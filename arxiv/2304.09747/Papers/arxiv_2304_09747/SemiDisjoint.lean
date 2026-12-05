module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. J. Amsberry, J. A. Bergquist, T. A.
   Horstkamp, M. H. Lee, D. N. Yetter, "Complementation of Subquandles", arXiv:2304.09747 (v1),
   https://arxiv.org/abs/2304.09747, DOI: https://doi.org/10.2140/involve.2025.18.417. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Augmented
public import PaperLib.Algebra.Quandle.Constructions
public import PaperLib.Algebra.Quandle.EnvelopingGroup
public import PaperLib.Algebra.Quandle.Subrack
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.GroupTheory.Perm.Support

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# Tait Quandle, Transpositions, Augmentations, and EGTY Semi-Disjoint Unions

Section 2 and the Section 3 join counterexample of Amsberry, Bergquist, Horstkamp, Lee, and Yetter,
*Complementation of Subquandles* (`arXiv:2304.09747v1`), isolated in
`namespace Papers.«arxiv-2304.09747»`, bridging the paper's right-distributive convention
$x \triangleright y$ with Mathlib's left-distributive convention `y ◃ x`:
- the three-element Tait quandle `Quandle.Tait3`, its isomorphism with `Quandle.Dihedral 3`, and
  the non-union subquandle join witness `{1} ⊔ {2} = ⊤`;
- the transposition subquandle `Quandle.transpositionSubquandle α` of `Quandle.Conj (Equiv.Perm α)`
  and the $S_3$ realization `Quandle.tait3EquivTranspositionsFin3`;
- the category `QuandleCat`, the adjunction `Quandle.adconjFunctor ⊣ Quandle.conjFunctor`, and
  disproofs of the inverted conjugation formula in Example 2.4 (`Erratum 3`);
- Joyce's normality theorem `Rack.innerAutSubgroup_normal_recall`, Joyce augmentations
  `Quandle.Augmentation`, equivalence with `Rack.IsAugmentedQuandle` / `Rack.Augmented`, canonical
  inner/automorphism/universal augmentations, initiality of `Quandle.Augmentation.universal`,
  uniqueness of `Rack.envelAutAction`, and orbit subquandles `Rack.orbitSubquandle`;
- infinite Alexander subshelf counterexample (`Erratum 4`) and finite / involutory sharp repairs
  `Subrack.subrack_of_subshelf_finite` and `Subrack.subrack_of_subshelf_isInvolutory`;
- EGTY semi-disjoint unions `Quandle.SemiDisjoint`, the mesh criterion
  `Quandle.isMesh_iff_self_distrib`, a finite disproof of distinct-triple quantification at $n = 2$,
  and unique semi-disjoint decompositions along `Inn(Q)`-invariant partitions and `Inn(Q)`-orbits.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations (all inside `namespace Papers.«arxiv-2304.09747»`)
- `Subrack.singleton`, `Subrack.closure_singleton`, `Subrack.coe_closure_singleton`,
  `Subrack.subrack_of_subshelf_finite`, `Subrack.subrack_of_subshelf_isInvolutory`: singleton
  subquandles and sharp subrack repairs of Definition 2.12.
- `Quandle.Tait3`, `Quandle.tait3EquivDihedral3`,
  `Quandle.Tait3.not_exists_subquandle_coe_pair_one_two`,
  `Quandle.Tait3.closure_one_sup_closure_two`: Tait quandle, dihedral isomorphism, and join witness.
- `Quandle.Conj.toGroup`, `Quandle.transpositionSubquandle`,
  `Quandle.tait3EquivTranspositionsFin3`, `Quandle.not_bijective_wrongConjAct`,
  `Quandle.not_rightSelfDistrib_wrongConjAct_perm_fin3`,
  `Quandle.exists_subshelf_not_subquandle_alexander_rat`: transposition subquandle, $S_3$
  realization, and Errata 3--4 counterexamples.
- `QuandleCat`, `Quandle.conjFunctor`, `Quandle.adconjFunctor`, `Quandle.adconjAdjunction`:
  bundled category of quandles and `Adconj ⊣ Conj` adjunction.
- `Quandle.Augmentation`, `Quandle.Augmentation.RightCarrier`,
  `Quandle.Augmentation.equivAugmented`, `Quandle.Augmentation.ofAugmentedQuandle`,
  `Quandle.Augmentation.toAutHom`, `Quandle.Augmentation.inner`, `Quandle.Augmentation.aut`,
  `Quandle.Augmentation.universal`, `Quandle.Augmentation.Hom`,
  `Quandle.Augmentation.instUniqueHomUniversal`,
  `Quandle.Augmentation.existsUnique_monoidHom_universal`, `Rack.innerAutSubgroup_normal_recall`,
  `Rack.existsUnique_envelAutAction`, `Rack.orbitSubquandle`: Joyce augmentations, equivalence with
  `Rack.IsAugmentedQuandle`, initiality, Figure 2 uniqueness, normality recall, and orbit
  subquandles.
- `Quandle.SemiDisjoint`, `Quandle.SemiDisjoint.rawAct`, `Quandle.SemiDisjoint.rawInvAct`,
  `Quandle.IsMesh`, `Quandle.SemiDisjoint.instQuandle`, `Quandle.SemiDisjoint.summandSubquandle`,
  `Quandle.SemiDisjoint.summandInclusion`, `Quandle.isMesh_iff_self_distrib`,
  `Quandle.isMesh_iff_distinct_triples`,
  `Quandle.exists_fin2_vacuous_distinct_triples_not_self_distrib`: semi-disjoint union and meshes.
- `Quandle.partitionMesh`, `Quandle.instIsMeshPartitionMesh`, `Quandle.partitionSemiDisjointEquiv`,
  `Quandle.eq_partitionMesh_of_shelfHom`, `Quandle.orbitClassSubquandle`, `Quandle.orbitMesh`,
  `Quandle.orbitDecompEquiv`, `Quandle.eq_orbitMesh_of_shelfHom`, `Quandle.orbitFinMesh`,
  `Quandle.orbitDecompFinEquiv`, `Quandle.eq_orbitFinMesh_of_shelfHom`: partition/orbit
  decompositions and mesh uniqueness.

## Source correspondence
`main.tex` (`arXiv:2304.09747v1`, Section 2, lines 119--263, and
Section 3, line 269):
- Example 2.2 (lines 130--144) & Section 3 (line 269): `Quandle.Tait3`,
  `Quandle.tait3EquivDihedral3`, `Subrack.coe_closure_singleton`,
  `Quandle.Tait3.not_exists_subquandle_coe_pair_one_two`,
  `Quandle.Tait3.closure_one_sup_closure_two`, `Quandle.Tait3.sup_closure_one_two_ne_union`.
- Example 2.3 (lines 146--148): `Quandle.transpositionSubquandle`,
  `Quandle.tait3EquivTranspositionsFin3`.
- Example 2.4 & prose (lines 150--155): `Quandle.not_bijective_wrongConjAct`,
  `Quandle.not_rightSelfDistrib_wrongConjAct_perm_fin3`, `QuandleCat`, `Quandle.conjFunctor`,
  `Quandle.adconjFunctor`, `Quandle.adconjAdjunction`.
- Normality of `Inn(Q)` (line 181): `Rack.innerAutSubgroup_normal_recall`.
- Definition 2.11, Joyce equivalence prose & Figure 2 (lines 193--233): `Quandle.Augmentation`,
  `Quandle.Augmentation.RightCarrier`, `Quandle.Augmentation.equivAugmented`,
  `Quandle.Augmentation.ofAugmentedQuandle`, `Quandle.Augmentation.inner`,
  `Quandle.Augmentation.aut`, `Quandle.Augmentation.universal`,
  `Quandle.Augmentation.instUniqueHomUniversal`,
  `Quandle.Augmentation.existsUnique_monoidHom_universal`, `Rack.existsUnique_envelAutAction`,
  `Rack.orbitSubquandle`.
- Definition 2.12 (lines 208--210): `Quandle.exists_subshelf_not_subquandle_alexander_rat`,
  `Subrack.subrack_of_subshelf_finite`, `Subrack.subrack_of_subshelf_isInvolutory`.
- Definition 2.13 (`\label{semi-disjoint}`): `Quandle.SemiDisjoint`, `Quandle.IsMesh`,
  `Quandle.SemiDisjoint.instQuandle`.
- Theorem 2.14 (`\label{meshcriterion}`): `Quandle.isMesh_iff_self_distrib`,
  `Quandle.isMesh_iff_distinct_triples`,
  `Quandle.exists_fin2_vacuous_distinct_triples_not_self_distrib`.
- Theorem 2.15 (`\label{orbitDecomp}`) & prose uniqueness (line 216): `Quandle.partitionMesh`,
  `Quandle.partitionSemiDisjointEquiv`, `Quandle.eq_partitionMesh_of_shelfHom`,
  `Quandle.orbitDecompEquiv`, `Quandle.eq_orbitMesh_of_shelfHom`, `Quandle.orbitDecompFinEquiv`,
  `Quandle.eq_orbitFinMesh_of_shelfHom`.

## Formalization notes
- **Theorem 2.14 (`\label{meshcriterion}`, `main.tex:242`, `arXiv:2304.09747v1`)**: Quantifying
  Condition (1) over pairwise distinct triples $(i, j, k)$ is equivalent to $i \ne j$ when $n \ge 3$
  (`Quandle.isMesh_iff_distinct_triples`), but is vacuously true at $n = 2$ (used in
  `\label{equivalenceTheorem}`, line 335) even when self-distributivity fails. `Quandle.IsMesh`
  quantifies Condition (1) over $i \ne j$ and Condition (2) over pairwise distinct $i, j, k$
  (`Quandle.isMesh_iff_self_distrib`), and
  `Quandle.exists_fin2_vacuous_distinct_triples_not_self_distrib` gives an explicit finite disproof
  at $n = 2$ (`Q 0 = Quandle.Dihedral 3`, `Q 1 = Shelf.Trivial Bool`).
- **Example 2.4 (`main.tex:150--152`, `arXiv:2304.09747v1`)**: The compiled text writes
  $x \triangleright y = x^{-1} y x$ instead of $y^{-1} x y$. For every nontrivial group $G$,
  $x \mapsto x^{-1} \cdot 1 \cdot x$ is constant and fails bijectivity
  (`Quandle.not_bijective_wrongConjAct`), and on $S_3$ right self-distributivity also fails
  (`Quandle.not_rightSelfDistrib_wrongConjAct_perm_fin3`).
- **Definition 2.12 (`main.tex:208--210`, `arXiv:2304.09747v1`)**: The compiled text claims that
  closure under $\triangleright|_{Q'}$ suffices for $Q' \subseteq Q$ to be a subquandle. In the
  infinite Alexander quandle `Quandle.Alexander ℚ ℚ (Units.mk0 2 two_ne_zero)`, $\mathbb{Z}
  \subseteq \mathbb{Q}$ is closed under $\triangleright$ yet fails closure under
  $\triangleright^{-1}$ and left-multiplication surjectivity
  (`Quandle.exists_subshelf_not_subquandle_alexander_rat`). Closure under $\triangleright$ does
  suffice when $Q'$ is finite (`Subrack.subrack_of_subshelf_finite`) or when $Q$ is involutory
  (`Subrack.subrack_of_subshelf_isInvolutory`).
-/

public section

namespace Papers.arxiv_2304_09747

open scoped Quandles
open CategoryTheory

universe u

/-! ### 1. Singleton Subquandles and the Tait Quandle `Quandle.Tait3` -/

namespace Subrack
section Singleton
variable {Q : Type*} [Quandle Q]
/-- Single-element subquandle `{x}` of a quandle `Q`. -/
@[expose] def singleton (x : Q) : Subquandle Q where
  carrier := {x}
  act_mem' {a b} ha hb := by
    rw [Set.mem_singleton_iff] at ha hb ⊢; rw [ha, hb, _root_.Quandle.fix]
  invAct_mem' {a b} ha hb := by
    rw [Set.mem_singleton_iff] at ha hb ⊢; rw [ha, hb, _root_.Quandle.fix_inv]
@[simp, grind =] theorem mem_singleton {x y : Q} : y ∈ singleton x ↔ y = x := Iff.rfl
@[simp] theorem coe_singleton (x : Q) : ((singleton x : Subquandle Q) : Set Q) = {x} := rfl
/-- In any quandle `Q`, the subquandle generated by `{x}` is `Subrack.singleton x`. -/
theorem closure_singleton (x : Q) : _root_.Subrack.closure ({x} : Set Q) = singleton x :=
  le_antisymm (_root_.Subrack.closure_le.mpr Set.Subset.rfl)
    (Set.singleton_subset_iff.mpr (_root_.Subrack.subset_closure rfl))
/-- In any quandle `Q`, the underlying set of `Subrack.closure {x}` is `{x}`. -/
theorem coe_closure_singleton (x : Q) :
    ((_root_.Subrack.closure ({x} : Set Q) : Subquandle Q) : Set Q) = {x} := by
  rw [closure_singleton, coe_singleton]
end Singleton

section SubshelfRepairs
/-- Every finite subshelf of a rack `R` is closed under `◃⁻¹` and forms a subrack. -/
theorem subrack_of_subshelf_finite {R : Type*} [Rack R] (U : Subshelf R) [Finite U] :
    ∃ V : _root_.Subrack R, (V : Set R) = (U : Set R) :=
  ⟨U.toSubrackOfFinite, Set.ext fun _ ↦ U.mem_toSubrackOfFinite⟩

/-- Every subshelf of an involutory rack `R` is closed under `◃⁻¹` and forms a subrack. -/
theorem subrack_of_subshelf_isInvolutory {R : Type*} [Rack R] (h : _root_.Rack.IsInvolutory R)
    (U : Subshelf R) :
    ∃ V : _root_.Subrack R, (V : Set R) = (U : Set R) :=
  ⟨{ toSubshelf := U
     invAct_mem' := fun {x y} hx hy ↦ by
       rw [(_root_.Rack.isInvolutory_iff_invAct_eq_act.mp h) x y]
       exact U.act_mem hx hy }, rfl⟩
end SubshelfRepairs
end Subrack

namespace Quandle
/-- Three-element carrier `{1, 2, 3}` of the Tait quandle $\mathbf{T}_3$. -/
inductive Tait3 : Type
  /-- First element `1` of the Tait quandle. -/ | one : Tait3
  /-- Second element `2` of the Tait quandle. -/ | two : Tait3
  /-- Third element `3` of the Tait quandle. -/ | three : Tait3
  deriving DecidableEq

namespace Tait3
/-- `Quandle.Tait3` is inhabited by `Tait3.one`. -/
instance instInhabited : Inhabited Tait3 := ⟨.one⟩
/-- `Quandle.Tait3` is nontrivial (`one ≠ two`). -/
instance instNontrivial : Nontrivial Tait3 := ⟨⟨.one, .two, by decide⟩⟩
/-- Canonical equivalence between `Quandle.Tait3` and `Fin 3`. -/
def equivFin3 : Tait3 ≃ Fin 3 where
  toFun | .one => 0 | .two => 1 | .three => 2
  invFun | 0 => .one | 1 => .two | 2 => .three
  left_inv x := by cases x <;> rfl
  right_inv i := by revert i; decide
/-- `Quandle.Tait3` carries a canonical `Fintype` structure of cardinality `3`. -/
instance instFintype : Fintype Tait3 := Fintype.ofEquiv (Fin 3) equivFin3.symm
/-- `Quandle.Tait3` has exactly `3` elements. -/
@[simp] theorem card : Fintype.card Tait3 = 3 := by decide

/-- Binary operation on `Quandle.Tait3` sending `(x, x) ↦ x` and distinct pairs to the third
element. -/
@[expose] def op : Tait3 → Tait3 → Tait3
  | .one, .one => .one | .one, .two => .three | .one, .three => .two
  | .two, .one => .three | .two, .two => .two | .two, .three => .one
  | .three, .one => .two | .three, .two => .one | .three, .three => .three

/-- Explicit quandle structure on `Quandle.Tait3`. -/
instance instQuandle : Quandle Tait3 where
  act := op; invAct := op
  self_distrib {x y z} := by cases x <;> cases y <;> cases z <;> rfl
  left_inv x y := by cases x <;> cases y <;> rfl
  right_inv x y := by cases x <;> cases y <;> rfl
  fix {x} := by cases x <;> rfl

@[simp, grind =] theorem one_act_two : (.one : Tait3) ◃ .two = .three := rfl
@[simp, grind =] theorem one_act_three : (.one : Tait3) ◃ .three = .two := rfl
@[simp, grind =] theorem two_act_one : (.two : Tait3) ◃ .one = .three := rfl
@[simp, grind =] theorem two_act_three : (.two : Tait3) ◃ .three = .one := rfl
@[simp, grind =] theorem three_act_one : (.three : Tait3) ◃ .one = .two := rfl
@[simp, grind =] theorem three_act_two : (.three : Tait3) ◃ .two = .one := rfl

/-- `Quandle.Tait3` is an involutory quandle (a kei). -/
theorem isInvolutory : Rack.IsInvolutory Tait3 := fun x y ↦ by cases x <;> cases y <;> rfl
/-- In `Quandle.Tait3`, `.one ◃ .two = .three` lies outside `{.one, .two}`. -/
theorem act_notMem_pair_one_two : (.one : Tait3) ◃ .two ∉ ({.one, .two} : Set Tait3) := by decide

/-- The two-element union `{.one, .two}` is not the underlying set of any subquandle of
`Quandle.Tait3`. -/
theorem not_exists_subquandle_coe_pair_one_two :
    ¬ ∃ U : Subquandle Tait3, (U : Set Tait3) = {.one, .two} := by
  rintro ⟨U, hU⟩
  have h1 : (.one : Tait3) ∈ U := by change (.one : Tait3) ∈ (U : Set Tait3); rw [hU]; simp
  have h2 : (.two : Tait3) ∈ U := by change (.two : Tait3) ∈ (U : Set Tait3); rw [hU]; simp
  have h3 : (.one : Tait3) ◃ .two ∈ (U : Set Tait3) := U.act_mem h1 h2
  rw [hU] at h3; exact act_notMem_pair_one_two h3

/-- In `Quandle.Tait3`, the subquandle join of `{.one}` and `{.two}` is the entire quandle `⊤`. -/
theorem closure_one_sup_closure_two :
    Subrack.closure ({.one} : Set Tait3) ⊔ Subrack.closure ({.two} : Set Tait3) = ⊤ := by
  rw [eq_top_iff]; intro x _
  let J : Subquandle Tait3 :=
    Subrack.closure ({.one} : Set Tait3) ⊔ Subrack.closure ({.two} : Set Tait3)
  have h1 : (.one : Tait3) ∈ J :=
    (IsConcreteLE.le_iff.mp (le_sup_left : Subrack.closure {.one} ≤ J)) (Subrack.subset_closure rfl)
  have h2 : (.two : Tait3) ∈ J :=
    (IsConcreteLE.le_iff.mp (le_sup_right : Subrack.closure {.two} ≤ J))
      (Subrack.subset_closure rfl)
  cases x with
  | one => exact h1 | two => exact h2 | three => exact one_act_two ▸ J.act_mem h1 h2

/-- Witness that the join of two subquandles need not equal their set-theoretic union: in
`Quandle.Tait3`, `{.one}` and `{.two}` have join `⊤`, strictly larger than `{.one} ∪ {.two}`. -/
theorem sup_closure_one_two_ne_union :
    (((Subrack.closure ({.one} : Set Tait3) ⊔ Subrack.closure ({.two} : Set Tait3) :
        Subquandle Tait3) : Set Tait3)) ≠
      (Subrack.closure ({.one} : Set Tait3) : Set Tait3) ∪
        (Subrack.closure ({.two} : Set Tait3) : Set Tait3) := by
  rw [closure_one_sup_closure_two, Subrack.coe_top, Subrack.coe_closure_singleton,
    Subrack.coe_closure_singleton]; intro h
  rcases (h ▸ Set.mem_univ Tait3.three : Tait3.three ∈ ({.one} : Set Tait3) ∪ {.two}) with h1 | h2
  · exact absurd (Set.mem_singleton_iff.mp h1) (by decide)
  · exact absurd (Set.mem_singleton_iff.mp h2) (by decide)
end Tait3

/-- Explicit quandle isomorphism between `Quandle.Tait3` and `Quandle.Dihedral 3`. -/
@[expose] def tait3EquivDihedral3 : Tait3 ≃◃ _root_.Quandle.Dihedral 3 where
  toFun
    | .one => _root_.Quandle.Dihedral.ofZMod 1
    | .two => _root_.Quandle.Dihedral.ofZMod 2
    | .three => _root_.Quandle.Dihedral.ofZMod 0
  invFun x :=
    if _root_.Quandle.Dihedral.toZMod x = 1 then .one
    else if _root_.Quandle.Dihedral.toZMod x = 2 then .two else .three
  left_inv x := by cases x <;> decide
  right_inv x := by
    obtain ⟨z, rfl⟩ : ∃ z : ZMod 3, _root_.Quandle.Dihedral.ofZMod z = x :=
      ⟨_root_.Quandle.Dihedral.toZMod x, by simp⟩
    revert z; decide
  map_act' {x y} := by cases x <;> cases y <;> decide
@[simp, grind =] theorem tait3EquivDihedral3_one :
    tait3EquivDihedral3 .one = _root_.Quandle.Dihedral.ofZMod 1 := rfl
@[simp, grind =] theorem tait3EquivDihedral3_two :
    tait3EquivDihedral3 .two = _root_.Quandle.Dihedral.ofZMod 2 := rfl
@[simp, grind =] theorem tait3EquivDihedral3_three :
    tait3EquivDihedral3 .three = _root_.Quandle.Dihedral.ofZMod 0 := rfl

/-! ### 2. Symmetric-Group Transposition Subquandle and Errata 3--4 Counterexamples -/

/-- Views an element of `Quandle.Conj G` in the underlying group `G`. -/
@[expose] def Conj.toGroup {G : Type*} (x : _root_.Quandle.Conj G) : G := x
/-- Views an element of a group `G` as an element of `Quandle.Conj G`. -/
@[expose] def Conj.ofGroup {G : Type*} (g : G) : _root_.Quandle.Conj G := g
@[simp, grind =] theorem Conj.toGroup_ofGroup {G : Type*} (g : G) :
    Conj.toGroup (Conj.ofGroup g) = g := rfl
@[simp, grind =] theorem Conj.ofGroup_toGroup {G : Type*} (x : _root_.Quandle.Conj G) :
    Conj.ofGroup (Conj.toGroup x) = x := rfl
@[grind =] theorem Conj.toGroup_act {G : Type*} [Group G] (x y : _root_.Quandle.Conj G) :
    Conj.toGroup (x ◃ y) = Conj.toGroup x * Conj.toGroup y * (Conj.toGroup x)⁻¹ := rfl
@[grind =] theorem Conj.toGroup_invAct {G : Type*} [Group G] (x y : _root_.Quandle.Conj G) :
    Conj.toGroup (x ◃⁻¹ y) = (Conj.toGroup x)⁻¹ * Conj.toGroup y * Conj.toGroup x := by
  change (x ◃⁻¹ y : G) = _; rw [_root_.Quandle.conj_invAct_eq]; rfl

/-- Conjugating a transposition `τ` in `Quandle.Conj (Equiv.Perm α)` by any permutation `π` yields
another transposition. -/
theorem Conj.isSwap_act {α : Type*} [DecidableEq α] (π : _root_.Quandle.Conj (Equiv.Perm α))
    {τ : _root_.Quandle.Conj (Equiv.Perm α)} (hτ : (Conj.toGroup τ).IsSwap) :
    (Conj.toGroup (π ◃ τ)).IsSwap := by
  obtain ⟨a, b, hab, hswap⟩ := hτ
  let p : Equiv.Perm α := Conj.toGroup π
  refine ⟨p a, p b, p.injective.ne hab, ?_⟩
  change p * Conj.toGroup τ * p⁻¹ = Equiv.swap (p a) (p b); rw [hswap]; ext z
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def]
  by_cases hza : z = p a
  · subst hza; simp
  · by_cases hzb : z = p b
    · subst hzb; simp [p.injective.ne hab.symm]
    · have hza' : p.symm z ≠ a := fun h ↦ hza (by rw [← h, p.apply_symm_apply])
      have hzb' : p.symm z ≠ b := fun h ↦ hzb (by rw [← h, p.apply_symm_apply])
      simp [hza, hzb, hza', hzb']

/-- For any type `α` with decidable equality, the transpositions `{σ | σ.IsSwap}` form a subquandle
of the conjugation quandle `Quandle.Conj (Equiv.Perm α)`. -/
@[expose] def transpositionSubquandle (α : Type*) [DecidableEq α] :
    Subquandle (_root_.Quandle.Conj (Equiv.Perm α)) where
  carrier := {σ | (Conj.toGroup σ).IsSwap}
  act_mem' {π _} _ hτ := Conj.isSwap_act π hτ
  invAct_mem' {π _} _ hτ := by
    have h := Conj.isSwap_act (Conj.ofGroup (Conj.toGroup π)⁻¹) hτ
    rwa [Conj.toGroup_act, Conj.toGroup_ofGroup, inv_inv, ← Conj.toGroup_invAct] at h
@[simp, grind =] theorem mem_transpositionSubquandle {α : Type*} [DecidableEq α]
    {σ : _root_.Quandle.Conj (Equiv.Perm α)} :
    σ ∈ transpositionSubquandle α ↔ (Conj.toGroup σ).IsSwap := Iff.rfl
@[simp] theorem coe_transpositionSubquandle (α : Type*) [DecidableEq α] :
    ((transpositionSubquandle α : Subquandle (_root_.Quandle.Conj (Equiv.Perm α))) :
      Set (_root_.Quandle.Conj (Equiv.Perm α))) = {σ | (Conj.toGroup σ).IsSwap} := rfl

/-- Explicit quandle isomorphism realizing `Quandle.Tait3` as `transpositionSubquandle (Fin 3)`. -/
@[expose] def tait3EquivTranspositionsFin3 : Tait3 ≃◃ transpositionSubquandle (Fin 3) where
  toFun
    | .one => ⟨Conj.ofGroup (Equiv.swap 1 2), ⟨1, 2, by decide, rfl⟩⟩
    | .two => ⟨Conj.ofGroup (Equiv.swap 0 2), ⟨0, 2, by decide, rfl⟩⟩
    | .three => ⟨Conj.ofGroup (Equiv.swap 0 1), ⟨0, 1, by decide, rfl⟩⟩
  invFun σ :=
    if Conj.toGroup σ.1 0 = 0 then .one else if Conj.toGroup σ.1 1 = 1 then .two else .three
  left_inv x := by cases x <;> decide
  right_inv := by
    rintro ⟨σ, ⟨a, b, hab, hσ⟩⟩; apply Subtype.ext; change Conj.ofGroup _ = σ
    have hσ' : σ = Conj.ofGroup (Equiv.swap a b) := hσ
    subst hσ'; revert a b hab; decide
  map_act' {x y} := by cases x <;> cases y <;> apply Subtype.ext <;> decide
@[simp, grind =] theorem coe_tait3EquivTranspositionsFin3_one :
    ((tait3EquivTranspositionsFin3 .one : transpositionSubquandle (Fin 3)) :
      _root_.Quandle.Conj (Equiv.Perm (Fin 3))) = Conj.ofGroup (Equiv.swap 1 2) := rfl
@[simp, grind =] theorem coe_tait3EquivTranspositionsFin3_two :
    ((tait3EquivTranspositionsFin3 .two : transpositionSubquandle (Fin 3)) :
      _root_.Quandle.Conj (Equiv.Perm (Fin 3))) = Conj.ofGroup (Equiv.swap 0 2) := rfl
@[simp, grind =] theorem coe_tait3EquivTranspositionsFin3_three :
    ((tait3EquivTranspositionsFin3 .three : transpositionSubquandle (Fin 3)) :
      _root_.Quandle.Conj (Equiv.Perm (Fin 3))) = Conj.ofGroup (Equiv.swap 0 1) := rfl

/-- For every nontrivial group `G`, right multiplication at `1` by the inverted conjugation formula
`x ↦ x⁻¹ * 1 * x` is constant and therefore fails bijectivity. -/
theorem not_bijective_wrongConjAct {G : Type*} [Group G] [Nontrivial G] :
    ¬ Function.Bijective (fun x : G ↦ x⁻¹ * (1 : G) * x) := by
  intro hbij
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact hab (hbij.1 (by simp))

/-- In `Equiv.Perm (Fin 3)`, the inverted conjugation formula `(x, y) ↦ x⁻¹ * y * x` also fails
right self-distributivity. -/
theorem not_rightSelfDistrib_wrongConjAct_perm_fin3 :
    ∃ x y z : Equiv.Perm (Fin 3),
      ((x⁻¹ * y * x)⁻¹ * z * (x⁻¹ * y * x)) ≠
        ((x⁻¹ * z * x)⁻¹ * (y⁻¹ * z * y) * (x⁻¹ * z * x)) :=
  ⟨Equiv.swap 0 1, 1, Equiv.swap 0 2, by decide⟩

/-- In the infinite Alexander quandle `Quandle.Alexander ℚ ℚ (Units.mk0 2 two_ne_zero)`, the
integer subset `ℤ ⊆ ℚ` is closed under `◃` (hence a `Subshelf`), yet is not the carrier of any
`Subquandle` and its restricted left action by `0` fails to be surjective. -/
theorem exists_subshelf_not_subquandle_alexander_rat :
    ∃ U : Subshelf (_root_.Quandle.Alexander ℚ ℚ (Units.mk0 (2 : ℚ) two_ne_zero)),
      (U : Set (_root_.Quandle.Alexander ℚ ℚ (Units.mk0 (2 : ℚ) two_ne_zero))) =
        {x | ∃ n : ℤ, x.val = (n : ℚ)} ∧
      (¬ ∃ V : Subquandle (_root_.Quandle.Alexander ℚ ℚ (Units.mk0 (2 : ℚ) two_ne_zero)),
        (V : Set (_root_.Quandle.Alexander ℚ ℚ (Units.mk0 (2 : ℚ) two_ne_zero))) =
          (U : Set (_root_.Quandle.Alexander ℚ ℚ (Units.mk0 (2 : ℚ) two_ne_zero)))) ∧
      (∃ a : U, ¬ Function.Surjective (fun y : U ↦ a ◃ y)) := by
  let t : ℚˣ := Units.mk0 (2 : ℚ) two_ne_zero
  let Q := _root_.Quandle.Alexander ℚ ℚ t
  let U : Subshelf Q :=
    { carrier := {x : Q | ∃ n : ℤ, x.val = (n : ℚ)}
      act_mem' := by
        rintro x y ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨2 * n - m, ?_⟩
        rw [_root_.Quandle.Alexander.act_eq, _root_.Quandle.Alexander.val_ofVal, hm, hn]
        change (2 : ℚ) * (n : ℚ) + (1 - (2 : ℚ)) * (m : ℚ) = ((2 * n - m : ℤ) : ℚ)
        push_cast; ring }
  have hhalf : ∀ k : ℤ, (2 : ℚ)⁻¹ ≠ (k : ℚ) := by
    intro k hk
    have h1 : (1 : ℚ) = 2 * (k : ℚ) := by
      have := congrArg (fun q : ℚ ↦ (2 : ℚ) * q) hk
      simpa using this
    have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast h1
    omega
  refine ⟨U, rfl, ?_, ?_⟩
  · rintro ⟨V, hV⟩
    have h0 : (_root_.Quandle.Alexander.ofVal (0 : ℚ) : Q) ∈ V := by
      change (_root_.Quandle.Alexander.ofVal (0 : ℚ) : Q) ∈ (V : Set Q)
      rw [hV]; exact ⟨0, by simp⟩
    have h1 : (_root_.Quandle.Alexander.ofVal (1 : ℚ) : Q) ∈ V := by
      change (_root_.Quandle.Alexander.ofVal (1 : ℚ) : Q) ∈ (V : Set Q)
      rw [hV]; exact ⟨1, by simp⟩
    have hinv : ((_root_.Quandle.Alexander.ofVal (0 : ℚ) : Q) ◃⁻¹
        _root_.Quandle.Alexander.ofVal (1 : ℚ)) ∈ (U : Set Q) := by
      rw [← hV]; exact V.invAct_mem h0 h1
    obtain ⟨k, hk⟩ := hinv
    rw [_root_.Quandle.Alexander.invAct_eq, _root_.Quandle.Alexander.val_ofVal,
      _root_.Quandle.Alexander.val_ofVal, _root_.Quandle.Alexander.val_ofVal] at hk
    have hk' : (2 : ℚ)⁻¹ = (k : ℚ) := by simpa [t] using hk
    exact hhalf k hk'
  · refine ⟨⟨_root_.Quandle.Alexander.ofVal (0 : ℚ), ⟨0, by simp⟩⟩, fun hsurj ↦ ?_⟩
    obtain ⟨⟨y, ⟨k, hk⟩⟩, hy⟩ :=
      hsurj ⟨_root_.Quandle.Alexander.ofVal (1 : ℚ), ⟨1, by simp⟩⟩
    have hval := congrArg (fun z : U ↦ z.1.val) hy
    rw [Subshelf.coe_act, _root_.Quandle.Alexander.act_eq, _root_.Quandle.Alexander.val_ofVal,
      _root_.Quandle.Alexander.val_ofVal, _root_.Quandle.Alexander.val_ofVal, hk] at hval
    have h2 : (2 : ℤ) * k = 1 := by
      have hq : (2 : ℚ) * (k : ℚ) = 1 := by simpa [t] using hval
      exact_mod_cast hq
    omega
end Quandle

/-! ### 3. Bundled Category `QuandleCat` and the `Adconj ⊣ Conj` Adjunction -/

/-- Bundled category of quandles and quandle homomorphisms (`ShelfHom`). -/
structure QuandleCat : Type (u + 1) where
  /-- Underlying carrier type of a bundled quandle. -/ (carrier : Type u)
  /-- Quandle structure on `carrier`. -/ [str : Quandle carrier]

namespace QuandleCat
/-- Coercion of a bundled `QuandleCat` object to its underlying type. -/
instance instCoeSort : CoeSort QuandleCat.{u} (Type u) := ⟨QuandleCat.carrier⟩
/-- Canonical quandle instance on the underlying carrier of an object `X : QuandleCat`. -/
instance instQuandle (X : QuandleCat.{u}) : Quandle X := X.str
attribute [coe] QuandleCat.carrier
/-- Bundles a type `Q` equipped with `[Quandle Q]` as an object of `QuandleCat`. -/
abbrev of (Q : Type u) [Quandle Q] : QuandleCat.{u} := ⟨Q⟩
/-- Carrier of `QuandleCat.of Q` is definitionally `Q`. -/
theorem coe_of (Q : Type u) [Quandle Q] : ↑(QuandleCat.of Q) = Q := rfl
/-- `QuandleCat` is inhabited by `Shelf.Trivial PUnit`. -/
instance instInhabited : Inhabited QuandleCat.{u} := ⟨of (Shelf.Trivial PUnit.{u + 1})⟩

/-- Bundled morphisms in `QuandleCat`, wrapping `ShelfHom` (`X →◃ Y`). -/
@[ext] structure Hom (X Y : QuandleCat.{u}) where
  /-- Internal constructor wrapping a `ShelfHom` into `QuandleCat.Hom`. -/ _mkInternal ::
  /-- Underlying quandle homomorphism `X →◃ Y`. -/ hom' : X →◃ Y

/-- Category structure on `QuandleCat.{u}`. -/
instance instCategory : Category QuandleCat.{u} where
  Hom := Hom; id X := ⟨ShelfHom.id X⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- Concrete category structure on `QuandleCat.{u}` over `ShelfHom`. -/
instance instConcreteCategory : ConcreteCategory QuandleCat.{u} (· →◃ ·) where
  hom := Hom.hom'; ofHom := Hom._mkInternal; id_apply _ := rfl; comp_apply _ _ _ := rfl
/-- Extracts the underlying `ShelfHom` (`X →◃ Y`) from a morphism in `QuandleCat`. -/
abbrev Hom.hom {X Y : QuandleCat.{u}} (f : Hom X Y) : X →◃ Y :=
  ConcreteCategory.hom (C := QuandleCat) f
/-- Bundles a quandle homomorphism `f : X →◃ Y` as a morphism `of X ⟶ of Y` in `QuandleCat`. -/
abbrev ofHom {X Y : Type u} [Quandle X] [Quandle Y] (f : X →◃ Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := QuandleCat) f

@[ext] theorem ext {X Y : QuandleCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h
@[simp] theorem hom_id {X : QuandleCat.{u}} : (𝟙 X : X ⟶ X).hom = ShelfHom.id X := rfl
@[simp] theorem hom_comp {X Y Z : QuandleCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp] theorem hom_ofHom {X Y : Type u} [Quandle X] [Quandle Y] (f : X →◃ Y) :
    (ofHom f).hom = f := rfl
@[simp] theorem ofHom_hom {X Y : QuandleCat.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl
@[simp] theorem ofHom_id {X : Type u} [Quandle X] : ofHom (ShelfHom.id X) = 𝟙 (of X) := rfl
@[simp] theorem ofHom_comp {X Y Z : Type u} [Quandle X] [Quandle Y] [Quandle Z]
    (f : X →◃ Y) (g : Y →◃ Z) : ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl
theorem ofHom_apply {X Y : Type u} [Quandle X] [Quandle Y] (f : X →◃ Y) (x : X) :
    (ofHom f) x = f x := rfl
/-- Builds an isomorphism in `QuandleCat` from a quandle equivalence `X ≃◃ Y`. -/
def isoOfEquiv {X Y : Type u} [Quandle X] [Quandle Y] (e : X ≃◃ Y) : of X ≅ of Y where
  hom := ofHom e.toShelfHom; inv := ofHom e.symm.toShelfHom
  hom_inv_id := by ext x; simp
  inv_hom_id := by ext y; simp
end QuandleCat

namespace Quandle
/-- Conjugation quandle functor `Conj : GrpCat.{u} ⥤ QuandleCat.{u}` equipping every group with its
conjugation quandle structure. -/
@[expose] def conjFunctor : GrpCat.{u} ⥤ QuandleCat.{u} where
  obj G := QuandleCat.of (_root_.Quandle.Conj G)
  map f := QuandleCat.ofHom (_root_.Quandle.Conj.map f.hom)
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl
@[simp] theorem conjFunctor_obj (G : GrpCat.{u}) :
    conjFunctor.obj G = QuandleCat.of (_root_.Quandle.Conj G) := rfl
@[simp] theorem conjFunctor_map {G H : GrpCat.{u}} (f : G ⟶ H) :
    conjFunctor.map f = QuandleCat.ofHom (_root_.Quandle.Conj.map f.hom) := rfl

/-- Universal enveloping group functor `Adconj : QuandleCat.{u} ⥤ GrpCat.{u}` sending `Q` to
`Rack.EnvelGroup Q` and `f` to `Rack.EnvelGroup.mapHom f`. -/
@[expose] def adconjFunctor : QuandleCat.{u} ⥤ GrpCat.{u} where
  obj Q := GrpCat.of (_root_.Rack.EnvelGroup Q)
  map f := GrpCat.ofHom (_root_.Rack.EnvelGroup.mapHom f.hom)
  map_id _ := GrpCat.hom_ext _root_.Rack.EnvelGroup.mapHom_id
  map_comp f g := GrpCat.hom_ext (_root_.Rack.EnvelGroup.mapHom_comp g.hom f.hom)
@[simp] theorem adconjFunctor_obj (Q : QuandleCat.{u}) :
    adconjFunctor.obj Q = GrpCat.of (_root_.Rack.EnvelGroup Q) := rfl
@[simp] theorem adconjFunctor_map {Q₁ Q₂ : QuandleCat.{u}} (f : Q₁ ⟶ Q₂) :
    adconjFunctor.map f = GrpCat.ofHom (_root_.Rack.EnvelGroup.mapHom f.hom) := rfl

/-- Left adjointness `Adconj ⊣ Conj` (`Quandle.adconjFunctor ⊣ Quandle.conjFunctor`) between the
universal enveloping group functor and the conjugation quandle functor. -/
@[expose] def adconjAdjunction : adconjFunctor.{u} ⊣ conjFunctor.{u} :=
  Adjunction.mk'
    { homEquiv := fun Q G ↦
        { toFun := fun φ ↦
            QuandleCat.ofHom ((_root_.Rack.toEnvelGroup.map (R := Q) (G := G)).symm φ.hom)
          invFun := fun f ↦
            GrpCat.ofHom (_root_.Rack.toEnvelGroup.map (R := Q) (G := G) f.hom)
          left_inv := fun φ ↦
            GrpCat.hom_ext ((_root_.Rack.toEnvelGroup.map (R := Q) (G := G)).apply_symm_apply φ.hom)
          right_inv := fun f ↦
            QuandleCat.Hom.ext
              ((_root_.Rack.toEnvelGroup.map (R := Q) (G := G)).symm_apply_apply f.hom) }
      unit :=
        { app := fun Q ↦ QuandleCat.ofHom (_root_.Rack.toEnvelGroup Q)
          naturality := fun _ _ f ↦ by
            ext x; exact (_root_.Rack.EnvelGroup.mapHom_toEnvelGroup f.hom x).symm }
      counit :=
        { app := fun G ↦
            GrpCat.ofHom (_root_.Rack.toEnvelGroup.map (ShelfHom.id (_root_.Quandle.Conj G)))
          naturality := fun G₁ G₂ g ↦ GrpCat.hom_ext <| by
            change (_root_.Rack.toEnvelGroup.map (ShelfHom.id (_root_.Quandle.Conj G₂))).comp
                (_root_.Rack.EnvelGroup.mapHom (_root_.Quandle.Conj.map g.hom)) =
              g.hom.comp (_root_.Rack.toEnvelGroup.map (ShelfHom.id (_root_.Quandle.Conj G₁)))
            ext x; simp }
      homEquiv_unit := rfl
      homEquiv_counit := fun {Q G f} ↦ GrpCat.hom_ext <| by
        change _root_.Rack.toEnvelGroup.map (R := Q) (G := G) f.hom =
          (_root_.Rack.toEnvelGroup.map (ShelfHom.id (_root_.Quandle.Conj G))).comp
            (_root_.Rack.EnvelGroup.mapHom (R₁ := Q) (R₂ := _root_.Quandle.Conj G) f.hom)
        ext x; simp }
/-- `Quandle.adconjFunctor` is a left adjoint functor. -/
instance instIsLeftAdjointAdconjFunctor : adconjFunctor.{u}.IsLeftAdjoint :=
  ⟨conjFunctor.{u}, ⟨adconjAdjunction.{u}⟩⟩
/-- `Quandle.conjFunctor` is a right adjoint functor. -/
instance instIsRightAdjointConjFunctor : conjFunctor.{u}.IsRightAdjoint :=
  ⟨adconjFunctor.{u}, ⟨adconjAdjunction.{u}⟩⟩
@[simp] theorem adconjAdjunction_unit_app (Q : QuandleCat.{u}) :
    adconjAdjunction.unit.app Q = QuandleCat.ofHom (_root_.Rack.toEnvelGroup Q) := rfl
theorem adconjAdjunction_counit_app_toEnvelGroup (G : GrpCat.{u}) (g : _root_.Quandle.Conj G) :
    adconjAdjunction.counit.app G (_root_.Rack.toEnvelGroup (_root_.Quandle.Conj G) g) = g :=
  _root_.Rack.toEnvelGroup.map_toEnvelGroup (ShelfHom.id (_root_.Quandle.Conj G)) g
theorem adconjAdjunction_homEquiv_apply {Q : QuandleCat.{u}} {G : GrpCat.{u}}
    (φ : adconjFunctor.obj Q ⟶ G) :
    (adconjAdjunction.homEquiv Q G φ).hom =
      (_root_.Rack.toEnvelGroup.map (R := Q) (G := G)).symm φ.hom := rfl
theorem adconjAdjunction_homEquiv_symm_apply {Q : QuandleCat.{u}} {G : GrpCat.{u}}
    (f : Q ⟶ conjFunctor.obj G) :
    ((adconjAdjunction.homEquiv Q G).symm f).hom =
      _root_.Rack.toEnvelGroup.map (R := Q) (G := G) f.hom := by
  rw [Adjunction.homEquiv_counit]
  change (_root_.Rack.toEnvelGroup.map (ShelfHom.id (_root_.Quandle.Conj G))).comp
      (_root_.Rack.EnvelGroup.mapHom (R₁ := Q) (R₂ := _root_.Quandle.Conj G) f.hom) =
    _root_.Rack.toEnvelGroup.map (R := Q) (G := G) f.hom
  ext x; simp
end Quandle

/-! ### 4. Joyce Augmentations, Initiality of `EnvelGroup`, Figure 2, and Orbit Subquandles -/

namespace Quandle
/-- A **Joyce augmentation** of a quandle `Q` in a group `G` (in the left-action convention):
a map `map : Q → G` together with a left group action `action : G → (Q →◃ Q)` of `G` on `Q` by
quandle homomorphisms satisfying `r ◃ q = action (map r) q` and conjugation equivariance
`map (action g q) = g * map q * g⁻¹`. -/
structure Augmentation (Q : Type*) [Quandle Q] (G : Type*) [Group G] where
  /-- Augmentation map `|·| : Q → G`. -/ map : Q → G
  /-- Group action of `G` on `Q` by quandle endomorphisms. -/ action : G → (Q →◃ Q)
  /-- Identity group element acts as the identity on `Q`. -/ one_action : ∀ q : Q, action 1 q = q
  /-- Group multiplication acts by composition on `Q`. -/
  mul_action : ∀ (g h : G) (q : Q), action (g * h) q = action g (action h q)
  /-- Compatibility `r ◃ q = action (map r) q` recovering the quandle operation on `Q`. -/
  act_eq : ∀ r q : Q, r ◃ q = action (map r) q
  /-- Equivariance of `map` with respect to `action` and conjugation in `G`. -/
  equivariant : ∀ (g : G) (q : Q), map (action g q) = g * map q * g⁻¹

namespace Augmentation
section Basic
variable {Q G : Type*} [Quandle Q] [Group G] (A : Augmentation Q G)
attribute [scoped simp, scoped grind =] one_action mul_action equivariant
@[simp, grind =] theorem action_inv_self (g : G) (q : Q) : A.action g⁻¹ (A.action g q) = q := by
  rw [← A.mul_action, inv_mul_cancel, A.one_action]
@[simp, grind =] theorem apply_action_inv (g : G) (q : Q) : A.action g (A.action g⁻¹ q) = q := by
  rw [← A.mul_action, mul_inv_cancel, A.one_action]
@[simp, grind =] theorem action_map_self (q : Q) : A.action (A.map q) q = q := by
  rw [← A.act_eq, _root_.Quandle.fix]
/-- Every augmentation map `Q → G` intertwines `◃` with conjugation in `G`. -/
theorem map_act (r q : Q) : A.map (r ◃ q) = A.map r * A.map q * (A.map r)⁻¹ := by
  rw [A.act_eq, A.equivariant]
/-- Canonical quandle homomorphism `Q →◃ Quandle.Conj G` underlying a Joyce augmentation. -/
@[expose] def toConjHom : Q →◃ _root_.Quandle.Conj G := ⟨A.map, fun {r q} ↦ A.map_act r q⟩
@[simp, grind =] theorem toConjHom_apply (q : Q) : A.toConjHom q = A.map q := rfl
/-- Every Joyce augmentation action upgrades automatically to `G →* (Q ≃◃ Q)`. -/
@[expose] def toAutHom : G →* (Q ≃◃ Q) where
  toFun g := ⟨⟨A.action g, A.action g⁻¹, A.action_inv_self g, A.apply_action_inv g⟩,
    (A.action g).map_act⟩
  map_one' := by ext q; exact A.one_action q
  map_mul' g h := by ext q; exact A.mul_action g h q
@[simp, grind =] theorem toAutHom_apply (g : G) (q : Q) : A.toAutHom g q = A.action g q := rfl
end Basic

section AugmentedBridge
variable {Q G : Type*} [Quandle Q] [Group G]

/-- Thin carrier wrapper equipping `Q` with the opposite right `G`-action
`MulOpposite.op g • ofVal q = ofVal (A.action g⁻¹ q)` induced by a Joyce augmentation
`A : Augmentation Q G`. -/
@[ext] structure RightCarrier (A : Augmentation Q G) where
  /-- Wraps an element of `Q` into `Augmentation.RightCarrier A`. -/ ofVal ::
  /-- Underlying element of `Q`. -/ val : Q

namespace RightCarrier
variable {A : Augmentation Q G}
@[simp] theorem val_ofVal (q : Q) : (ofVal q : RightCarrier A).val = q := rfl
@[simp, grind =] theorem ofVal_val (x : RightCarrier A) : ofVal x.val = x := rfl

/-- Right `G`-action on `Augmentation.RightCarrier A` via `MulOpposite.op g • x = A.action g⁻¹ x`.
-/
instance instMulAction : MulAction Gᵐᵒᵖ (RightCarrier A) where
  smul g x := ofVal (A.action (MulOpposite.unop g)⁻¹ x.val)
  one_smul x := by change ofVal (A.action 1⁻¹ x.val) = x; simp
  mul_smul g h x := by
    change ofVal (A.action (MulOpposite.unop (g * h))⁻¹ x.val) =
      ofVal (A.action (MulOpposite.unop g)⁻¹ (A.action (MulOpposite.unop h)⁻¹ x.val))
    rw [MulOpposite.unop_mul, mul_inv_rev, A.mul_action]

@[simp, grind =] theorem op_smul_ofVal (g : G) (q : Q) :
    MulOpposite.op g • (ofVal q : RightCarrier A) = ofVal (A.action g⁻¹ q) := rfl

/-- Every Joyce augmentation `A : Augmentation Q G` satisfies `Rack.IsAugmentedQuandle` on
`RightCarrier A` with augmentation map `x ↦ (A.map x.val)⁻¹`, converting left-conjugation
equivariance to Fenn--Rourke right-conjugation equivariance while preserving the quandle product. -/
instance instIsAugmentedQuandle :
    _root_.Rack.IsAugmentedQuandle G (fun x : RightCarrier A ↦ (A.map x.val)⁻¹) where
  map_op_smul x g := by
    change (A.map (A.action g⁻¹ x.val))⁻¹ = g⁻¹ * (A.map x.val)⁻¹ * g
    rw [A.equivariant]; group
  fix_op_smul x := by
    change ofVal (A.action (A.map x.val)⁻¹⁻¹ x.val) = x
    rw [inv_inv, A.action_map_self]
end RightCarrier

/-- Every Joyce augmentation `A : Augmentation Q G` induces an explicit `Rack.IsAugmentedQuandle`
witness on `RightCarrier A`. -/
theorem isAugmentedQuandle_rightCarrier (A : Augmentation Q G) :
    _root_.Rack.IsAugmentedQuandle G (fun x : RightCarrier A ↦ (A.map x.val)⁻¹) :=
  RightCarrier.instIsAugmentedQuandle

/-- Canonical quandle isomorphism identifying `Q` with the augmented quandle induced by a Joyce
augmentation `A : Augmentation Q G`. -/
@[expose] def equivAugmented (A : Augmentation Q G) :
    Q ≃◃ _root_.Rack.Augmented G (RightCarrier A) (fun x ↦ (A.map x.val)⁻¹) where
  toFun q := _root_.Rack.Augmented.ofVal (RightCarrier.ofVal q)
  invFun x := x.val.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {r q} := by
    rw [_root_.Rack.Augmented.act_eq_op_smul]
    change _root_.Rack.Augmented.ofVal (RightCarrier.ofVal (r ◃ q)) =
      _root_.Rack.Augmented.ofVal (RightCarrier.ofVal (A.action (A.map r)⁻¹⁻¹ q))
    rw [inv_inv, ← A.act_eq]

@[simp, grind =] theorem equivAugmented_apply (A : Augmentation Q G) (q : Q) :
    A.equivAugmented q = _root_.Rack.Augmented.ofVal (RightCarrier.ofVal q) := rfl
@[simp, grind =] theorem equivAugmented_symm_apply (A : Augmentation Q G)
    (x : _root_.Rack.Augmented G (RightCarrier A) (fun y ↦ (A.map y.val)⁻¹)) :
    A.equivAugmented.symm x = x.val.val := rfl
end AugmentedBridge

section OfAugmentedQuandle
variable (G X : Type*) [Group G] [MulAction Gᵐᵒᵖ X] (ν : X → G)
  [_root_.Rack.IsAugmentedQuandle G ν]

/-- Conversely, every `Rack.IsAugmentedQuandle G ν` on a right `G`-set `X` equips the induced
quandle `Rack.Augmented G X ν` with a canonical `Augmentation`. -/
@[expose] def ofAugmentedQuandle :
    Augmentation (_root_.Rack.Augmented G X ν) G where
  map x := (ν x.val)⁻¹
  action g := (_root_.Rack.Augmented.rightActAutHom G X ν (MulOpposite.op g⁻¹)).toShelfHom
  one_action x := by
    change _root_.Rack.Augmented.ofVal (MulOpposite.op (1 : G)⁻¹ • x.val) = x
    simp
  mul_action g h x := by
    change _root_.Rack.Augmented.ofVal (MulOpposite.op (g * h)⁻¹ • x.val) =
      _root_.Rack.Augmented.ofVal (MulOpposite.op g⁻¹ • (MulOpposite.op h⁻¹ • x.val))
    rw [mul_inv_rev, MulOpposite.op_mul, mul_smul]
  act_eq r q := by
    rw [_root_.Rack.Augmented.act_eq_op_smul]
    change _root_.Rack.Augmented.ofVal (MulOpposite.op (ν r.val) • q.val) =
      _root_.Rack.Augmented.ofVal (MulOpposite.op (ν r.val)⁻¹⁻¹ • q.val)
    rw [inv_inv]
  equivariant g q := by
    change (ν (MulOpposite.op g⁻¹ • q.val))⁻¹ = g * (ν q.val)⁻¹ * g⁻¹
    rw [_root_.Rack.IsAugmentedMap.map_op_inv_smul (G := G) (ν := ν) q.val g]
    group

@[simp, grind =] theorem ofAugmentedQuandle_map (x : _root_.Rack.Augmented G X ν) :
    (ofAugmentedQuandle G X ν).map x = (ν x.val)⁻¹ := rfl

@[simp, grind =] theorem ofAugmentedQuandle_action (g : G) (x : _root_.Rack.Augmented G X ν) :
    (ofAugmentedQuandle G X ν).action g x =
      _root_.Rack.Augmented.ofVal (MulOpposite.op g⁻¹ • x.val) := rfl
end OfAugmentedQuandle

section Canonical
variable (Q : Type*) [Quandle Q]
/-- Canonical augmentation of a quandle `Q` in its full automorphism group `Q ≃◃ Q`. -/
@[expose] def aut : Augmentation Q (Q ≃◃ Q) where
  map := _root_.Rack.innerAut; action α := α.toShelfHom
  one_action _ := rfl; mul_action _ _ _ := rfl; act_eq _ _ := rfl
  equivariant α q := (_root_.Rack.conj_innerAut α q).symm
@[simp, grind =] theorem aut_map (q : Q) : (aut Q).map q = _root_.Rack.innerAut q := rfl
@[simp, grind =] theorem aut_action (α : Q ≃◃ Q) (q : Q) : (aut Q).action α q = α q := rfl
/-- Canonical augmentation of a quandle `Q` in `Rack.innerAutSubgroup Q`. -/
@[expose] def inner : Augmentation Q (_root_.Rack.innerAutSubgroup Q) where
  map q := ⟨_root_.Rack.innerAut q, _root_.Rack.innerAut_mem_innerAutSubgroup q⟩
  action σ := σ.1.toShelfHom
  one_action _ := rfl; mul_action _ _ _ := rfl; act_eq _ _ := rfl
  equivariant σ q := Subtype.ext (_root_.Rack.conj_innerAut σ.1 q).symm
@[simp, grind =] theorem coe_inner_map (q : Q) :
    ((inner Q).map q : Q ≃◃ Q) = _root_.Rack.innerAut q := rfl
@[simp, grind =] theorem inner_action (σ : _root_.Rack.innerAutSubgroup Q) (q : Q) :
    (inner Q).action σ q = σ • q := rfl
/-- Universal Joyce augmentation of a quandle `Q` in its enveloping group `Rack.EnvelGroup Q`. -/
@[expose] def universal : Augmentation Q (_root_.Rack.EnvelGroup Q) where
  map := _root_.Rack.toEnvelGroup Q; action w := (_root_.Rack.envelAutAction Q w).toShelfHom
  one_action q := by simp
  mul_action u v q := by simp
  act_eq r q := by simp
  equivariant w q := (_root_.Rack.conj_toEnvelGroup w q).symm
@[simp, grind =] theorem universal_map (q : Q) :
    (universal Q).map q = _root_.Rack.toEnvelGroup Q q := rfl
@[simp, grind =] theorem universal_action (w : _root_.Rack.EnvelGroup Q) (q : Q) :
    (universal Q).action w q = _root_.Rack.envelAutAction Q w q := rfl
end Canonical

/-- Morphism between two Joyce augmentations `A₁` and `A₂` of `Q`: a group homomorphism
`G₁ →* G₂` commuting with the augmentation maps and intertwining the actions on `Q`. -/
@[ext] structure Hom {Q G₁ G₂ : Type*} [Quandle Q] [Group G₁] [Group G₂]
    (A₁ : Augmentation Q G₁) (A₂ : Augmentation Q G₂) where
  /-- Underlying group homomorphism `G₁ →* G₂`. -/ hom : G₁ →* G₂
  /-- Commutativity `hom (A₁.map q) = A₂.map q` on `Q`. -/
  comp_map : ∀ q : Q, hom (A₁.map q) = A₂.map q
  /-- Action equivariance `A₂.action (hom g) q = A₁.action g q`. -/
  action_hom : ∀ (g : G₁) (q : Q), A₂.action (hom g) q = A₁.action g q

namespace Hom
/-- Identity morphism on a Joyce augmentation `A`. -/
def id {Q G : Type*} [Quandle Q] [Group G] (A : Augmentation Q G) : Hom A A :=
  ⟨MonoidHom.id G, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Composition of morphisms of Joyce augmentations. -/
def comp {Q G₁ G₂ G₃ : Type*} [Quandle Q] [Group G₁] [Group G₂] [Group G₃]
    {A₁ : Augmentation Q G₁} {A₂ : Augmentation Q G₂} {A₃ : Augmentation Q G₃}
    (g : Hom A₂ A₃) (f : Hom A₁ A₂) : Hom A₁ A₃ where
  hom := g.hom.comp f.hom
  comp_map q := by simp [f.comp_map, g.comp_map]
  action_hom x q := by simp [g.action_hom, f.action_hom]
end Hom

section Initiality
variable {Q G : Type*} [Quandle Q] [Group G]
/-- Canonical augmentation morphism from `Augmentation.universal Q` to `A : Augmentation Q G`. -/
@[expose] def universalLift (A : Augmentation Q G) : Hom (universal Q) A where
  hom := _root_.Rack.toEnvelGroup.map A.toConjHom
  comp_map q := _root_.Rack.toEnvelGroup.map_toEnvelGroup A.toConjHom q
  action_hom w q := by
    have hAut : A.toAutHom.comp (_root_.Rack.toEnvelGroup.map A.toConjHom) =
        _root_.Rack.envelAutAction Q := by
      ext r z; simp [← A.act_eq]
    exact DFunLike.congr_fun (DFunLike.congr_fun hAut w) q
@[simp, grind =] theorem universalLift_hom (A : Augmentation Q G) :
    (universalLift A).hom = _root_.Rack.toEnvelGroup.map A.toConjHom := rfl
/-- Any morphism out of `Augmentation.universal Q` equals `Augmentation.universalLift A`. -/
theorem hom_universal_eq (A : Augmentation Q G) (f : Hom (universal Q) A) :
    f = universalLift A := by
  ext x; exact (f.comp_map x).trans ((universalLift A).comp_map x).symm
/-- Initiality of `Augmentation.universal Q`: `Hom (Augmentation.universal Q) A` is a singleton. -/
instance instUniqueHomUniversal (A : Augmentation Q G) : Unique (Hom (universal Q) A) where
  default := universalLift A; uniq := hom_universal_eq A
/-- Explicit `∃!` initiality statement for `Augmentation.universal Q` on `EnvelGroup Q →* G`. -/
theorem existsUnique_monoidHom_universal (A : Augmentation Q G) :
    ∃! ψ : _root_.Rack.EnvelGroup Q →* G,
      (∀ q : Q, ψ (_root_.Rack.toEnvelGroup Q q) = A.map q) ∧
        ∀ (w : _root_.Rack.EnvelGroup Q) (q : Q), A.action (ψ w) q = (universal Q).action w q :=
  ⟨(universalLift A).hom, ⟨(universalLift A).comp_map, (universalLift A).action_hom⟩,
    fun ψ ⟨hmap, hact⟩ ↦ congrArg Hom.hom (hom_universal_eq A ⟨ψ, hmap, hact⟩)⟩
end Initiality
end Augmentation
end Quandle

namespace Rack
/-- Recall of Joyce's theorem that the inner automorphism subgroup `Rack.innerAutSubgroup Q` is a
normal subgroup of the automorphism group `Q ≃◃ Q`. -/
theorem innerAutSubgroup_normal_recall (Q : Type*) [Quandle Q] :
    (_root_.Rack.innerAutSubgroup Q).Normal :=
  _root_.Rack.innerAutSubgroup_normal Q

/-- Uniqueness of the canonical group homomorphism `Rack.envelAutAction Q` from `EnvelGroup Q` to
`Q ≃◃ Q` sending every generator `toEnvelGroup Q q` to its symmetry `innerAut q`. -/
theorem existsUnique_envelAutAction (Q : Type*) [Rack Q] :
    ∃! φ : _root_.Rack.EnvelGroup Q →* (Q ≃◃ Q),
      ∀ q : Q, φ (_root_.Rack.toEnvelGroup Q q) = _root_.Rack.innerAut q :=
  ⟨_root_.Rack.envelAutAction Q, _root_.Rack.envelAutAction_toEnvelGroup, fun _ hφ ↦
    _root_.Rack.EnvelGroup.hom_ext fun q ↦
      (hφ q).trans (_root_.Rack.envelAutAction_toEnvelGroup q).symm⟩
/-- Every orbit of `Rack.innerAutSubgroup Q` on a quandle `Q` is a subquandle of `Q`. -/
@[expose] def orbitSubquandle {Q : Type*} [Quandle Q] (s : Q) : Subquandle Q where
  carrier := MulAction.orbit (_root_.Rack.innerAutSubgroup Q) s
  act_mem' {x _} _ hy := by
    obtain ⟨σ, rfl⟩ := hy
    exact ⟨⟨_root_.Rack.innerAut x, _root_.Rack.innerAut_mem_innerAutSubgroup x⟩ * σ, rfl⟩
  invAct_mem' {x _} _ hy := by
    obtain ⟨σ, rfl⟩ := hy
    exact ⟨⟨(_root_.Rack.innerAut x)⁻¹,
      Subgroup.inv_mem _ (_root_.Rack.innerAut_mem_innerAutSubgroup x)⟩ * σ, rfl⟩
@[simp, grind =] theorem mem_orbitSubquandle {Q : Type*} [Quandle Q] {s x : Q} :
    x ∈ orbitSubquandle s ↔ x ∈ MulAction.orbit (_root_.Rack.innerAutSubgroup Q) s := Iff.rfl
@[simp] theorem coe_orbitSubquandle {Q : Type*} [Quandle Q] (s : Q) :
    ((orbitSubquandle s : Subquandle Q) : Set Q) =
      MulAction.orbit (_root_.Rack.innerAutSubgroup Q) s := rfl
theorem self_mem_orbitSubquandle {Q : Type*} [Quandle Q] (s : Q) :
    s ∈ orbitSubquandle s := MulAction.mem_orbit_self s
/-- `Rack.orbitSubquandle s` is invariant under the action of `Rack.innerAutSubgroup Q`. -/
theorem smul_mem_orbitSubquandle {Q : Type*} [Quandle Q] (s : Q)
    (σ : _root_.Rack.innerAutSubgroup Q) {x : Q} (hx : x ∈ orbitSubquandle s) :
    σ • x ∈ orbitSubquandle s := by
  obtain ⟨τ, rfl⟩ := hx; exact ⟨σ * τ, mul_smul σ τ s⟩
end Rack

/-! ### 5. EGTY Semi-Disjoint Union, Mesh Criterion, and $n = 2$ Counterexample -/

namespace Quandle
/-- Carrier of the Ehrman--Gurpinar--Thibault--Yetter semi-disjoint union of an indexed family of
quandles `Q : ι → Type*` with respect to `M : ∀ i j, Rack.EnvelGroup (Q i) →* (Q j ≃◃ Q j)`. -/
@[ext] structure SemiDisjoint {ι : Type*} (Q : ι → Type*) [∀ i, Quandle (Q i)]
    (M : ∀ i j, Rack.EnvelGroup (Q i) →* (Q j ≃◃ Q j)) where
  /-- Builds an element of `Quandle.SemiDisjoint Q M` in summand `idx`. -/ mk ::
  /-- Summand index `idx : ι`. -/ idx : ι
  /-- Underlying element `val : Q idx` in the `idx`-th quandle summand. -/ val : Q idx

namespace SemiDisjoint
section Raw
variable {ι : Type*} {Q : ι → Type*} [∀ i, Quandle (Q i)]
  {M : ∀ i j, Rack.EnvelGroup (Q i) →* (Q j ≃◃ Q j)}
/-- Canonical bijection between `Quandle.SemiDisjoint Q M` and the dependent sum `Σ i, Q i`. -/
@[expose] def equivSigma (Q : ι → Type*) [∀ i, Quandle (Q i)]
    (M : ∀ i j, Rack.EnvelGroup (Q i) →* (Q j ≃◃ Q j)) : SemiDisjoint Q M ≃ Σ i, Q i :=
  ⟨fun p ↦ ⟨p.idx, p.val⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[grind =] theorem mk_eq_mk_iff {i : ι} {x y : Q i} :
    (mk i x : SemiDisjoint Q M) = mk i y ↔ x = y :=
  ⟨fun h ↦ eq_of_heq (Sigma.ext_iff.mp (congrArg (equivSigma Q M) h)).2, congrArg (mk i)⟩
/-- Extensionality for `SemiDisjoint` over a family of subquandles `U : ι → Subquandle Q₀`. -/
theorem subquandle_ext {Q₀ : Type*} [Quandle Q₀] {U : ι → Subquandle Q₀}
    {M' : ∀ i j, Rack.EnvelGroup (U i) →* (U j ≃◃ U j)}
    {p q : SemiDisjoint (fun i ↦ U i) M'}
    (hidx : p.idx = q.idx) (hval : (p.val : Q₀) = (q.val : Q₀)) : p = q := by
  obtain ⟨i, _⟩ := p; obtain ⟨j, _⟩ := q; dsimp at hidx hval; subst hidx
  exact congrArg (mk i) (Subtype.ext hval)
/-- `SemiDisjoint Q M` is nonempty whenever `Σ i, Q i` is nonempty. -/
instance instNonempty [h : Nonempty (Σ i, Q i)] : Nonempty (SemiDisjoint Q M) :=
  h.map (equivSigma Q M).symm
/-- `SemiDisjoint Q M` is inhabited when `ι` and `Q default` are inhabited. -/
instance instInhabited [Inhabited ι] [Inhabited (Q default)] : Inhabited (SemiDisjoint Q M) :=
  ⟨mk default default⟩
/-- `SemiDisjoint Q M` is finite when `ι` and every `Q i` are finite. -/
instance instFinite [Finite ι] [∀ i, Finite (Q i)] : Finite (SemiDisjoint Q M) :=
  Finite.of_equiv (Σ i, Q i) (equivSigma Q M).symm
/-- `SemiDisjoint Q M` carries a canonical `Fintype` structure when `ι` and every `Q i` do. -/
instance instFintype [Fintype ι] [∀ i, Fintype (Q i)] : Fintype (SemiDisjoint Q M) :=
  Fintype.ofEquiv (Σ i, Q i) (equivSigma Q M).symm
/-- `SemiDisjoint Q M` inherits decidable equality from `ι` and `Q i`. -/
instance instDecidableEq [DecidableEq ι] [∀ i, DecidableEq (Q i)] :
    DecidableEq (SemiDisjoint Q M) := (equivSigma Q M).decidableEq

/-- Raw forward binary operation on `Quandle.SemiDisjoint Q M` defined prior to `IsMesh`. -/
@[expose] def rawAct (p q : SemiDisjoint Q M) : SemiDisjoint Q M :=
  ⟨q.idx, M p.idx q.idx (Rack.toEnvelGroup (Q p.idx) p.val) q.val⟩
/-- Raw inverse binary operation on `Quandle.SemiDisjoint Q M` defined prior to `IsMesh`. -/
@[expose] def rawInvAct (p q : SemiDisjoint Q M) : SemiDisjoint Q M :=
  ⟨q.idx, (M p.idx q.idx (Rack.toEnvelGroup (Q p.idx) p.val)).symm q.val⟩
@[simp, grind =] theorem rawAct_mk (i j : ι) (y : Q i) (x : Q j) :
    rawAct (M := M) (mk i y) (mk j x) = mk j (M i j (Rack.toEnvelGroup (Q i) y) x) := rfl
@[simp, grind =] theorem rawInvAct_mk (i j : ι) (y : Q i) (x : Q j) :
    rawInvAct (M := M) (mk i y) (mk j x) = mk j ((M i j (Rack.toEnvelGroup (Q i) y)).symm x) := rfl
@[simp, grind =] theorem idx_rawAct (p q : SemiDisjoint Q M) : (rawAct p q).idx = q.idx := rfl
@[simp, grind =] theorem idx_rawInvAct (p q : SemiDisjoint Q M) :
    (rawInvAct p q).idx = q.idx := rfl
@[simp, grind =] theorem rawInvAct_rawAct (p q : SemiDisjoint Q M) :
    rawInvAct p (rawAct p q) = q := by obtain ⟨i, y⟩ := p; obtain ⟨j, x⟩ := q; simp
@[simp, grind =] theorem rawAct_rawInvAct (p q : SemiDisjoint Q M) :
    rawAct p (rawInvAct p q) = q := by obtain ⟨i, y⟩ := p; obtain ⟨j, x⟩ := q; simp
end Raw
end SemiDisjoint

/-- Compatibility mixin asserting that `M : ∀ i j, Rack.EnvelGroup (Q i) →* (Q j ≃◃ Q j)` is an
**EGTY mesh** for `(Q i)_{i : ι}`: canonical diagonal `M i i = Rack.envelAutAction (Q i)`,
two-summand compatibility (`cond1`) for `i ≠ j`, and three-summand compatibility (`cond2`) for
pairwise distinct `i, j, k`. -/
class IsMesh {ι : Type*} (Q : ι → Type*) [∀ i, Quandle (Q i)]
    (M : ∀ i j, Rack.EnvelGroup (Q i) →* (Q j ≃◃ Q j)) : Prop where
  /-- Diagonal entries equal the canonical action `Rack.envelAutAction (Q i)`. -/
  diag : ∀ i, M i i = Rack.envelAutAction (Q i)
  /-- Mixed self-distributivity for distinct indices `i ≠ j`. -/
  cond1 : ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x z : Q i) (y : Q j),
    z ◃ M j i (Rack.toEnvelGroup (Q j) y) x =
      M j i (Rack.toEnvelGroup (Q j) (M i j (Rack.toEnvelGroup (Q i) z) y)) (z ◃ x)
  /-- Three-summand self-distributivity for pairwise distinct indices `i, j, k`. -/
  cond2 : ∀ ⦃i j k : ι⦄, i ≠ j → i ≠ k → j ≠ k → ∀ (x : Q i) (y : Q j) (z : Q k),
    M k i (Rack.toEnvelGroup (Q k) z) (M j i (Rack.toEnvelGroup (Q j) y) x) =
      M j i (Rack.toEnvelGroup (Q j) (M k j (Rack.toEnvelGroup (Q k) z) y))
        (M k i (Rack.toEnvelGroup (Q k) z) x)

/-- Characterization of `Quandle.IsMesh Q M` via its diagonal and compatibility equations. -/
@[simp, grind =] theorem isMesh_iff {ι : Type*} (Q : ι → Type*) [∀ i, Quandle (Q i)]
    (M : ∀ i j, Rack.EnvelGroup (Q i) →* (Q j ≃◃ Q j)) :
    IsMesh Q M ↔
      (∀ i, M i i = Rack.envelAutAction (Q i)) ∧
      (∀ ⦃i j : ι⦄, i ≠ j → ∀ (x z : Q i) (y : Q j),
        z ◃ M j i (Rack.toEnvelGroup (Q j) y) x =
          M j i (Rack.toEnvelGroup (Q j) (M i j (Rack.toEnvelGroup (Q i) z) y)) (z ◃ x)) ∧
      (∀ ⦃i j k : ι⦄, i ≠ j → i ≠ k → j ≠ k → ∀ (x : Q i) (y : Q j) (z : Q k),
        M k i (Rack.toEnvelGroup (Q k) z) (M j i (Rack.toEnvelGroup (Q j) y) x) =
          M j i (Rack.toEnvelGroup (Q j) (M k j (Rack.toEnvelGroup (Q k) z) y))
            (M k i (Rack.toEnvelGroup (Q k) z) x)) :=
  ⟨fun h ↦ ⟨h.diag, h.cond1, h.cond2⟩, fun ⟨hd, hc1, hc2⟩ ↦ ⟨hd, hc1, hc2⟩⟩

/-- Mesh criterion: for any indexed family of quandles `Q : ι → Type*` and any matrix of group
homomorphisms `M` with canonical diagonal `M i i = Rack.envelAutAction (Q i)`, `M` is a mesh
if and only if `SemiDisjoint.rawAct` on `SemiDisjoint Q M` is left self-distributive. -/
theorem isMesh_iff_self_distrib {ι : Type*} {Q : ι → Type*} [∀ i, Quandle (Q i)]
    {M : ∀ i j, Rack.EnvelGroup (Q i) →* (Q j ≃◃ Q j)}
    (hdiag : ∀ i, M i i = Rack.envelAutAction (Q i)) :
    IsMesh Q M ↔
      ∀ p q r : SemiDisjoint Q M,
        SemiDisjoint.rawAct p (SemiDisjoint.rawAct q r) =
          SemiDisjoint.rawAct (SemiDisjoint.rawAct p q) (SemiDisjoint.rawAct p r) := by
  classical
  refine ⟨fun h p q r ↦ ?_, fun hsd ↦ ⟨hdiag, ?_, ?_⟩⟩
  · obtain ⟨k, z⟩ := p; obtain ⟨j, y⟩ := q; obtain ⟨i, x⟩ := r
    simp only [SemiDisjoint.rawAct_mk, SemiDisjoint.mk_eq_mk_iff]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik; simp only [hdiag i, Rack.envelAutAction_toEnvelGroup, Rack.innerAut_apply]
        exact Shelf.self_distrib
      · rw [hdiag i]; simp only [Rack.envelAutAction_toEnvelGroup, Rack.innerAut_apply]
        exact (M k i (Rack.toEnvelGroup (Q k) z)).map_act y x
    · by_cases hik : i = k
      · subst hik
        simpa only [hdiag i, Rack.envelAutAction_toEnvelGroup, Rack.innerAut_apply] using
          h.cond1 hij x z y
      · by_cases hjk : j = k
        · subst hjk; rw [hdiag j]
          simp only [Rack.envelAutAction_toEnvelGroup, Rack.innerAut_apply,
            Rack.toEnvelGroup_act, map_mul, map_inv, ShelfEquiv.mul_apply,
            ShelfEquiv.inv_apply_self]
        · exact h.cond2 hij hik hjk x y z
  · intro i j hij x z y
    have h := hsd (.mk i z) (.mk j y) (.mk i x)
    simp only [SemiDisjoint.rawAct_mk, SemiDisjoint.mk_eq_mk_iff] at h
    simpa only [hdiag i, Rack.envelAutAction_toEnvelGroup, Rack.innerAut_apply] using h
  · intro i j k hij hik hjk x y z
    simpa only [SemiDisjoint.rawAct_mk, SemiDisjoint.mk_eq_mk_iff] using
      hsd (.mk k z) (.mk j y) (.mk i x)

/-- When the index type `ι` has at least three distinct elements
(`∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j`), `Quandle.IsMesh Q M` (given `hdiag`) is equivalent to the
literal distinct-triple quantification of both mesh equations. -/
theorem isMesh_iff_distinct_triples {ι : Type*} {Q : ι → Type*} [∀ i, Quandle (Q i)]
    {M : ∀ i j, Rack.EnvelGroup (Q i) →* (Q j ≃◃ Q j)}
    (hdiag : ∀ i, M i i = Rack.envelAutAction (Q i))
    (hcard : ∀ i j : ι, i ≠ j → ∃ k : ι, k ≠ i ∧ k ≠ j) :
    IsMesh Q M ↔
      ∀ ⦃i j k : ι⦄, i ≠ j → i ≠ k → j ≠ k →
        (∀ (x z : Q i) (y : Q j),
          z ◃ M j i (Rack.toEnvelGroup (Q j) y) x =
            M j i (Rack.toEnvelGroup (Q j) (M i j (Rack.toEnvelGroup (Q i) z) y)) (z ◃ x)) ∧
        (∀ (x : Q i) (y : Q j) (z : Q k),
          M k i (Rack.toEnvelGroup (Q k) z) (M j i (Rack.toEnvelGroup (Q j) y) x) =
            M j i (Rack.toEnvelGroup (Q j) (M k j (Rack.toEnvelGroup (Q k) z) y))
              (M k i (Rack.toEnvelGroup (Q k) z) x)) := by
  refine ⟨fun h i j k hij hik hjk ↦ ⟨h.cond1 hij, h.cond2 hij hik hjk⟩,
    fun h ↦ ⟨hdiag, fun i j hij ↦ ?_, fun i j k hij hik hjk ↦ (h hij hik hjk).2⟩⟩
  obtain ⟨k, hki, hkj⟩ := hcard i j hij; exact (h hij hki.symm hkj.symm).1

/-- Compiling counterexample at `ι = Fin 2`: for `Q 0 = Quandle.Dihedral 3` and
`Q 1 = Shelf.Trivial Bool`, there exists `M` with canonical diagonal satisfying both mesh equations
for all pairwise distinct triples `i, j, k : Fin 2`, yet `SemiDisjoint.rawAct` fails left
self-distributivity. -/
theorem exists_fin2_vacuous_distinct_triples_not_self_distrib :
    ∃ (Q : Fin 2 → Type) (_ : ∀ i, Quandle (Q i)) (_ : ∀ i, Fintype (Q i))
      (M : ∀ i j : Fin 2, Rack.EnvelGroup (Q i) →* (Q j ≃◃ Q j)),
      Q 0 = _root_.Quandle.Dihedral 3 ∧ Q 1 = Shelf.Trivial Bool ∧
      (∀ i : Fin 2, M i i = Rack.envelAutAction (Q i)) ∧
      (∀ ⦃i j k : Fin 2⦄, i ≠ j → i ≠ k → j ≠ k →
        (∀ (x z : Q i) (y : Q j),
          z ◃ M j i (Rack.toEnvelGroup (Q j) y) x =
            M j i (Rack.toEnvelGroup (Q j) (M i j (Rack.toEnvelGroup (Q i) z) y)) (z ◃ x)) ∧
        (∀ (x : Q i) (y : Q j) (z : Q k),
          M k i (Rack.toEnvelGroup (Q k) z) (M j i (Rack.toEnvelGroup (Q j) y) x) =
            M j i (Rack.toEnvelGroup (Q j) (M k j (Rack.toEnvelGroup (Q k) z) y))
              (M k i (Rack.toEnvelGroup (Q k) z) x))) ∧
      ¬ ∀ p q r : SemiDisjoint Q M,
          SemiDisjoint.rawAct p (SemiDisjoint.rawAct q r) =
            SemiDisjoint.rawAct (SemiDisjoint.rawAct p q) (SemiDisjoint.rawAct p r) := by
  let Q : Fin 2 → Type := fun | 0 => _root_.Quandle.Dihedral 3 | 1 => Shelf.Trivial Bool
  let instQ : ∀ i, Quandle (Q i) := fun
    | 0 => inferInstanceAs (Quandle (_root_.Quandle.Dihedral 3))
    | 1 => inferInstanceAs (Quandle (Shelf.Trivial Bool))
  let instF : ∀ i, Fintype (Q i) := fun
    | 0 => inferInstanceAs (Fintype (_root_.Quandle.Dihedral 3))
    | 1 => inferInstanceAs (Fintype (Shelf.Trivial Bool))
  let α : _root_.Quandle.Dihedral 3 ≃◃ _root_.Quandle.Dihedral 3 :=
    Rack.innerAut (_root_.Quandle.Dihedral.ofZMod 0)
  let cHom : Shelf.Trivial Bool →◃
      _root_.Quandle.Conj (_root_.Quandle.Dihedral 3 ≃◃ _root_.Quandle.Dihedral 3) :=
    ⟨fun _ ↦ Conj.ofGroup α, fun {_ _} ↦ _root_.Quandle.fix.symm⟩
  let M : ∀ i j : Fin 2, Rack.EnvelGroup (Q i) →* (Q j ≃◃ Q j) := fun
    | 0, 0 => Rack.envelAutAction (_root_.Quandle.Dihedral 3) | 0, 1 => 1
    | 1, 0 => Rack.toEnvelGroup.map cHom | 1, 1 => Rack.envelAutAction (Shelf.Trivial Bool)
  refine ⟨Q, instQ, instF, M, rfl, rfl, fun | 0 => rfl | 1 => rfl, ?_, ?_⟩
  · intro i j k hij hik hjk; exfalso; revert i j k hij hik hjk; decide
  · intro hsd
    have hbad := hsd
      (.mk (0 : Fin 2) (_root_.Quandle.Dihedral.ofZMod 1 : _root_.Quandle.Dihedral 3))
      (.mk (1 : Fin 2) (Shelf.Trivial.ofVal false : Shelf.Trivial Bool))
      (.mk (0 : Fin 2) (_root_.Quandle.Dihedral.ofZMod 0 : _root_.Quandle.Dihedral 3))
    simp only [SemiDisjoint.rawAct_mk, SemiDisjoint.mk_eq_mk_iff, M] at hbad
    change Rack.envelAutAction (_root_.Quandle.Dihedral 3)
        (Rack.toEnvelGroup (_root_.Quandle.Dihedral 3) (_root_.Quandle.Dihedral.ofZMod 1))
        (Rack.toEnvelGroup.map cHom
          (Rack.toEnvelGroup (Shelf.Trivial Bool) (.ofVal false))
          (_root_.Quandle.Dihedral.ofZMod 0)) =
      Rack.toEnvelGroup.map cHom (Rack.toEnvelGroup (Shelf.Trivial Bool) (.ofVal false))
        (Rack.envelAutAction (_root_.Quandle.Dihedral 3)
          (Rack.toEnvelGroup (_root_.Quandle.Dihedral 3) (_root_.Quandle.Dihedral.ofZMod 1))
          (_root_.Quandle.Dihedral.ofZMod 0)) at hbad
    simp only [Rack.envelAutAction_toEnvelGroup, Rack.toEnvelGroup.map_toEnvelGroup, cHom, α,
      Conj.ofGroup, Rack.innerAut_apply] at hbad
    exact absurd hbad (by decide)

namespace SemiDisjoint
section MeshQuandle
variable {ι : Type*} {Q : ι → Type*} [∀ i, Quandle (Q i)]
  {M : ∀ i j, Rack.EnvelGroup (Q i) →* (Q j ≃◃ Q j)} [IsMesh Q M]
/-- Quandle structure on `Quandle.SemiDisjoint Q M` induced by an EGTY mesh `[IsMesh Q M]`. -/
instance instQuandle : Quandle (SemiDisjoint Q M) where
  act := rawAct; invAct := rawInvAct
  self_distrib {p q r} := (isMesh_iff_self_distrib IsMesh.diag).mp ‹IsMesh Q M› p q r
  left_inv := rawInvAct_rawAct; right_inv := rawAct_rawInvAct
  fix {p} := by obtain ⟨i, x⟩ := p; simp [rawAct, IsMesh.diag i]
theorem act_eq_rawAct (p q : SemiDisjoint Q M) : p ◃ q = rawAct p q := rfl
theorem invAct_eq_rawInvAct (p q : SemiDisjoint Q M) : p ◃⁻¹ q = rawInvAct p q := rfl
@[simp, grind =] theorem mk_act_mk (i j : ι) (y : Q i) (x : Q j) :
    (mk i y : SemiDisjoint Q M) ◃ mk j x = mk j (M i j (Rack.toEnvelGroup (Q i) y) x) := rfl
@[simp, grind =] theorem mk_invAct_mk (i j : ι) (y : Q i) (x : Q j) :
    (mk i y : SemiDisjoint Q M) ◃⁻¹ mk j x =
      mk j ((M i j (Rack.toEnvelGroup (Q i) y)).symm x) := rfl
@[simp, grind =] theorem idx_act (p q : SemiDisjoint Q M) : (p ◃ q).idx = q.idx := rfl
@[simp, grind =] theorem idx_invAct (p q : SemiDisjoint Q M) : (p ◃⁻¹ q).idx = q.idx := rfl
@[grind =] theorem mk_act_mk_same (i : ι) (y x : Q i) :
    (mk i y : SemiDisjoint Q M) ◃ mk i x = mk i (y ◃ x) := by simp [IsMesh.diag i]
@[grind =] theorem mk_invAct_mk_same (i : ι) (y x : Q i) :
    (mk i y : SemiDisjoint Q M) ◃⁻¹ mk i x = mk i (y ◃⁻¹ x) := by simp [IsMesh.diag i]

/-- Canonical `i`-th summand subquandle `{p : SemiDisjoint Q M | p.idx = i}`. -/
@[expose] def summandSubquandle (i : ι) : Subquandle (SemiDisjoint Q M) :=
  ⟨⟨{p | p.idx = i}, fun {_ _} _ hq ↦ hq⟩, fun {_ _} _ hq ↦ hq⟩
@[simp, grind =] theorem mem_summandSubquandle {i : ι} {p : SemiDisjoint Q M} :
    p ∈ summandSubquandle (Q := Q) (M := M) i ↔ p.idx = i := Iff.rfl
@[simp] theorem coe_summandSubquandle (i : ι) :
    ((summandSubquandle i : Subquandle (SemiDisjoint Q M)) : Set (SemiDisjoint Q M)) =
      {p | p.idx = i} := rfl

/-- Every inner automorphism of `SemiDisjoint Q M` preserves the summand index `.idx`. -/
theorem idx_innerAutSubgroup_smul (σ : Rack.innerAutSubgroup (SemiDisjoint Q M))
    (p : SemiDisjoint Q M) : (σ • p).idx = p.idx := by
  obtain ⟨g, hg⟩ := σ
  suffices ∀ q : SemiDisjoint Q M, (g q).idx = q.idx from this p
  induction hg using Subgroup.closure_induction with
  | mem u hu => obtain ⟨_, rfl⟩ := hu; exact fun _ ↦ rfl
  | one => exact fun _ ↦ rfl
  | mul _ v _ _ ihu ihv => exact fun q ↦ (ihu (v q)).trans (ihv q)
  | inv u _ ihu =>
    exact fun q ↦ by simpa only [ShelfEquiv.apply_inv_self] using (ihu (u⁻¹ q)).symm

/-- Canonical injective quandle homomorphism `Q i →◃ SemiDisjoint Q M` embedding summand `i`. -/
@[expose] def summandInclusion (i : ι) : Q i →◃ SemiDisjoint Q M :=
  ⟨mk i, fun {x y} ↦ (mk_act_mk_same i x y).symm⟩
@[simp, grind =] theorem summandInclusion_apply (i : ι) (x : Q i) :
    summandInclusion (M := M) i x = mk i x := rfl
theorem summandInclusion_injective (i : ι) :
    Function.Injective (summandInclusion (Q := Q) (M := M) i) := fun _ _ h ↦ mk_eq_mk_iff.mp h

/-- Canonical quandle isomorphism `Q i ≃◃ summandSubquandle i` onto summand `i`. -/
@[expose] def summandEquiv (i : ι) : Q i ≃◃ summandSubquandle (Q := Q) (M := M) i where
  toFun x := ⟨mk i x, mem_summandSubquandle.mpr rfl⟩
  invFun p := (mem_summandSubquandle.mp p.2) ▸ p.1.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨j, x⟩, hj⟩; have hj' : j = i := mem_summandSubquandle.mp hj; subst hj'; rfl
  map_act' {x y} := Subtype.ext (mk_act_mk_same i x y).symm
@[simp, grind =] theorem coe_summandEquiv_apply (i : ι) (x : Q i) :
    ((summandEquiv (M := M) i x : summandSubquandle (Q := Q) (M := M) i) : SemiDisjoint Q M) =
      mk i x := rfl
end MeshQuandle
end SemiDisjoint

/-! ### 6. Invariant-Partition & Orbit Semi-Disjoint Decomposition and Uniqueness -/

section PartitionDecomposition
variable {Q ι : Type*} [Quandle Q] (U : ι → Subquandle Q)
  (hinv : ∀ (i : ι) (σ : Rack.innerAutSubgroup Q) {x : Q}, x ∈ U i → σ • x ∈ U i)
/-- Restriction of `Rack.innerAut y` (`y : Q`) to an `Inn(Q)`-invariant subquandle `U j`. -/
@[expose] def restrictInnerAut (j : ι) (y : Q) : U j ≃◃ U j where
  toFun x := ⟨y ◃ x.1, hinv j ⟨Rack.innerAut y, Rack.innerAut_mem_innerAutSubgroup y⟩ x.2⟩
  invFun x := ⟨y ◃⁻¹ x.1,
    hinv j ⟨(Rack.innerAut y)⁻¹, Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup y)⟩ x.2⟩
  left_inv x := Subtype.ext (Rack.left_inv y x.1)
  right_inv x := Subtype.ext (Rack.right_inv y x.1)
  map_act' := Subtype.ext Rack.self_distrib
@[simp, grind =] theorem coe_restrictInnerAut_apply (j : ι) (y : Q) (x : U j) :
    ((restrictInnerAut U hinv j y x : U j) : Q) = y ◃ (x : Q) := rfl
@[simp, grind =] theorem coe_restrictInnerAut_symm_apply (j : ι) (y : Q) (x : U j) :
    (((restrictInnerAut U hinv j y).symm x : U j) : Q) = y ◃⁻¹ (x : Q) := rfl

/-- Canonical mesh matrix `∀ i j, Rack.EnvelGroup (U i) →* (U j ≃◃ U j)` induced by a family
`U : ι → Subquandle Q` of `Inn(Q)`-invariant subquandles of `Q`. -/
@[expose] def partitionMesh (i j : ι) : Rack.EnvelGroup (U i) →* (U j ≃◃ U j) :=
  Rack.toEnvelGroup.map
    { toFun := fun y ↦ Conj.ofGroup (restrictInnerAut U hinv j y.1)
      map_act' := fun {y₁ y₂} ↦ by
        apply ShelfEquiv.ext; intro x; apply Subtype.ext
        change ((y₁ : Q) ◃ (y₂ : Q)) ◃ (x : Q) = (y₁ : Q) ◃ ((y₂ : Q) ◃ ((y₁ : Q) ◃⁻¹ (x : Q)))
        rw [Shelf.self_distrib, Rack.act_invAct_eq] }
@[simp, grind =] theorem partitionMesh_toEnvelGroup (i j : ι) (y : U i) :
    partitionMesh U hinv i j (Rack.toEnvelGroup (U i) y) = restrictInnerAut U hinv j y.1 :=
  Rack.toEnvelGroup.map_toEnvelGroup _ y
@[grind =] theorem coe_partitionMesh_toEnvelGroup_apply (i j : ι) (y : U i) (x : U j) :
    ((partitionMesh U hinv i j (Rack.toEnvelGroup (U i) y) x : U j) : Q) = (y : Q) ◃ (x : Q) := by
  rw [partitionMesh_toEnvelGroup, coe_restrictInnerAut_apply]

/-- For any family `U` of `Inn(Q)`-invariant subquandles, `partitionMesh U hinv` is a mesh. -/
instance instIsMeshPartitionMesh : IsMesh (fun i ↦ U i) (partitionMesh U hinv) where
  diag _ := by ext y x; rfl
  cond1 _ _ _ _ _ _ := Subtype.ext <| by
    simp only [Subrack.coe_act, coe_partitionMesh_toEnvelGroup_apply]; exact Shelf.self_distrib
  cond2 _ _ _ _ _ _ _ _ _ := Subtype.ext <| by
    simp only [coe_partitionMesh_toEnvelGroup_apply]; exact Shelf.self_distrib

/-- Canonical quandle homomorphism `SemiDisjoint (fun i ↦ U i) (partitionMesh U hinv) →◃ Q`
sending `mk i x ↦ (x : Q)`. -/
@[expose] def partitionSemiDisjointHom :
    SemiDisjoint (fun i ↦ U i) (partitionMesh U hinv) →◃ Q where
  toFun p := p.val.1
  map_act' {p q} := by
    obtain ⟨i, y⟩ := p; obtain ⟨j, x⟩ := q
    exact coe_partitionMesh_toEnvelGroup_apply U hinv i j y x
@[simp, grind =] theorem partitionSemiDisjointHom_mk (i : ι) (x : U i) :
    partitionSemiDisjointHom U hinv (.mk i x) = (x : Q) := rfl

/-- Canonical quandle isomorphism `SemiDisjoint (fun i ↦ U i) (partitionMesh U hinv) ≃◃ Q` sending
`mk i x ↦ (x : Q)` when `U` is an `Inn(Q)`-invariant pairwise-disjoint subquandle cover of `Q`. -/
@[expose] noncomputable def partitionSemiDisjointEquiv
    (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hcov : (⋃ i, (U i : Set Q)) = Set.univ) :
    SemiDisjoint (fun i ↦ U i) (partitionMesh U hinv) ≃◃ Q :=
  ShelfEquiv.ofBijective (partitionSemiDisjointHom U hinv)
    ⟨by
      rintro ⟨i, x⟩ ⟨j, y⟩ hxy; have hxy' : (x : Q) = (y : Q) := hxy; classical
      by_cases hij : i = j
      · subst hij; exact congrArg (SemiDisjoint.mk i) (Subtype.ext hxy')
      · exact False.elim (Subrack.notMem_bot _ ((hdisj hij).le_bot ⟨x.2, hxy'.symm ▸ y.2⟩)),
     fun q ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ q)
      exact ⟨.mk i ⟨q, hi⟩, rfl⟩⟩
@[simp, grind =] theorem partitionSemiDisjointEquiv_mk
    (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hcov : (⋃ i, (U i : Set Q)) = Set.univ) (i : ι) (x : U i) :
    partitionSemiDisjointEquiv U hinv hdisj hcov (.mk i x) = (x : Q) := rfl

/-- Uniqueness of `M`: if `M'` is any mesh on `(U i)_{i : ι}` for which `mk i x ↦ (x : Q)` is a
quandle homomorphism `SemiDisjoint (fun i ↦ U i) M' →◃ Q`, then `M' = partitionMesh U hinv`. -/
theorem eq_partitionMesh_of_shelfHom
    {M' : ∀ i j, Rack.EnvelGroup (U i) →* (U j ≃◃ U j)} [IsMesh (fun i ↦ U i) M']
    (f : SemiDisjoint (fun i ↦ U i) M' →◃ Q)
    (hf : ∀ (i : ι) (x : U i), f (.mk i x) = (x : Q)) :
    M' = partitionMesh U hinv := by
  funext i j; apply Rack.EnvelGroup.hom_ext; intro y; apply ShelfEquiv.ext; intro x
  apply Subtype.ext
  calc
    ((M' i j (Rack.toEnvelGroup (U i) y) x : U j) : Q)
        = f (.mk j (M' i j (Rack.toEnvelGroup (U i) y) x)) := (hf j _).symm
    _ = f (.mk i y ◃ .mk j x) := rfl
    _ = f (.mk i y) ◃ f (.mk j x) := f.map_act
    _ = (y : Q) ◃ (x : Q) := by rw [hf, hf]
    _ = ((partitionMesh U hinv i j (Rack.toEnvelGroup (U i) y) x : U j) : Q) :=
        (coe_partitionMesh_toEnvelGroup_apply U hinv i j y x).symm
end PartitionDecomposition

section OrbitDecomposition
/-- Quotient of a rack `R` by the orbit equivalence relation of `Rack.innerAutSubgroup R`. -/
abbrev OrbitQuot (R : Type*) [Rack R] :=
  Quotient (MulAction.orbitRel (Rack.innerAutSubgroup R) R)

/-- Subquandle of `Q` corresponding to an equivalence class `o : OrbitQuot Q`. -/
@[expose] def orbitClassSubquandle (Q : Type*) [Quandle Q] (o : OrbitQuot Q) : Subquandle Q where
  carrier := {x : Q | Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x = o}
  act_mem' {x y} _ hy := by
    change Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) (x ◃ y) = o
    rw [← hy]; exact Quotient.sound ⟨⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩, rfl⟩
  invAct_mem' {x y} _ hy := by
    change Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) (x ◃⁻¹ y) = o; rw [← hy]
    exact Quotient.sound
      ⟨⟨(Rack.innerAut x)⁻¹, Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup x)⟩, rfl⟩
@[simp, grind =] theorem mem_orbitClassSubquandle {Q : Type*} [Quandle Q]
    {o : OrbitQuot Q} {x : Q} :
    x ∈ orbitClassSubquandle Q o ↔
      Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) x = o := Iff.rfl
/-- For `s : Q`, `orbitClassSubquandle Q ⟦s⟧` coincides with `Rack.orbitSubquandle s`. -/
@[simp] theorem orbitClassSubquandle_mk (Q : Type*) [Quandle Q] (s : Q) :
    orbitClassSubquandle Q (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) s) =
      Rack.orbitSubquandle s := by
  ext x; simp only [mem_orbitClassSubquandle, Rack.mem_orbitSubquandle, Quotient.eq]
  exact MulAction.orbitRel_apply

theorem smul_mem_orbitClassSubquandle (Q : Type*) [Quandle Q] (o : OrbitQuot Q)
    (σ : Rack.innerAutSubgroup Q) {x : Q} (hx : x ∈ orbitClassSubquandle Q o) :
    σ • x ∈ orbitClassSubquandle Q o := by
  change Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) (σ • x) = o
  rw [← hx]; exact Quotient.sound ⟨σ, rfl⟩

/-- Canonical mesh on the `Inn(Q)`-orbit subquandles of an arbitrary quandle `Q`. -/
@[expose] def orbitMesh (Q : Type*) [Quandle Q] :
    ∀ o₁ o₂ : OrbitQuot Q, Rack.EnvelGroup (orbitClassSubquandle Q o₁) →*
      (orbitClassSubquandle Q o₂ ≃◃ orbitClassSubquandle Q o₂) :=
  partitionMesh (orbitClassSubquandle Q) (smul_mem_orbitClassSubquandle Q)
/-- `Quandle.orbitMesh Q` is an EGTY mesh for the `Inn(Q)`-orbits of `Q`. -/
instance instIsMeshOrbitMesh (Q : Type*) [Quandle Q] :
    IsMesh (fun o ↦ orbitClassSubquandle Q o) (orbitMesh Q) :=
  instIsMeshPartitionMesh (orbitClassSubquandle Q) (smul_mem_orbitClassSubquandle Q)

/-- Orbit decomposition theorem for an arbitrary quandle `Q`: `Q` is canonically isomorphic to the
semi-disjoint union of its `Inn(Q)`-orbits with respect to `Quandle.orbitMesh Q`. -/
@[expose] def orbitDecompEquiv (Q : Type*) [Quandle Q] :
    Q ≃◃ SemiDisjoint (fun o ↦ orbitClassSubquandle Q o) (orbitMesh Q) where
  toFun q := .mk (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) q)
    ⟨q, mem_orbitClassSubquandle.mpr rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, hq⟩⟩ ↦
    SemiDisjoint.subquandle_ext (mem_orbitClassSubquandle.mp hq) rfl
  map_act' {x _} :=
    SemiDisjoint.subquandle_ext
      (Quotient.sound ⟨⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩, rfl⟩) rfl
@[simp, grind =] theorem orbitDecompEquiv_apply (Q : Type*) [Quandle Q] (q : Q) :
    orbitDecompEquiv Q q = .mk (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) q)
      ⟨q, mem_orbitClassSubquandle.mpr rfl⟩ := rfl
@[simp, grind =] theorem orbitDecompEquiv_symm_mk (Q : Type*) [Quandle Q]
    (o : OrbitQuot Q) (x : orbitClassSubquandle Q o) :
    (orbitDecompEquiv Q).symm (.mk o x) = (x : Q) := rfl

/-- Uniqueness of `Quandle.orbitMesh Q` among all meshes on the `Inn(Q)`-orbits of `Q` whose
summand inclusions assemble into a quandle homomorphism into `Q`. -/
theorem eq_orbitMesh_of_shelfHom {Q : Type*} [Quandle Q]
    {M' : ∀ o₁ o₂ : OrbitQuot Q, Rack.EnvelGroup (orbitClassSubquandle Q o₁) →*
      (orbitClassSubquandle Q o₂ ≃◃ orbitClassSubquandle Q o₂)}
    [IsMesh (fun o ↦ orbitClassSubquandle Q o) M']
    (f : SemiDisjoint (fun o ↦ orbitClassSubquandle Q o) M' →◃ Q)
    (hf : ∀ o (x : orbitClassSubquandle Q o), f (.mk o x) = (x : Q)) :
    M' = orbitMesh Q :=
  eq_partitionMesh_of_shelfHom (orbitClassSubquandle Q) (smul_mem_orbitClassSubquandle Q) f hf

/-- Canonical `Fin n`-indexed mesh on the `Inn(Q)`-orbits of `Q` given `e : Fin n ≃ OrbitQuot Q`. -/
@[expose] def orbitFinMesh {Q : Type*} [Quandle Q] {n : ℕ} (e : Fin n ≃ OrbitQuot Q) :
    ∀ i j : Fin n, Rack.EnvelGroup (orbitClassSubquandle Q (e i)) →*
      (orbitClassSubquandle Q (e j) ≃◃ orbitClassSubquandle Q (e j)) :=
  partitionMesh (fun i ↦ orbitClassSubquandle Q (e i))
    (fun i ↦ smul_mem_orbitClassSubquandle Q (e i))
/-- `Quandle.orbitFinMesh e` is an EGTY mesh for the `Fin n`-indexed `Inn(Q)`-orbits of `Q`. -/
instance instIsMeshOrbitFinMesh {Q : Type*} [Quandle Q] {n : ℕ} (e : Fin n ≃ OrbitQuot Q) :
    IsMesh (fun i ↦ orbitClassSubquandle Q (e i)) (orbitFinMesh e) :=
  instIsMeshPartitionMesh (fun i ↦ orbitClassSubquandle Q (e i))
    (fun i ↦ smul_mem_orbitClassSubquandle Q (e i))

/-- Finite-orbit EGTY decomposition theorem: given `e : Fin n ≃ OrbitQuot Q`, `Q` is canonically
isomorphic to `SemiDisjoint (fun i ↦ orbitClassSubquandle Q (e i)) (orbitFinMesh e)`. -/
@[expose] def orbitDecompFinEquiv {Q : Type*} [Quandle Q] {n : ℕ} (e : Fin n ≃ OrbitQuot Q) :
    Q ≃◃ SemiDisjoint (fun i ↦ orbitClassSubquandle Q (e i)) (orbitFinMesh e) where
  toFun q := .mk (e.symm (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) q))
    ⟨q, mem_orbitClassSubquandle.mpr (e.apply_symm_apply _).symm⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, ⟨_, hq⟩⟩; refine SemiDisjoint.subquandle_ext ?_ rfl
    change e.symm _ = i; rw [mem_orbitClassSubquandle.mp hq, e.symm_apply_apply]
  map_act' {x _} :=
    SemiDisjoint.subquandle_ext
      (congrArg e.symm
        (Quotient.sound ⟨⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩, rfl⟩)) rfl
@[simp, grind =] theorem orbitDecompFinEquiv_apply {Q : Type*} [Quandle Q] {n : ℕ}
    (e : Fin n ≃ OrbitQuot Q) (q : Q) :
    orbitDecompFinEquiv e q =
      .mk (e.symm (Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup Q) Q) q))
        ⟨q, mem_orbitClassSubquandle.mpr (e.apply_symm_apply _).symm⟩ := rfl
@[simp, grind =] theorem orbitDecompFinEquiv_symm_mk {Q : Type*} [Quandle Q] {n : ℕ}
    (e : Fin n ≃ OrbitQuot Q) (i : Fin n) (x : orbitClassSubquandle Q (e i)) :
    (orbitDecompFinEquiv e).symm (.mk i x) = (x : Q) := rfl

/-- Uniqueness of the `Fin n`-indexed orbit mesh `Quandle.orbitFinMesh e`. -/
theorem eq_orbitFinMesh_of_shelfHom {Q : Type*} [Quandle Q] {n : ℕ} (e : Fin n ≃ OrbitQuot Q)
    {M' : ∀ i j : Fin n, Rack.EnvelGroup (orbitClassSubquandle Q (e i)) →*
      (orbitClassSubquandle Q (e j) ≃◃ orbitClassSubquandle Q (e j))}
    [IsMesh (fun i ↦ orbitClassSubquandle Q (e i)) M']
    (f : SemiDisjoint (fun i ↦ orbitClassSubquandle Q (e i)) M' →◃ Q)
    (hf : ∀ i (x : orbitClassSubquandle Q (e i)), f (.mk i x) = (x : Q)) :
    M' = orbitFinMesh e :=
  eq_partitionMesh_of_shelfHom (fun i ↦ orbitClassSubquandle Q (e i))
    (fun i ↦ smul_mem_orbitClassSubquandle Q (e i)) f hf
end OrbitDecomposition
end Quandle
end Papers.arxiv_2304_09747
end
