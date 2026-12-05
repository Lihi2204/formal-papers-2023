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

public import PaperLib.Algebra.Quandle.Constructions
public import PaperLib.Algebra.Quandle.SubrackComplementation
public import Mathlib.Order.Closure
public import Papers.arxiv_2304_09747.SemiDisjoint

import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Strongly Complemented Subquandles and Chains of Strong Complements

Sections 3.1 (Strongly Complemented Subquandles) and 3.2 (Chains of Strongly Complemented
Subquandles) of Amsberry, Bergquist, Horstkamp, Lee, and Yetter, *Complementation of
Subquandles* (`arXiv:2304.09747v1`), isolated in `namespace Papers.arxiv_2304_09747`, reusing
the general strong-complementation and chain definitions from
`PaperLib.Algebra.Quandle.SubrackComplementation` and bridging the paper's right-action
convention $x \triangleright y$ with Mathlib's left-action convention `y ◃ x`:
- strongly complemented subracks and subquandles `Subrack.IsStronglyComplemented`, the canonical
  set-theoretic complement subrack `Subrack.IsStronglyComplemented.strongCompl`, lattice
  complementation `Subrack.IsStronglyComplemented.isCompl_strongCompl`, and the parity, conjugacy
  class, and orbit-union examples;
- orbit closures `Subrack.orbitClosure`, the bundled `ClosureOperator`
  `Subrack.orbitClosureOperator` (and inflationary-idempotent predicate
  `Subrack.IsClosureOperation`), and the scoped image action `Subrack.instMulActionShelfEquiv` of
  `R ≃◃ R` (and `Rack.innerAutSubgroup R`) on `Subrack R`;
- the non-fixed-point symmetry helper lemma, the compiling `Option ℤ` counterexample
  `Quandle.OptionIntShift` disproving the unquantified forward-only reformulation on infinite
  quandles, the sharp finite and involutory specializations, the four-way equivalence
  `Subrack.isStronglyComplemented_tfae`, the connected-quandle dichotomy, and the `BooleanAlgebra`
  structure `Subrack.booleanAlgebraStronglyComplementeds` on
  `{U : Subrack R // U.IsStronglyComplemented}`;
- the inner-automorphism subquotient theorem (`Subrack.innerGenSubgroup`,
  `Subrack.restrictInnerAutHom`, `Subrack.innerGenQuotientKerEquiv`,
  `Subrack.exists_innerAutSubgroup_subquotient`), relative strong complementation
  `Subrack.IsStronglyComplementedIn`, downward inheritance, orbit-closure containment,
  `Inn(Q)`-invariance, symmetry removal outside `Q'`, two-step chain complementation (including
  strong complementation of `Q \ (Q'' · Inn(Q))` in
  `Subrack.isStronglyComplemented_strongCompl_orbitClosure`), and the infinite non-abelian
  non-involutory `DihedralGroup 0` conjugation quandle witness.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations (all inside `namespace Papers.arxiv_2304_09747`)
- `Subrack.IsStronglyComplemented`, `Subrack.IsStronglyComplemented.strongCompl`,
  `Subrack.IsStronglyComplemented.isCompl_strongCompl`,
  `Subrack.IsStronglyComplemented.isComplemented`, `Quandle.AddCore.evenIntSubquandle`,
  `Quandle.AddCore.oddIntSubquandle`, `Quandle.Conj.conjClassesSubquandle`,
  `Rack.coe_iSup_orbitSubquandle`, `Rack.isStronglyComplemented_iSup_orbitSubquandle`: strong
  complementation (recalled from `PaperLib.Algebra.Quandle.SubrackComplementation`) and
  motivating examples.
- `Subrack.orbitClosure`, `Subrack.IsClosureOperation`, `Subrack.orbitClosureOperator`,
  `Subrack.instMulActionShelfEquiv`: orbit closure operator and scoped automorphism action on
  subracks.
- `Subrack.exists_notMem_innerAut_smul_ne_of_not_mem_fixedPoints`,
  `Subrack.exists_notMem_act_or_invAct_notMem_of_not_mem_fixedPoints`,
  `Subrack.exists_notMem_act_notMem_of_not_mem_fixedPoints_of_finite`,
  `Subrack.exists_notMem_act_notMem_of_not_mem_fixedPoints_of_isInvolutory`,
  `Quandle.OptionIntShift`, `Quandle.OptionIntShift.natSubquandle`,
  `Quandle.OptionIntShift.not_fixedPoint_and_forall_act_mem`,
  `Subrack.isStronglyComplemented_tfae`, `Rack.IsConnected.isStronglyComplemented_iff`,
  `Subrack.StronglyComplementeds`, `Subrack.booleanAlgebraStronglyComplementeds`,
  `Subrack.instBooleanAlgebraStronglyComplementeds`: helper lemma, erratum disproof, four-way
  classification, connected dichotomy, and Boolean algebra of strong complements.
- `Subrack.innerGenSubgroup`, `Subrack.restrictInnerAut`, `Subrack.restrictInnerAutHom`,
  `Subrack.restrictInnerAutHom_surjective`, `Subrack.innerGenQuotientKerEquiv`,
  `Subrack.exists_innerAutSubgroup_subquotient`, `Subrack.IsStronglyComplementedIn`,
  `Subrack.IsStronglyComplemented.isStronglyComplementedIn`,
  `Subrack.orbitClosure_le_of_isStronglyComplemented`, `Subrack.IsStronglyComplementedIn.smul`,
  `Subrack.exists_closure_notMem_smul_eq`, `Subrack.isCompl_strongCompl_orbitClosure`,
  `Subrack.isStronglyComplemented_strongCompl_orbitClosure`,
  `Subrack.strongCompl_strongCompl_orbitClosure`,
  `Subrack.isComplemented_of_isStronglyComplementedIn`, `Subrack.IsStronglyComplementedChain`,
  `Subrack.isComplemented_of_isStronglyComplementedChain_two`,
  `Quandle.StronglyComplementedChainConjecture`,
  `Quandle.exists_infinite_stronglyComplementedIn_chain`: inner subquotient theorem, two-link chain
  complementation, finite-length chain open question, and infinite dihedral group witness.

## Source correspondence
`main.tex` (`arXiv:2304.09747v1`, Sections 3.1--3.2, lines 281--471):
- Definition 3.3 (lines 286--288): `Subrack.IsStronglyComplemented`,
  `Subrack.IsStronglyComplemented.strongCompl`,
  `Subrack.IsStronglyComplemented.isCompl_strongCompl`,
  `Subrack.IsStronglyComplemented.isComplemented`.
- Example 3.4 (lines 292--299): `Quandle.AddCore.evenIntSubquandle`,
  `Quandle.AddCore.oddIntSubquandle`, `Quandle.AddCore.isStronglyComplemented_evenIntSubquandle`,
  `Quandle.AddCore.isStronglyComplemented_oddIntSubquandle`, `Quandle.Conj.conjClassesSubquandle`,
  `Quandle.Conj.isStronglyComplemented_conjClassesSubquandle`, `Rack.coe_iSup_orbitSubquandle`,
  `Rack.isStronglyComplemented_iSup_orbitSubquandle`.
- Definition 3.5 & Proposition 3.6 (lines 311--326): `Subrack.orbitClosure`,
  `Subrack.IsClosureOperation`, `Subrack.isClosureOperation_orbitClosure`,
  `Subrack.orbitClosureOperator`, `Subrack.instMulActionShelfEquiv`.
- Theorem 3.7 & Lemma 3.8 (lines 328--359):
  `Subrack.exists_notMem_innerAut_smul_ne_of_not_mem_fixedPoints`,
  `Subrack.exists_notMem_act_or_invAct_notMem_of_not_mem_fixedPoints`,
  `Subrack.exists_notMem_act_notMem_of_not_mem_fixedPoints_of_finite`,
  `Subrack.exists_notMem_act_notMem_of_not_mem_fixedPoints_of_isInvolutory`,
  `Subrack.isStronglyComplemented_tfae`.
- Corollaries (line 360): `Rack.IsConnected.isStronglyComplemented_iff`,
  `Subrack.coe_sup_of_isStronglyComplemented`, `Subrack.booleanAlgebraStronglyComplementeds`,
  `Subrack.instBooleanAlgebraStronglyComplementeds`.
- Lemma 3.9 & Claims 3.10--3.12 (lines 365--406): `Subrack.innerGenSubgroup`,
  `Subrack.restrictInnerAut`, `Subrack.restrictInnerAutHom`,
  `Subrack.restrictInnerAutHom_surjective`, `Subrack.innerGenQuotientKerEquiv`,
  `Subrack.exists_innerAutSubgroup_subquotient`.
- Theorem 3.13 (Downward Inheritance, lines 407--413): `Subrack.IsStronglyComplementedIn`,
  `Subrack.IsStronglyComplemented.isStronglyComplementedIn`,
  `Subrack.isStronglyComplemented_of_map_subtype`.
- Lemma 3.14 (lines 415--421):
  `Subrack.orbitClosure_le_of_isStronglyComplemented`.
- Lemma 3.15 (Action Invariance, lines 423--429): `Subrack.IsStronglyComplementedIn.smul`.
- Lemma 3.16 (Symmetry Removal, lines 431--447): `Subrack.exists_closure_notMem_smul_eq`.
- Theorem 3.17 (Chain Complementation), Infinite Witness & Finite-Chain Open Question
  (lines 449--470): `Subrack.isCompl_strongCompl_orbitClosure`,
  `Subrack.isStronglyComplemented_strongCompl_orbitClosure`,
  `Subrack.strongCompl_strongCompl_orbitClosure`,
  `Subrack.isComplemented_of_isStronglyComplementedIn`, `Subrack.IsStronglyComplementedChain`,
  `Subrack.isComplemented_of_isStronglyComplementedChain_zero`,
  `Subrack.isComplemented_of_isStronglyComplementedChain_one`,
  `Subrack.isComplemented_of_isStronglyComplementedChain_two`,
  `Quandle.StronglyComplementedChainConjecture`,
  `Quandle.exists_infinite_stronglyComplementedIn_chain`.

## Formalization notes
- **Lemma 3.8 (inside the proof of Theorem 3.7, `main.tex:346--348`, `arXiv:2304.09747v1`)**:
  Sentence 1 (`∃ x ∉ Q'`, `S_x(Q') ≠ Q'`) holds unconditionally
  (`Subrack.exists_notMem_innerAut_smul_ne_of_not_mem_fixedPoints`), but Sentence 2 ("In other
  words, there exists some $x \in Q \setminus Q'$ and some $y \in Q'$ such that
  $y \triangleright x \notin Q'$") fails for infinite quandles when `S_x` maps `Q'` injectively and
  strictly into `Q'`. On `Quandle.OptionIntShift` (`Option ℤ` with `some _ ◃ b = b`,
  `none ◃ none = none`, `none ◃ some n = some (n + 1)`), `Quandle.OptionIntShift.natSubquandle`
  (`{some n | 0 ≤ n}`) is closed under both `◃` and `◃⁻¹` and is not an `Inn`-fixed point, yet
  every `x` and `y ∈ natSubquandle` satisfy `x ◃ y ∈ natSubquandle`
  (`Quandle.OptionIntShift.not_fixedPoint_and_forall_act_mem`). Unconditionally, `x ◃ y ∉ Q' ∨
  x ◃⁻¹ y ∉ Q'` holds (`Subrack.exists_notMem_act_or_invAct_notMem_of_not_mem_fixedPoints`), which
  suffices to prove Theorem 3.7 in full generality without finiteness; Sentence 2 itself holds under
  `[Finite Q']` or `Rack.IsInvolutory Q`.
-/

public section

namespace Papers.arxiv_2304_09747

open scoped Quandles

universe u

/-! ### 1. Strongly Complemented Subracks, Subquandles, and Motivating Examples -/

namespace Subrack
section StrongComplementation
variable {R : Type*} [Rack R]

/-- A subrack `U : Subrack R` is **strongly complemented** if its set-theoretic complement
`(U : Set R)ᶜ` is the underlying set of a subrack of `R` (recalled from
`PaperLib.Algebra.Quandle.SubrackComplementation`). -/
abbrev IsStronglyComplemented (U : _root_.Subrack R) : Prop :=
  _root_.Subrack.IsStronglyComplemented U

/-- Canonical set-theoretic complement subrack `(U : Set R)ᶜ` of `U : Subrack R` (recalled from
`PaperLib.Algebra.Quandle.SubrackComplementation`). -/
abbrev IsStronglyComplemented.strongCompl {U : _root_.Subrack R}
    (h : _root_.Subrack.IsStronglyComplemented U) : _root_.Subrack R :=
  _root_.Subrack.IsStronglyComplemented.strongCompl h

/-- `U` and `h.strongCompl` are lattice complements (`IsCompl U h.strongCompl`) in `Subrack R`. -/
theorem IsStronglyComplemented.isCompl_strongCompl {U : _root_.Subrack R}
    (h : _root_.Subrack.IsStronglyComplemented U) : IsCompl U h.strongCompl :=
  _root_.Subrack.IsStronglyComplemented.isCompl_strongCompl h

/-- Every strongly complemented subrack is complemented in the subrack lattice `Subrack R`. -/
theorem IsStronglyComplemented.isComplemented {U : _root_.Subrack R}
    (h : _root_.Subrack.IsStronglyComplemented U) : IsComplemented U :=
  _root_.Subrack.IsStronglyComplemented.isComplemented h

end StrongComplementation
end Subrack

namespace Quandle.AddCore
/-- Subquandle `{x : AddCore ℤ | Even x.val}` of even integers in `Quandle.AddCore ℤ`. -/
@[expose] def evenIntSubquandle : Subquandle (_root_.Quandle.AddCore ℤ) where
  carrier := {x : _root_.Quandle.AddCore ℤ | Even x.val}
  act_mem' := fun {x y} _ hy ↦ by
    change Even (x ◃ y).val
    rw [_root_.Quandle.AddCore.act_eq_two_nsmul_sub, _root_.Quandle.AddCore.val_ofVal, two_nsmul]
    exact Even.sub (⟨x.val, rfl⟩ : Even (x.val + x.val)) hy
  invAct_mem' := fun {x y} _ hy ↦ by
    change Even (x ◃⁻¹ y).val
    rw [_root_.Quandle.AddCore.invAct_eq_two_nsmul_sub, _root_.Quandle.AddCore.val_ofVal, two_nsmul]
    exact Even.sub (⟨x.val, rfl⟩ : Even (x.val + x.val)) hy

@[simp, grind =] theorem mem_evenIntSubquandle {x : _root_.Quandle.AddCore ℤ} :
    x ∈ evenIntSubquandle ↔ Even x.val := Iff.rfl
@[simp] theorem coe_evenIntSubquandle :
    ((evenIntSubquandle : Subquandle (_root_.Quandle.AddCore ℤ)) :
      Set (_root_.Quandle.AddCore ℤ)) = {x | Even x.val} := rfl

/-- Subquandle `{x : AddCore ℤ | Odd x.val}` of odd integers in `Quandle.AddCore ℤ`. -/
@[expose] def oddIntSubquandle : Subquandle (_root_.Quandle.AddCore ℤ) where
  carrier := {x : _root_.Quandle.AddCore ℤ | Odd x.val}
  act_mem' := fun {x y} _ hy ↦ by
    change Odd (x ◃ y).val
    rw [_root_.Quandle.AddCore.act_eq_two_nsmul_sub, _root_.Quandle.AddCore.val_ofVal, two_nsmul]
    exact Even.sub_odd (⟨x.val, rfl⟩ : Even (x.val + x.val)) hy
  invAct_mem' := fun {x y} _ hy ↦ by
    change Odd (x ◃⁻¹ y).val
    rw [_root_.Quandle.AddCore.invAct_eq_two_nsmul_sub, _root_.Quandle.AddCore.val_ofVal, two_nsmul]
    exact Even.sub_odd (⟨x.val, rfl⟩ : Even (x.val + x.val)) hy

@[simp, grind =] theorem mem_oddIntSubquandle {x : _root_.Quandle.AddCore ℤ} :
    x ∈ oddIntSubquandle ↔ Odd x.val := Iff.rfl
@[simp] theorem coe_oddIntSubquandle :
    ((oddIntSubquandle : Subquandle (_root_.Quandle.AddCore ℤ)) :
      Set (_root_.Quandle.AddCore ℤ)) = {x | Odd x.val} := rfl

/-- `oddIntSubquandle` is the set-theoretic complement of `evenIntSubquandle` in `AddCore ℤ`. -/
theorem coe_oddIntSubquandle_eq_compl :
    ((oddIntSubquandle : Subquandle (_root_.Quandle.AddCore ℤ)) :
      Set (_root_.Quandle.AddCore ℤ)) =
      (evenIntSubquandle : Set (_root_.Quandle.AddCore ℤ))ᶜ := by
  ext x; simp [Int.not_even_iff_odd]

/-- `evenIntSubquandle` is the set-theoretic complement of `oddIntSubquandle` in `AddCore ℤ`. -/
theorem coe_evenIntSubquandle_eq_compl :
    ((evenIntSubquandle : Subquandle (_root_.Quandle.AddCore ℤ)) :
      Set (_root_.Quandle.AddCore ℤ)) =
      (oddIntSubquandle : Set (_root_.Quandle.AddCore ℤ))ᶜ := by
  ext x; simp [Int.not_odd_iff_even]

/-- The even integers form a strongly complemented subquandle of `Quandle.AddCore ℤ`. -/
theorem isStronglyComplemented_evenIntSubquandle :
    _root_.Subrack.IsStronglyComplemented evenIntSubquandle :=
  _root_.Subrack.isStronglyComplemented_iff_exists.mpr
    ⟨oddIntSubquandle, coe_oddIntSubquandle_eq_compl⟩

/-- The odd integers form a strongly complemented subquandle of `Quandle.AddCore ℤ`. -/
theorem isStronglyComplemented_oddIntSubquandle :
    _root_.Subrack.IsStronglyComplemented oddIntSubquandle :=
  _root_.Subrack.isStronglyComplemented_iff_exists.mpr
    ⟨evenIntSubquandle, coe_evenIntSubquandle_eq_compl⟩

end Quandle.AddCore

namespace Quandle.Conj
section ConjClasses
variable {G : Type*} [Group G]

/-- Subquandle `{x : Conj G | ConjClasses.mk (x : G) ∈ C}` of `Quandle.Conj G` formed by
the union of an arbitrary set `C : Set (ConjClasses G)` of conjugacy classes of `G`. -/
@[expose] def conjClassesSubquandle (C : Set (ConjClasses G)) :
    Subquandle (_root_.Quandle.Conj G) where
  carrier := {x : _root_.Quandle.Conj G | ConjClasses.mk (x : G) ∈ C}
  act_mem' := fun {x y} _ hy ↦ by
    have hconj : ConjClasses.mk (y : G) = ConjClasses.mk ((x ◃ y : _root_.Quandle.Conj G) : G) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr
        (isConj_iff.mpr ⟨(x : G), (_root_.Quandle.conj_act_eq_conj x y).symm⟩)
    change ConjClasses.mk ((x ◃ y : _root_.Quandle.Conj G) : G) ∈ C; rwa [← hconj]
  invAct_mem' := fun {x y} _ hy ↦ by
    have hconj :
        ConjClasses.mk (y : G) = ConjClasses.mk ((x ◃⁻¹ y : _root_.Quandle.Conj G) : G) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr
        (isConj_iff.mpr
          ⟨(x : G)⁻¹, by rw [_root_.Quandle.conj_invAct_eq x y, inv_inv]⟩)
    change ConjClasses.mk ((x ◃⁻¹ y : _root_.Quandle.Conj G) : G) ∈ C; rwa [← hconj]

@[simp, grind =] theorem mem_conjClassesSubquandle {C : Set (ConjClasses G)}
    {x : _root_.Quandle.Conj G} :
    x ∈ conjClassesSubquandle C ↔ ConjClasses.mk (x : G) ∈ C := Iff.rfl
@[simp] theorem coe_conjClassesSubquandle (C : Set (ConjClasses G)) :
    ((conjClassesSubquandle C : Subquandle (_root_.Quandle.Conj G)) :
      Set (_root_.Quandle.Conj G)) =
      {x | ConjClasses.mk (x : G) ∈ C} := rfl

/-- For any group `G` and any collection `C : Set (ConjClasses G)` of conjugacy classes, the union
`conjClassesSubquandle C` is strongly complemented in `Quandle.Conj G`. -/
theorem isStronglyComplemented_conjClassesSubquandle (C : Set (ConjClasses G)) :
    _root_.Subrack.IsStronglyComplemented (conjClassesSubquandle C) :=
  _root_.Subrack.isStronglyComplemented_iff_exists.mpr ⟨conjClassesSubquandle Cᶜ, rfl⟩

end ConjClasses
end Quandle.Conj

namespace Rack
section OrbitUnion
variable {Q : Type*} [Quandle Q]

/-- For any indexed family `s : ι → Q` in a quandle `Q`, the subquandle join
`⨆ i, Rack.orbitSubquandle (s i)` has underlying set `⋃ i, MulAction.orbit (innerAutSubgroup Q)
(s i)`. -/
theorem coe_iSup_orbitSubquandle {ι : Sort*} (s : ι → Q) :
    (((⨆ i, orbitSubquandle (s i)) : Subquandle Q) : Set Q) =
      ⋃ i, MulAction.orbit (_root_.Rack.innerAutSubgroup Q) (s i) := by
  let W : Subquandle Q :=
    { carrier := ⋃ i, MulAction.orbit (_root_.Rack.innerAutSubgroup Q) (s i)
      act_mem' := fun {x y} _ hy ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨i, smul_mem_orbitSubquandle (s i)
          ⟨_root_.Rack.innerAut x, _root_.Rack.innerAut_mem_innerAutSubgroup x⟩ hi⟩
      invAct_mem' := fun {x y} _ hy ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨i, smul_mem_orbitSubquandle (s i)
          ⟨(_root_.Rack.innerAut x)⁻¹,
            Subgroup.inv_mem _ (_root_.Rack.innerAut_mem_innerAutSubgroup x)⟩ hi⟩ }
  have hEq : (⨆ i, orbitSubquandle (s i)) = W := by
    refine le_antisymm (iSup_le fun i _ hx ↦ Set.mem_iUnion.mpr ⟨i, hx⟩) fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (IsConcreteLE.le_iff.mp (le_iSup (fun j ↦ orbitSubquandle (s j)) i)) hi
  exact congrArg SetLike.coe hEq

/-- Any indexed union `⨆ i, Rack.orbitSubquandle (s i)` of `Inn(Q)`-orbits is strongly
complemented. -/
theorem isStronglyComplemented_iSup_orbitSubquandle {ι : Sort*} (s : ι → Q) :
    _root_.Subrack.IsStronglyComplemented (⨆ i, orbitSubquandle (s i)) := by
  rw [_root_.Subrack.isStronglyComplemented_iff]
  have hmem : ∀ z : Q, z ∈ (⨆ i, orbitSubquandle (s i)) ↔
      z ∈ ⋃ i, MulAction.orbit (_root_.Rack.innerAutSubgroup Q) (s i) := fun z ↦ by
    rw [← SetLike.mem_coe, coe_iSup_orbitSubquandle]
  refine ⟨fun x y _ hy hxy ↦ hy ?_, fun x y _ hy hxy ↦ hy ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((hmem _).mp hxy)
    exact (hmem y).mpr (Set.mem_iUnion.mpr ⟨i, by
      simpa using smul_mem_orbitSubquandle (s i)
        ⟨(_root_.Rack.innerAut x)⁻¹,
          Subgroup.inv_mem _ (_root_.Rack.innerAut_mem_innerAutSubgroup x)⟩ hi⟩)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((hmem _).mp hxy)
    exact (hmem y).mpr (Set.mem_iUnion.mpr ⟨i, by
      simpa using smul_mem_orbitSubquandle (s i)
        ⟨_root_.Rack.innerAut x, _root_.Rack.innerAut_mem_innerAutSubgroup x⟩ hi⟩)

end OrbitUnion
end Rack

/-! ### 2. Orbit Closure Operator and the Automorphism Action on `Subrack R` -/

namespace Subrack
section OrbitClosureAndAction
variable {R : Type*} [Rack R]

/-- **Orbit closure** `U.orbitClosure` of `U : Subrack R`: the union of all
`Rack.innerAutSubgroup R`-orbits of elements of `U`. -/
@[expose] def orbitClosure (U : _root_.Subrack R) : _root_.Subrack R where
  carrier := {x : R | ∃ (σ : Rack.innerAutSubgroup R) (q : R), q ∈ U ∧ σ • q = x}
  act_mem' := fun {x _} _ hy ↦ by
    obtain ⟨σ, q, hq, rfl⟩ := hy
    exact ⟨⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ * σ, q, hq, rfl⟩
  invAct_mem' := fun {x _} _ hy ↦ by
    obtain ⟨σ, q, hq, rfl⟩ := hy
    exact ⟨⟨(Rack.innerAut x)⁻¹, Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup x)⟩ * σ,
      q, hq, rfl⟩

@[simp, grind =] theorem mem_orbitClosure {U : _root_.Subrack R} {x : R} :
    x ∈ orbitClosure U ↔ ∃ (σ : Rack.innerAutSubgroup R) (q : R), q ∈ U ∧ σ • q = x := Iff.rfl

@[simp] theorem coe_orbitClosure (U : _root_.Subrack R) :
    ((orbitClosure U : _root_.Subrack R) : Set R) =
      ⋃ q ∈ U, MulAction.orbit (Rack.innerAutSubgroup R) q := by
  ext x; simp only [SetLike.mem_coe, mem_orbitClosure, Set.mem_iUnion, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨σ, q, hq, hσ⟩ ↦ ⟨q, hq, σ, hσ⟩, fun ⟨q, hq, σ, hσ⟩ ↦ ⟨σ, q, hq, hσ⟩⟩

/-- `Subrack.orbitClosure` is invariant under `Rack.innerAutSubgroup R`. -/
theorem smul_mem_orbitClosure {U : _root_.Subrack R} (σ : Rack.innerAutSubgroup R) {x : R}
    (hx : x ∈ orbitClosure U) : σ • x ∈ orbitClosure U := by
  obtain ⟨τ, q, hq, rfl⟩ := hx; exact ⟨σ * τ, q, hq, mul_smul σ τ q⟩

/-- Inflationarity of orbit closure: `U ≤ orbitClosure U`. -/
theorem le_orbitClosure (U : _root_.Subrack R) : U ≤ orbitClosure U :=
  fun q hq ↦ ⟨1, q, hq, one_smul _ q⟩

/-- Monotonicity of `Subrack.orbitClosure`. -/
@[gcongr] theorem orbitClosure_mono {U V : _root_.Subrack R} (h : U ≤ V) :
    orbitClosure U ≤ orbitClosure V :=
  fun _ ⟨σ, q, hq, hσ⟩ ↦ ⟨σ, q, h hq, hσ⟩

/-- Idempotence of orbit closure: `orbitClosure (orbitClosure U) = orbitClosure U`. -/
@[simp] theorem orbitClosure_idem (U : _root_.Subrack R) :
    orbitClosure (orbitClosure U) = orbitClosure U := by
  refine le_antisymm (fun _ hx ↦ ?_) (le_orbitClosure (orbitClosure U))
  obtain ⟨σ, _, ⟨τ, q, hq, rfl⟩, rfl⟩ := hx; exact ⟨σ * τ, q, hq, mul_smul σ τ q⟩

/-- The orbit closure `orbitClosure U` of any subrack `U` is strongly complemented. -/
theorem isStronglyComplemented_orbitClosure (U : _root_.Subrack R) :
    _root_.Subrack.IsStronglyComplemented (orbitClosure U) := by
  rw [_root_.Subrack.isStronglyComplemented_iff]
  refine ⟨fun x y _ hy hxy ↦ hy ?_, fun x y _ hy hxy ↦ hy ?_⟩
  · simpa using smul_mem_orbitClosure
      ⟨(Rack.innerAut x)⁻¹, Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup x)⟩ hxy
  · simpa using smul_mem_orbitClosure ⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ hxy

/-- Predicate asserting that `cl : X → X` on a partially ordered type `X` is inflationary
(`∀ x, x ≤ cl x`) and idempotent (`∀ x, cl (cl x) = cl x`). -/
def IsClosureOperation {X : Type*} [PartialOrder X] (cl : X → X) : Prop :=
  (∀ x : X, x ≤ cl x) ∧ ∀ x : X, cl (cl x) = cl x

@[simp, grind =] theorem isClosureOperation_iff {X : Type*} [PartialOrder X] {cl : X → X} :
    IsClosureOperation cl ↔ (∀ x : X, x ≤ cl x) ∧ ∀ x : X, cl (cl x) = cl x := Iff.rfl

/-- `Subrack.orbitClosure` is an inflationary and idempotent closure operation on `Subrack R`. -/
theorem isClosureOperation_orbitClosure :
    IsClosureOperation (orbitClosure : _root_.Subrack R → _root_.Subrack R) :=
  ⟨le_orbitClosure, orbitClosure_idem⟩

variable (R) in
/-- Bundled `ClosureOperator` on `Subrack R` sending each subrack `U` to `orbitClosure U`. -/
@[expose] def orbitClosureOperator : ClosureOperator (_root_.Subrack R) where
  toFun := orbitClosure
  monotone' _ _ h := orbitClosure_mono h
  le_closure' := le_orbitClosure
  idempotent' := orbitClosure_idem

@[simp, grind =] theorem orbitClosureOperator_apply (U : _root_.Subrack R) :
    orbitClosureOperator R U = orbitClosure U := rfl

/-- Scoped multiplicative action of `R ≃◃ R` on `Subrack R` by subrack image
`e • U = U.map e.toShelfHom` (inducing `MulAction (Rack.innerAutSubgroup R) (Subrack R)`). -/
scoped instance instMulActionShelfEquiv :
    MulAction (R ≃◃ R) (_root_.Subrack R) where
  smul e U := U.map e.toShelfHom
  one_smul U := by ext x; exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  mul_smul e₁ e₂ U := by
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨e₂ y, ⟨y, hy, rfl⟩, hxy⟩, fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦ ⟨y, hy, hxy⟩⟩

open scoped Papers.arxiv_2304_09747.Subrack

private lemma shelfEquiv_smul_def (e : R ≃◃ R) (U : _root_.Subrack R) :
    e • U = U.map e.toShelfHom := rfl

/-- Underlying set of the image subrack `e • U`. -/
theorem coe_smul (e : R ≃◃ R) (U : _root_.Subrack R) :
    ((e • U : _root_.Subrack R) : Set R) = e '' (U : Set R) := by ext x; simp [shelfEquiv_smul_def]

/-- Membership characterization for `e • U` under `R ≃◃ R`. -/
theorem mem_smul_iff {e : R ≃◃ R} {U : _root_.Subrack R} {x : R} :
    x ∈ e • U ↔ e⁻¹ x ∈ U := by
  rw [shelfEquiv_smul_def, _root_.Subrack.mem_map]
  refine ⟨fun ⟨y, hy, hye⟩ ↦ ?_, fun hx ↦ ⟨e⁻¹ x, hx, e.apply_inv_self x⟩⟩
  change e y = x at hye; rw [← hye, e.inv_apply_self]; exact hy

/-- Membership characterization for `σ • U` under `Rack.innerAutSubgroup R`. -/
theorem innerAutSubgroup_mem_smul_iff {σ : Rack.innerAutSubgroup R}
    {U : _root_.Subrack R} {x : R} : x ∈ σ • U ↔ σ⁻¹ • x ∈ U := by
  change x ∈ (σ : R ≃◃ R) • U ↔ _; rw [mem_smul_iff]; rfl

/-- Monotonicity of the `R ≃◃ R`-action on `Subrack R`. -/
theorem smul_mono {e : R ≃◃ R} {U V : _root_.Subrack R} (h : U ≤ V) : e • U ≤ e • V :=
  fun _ hx ↦ mem_smul_iff.mpr (h (mem_smul_iff.mp hx))

/-- Every element `x ∈ U` of a subrack `U` fixes `U` under `Rack.innerAut x`. -/
theorem innerAut_smul_eq_self_of_mem {U : _root_.Subrack R} {x : R} (hx : x ∈ U) :
    Rack.innerAut x • U = U := by
  ext y; rw [mem_smul_iff, ShelfEquiv.inv_apply, Rack.innerAut_symm_apply]
  exact ⟨fun hy ↦ Rack.act_invAct_eq x y ▸ U.act_mem hx hy, fun hy ↦ U.invAct_mem hx hy⟩

/-- Every element `x ∈ U` fixes `U` under the `Rack.innerAutSubgroup R`-action. -/
theorem innerAutSubgroup_smul_eq_self_of_mem {U : _root_.Subrack R} {x : R} (hx : x ∈ U) :
    (⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ : Rack.innerAutSubgroup R) • U = U :=
  innerAut_smul_eq_self_of_mem hx

end OrbitClosureAndAction

/-! ### 3. Non-Fixed-Point Helper Lemma, `OptionIntShift` Erratum Disproof, and Classification -/

section HelperAndEquivalence
variable {R : Type*} [Rack R]

open scoped Papers.arxiv_2304_09747.Subrack

/-- If `U : Subrack R` is not a fixed point of `Rack.innerAutSubgroup R` on `Subrack R`, then there
exists `x ∉ U` whose symmetry `Rack.innerAut x` does not fix `U`. -/
theorem exists_notMem_innerAut_smul_ne_of_not_mem_fixedPoints {U : _root_.Subrack R}
    (h : U ∉ MulAction.fixedPoints (Rack.innerAutSubgroup R) (_root_.Subrack R)) :
    ∃ x ∉ U,
      (⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ : Rack.innerAutSubgroup R) • U ≠
        U := by
  by_contra! hall; apply h; intro ⟨g, hg⟩
  have hle : Rack.innerAutSubgroup R ≤ MulAction.stabilizer (R ≃◃ R) U := by
    rw [Rack.innerAutSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩; change Rack.innerAut x • U = U
    by_cases hx : x ∈ U
    · exact innerAut_smul_eq_self_of_mem hx
    · exact hall x hx
  exact hle hg

/-- Unconditional elementwise form of the non-fixed-point helper lemma: if `U` is not a fixed point
of `Rack.innerAutSubgroup R` on `Subrack R`, then there exist `x ∉ U` and `y ∈ U` such that
`x ◃ y ∉ U` or `x ◃⁻¹ y ∉ U`. -/
theorem exists_notMem_act_or_invAct_notMem_of_not_mem_fixedPoints {U : _root_.Subrack R}
    (h : U ∉ MulAction.fixedPoints (Rack.innerAutSubgroup R) (_root_.Subrack R)) :
    ∃ x ∉ U, ∃ y ∈ U, x ◃ y ∉ U ∨ x ◃⁻¹ y ∉ U := by
  obtain ⟨x, hx, hne⟩ := exists_notMem_innerAut_smul_ne_of_not_mem_fixedPoints h
  have hne' : ¬ ∀ z : R,
      z ∈ (⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ : Rack.innerAutSubgroup R) • U ↔
        z ∈ U := fun hiff ↦ hne (_root_.Subrack.ext hiff)
  push Not at hne'; obtain ⟨z, hz⟩ := hne'
  rw [innerAutSubgroup_mem_smul_iff] at hz
  rcases hz with ⟨hinv, hzu⟩ | ⟨hinv, hzu⟩
  · exact ⟨x, hx, x ◃⁻¹ z, hinv, Or.inl (by rwa [Rack.act_invAct_eq])⟩
  · exact ⟨x, hx, z, hzu, Or.inr hinv⟩

/-- Finite specialization of Sentence 2 of the helper lemma: when `[Finite U]`, if `U` is not a
fixed point of `Rack.innerAutSubgroup R`, then there exist `x ∉ U` and `y ∈ U` with `x ◃ y ∉ U`. -/
theorem exists_notMem_act_notMem_of_not_mem_fixedPoints_of_finite {U : _root_.Subrack R} [Finite U]
    (h : U ∉ MulAction.fixedPoints (Rack.innerAutSubgroup R) (_root_.Subrack R)) :
    ∃ x ∉ U, ∃ y ∈ U, x ◃ y ∉ U := by
  obtain ⟨x, hx, y, hy, hxy | hxy⟩ := exists_notMem_act_or_invAct_notMem_of_not_mem_fixedPoints h
  · exact ⟨x, hx, y, hy, hxy⟩
  · by_contra! hall
    let f : U → U := fun u ↦ ⟨x ◃ u.1, hall x hx u.1 u.2⟩
    have hinj : Function.Injective f := fun _ _ hfu ↦
      Subtype.ext ((Rack.left_cancel x).mp (congrArg Subtype.val hfu))
    obtain ⟨u, hu⟩ := Finite.surjective_of_injective hinj ⟨y, hy⟩
    have hy_eq : x ◃ u.1 = y := congrArg Subtype.val hu
    rw [← hy_eq, Rack.invAct_act_eq] at hxy; exact hxy u.2

/-- Involutory (kei) specialization of Sentence 2 of the helper lemma: when `Rack.IsInvolutory R`,
if `U` is not a fixed point of `Rack.innerAutSubgroup R`, then there exist `x ∉ U` and `y ∈ U` with
`x ◃ y ∉ U`. -/
theorem exists_notMem_act_notMem_of_not_mem_fixedPoints_of_isInvolutory {U : _root_.Subrack R}
    (hinv : Rack.IsInvolutory R)
    (h : U ∉ MulAction.fixedPoints (Rack.innerAutSubgroup R) (_root_.Subrack R)) :
    ∃ x ∉ U, ∃ y ∈ U, x ◃ y ∉ U := by
  obtain ⟨x, hx, y, hy, hxy | hxy⟩ := exists_notMem_act_or_invAct_notMem_of_not_mem_fixedPoints h
  · exact ⟨x, hx, y, hy, hxy⟩
  · exact ⟨x, hx, y, hy, Rack.isInvolutory_iff_invAct_eq_act.mp hinv x y ▸ hxy⟩

/-- `orbitClosure U = U` iff `U` is a fixed point of `Rack.innerAutSubgroup R` on `Subrack R`. -/
theorem orbitClosure_eq_self_iff_mem_fixedPoints {U : _root_.Subrack R} :
    orbitClosure U = U ↔
      U ∈ MulAction.fixedPoints (Rack.innerAutSubgroup R) (_root_.Subrack R) := by
  refine ⟨fun hU σ ↦ ?_, fun hfix ↦ le_antisymm ?_ (le_orbitClosure U)⟩
  · ext x; rw [innerAutSubgroup_mem_smul_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hmem : σ • (σ⁻¹ • x) ∈ orbitClosure U := ⟨σ, σ⁻¹ • x, hx, rfl⟩
      rwa [smul_inv_smul, hU] at hmem
    · have hmem : σ⁻¹ • x ∈ orbitClosure U := ⟨σ⁻¹, x, hx, rfl⟩
      rwa [hU] at hmem
  · rintro _ ⟨σ, q, hq, rfl⟩
    have hmem : σ • q ∈ σ • U := by rw [innerAutSubgroup_mem_smul_iff, inv_smul_smul]; exact hq
    rwa [hfix σ] at hmem

/-- `orbitClosure U = U` iff `(U : Set R)` is a union of orbits of `Rack.innerAutSubgroup R`. -/
theorem orbitClosure_eq_self_iff_sUnion_orbits {U : _root_.Subrack R} :
    orbitClosure U = U ↔
      ∃ S : Set (Set R),
        (∀ O ∈ S, O ∈ Set.range (MulAction.orbit (Rack.innerAutSubgroup R))) ∧
          (U : Set R) = ⋃₀ S := by
  refine ⟨fun hU ↦ ⟨{MulAction.orbit (Rack.innerAutSubgroup R) q | q ∈ U}, ?_, ?_⟩,
    fun ⟨S, hS, hUS⟩ ↦ le_antisymm ?_ (le_orbitClosure U)⟩
  · rintro _ ⟨q, _, rfl⟩; exact ⟨q, rfl⟩
  · ext x; have hUx : x ∈ U ↔ x ∈ orbitClosure U := by rw [hU]
    rw [SetLike.mem_coe, hUx, mem_orbitClosure, Set.mem_sUnion]
    exact ⟨fun ⟨σ, q, hq, hσ⟩ ↦ ⟨_, ⟨q, hq, rfl⟩, ⟨σ, hσ⟩⟩,
      fun ⟨_, ⟨q, hq, rfl⟩, ⟨σ, hσ⟩⟩ ↦ ⟨σ, q, hq, hσ⟩⟩
  · rintro _ ⟨σ, q, hq, rfl⟩
    obtain ⟨O, hOS, hqO⟩ := Set.mem_sUnion.mp (hUS ▸ hq : q ∈ ⋃₀ S)
    obtain ⟨s, rfl⟩ := hS O hOS; obtain ⟨τ, rfl⟩ := hqO
    have hmem : (σ * τ) • s ∈ ⋃₀ S := Set.mem_sUnion.mpr ⟨_, hOS, ⟨σ * τ, rfl⟩⟩
    rwa [mul_smul, ← hUS] at hmem

/-- A subrack `U : Subrack R` is strongly complemented iff it is a fixed point of
`Rack.innerAutSubgroup R` on `Subrack R`. -/
theorem isStronglyComplemented_iff_mem_fixedPoints {U : _root_.Subrack R} :
    _root_.Subrack.IsStronglyComplemented U ↔
      U ∈ MulAction.fixedPoints (Rack.innerAutSubgroup R) (_root_.Subrack R) := by
  refine ⟨fun hU ↦ ?_, fun hfix ↦ ?_⟩
  · by_contra hnf
    obtain ⟨x, hx, y, hy, hxy | hxy⟩ :=
      exists_notMem_act_or_invAct_notMem_of_not_mem_fixedPoints hnf
    · have hy' := hU.strongCompl.invAct_mem ((_root_.Subrack.mem_strongCompl hU).mpr hx)
        ((_root_.Subrack.mem_strongCompl hU).mpr hxy)
      rw [Rack.invAct_act_eq, _root_.Subrack.mem_strongCompl] at hy'; exact hy' hy
    · have hy' := hU.strongCompl.act_mem ((_root_.Subrack.mem_strongCompl hU).mpr hx)
        ((_root_.Subrack.mem_strongCompl hU).mpr hxy)
      rw [Rack.act_invAct_eq, _root_.Subrack.mem_strongCompl] at hy'; exact hy' hy
  · rw [← orbitClosure_eq_self_iff_mem_fixedPoints.mpr hfix]
    exact isStronglyComplemented_orbitClosure U

/-- A subrack `U : Subrack R` is strongly complemented iff `orbitClosure U = U`. -/
theorem isStronglyComplemented_iff_orbitClosure_eq {U : _root_.Subrack R} :
    _root_.Subrack.IsStronglyComplemented U ↔ orbitClosure U = U :=
  isStronglyComplemented_iff_mem_fixedPoints.trans orbitClosure_eq_self_iff_mem_fixedPoints.symm

end HelperAndEquivalence
end Subrack

namespace Quandle
/-- Infinite quandle on `Option ℤ` where `some m` acts as the identity and `none` shifts `some n`
to `some (n + 1)` while fixing `none`, witnessing **Erratum 2** (failure of Sentence 2 of the
non-fixed-point helper lemma on infinite quandles). -/
@[ext] structure OptionIntShift where
  /-- Wraps an element of `Option ℤ` into `Quandle.OptionIntShift`. -/ ofOption ::
  /-- Underlying `Option ℤ` coordinate of `Quandle.OptionIntShift`. -/ val : Option ℤ

namespace OptionIntShift
open scoped Papers.arxiv_2304_09747.Subrack

/-- Forward quandle operation on `OptionIntShift`: `some _ ◃ b = b`, `none ◃ none = none`, and
`none ◃ some n = some (n + 1)`. -/
@[expose] def actOp : OptionIntShift → OptionIntShift → OptionIntShift
  | ⟨some _⟩, b => b
  | ⟨none⟩, ⟨none⟩ => ⟨none⟩
  | ⟨none⟩, ⟨some n⟩ => ⟨some (n + 1)⟩

/-- Inverse quandle operation on `OptionIntShift`: `some _ ◃⁻¹ b = b`, `none ◃⁻¹ none = none`, and
`none ◃⁻¹ some n = some (n - 1)`. -/
@[expose] def invActOp : OptionIntShift → OptionIntShift → OptionIntShift
  | ⟨some _⟩, b => b
  | ⟨none⟩, ⟨none⟩ => ⟨none⟩
  | ⟨none⟩, ⟨some n⟩ => ⟨some (n - 1)⟩

/-- Quandle structure on `Quandle.OptionIntShift`. -/
instance instQuandle : Quandle OptionIntShift where
  act := actOp
  invAct := invActOp
  self_distrib {x y z} := by
    obtain ⟨_ | _⟩ := x <;> obtain ⟨_ | _⟩ := y <;> obtain ⟨_ | _⟩ := z <;> rfl
  left_inv x y := by obtain ⟨_ | _⟩ := x <;> obtain ⟨_ | _⟩ := y <;> simp [actOp, invActOp]
  right_inv x y := by obtain ⟨_ | _⟩ := x <;> obtain ⟨_ | _⟩ := y <;> simp [actOp, invActOp]
  fix {x} := by obtain ⟨_ | _⟩ := x <;> rfl

@[simp, grind =] theorem some_act (m : ℤ) (b : OptionIntShift) : ⟨some m⟩ ◃ b = b := rfl
@[simp, grind =] theorem some_invAct (m : ℤ) (b : OptionIntShift) : ⟨some m⟩ ◃⁻¹ b = b := rfl
@[simp, grind =] theorem none_act_none : (⟨none⟩ : OptionIntShift) ◃ ⟨none⟩ = ⟨none⟩ := rfl
@[simp, grind =] theorem none_invAct_none : (⟨none⟩ : OptionIntShift) ◃⁻¹ ⟨none⟩ = ⟨none⟩ := rfl
@[simp, grind =] theorem none_act_some (n : ℤ) :
    (⟨none⟩ : OptionIntShift) ◃ ⟨some n⟩ = ⟨some (n + 1)⟩ := rfl
@[simp, grind =] theorem none_invAct_some (n : ℤ) :
    (⟨none⟩ : OptionIntShift) ◃⁻¹ ⟨some n⟩ = ⟨some (n - 1)⟩ := rfl

/-- Nonnegative-integer subquandle `{⟨some n⟩ | 0 ≤ n}` of `Quandle.OptionIntShift`, closed under
both `◃` and `◃⁻¹` because every `⟨some m⟩` acts as the identity. -/
def natSubquandle : Subquandle OptionIntShift where
  carrier := {q | ∃ n : ℤ, 0 ≤ n ∧ q = ⟨some n⟩}
  act_mem' := fun {_ _} hx hy ↦ by obtain ⟨_, _, rfl⟩ := hx; simpa using hy
  invAct_mem' := fun {_ _} hx hy ↦ by obtain ⟨_, _, rfl⟩ := hx; simpa using hy

@[simp, grind =] theorem mem_natSubquandle {q : OptionIntShift} :
    q ∈ natSubquandle ↔ ∃ n : ℤ, 0 ≤ n ∧ q = ⟨some n⟩ := Iff.rfl

/-- Compiling disproof of Sentence 2 of the helper lemma on infinite quandles: `natSubquandle` is
not a fixed point of `Rack.innerAutSubgroup OptionIntShift` on `Subquandle OptionIntShift`, yet
there do not exist `x ∉ natSubquandle` and `y ∈ natSubquandle` with `x ◃ y ∉ natSubquandle`. -/
theorem not_fixedPoint_and_forall_act_mem :
    natSubquandle ∉
        MulAction.fixedPoints (Rack.innerAutSubgroup OptionIntShift) (Subquandle OptionIntShift) ∧
      ¬ ∃ x ∉ natSubquandle, ∃ y ∈ natSubquandle, x ◃ y ∉ natSubquandle := by
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · let σ : Rack.innerAutSubgroup OptionIntShift :=
      ⟨Rack.innerAut (ofOption none), Rack.innerAut_mem_innerAutSubgroup (ofOption none)⟩
    have h0 : ofOption (some 0) ∈ σ • natSubquandle := by
      rw [hfix σ, mem_natSubquandle]; exact ⟨0, le_rfl, rfl⟩
    rw [Subrack.innerAutSubgroup_mem_smul_iff] at h0
    obtain ⟨n, hn, h0'⟩ := mem_natSubquandle.mp h0
    have hval : (some (-1) : Option ℤ) = some n := congrArg OptionIntShift.val h0'
    injection hval with hn'; exact absurd (hn' ▸ hn : (0 : ℤ) ≤ -1) (by decide)
  · rintro ⟨⟨_ | m⟩, _, y, hy, hbad⟩ <;> obtain ⟨n, hn, rfl⟩ := mem_natSubquandle.mp hy
    · exact hbad ⟨n + 1, Int.add_nonneg hn (by decide), rfl⟩
    · exact hbad ⟨n, hn, rfl⟩

end OptionIntShift

/-- Scoped `Quandle` instance on a two-component `Bool.rec Q₀ Q₁` family of quandles. -/
scoped instance instQuandleBoolRec {Q₀ Q₁ : Type u} [Quandle Q₀]
    [Quandle Q₁] : ∀ b : Bool, Quandle (Bool.rec (motive := fun _ ↦ Type u) Q₀ Q₁ b)
  | false => inferInstanceAs (Quandle Q₀)
  | true => inferInstanceAs (Quandle Q₁)

end Quandle

namespace Subrack
section ClassificationAndCorollaries
open scoped Papers.arxiv_2304_09747.Subrack Papers.arxiv_2304_09747.Quandle

/-- Four-way classification of strongly complemented subquandles `Q' : Subquandle Q`:
1. `Q'` is strongly complemented (`Q \ Q' ≼ Q`);
2. `(Q' : Set Q)` is a union of orbits of `Rack.innerAutSubgroup Q` on `Q`;
3. `Q'` is a fixed point of `Rack.innerAutSubgroup Q` acting on `Subquandle Q`;
4. `Q` decomposes as a two-summand EGTY semi-disjoint union `SemiDisjoint (Bool.rec Q₂ Q') M ≃◃ Q`
   identifying the `true` summand with `Q'`. -/
theorem isStronglyComplemented_tfae {Q : Type u} [Quandle Q] (Q' : Subquandle Q) :
    List.TFAE
      [_root_.Subrack.IsStronglyComplemented Q',
       ∃ S : Set (Set Q),
         (∀ O ∈ S, O ∈ Set.range (MulAction.orbit (Rack.innerAutSubgroup Q))) ∧
           (Q' : Set Q) = ⋃₀ S,
       Q' ∈ MulAction.fixedPoints (Rack.innerAutSubgroup Q) (Subquandle Q),
       ∃ (Q₂ : Type u) (_ : Quandle Q₂)
         (M : ∀ i j : Bool,
           Rack.EnvelGroup (Bool.rec (motive := fun _ ↦ Type u) Q₂ Q' i) →*
             (Bool.rec (motive := fun _ ↦ Type u) Q₂ Q' j ≃◃
               Bool.rec (motive := fun _ ↦ Type u) Q₂ Q' j))
         (_ : Quandle.IsMesh (Bool.rec (motive := fun _ ↦ Type u) Q₂ Q') M)
         (e : Quandle.SemiDisjoint (Bool.rec (motive := fun _ ↦ Type u) Q₂ Q') M ≃◃ Q),
         ∀ x : Q', e (.mk true x) = (x : Q)] := by
  tfae_have 1 ↔ 3 := isStronglyComplemented_iff_mem_fixedPoints
  tfae_have 2 ↔ 3 :=
    orbitClosure_eq_self_iff_sUnion_orbits.symm.trans orbitClosure_eq_self_iff_mem_fixedPoints
  tfae_have 1 → 4 := fun hQ' ↦ by
    let U : Bool → Subquandle Q := fun b ↦ Bool.rec hQ'.strongCompl Q' b
    have hinv : ∀ (b : Bool) (σ : Rack.innerAutSubgroup Q) {x : Q}, x ∈ U b → σ • x ∈ U b := by
      rintro (false | true) σ x hx <;> dsimp [U] at hx ⊢
      · rw [← isStronglyComplemented_iff_mem_fixedPoints.mp
          hQ'.isStronglyComplemented_strongCompl σ, innerAutSubgroup_mem_smul_iff, inv_smul_smul]
        exact hx
      · rw [← isStronglyComplemented_iff_mem_fixedPoints.mp hQ' σ,
          innerAutSubgroup_mem_smul_iff, inv_smul_smul]; exact hx
    let M₀ := Quandle.partitionMesh U hinv
    let M : ∀ i j : Bool,
        Rack.EnvelGroup (Bool.rec (motive := fun _ ↦ Type u) hQ'.strongCompl Q' i) →*
          (Bool.rec (motive := fun _ ↦ Type u) hQ'.strongCompl Q' j ≃◃
            Bool.rec (motive := fun _ ↦ Type u) hQ'.strongCompl Q' j) := fun
      | false, false => M₀ false false | false, true => M₀ false true
      | true, false => M₀ true false | true, true => M₀ true true
    have : Quandle.IsMesh (Bool.rec (motive := fun _ ↦ Type u) hQ'.strongCompl Q') M :=
      { diag := fun
          | false => Quandle.IsMesh.diag (M := M₀) false
          | true => Quandle.IsMesh.diag (M := M₀) true
        cond1 := fun {i j} hij ↦ by
          cases i <;> cases j
          · exact False.elim (hij rfl)
          · exact Quandle.IsMesh.cond1 (M := M₀) hij
          · exact Quandle.IsMesh.cond1 (M := M₀) hij
          · exact False.elim (hij rfl)
        cond2 := fun {i j k} hij hik hjk ↦ by
          cases i <;> cases j <;> cases k <;>
            first | exact False.elim (hij rfl) | exact False.elim (hik rfl) |
              exact False.elim (hjk rfl) }
    let sdHom :
        Quandle.SemiDisjoint (Bool.rec (motive := fun _ ↦ Type u) hQ'.strongCompl Q') M →◃ Q :=
      { toFun := fun | ⟨false, x⟩ => (x : Q) | ⟨true, x⟩ => (x : Q)
        map_act' := fun {p q} ↦ by
          cases p with | mk bp y => cases q with | mk bq x =>
            cases bp <;> cases bq
            · exact Quandle.coe_partitionMesh_toEnvelGroup_apply U hinv false false y x
            · exact Quandle.coe_partitionMesh_toEnvelGroup_apply U hinv false true y x
            · exact Quandle.coe_partitionMesh_toEnvelGroup_apply U hinv true false y x
            · exact Quandle.coe_partitionMesh_toEnvelGroup_apply U hinv true true y x }
    have hbij : Function.Bijective sdHom := by
      refine ⟨fun ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h ↦ ?_, fun q ↦ ?_⟩
      · cases b₁ <;> cases b₂
        · exact congrArg (Quandle.SemiDisjoint.mk false) (Subtype.ext h)
        · change (x₁ : Q) = (x₂ : Q) at h
          exact False.elim (((_root_.Subrack.mem_strongCompl hQ').mp x₁.2) (h ▸ x₂.2))
        · change (x₁ : Q) = (x₂ : Q) at h
          exact False.elim (((_root_.Subrack.mem_strongCompl hQ').mp x₂.2) (h.symm ▸ x₁.2))
        · exact congrArg (Quandle.SemiDisjoint.mk true) (Subtype.ext h)
      · by_cases hq : q ∈ Q'
        · exact ⟨.mk true ⟨q, hq⟩, rfl⟩
        · exact ⟨.mk false ⟨q, (_root_.Subrack.mem_strongCompl hQ').mpr hq⟩, rfl⟩
    refine ⟨↥hQ'.strongCompl, inferInstance, ?_⟩
    exact ⟨M, this, ShelfEquiv.ofBijective sdHom hbij, fun _ ↦ rfl⟩
  tfae_have 4 → 1 := by
    rintro ⟨Q₂, instQ₂, M, instM, e, he⟩
    let F : Bool → Type u := Bool.rec (motive := fun _ ↦ Type u) Q₂ Q'
    refine _root_.Subrack.isStronglyComplemented_iff_exists.mpr
      ⟨(Quandle.SemiDisjoint.summandSubquandle (Q := F) (M := M) false).map e.toShelfHom, ?_⟩
    ext q
    simp only [SetLike.mem_coe, _root_.Subrack.mem_map, ShelfEquiv.coe_toShelfHom,
      Quandle.SemiDisjoint.mem_summandSubquandle, Set.mem_compl_iff]
    have hfalse : (∃ x : Quandle.SemiDisjoint F M, x.idx = false ∧ e x = q) ↔
        (e.symm q).idx = false :=
      ⟨fun ⟨x, hx, hxeq⟩ ↦ by rw [← hxeq, e.symm_apply_apply]; exact hx,
       fun hidx ↦ ⟨e.symm q, hidx, e.apply_symm_apply q⟩⟩
    have htrue : q ∈ Q' ↔ (e.symm q).idx = true := by
      refine ⟨fun hq ↦ ?_, fun hidx ↦ ?_⟩
      · have heq : e (.mk true ⟨q, hq⟩) = e (e.symm q) :=
          (he ⟨q, hq⟩).trans (e.apply_symm_apply q).symm
        exact congrArg Quandle.SemiDisjoint.idx (e.injective heq).symm
      · cases hsymm : e.symm q with
        | mk b x =>
          rw [hsymm] at hidx; cases b
          · cases hidx
          · exact ((e.apply_symm_apply q).symm.trans ((congrArg e hsymm).trans (he x))) ▸ x.2
    rw [hfalse, htrue, Bool.eq_false_iff]
  tfae_finish

end ClassificationAndCorollaries
end Subrack

namespace Rack
/-- In a connected rack `R` (in particular, any connected quandle), the only strongly complemented
subracks are `⊥` and `⊤`. -/
theorem IsConnected.isStronglyComplemented_iff {R : Type*} [Rack R]
    (hR : _root_.Rack.IsConnected R) (U : _root_.Subrack R) :
    _root_.Subrack.IsStronglyComplemented U ↔ U = ⊥ ∨ U = ⊤ := by
  refine ⟨fun hU ↦ ?_, fun h ↦ h.elim (· ▸ _root_.Subrack.isStronglyComplemented_bot)
    (· ▸ _root_.Subrack.isStronglyComplemented_top)⟩
  classical
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    have hex : ∃ q : R, q ∈ U := by
      by_contra! hall
      exact hbot (_root_.Subrack.ext fun z ↦ ⟨fun hz ↦ False.elim (hall z hz), False.elim⟩)
    obtain ⟨q, hq⟩ := hex; obtain ⟨g, hg⟩ := (_root_.Rack.isConnected_iff.mp hR).2 q x
    have hx : x ∈ Subrack.orbitClosure U := ⟨g, q, hq, hg⟩
    rwa [Subrack.isStronglyComplemented_iff_orbitClosure_eq.mp hU] at hx

end Rack

namespace Subrack
section BooleanAlgebra
variable {R : Type*} [Rack R]

/-- For strongly complemented subracks `U` and `V`, the underlying set of their subrack join `U ⊔ V`
equals the set-theoretic union `(U : Set R) ∪ (V : Set R)`. -/
theorem coe_sup_of_isStronglyComplemented {U V : _root_.Subrack R}
    (hU : _root_.Subrack.IsStronglyComplemented U)
    (hV : _root_.Subrack.IsStronglyComplemented V) :
    ((U ⊔ V : _root_.Subrack R) : Set R) = (U : Set R) ∪ (V : Set R) := by
  have hUorb := isStronglyComplemented_iff_orbitClosure_eq.mp hU
  have hVorb := isStronglyComplemented_iff_orbitClosure_eq.mp hV
  let W : _root_.Subrack R :=
    { carrier := (U : Set R) ∪ (V : Set R)
      act_mem' := fun {x y} _ hy ↦ hy.imp
        (fun hyU ↦ hUorb ▸ ⟨⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩, y, hyU, rfl⟩)
        (fun hyV ↦ hVorb ▸ ⟨⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩, y, hyV, rfl⟩)
      invAct_mem' := fun {x y} _ hy ↦ hy.imp
        (fun hyU ↦ hUorb ▸
          ⟨⟨(Rack.innerAut x)⁻¹, Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup x)⟩,
            y, hyU, rfl⟩)
        (fun hyV ↦ hVorb ▸
          ⟨⟨(Rack.innerAut x)⁻¹, Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup x)⟩,
            y, hyV, rfl⟩) }
  have hEq : U ⊔ V = W := by
    refine le_antisymm (sup_le (fun _ ↦ Or.inl) (fun _ ↦ Or.inr)) ?_
    rintro x (hxU | hxV)
    · exact (IsConcreteLE.le_iff.mp (le_sup_left : U ≤ U ⊔ V)) hxU
    · exact (IsConcreteLE.le_iff.mp (le_sup_right : V ≤ U ⊔ V)) hxV
  exact congrArg SetLike.coe hEq

/-- Strong complementation is preserved under binary subrack join `⊔`. -/
theorem IsStronglyComplemented.sup {U V : _root_.Subrack R}
    (hU : _root_.Subrack.IsStronglyComplemented U)
    (hV : _root_.Subrack.IsStronglyComplemented V) :
    _root_.Subrack.IsStronglyComplemented (U ⊔ V) :=
  _root_.Subrack.isStronglyComplemented_iff_exists.mpr
    ⟨hU.strongCompl ⊓ hV.strongCompl, by
      rw [_root_.Subrack.coe_inf, _root_.Subrack.coe_strongCompl, _root_.Subrack.coe_strongCompl,
        coe_sup_of_isStronglyComplemented hU hV, Set.compl_union]⟩

/-- Strong complementation is preserved under binary subrack meet `⊓`. -/
theorem IsStronglyComplemented.inf {U V : _root_.Subrack R}
    (hU : _root_.Subrack.IsStronglyComplemented U)
    (hV : _root_.Subrack.IsStronglyComplemented V) :
    _root_.Subrack.IsStronglyComplemented (U ⊓ V) :=
  _root_.Subrack.isStronglyComplemented_iff_exists.mpr
    ⟨hU.strongCompl ⊔ hV.strongCompl, by
      rw [coe_sup_of_isStronglyComplemented hU.isStronglyComplemented_strongCompl
        hV.isStronglyComplemented_strongCompl, _root_.Subrack.coe_strongCompl,
        _root_.Subrack.coe_strongCompl, _root_.Subrack.coe_inf, Set.compl_inter]⟩

variable (R) in
/-- Subtype `{U : Subrack R // U.IsStronglyComplemented}` of strongly complemented subracks. -/
abbrev StronglyComplementeds : Type _ :=
  {U : _root_.Subrack R // _root_.Subrack.IsStronglyComplemented U}

/-- Explicit `BooleanAlgebra` structure on `{U : Subrack R // U.IsStronglyComplemented}` as a
sublattice of `Subrack R` with complement given by `IsStronglyComplemented.strongCompl`. -/
@[expose, instance_reducible] def booleanAlgebraStronglyComplementeds :
    BooleanAlgebra {U : _root_.Subrack R // _root_.Subrack.IsStronglyComplemented U} where
  le a b := a.1 ≤ b.1
  lt a b := a.1 < b.1
  le_refl a := le_refl a.1
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  sup a b := ⟨a.1 ⊔ b.1, IsStronglyComplemented.sup a.2 b.2⟩
  le_sup_left a b := (le_sup_left : a.1 ≤ a.1 ⊔ b.1)
  le_sup_right a b := (le_sup_right : b.1 ≤ a.1 ⊔ b.1)
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf a b := ⟨a.1 ⊓ b.1, IsStronglyComplemented.inf a.2 b.2⟩
  inf_le_left a b := (inf_le_left : a.1 ⊓ b.1 ≤ a.1)
  inf_le_right a b := (inf_le_right : a.1 ⊓ b.1 ≤ b.1)
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  le_sup_inf a b c := by
    apply SetLike.coe_subset_coe.mp
    change (((a.1 ⊔ b.1) ⊓ (a.1 ⊔ c.1) : _root_.Subrack R) : Set R) ⊆
      ((a.1 ⊔ (b.1 ⊓ c.1) : _root_.Subrack R) : Set R)
    rw [_root_.Subrack.coe_inf, coe_sup_of_isStronglyComplemented a.2 b.2,
      coe_sup_of_isStronglyComplemented a.2 c.2,
      coe_sup_of_isStronglyComplemented a.2 (IsStronglyComplemented.inf b.2 c.2),
      _root_.Subrack.coe_inf]
    rintro x ⟨hxa | hxb, hxa' | hxc⟩
    · exact Or.inl hxa
    · exact Or.inl hxa
    · exact Or.inl hxa'
    · exact Or.inr ⟨hxb, hxc⟩
  top := ⟨⊤, _root_.Subrack.isStronglyComplemented_top⟩
  le_top a := (le_top : a.1 ≤ ⊤)
  bot := ⟨⊥, _root_.Subrack.isStronglyComplemented_bot⟩
  bot_le a := (bot_le : ⊥ ≤ a.1)
  compl a := ⟨a.2.strongCompl, a.2.isStronglyComplemented_strongCompl⟩
  sdiff a b := ⟨a.1 ⊓ b.2.strongCompl, IsStronglyComplemented.inf a.2
    b.2.isStronglyComplemented_strongCompl⟩
  himp a b := ⟨b.1 ⊔ a.2.strongCompl, IsStronglyComplemented.sup b.2
    a.2.isStronglyComplemented_strongCompl⟩
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl
  inf_compl_le_bot a := a.2.isCompl_strongCompl.disjoint.le_bot
  top_le_sup_compl a := a.2.isCompl_strongCompl.codisjoint.top_le

/-- Scoped `BooleanAlgebra` instance on `{U : Subrack R // U.IsStronglyComplemented}`. -/
scoped instance instBooleanAlgebraStronglyComplementeds :
    BooleanAlgebra {U : _root_.Subrack R // _root_.Subrack.IsStronglyComplemented U} :=
  booleanAlgebraStronglyComplementeds

section
open scoped Papers.arxiv_2304_09747.Subrack

theorem coe_sup_stronglyComplementeds
    (a b : {U : _root_.Subrack R // _root_.Subrack.IsStronglyComplemented U}) :
    (a ⊔ b).1 = a.1 ⊔ b.1 := rfl
theorem coe_inf_stronglyComplementeds
    (a b : {U : _root_.Subrack R // _root_.Subrack.IsStronglyComplemented U}) :
    (a ⊓ b).1 = a.1 ⊓ b.1 := rfl
theorem coe_top_stronglyComplementeds :
    (⊤ : {U : _root_.Subrack R // _root_.Subrack.IsStronglyComplemented U}).1 = ⊤ := rfl
theorem coe_bot_stronglyComplementeds :
    (⊥ : {U : _root_.Subrack R // _root_.Subrack.IsStronglyComplemented U}).1 = ⊥ := rfl
theorem coe_compl_stronglyComplementeds
    (a : {U : _root_.Subrack R // _root_.Subrack.IsStronglyComplemented U}) :
    (aᶜ).1 = a.2.strongCompl := rfl

end
end BooleanAlgebra

/-! ### 4. Inner Automorphism Subquotient and Chains of Strongly Complemented Subquandles -/

section InnerSubquotient
variable {Q : Type*} [Quandle Q]

open scoped Papers.arxiv_2304_09747.Subrack

/-- Subgroup `S_{Q'} ≤ Rack.innerAutSubgroup Q` generated by the ambient symmetries
`{⟨Rack.innerAut x, _⟩ | x ∈ Q'}` at elements of a subquandle `Q' : Subquandle Q`. -/
@[expose] def innerGenSubgroup (Q' : Subquandle Q) : Subgroup (Rack.innerAutSubgroup Q) :=
  Subgroup.closure
    {(⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ : Rack.innerAutSubgroup Q) | x ∈ Q'}

/-- Definitional unfolding of `Subrack.innerGenSubgroup`. -/
theorem innerGenSubgroup_def (Q' : Subquandle Q) :
    innerGenSubgroup Q' =
      Subgroup.closure
        {(⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ : Rack.innerAutSubgroup Q) |
          x ∈ Q'} := rfl

/-- Every ambient symmetry at `x ∈ Q'` belongs to `Q'.innerGenSubgroup`. -/
theorem innerAut_mem_innerGenSubgroup {Q' : Subquandle Q} {x : Q} (hx : x ∈ Q') :
    (⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ : Rack.innerAutSubgroup Q) ∈
      innerGenSubgroup Q' :=
  Subgroup.subset_closure ⟨x, hx, rfl⟩

/-- Every element of `Q'.innerGenSubgroup` fixes `Q'` under the `Rack.innerAutSubgroup Q`-action. -/
theorem innerGenSubgroup_smul_eq_self {Q' : Subquandle Q} {σ : Rack.innerAutSubgroup Q}
    (hσ : σ ∈ innerGenSubgroup Q') : σ • Q' = Q' := by
  have hle : innerGenSubgroup Q' ≤
      MulAction.stabilizer (Rack.innerAutSubgroup Q) Q' := by
    rw [innerGenSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩; exact innerAutSubgroup_smul_eq_self_of_mem hx
  exact hle hσ

/-- Every element `g : Q'.innerGenSubgroup` maps `Q'` into `Q'`. -/
theorem innerGenSubgroup_smul_mem (Q' : Subquandle Q) (g : innerGenSubgroup Q')
    {y : Q} (hy : y ∈ Q') : (g : Rack.innerAutSubgroup Q) • y ∈ Q' := by
  have hmem : (g : Rack.innerAutSubgroup Q) • y ∈ (g : Rack.innerAutSubgroup Q) • Q' := by
    rw [innerAutSubgroup_mem_smul_iff, inv_smul_smul]; exact hy
  rwa [innerGenSubgroup_smul_eq_self g.2] at hmem

/-- Restriction of `g : Q'.innerGenSubgroup` to a quandle automorphism `Q' ≃◃ Q'`. -/
@[expose] def restrictInnerAut (Q' : Subquandle Q) (g : innerGenSubgroup Q') :
    Q' ≃◃ Q' where
  toFun y := ⟨(g : Rack.innerAutSubgroup Q) • y.1,
    innerGenSubgroup_smul_mem Q' g y.2⟩
  invFun y := ⟨(g⁻¹ : innerGenSubgroup Q').1 • y.1,
    innerGenSubgroup_smul_mem Q' g⁻¹ y.2⟩
  left_inv y := Subtype.ext (inv_smul_smul (g : Rack.innerAutSubgroup Q) y.1)
  right_inv y := Subtype.ext (smul_inv_smul (g : Rack.innerAutSubgroup Q) y.1)
  map_act' := Subtype.ext (g.1.1.map_act _ _)

@[simp, grind =] theorem coe_restrictInnerAut_apply (Q' : Subquandle Q)
    (g : innerGenSubgroup Q') (y : Q') :
    ((restrictInnerAut Q' g y : Q') : Q) =
      (g : Rack.innerAutSubgroup Q) • (y : Q) := rfl

/-- Every restricted automorphism `Q'.restrictInnerAut g` lies in `Rack.innerAutSubgroup Q'`. -/
theorem restrictInnerAut_mem_innerAutSubgroup (Q' : Subquandle Q)
    (g : innerGenSubgroup Q') :
    restrictInnerAut Q' g ∈ Rack.innerAutSubgroup Q' := by
  let P : Subgroup (Rack.innerAutSubgroup Q) :=
    { carrier := {σ | ∃ hσ : σ ∈ innerGenSubgroup Q',
        restrictInnerAut Q' ⟨σ, hσ⟩ ∈ Rack.innerAutSubgroup Q'}
      one_mem' := ⟨Subgroup.one_mem _, by
        have h1 : restrictInnerAut Q' ⟨1, Subgroup.one_mem _⟩ = 1 := by ext y; rfl
        rw [h1]; exact Subgroup.one_mem _⟩
      mul_mem' := fun ⟨hu, ihu⟩ ⟨hv, ihv⟩ ↦ ⟨Subgroup.mul_mem _ hu hv, by
        have hm : restrictInnerAut Q' ⟨_, Subgroup.mul_mem _ hu hv⟩ =
            restrictInnerAut Q' ⟨_, hu⟩ *
              restrictInnerAut Q' ⟨_, hv⟩ := by ext y; rfl
        rw [hm]; exact Subgroup.mul_mem _ ihu ihv⟩
      inv_mem' := fun ⟨hu, ihu⟩ ↦ ⟨Subgroup.inv_mem _ hu, by
        have hi : restrictInnerAut Q' ⟨_, Subgroup.inv_mem _ hu⟩ =
            (restrictInnerAut Q' ⟨_, hu⟩)⁻¹ := by ext y; rfl
        rw [hi]; exact Subgroup.inv_mem _ ihu⟩ }
  have hle : innerGenSubgroup Q' ≤ P := by
    rw [innerGenSubgroup_def, Subgroup.closure_le]; rintro _ ⟨x, hx, rfl⟩
    refine ⟨innerAut_mem_innerGenSubgroup hx, ?_⟩
    have hx' : restrictInnerAut Q'
        ⟨⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩,
          innerAut_mem_innerGenSubgroup hx⟩ =
        Rack.innerAut (⟨x, hx⟩ : Q') := by ext y; rfl
    rw [hx']; exact Rack.innerAut_mem_innerAutSubgroup (⟨x, hx⟩ : Q')
  exact (hle g.2).2

/-- Restriction group homomorphism `Q'.innerGenSubgroup →* Rack.innerAutSubgroup Q'`. -/
@[expose] def restrictInnerAutHom (Q' : Subquandle Q) :
    innerGenSubgroup Q' →* Rack.innerAutSubgroup Q' where
  toFun g := ⟨restrictInnerAut Q' g,
    restrictInnerAut_mem_innerAutSubgroup Q' g⟩
  map_one' := by apply Subtype.ext; ext y; rfl
  map_mul' _ _ := by apply Subtype.ext; ext y; rfl

@[simp, grind =] theorem coe_restrictInnerAutHom_smul (Q' : Subquandle Q)
    (g : innerGenSubgroup Q') (y : Q') :
    (((restrictInnerAutHom Q' g : Rack.innerAutSubgroup Q') • y : Q') : Q) =
      (g : Rack.innerAutSubgroup Q) • (y : Q) := rfl

@[simp] theorem restrictInnerAutHom_innerAut (Q' : Subquandle Q) (x : Q') :
    restrictInnerAutHom Q'
      ⟨⟨Rack.innerAut x.1, Rack.innerAut_mem_innerAutSubgroup x.1⟩,
        innerAut_mem_innerGenSubgroup x.2⟩ =
      ⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ := by
  apply Subtype.ext; ext y; rfl

/-- `Q'.restrictInnerAutHom : Q'.innerGenSubgroup →* Rack.innerAutSubgroup Q'` is surjective. -/
theorem restrictInnerAutHom_surjective (Q' : Subquandle Q) :
    Function.Surjective (restrictInnerAutHom Q') := by
  rintro ⟨f, hf⟩
  induction hf using Subgroup.closure_induction with
  | mem _ hu =>
    obtain ⟨x, rfl⟩ := hu
    exact ⟨⟨⟨Rack.innerAut x.1, Rack.innerAut_mem_innerAutSubgroup x.1⟩,
      innerAut_mem_innerGenSubgroup x.2⟩, restrictInnerAutHom_innerAut Q' x⟩
  | one => exact ⟨1, map_one _⟩
  | mul _ _ _ _ ihu ihv =>
    obtain ⟨gu, hgu⟩ := ihu; obtain ⟨gv, hgv⟩ := ihv
    exact ⟨gu * gv, by rw [map_mul, hgu, hgv]; rfl⟩
  | inv _ _ ihu =>
    obtain ⟨gu, hgu⟩ := ihu; exact ⟨gu⁻¹, by rw [map_inv, hgu]; rfl⟩

/-- First Isomorphism Theorem isomorphism `(Q'.innerGenSubgroup ⧸ Q'.restrictInnerAutHom.ker) ≃*
Rack.innerAutSubgroup Q'`. -/
noncomputable def innerGenQuotientKerEquiv (Q' : Subquandle Q) :
    (innerGenSubgroup Q' ⧸
      (restrictInnerAutHom Q').ker) ≃* Rack.innerAutSubgroup Q' :=
  QuotientGroup.quotientKerEquivOfSurjective (restrictInnerAutHom Q')
    (restrictInnerAutHom_surjective Q')

/-- The inner automorphism group `Rack.innerAutSubgroup Q'` of any subquandle `Q' : Subquandle Q`
is isomorphic to a subquotient `S ⧸ K` of `Rack.innerAutSubgroup Q`. -/
theorem exists_innerAutSubgroup_subquotient (Q' : Subquandle Q) :
    ∃ (S : Subgroup (Rack.innerAutSubgroup Q)) (K : Subgroup S) (_ : K.Normal),
      Nonempty (Rack.innerAutSubgroup Q' ≃* (S ⧸ K)) :=
  ⟨innerGenSubgroup Q', (restrictInnerAutHom Q').ker,
    inferInstance, ⟨(innerGenQuotientKerEquiv Q').symm⟩⟩

end InnerSubquotient

section RelativeStrongComplementation
variable {R : Type*} [Rack R]

open scoped Papers.arxiv_2304_09747.Subrack

/-- A subrack `U : Subrack R` is **strongly complemented in** `V : Subrack R` if `U ≤ V` and the
pullback `U.comap V.subtype` is strongly complemented in the rack `V` (recalled from
`PaperLib.Algebra.Quandle.SubrackComplementation`). -/
abbrev IsStronglyComplementedIn (U V : _root_.Subrack R) : Prop :=
  _root_.Subrack.IsStronglyComplementedIn U V

/-- Downward inheritance of strong complementation: if `Q'' ≤ Q'` and `Q''` is strongly
complemented in `R`, then `Q''` is strongly complemented in `Q'`. -/
theorem IsStronglyComplemented.isStronglyComplementedIn {Q'' Q' : _root_.Subrack R}
    (h : Q'' ≤ Q') (hQ'' : _root_.Subrack.IsStronglyComplemented Q'') :
    _root_.Subrack.IsStronglyComplementedIn Q'' Q' :=
  _root_.Subrack.IsStronglyComplemented.isStronglyComplementedIn h hQ''

/-- Subtype form of downward inheritance: for `Q' : Subrack R` and `U : Subrack Q'`, if
`U.map Q'.subtype` is strongly complemented in `R`, then `U` is strongly complemented in `Q'`. -/
theorem isStronglyComplemented_of_map_subtype {Q' : _root_.Subrack R} {U : _root_.Subrack Q'}
    (hU : _root_.Subrack.IsStronglyComplemented (U.map Q'.subtype)) :
    _root_.Subrack.IsStronglyComplemented U :=
  _root_.Subrack.isStronglyComplemented_of_map_subtype hU

/-- If `Q'' ≤ Q'` and `Q'` is strongly complemented in `R`, then `orbitClosure Q'' ≤ Q'`. -/
theorem orbitClosure_le_of_isStronglyComplemented {Q'' Q' : _root_.Subrack R}
    (h : Q'' ≤ Q') (hQ' : _root_.Subrack.IsStronglyComplemented Q') :
    orbitClosure Q'' ≤ Q' :=
  (orbitClosure_mono h).trans (isStronglyComplemented_iff_orbitClosure_eq.mp hQ').le

/-- If `Q''` is strongly complemented in `Q'` and `Q'` is strongly complemented in `R`, then for
every `γ : Rack.innerAutSubgroup R`, `γ • Q''` is strongly complemented in `Q'`. -/
theorem IsStronglyComplementedIn.smul {Q'' Q' : _root_.Subrack R}
    (hQ'' : _root_.Subrack.IsStronglyComplementedIn Q'' Q')
    (hQ' : _root_.Subrack.IsStronglyComplemented Q')
    (γ : Rack.innerAutSubgroup R) :
    _root_.Subrack.IsStronglyComplementedIn (γ • Q'') Q' := by
  have hγQ' : γ • Q' = Q' := isStronglyComplemented_iff_mem_fixedPoints.mp hQ' γ
  obtain ⟨hle, W, hW⟩ := _root_.Subrack.isStronglyComplementedIn_iff.mp hQ''
  refine _root_.Subrack.isStronglyComplementedIn_iff.mpr ⟨(smul_mono hle).trans hγQ'.le, γ • W, ?_⟩
  ext x; simp only [SetLike.mem_coe, innerAutSubgroup_mem_smul_iff, Set.mem_sdiff]
  change (γ⁻¹ • x : R) ∈ (W : Set R) ↔ _
  rw [hW, Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe, ← innerAutSubgroup_mem_smul_iff,
    ← innerAutSubgroup_mem_smul_iff, hγQ']

end RelativeStrongComplementation

section Chains
variable {Q : Type*} [Quandle Q]

open scoped Papers.arxiv_2304_09747.Subrack

private theorem innerAut_smul_eq_of_isStronglyComplementedIn {W Q' : Subquandle Q}
    (hW : _root_.Subrack.IsStronglyComplementedIn W Q') {x : Q} (hx : x ∈ Q') :
    (⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ : Rack.innerAutSubgroup Q) • W =
      W := by
  obtain ⟨hW1, hW2⟩ := _root_.Subrack.isStronglyComplementedIn_def W Q' ▸ hW
  let x' : Q' := ⟨x, hx⟩
  let tx : Rack.innerAutSubgroup Q' := ⟨Rack.innerAut x', Rack.innerAut_mem_innerAutSubgroup x'⟩
  have hfix := isStronglyComplemented_iff_mem_fixedPoints.mp hW2 tx
  ext y; rw [innerAutSubgroup_mem_smul_iff]; change x ◃⁻¹ y ∈ W ↔ y ∈ W
  refine ⟨fun hyinv ↦ ?_, fun hy ↦ ?_⟩
  · have hyQ' : y ∈ Q' := Rack.act_invAct_eq x y ▸ Q'.act_mem hx (hW1 hyinv)
    have hmem : (⟨y, hyQ'⟩ : Q') ∈ tx • W.comap Q'.subtype := by
      rw [innerAutSubgroup_mem_smul_iff]; exact hyinv
    rwa [hfix, _root_.Subrack.mem_comap, _root_.Subrack.subtype_apply] at hmem
  · have hmem : (⟨y, hW1 hy⟩ : Q') ∈ tx • W.comap Q'.subtype := by
      rw [hfix, _root_.Subrack.mem_comap, _root_.Subrack.subtype_apply]; exact hy
    rwa [innerAutSubgroup_mem_smul_iff] at hmem

/-- Symmetry-removal lemma: if `Q''` is strongly complemented in `Q'` and `Q'` is strongly
complemented in `Q`, then for every `σ : Rack.innerAutSubgroup Q` there exists `σ'` in the subgroup
generated by symmetries outside `Q'` such that `σ • Q'' = σ' • Q''`. -/
theorem exists_closure_notMem_smul_eq {Q'' Q' : Subquandle Q}
    (hQ'' : _root_.Subrack.IsStronglyComplementedIn Q'' Q')
    (hQ' : _root_.Subrack.IsStronglyComplemented Q')
    (σ : Rack.innerAutSubgroup Q) :
    ∃ σ' ∈ Subgroup.closure
      {(⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ : Rack.innerAutSubgroup Q) |
        x ∉ Q'},
      σ • Q'' = σ' • Q'' := by
  let Hc : Subgroup (Rack.innerAutSubgroup Q) :=
    Subgroup.closure
      {(⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ : Rack.innerAutSubgroup Q) |
        x ∉ Q'}
  suffices ∀ (g : Q ≃◃ Q) (hg : g ∈ Rack.innerAutSubgroup Q) (W : Subquandle Q),
      _root_.Subrack.IsStronglyComplementedIn W Q' →
        ∃ σ' ∈ Hc, (⟨g, hg⟩ : Rack.innerAutSubgroup Q) • W = σ' • W from
    this σ.1 σ.2 Q'' hQ''
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem _ hu =>
    obtain ⟨x, rfl⟩ := hu; intro W hW; classical
    exact if hx : x ∈ Q' then
      ⟨1, Subgroup.one_mem _,
        (innerAut_smul_eq_of_isStronglyComplementedIn hW hx).trans (one_smul _ W).symm⟩
    else ⟨⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩,
      Subgroup.subset_closure ⟨x, hx, rfl⟩, rfl⟩
  | one => intro _ _; exact ⟨1, Subgroup.one_mem _, rfl⟩
  | mul u v hu hv ihu ihv =>
    intro W hW; let γv : Rack.innerAutSubgroup Q := ⟨v, hv⟩
    obtain ⟨σv, hσv, hv_eq⟩ := ihv W hW
    obtain ⟨σu, hσu, hu_eq⟩ := ihu (γv • W) (IsStronglyComplementedIn.smul hW hQ' γv)
    refine ⟨σu * σv, Subgroup.mul_mem _ hσu hσv, ?_⟩
    change (⟨u, hu⟩ * γv : Rack.innerAutSubgroup Q) • W = (σu * σv) • W
    rw [mul_smul, hu_eq, hv_eq, ← mul_smul]
  | inv u hu ihu =>
    intro W hW; let γ : Rack.innerAutSubgroup Q := ⟨u, hu⟩
    obtain ⟨τ, hτ, hτ_eq⟩ := ihu (γ⁻¹ • W) (IsStronglyComplementedIn.smul hW hQ' γ⁻¹)
    have hW_eq : W = τ • (γ⁻¹ • W) := (smul_inv_smul γ W).symm.trans hτ_eq
    exact ⟨τ⁻¹, Subgroup.inv_mem _ hτ,
      (inv_smul_smul τ (γ⁻¹ • W)).symm.trans (by rw [← hW_eq])⟩

/-- Two-link strong-complementation theorem (explicit complement form): if `Q''` is strongly
complemented in `Q'` and `Q'` is strongly complemented in `Q`, then the set-theoretic complement
`(isStronglyComplemented_orbitClosure Q'').strongCompl` of `orbitClosure Q''` is a lattice
complement of `Q''` in `Subquandle Q`. -/
theorem isCompl_strongCompl_orbitClosure {Q'' Q' : Subquandle Q}
    (hQ'' : _root_.Subrack.IsStronglyComplementedIn Q'' Q')
    (hQ' : _root_.Subrack.IsStronglyComplemented Q') :
    IsCompl Q'' (isStronglyComplemented_orbitClosure Q'').strongCompl := by
  let C : Subquandle Q := (isStronglyComplemented_orbitClosure Q'').strongCompl
  let J : Subquandle Q := Q'' ⊔ C
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext x
    simp only [_root_.Subrack.mem_inf, _root_.Subrack.mem_strongCompl, _root_.Subrack.notMem_bot,
      iff_false, not_and, not_not]
    exact fun hx ↦ le_orbitClosure Q'' hx
  · rw [eq_top_iff]; intro x _; classical
    by_cases hx : x ∈ orbitClosure Q''
    · obtain ⟨σ, q, hq, rfl⟩ := hx
      obtain ⟨σ', hσ', hσ'_eq⟩ := exists_closure_notMem_smul_eq hQ'' hQ' σ
      have hstab : Subgroup.closure
          {(⟨Rack.innerAut z, Rack.innerAut_mem_innerAutSubgroup z⟩ : Rack.innerAutSubgroup Q) |
            z ∉ Q'} ≤
          MulAction.stabilizer (Rack.innerAutSubgroup Q) J := by
        rw [Subgroup.closure_le]; rintro _ ⟨z, hz, rfl⟩
        have hz_not_orb : z ∉ orbitClosure Q'' :=
          fun hz_orb ↦ hz (orbitClosure_le_of_isStronglyComplemented hQ''.le hQ' hz_orb)
        exact innerAutSubgroup_smul_eq_self_of_mem ((IsConcreteLE.le_iff.mp (le_sup_right : C ≤ J))
          ((_root_.Subrack.mem_strongCompl (isStronglyComplemented_orbitClosure Q'')).mpr
            hz_not_orb))
      have hx_smul : σ • q ∈ σ' • Q'' := by
        rw [← hσ'_eq, innerAutSubgroup_mem_smul_iff, inv_smul_smul]; exact hq
      exact ((smul_mono (le_sup_left : Q'' ≤ J)).trans (hstab hσ').le) hx_smul
    · exact (IsConcreteLE.le_iff.mp (le_sup_right : C ≤ J))
        ((_root_.Subrack.mem_strongCompl (isStronglyComplemented_orbitClosure Q'')).mpr hx)

/-- The explicit complement `(isStronglyComplemented_orbitClosure U).strongCompl` (modeling
$Q \setminus (Q'' \cdot \mathrm{Inn}(Q))$) is itself strongly complemented in `R`. -/
theorem isStronglyComplemented_strongCompl_orbitClosure {R : Type*} [Rack R]
    (U : _root_.Subrack R) :
    _root_.Subrack.IsStronglyComplemented (isStronglyComplemented_orbitClosure U).strongCompl :=
  (isStronglyComplemented_orbitClosure U).isStronglyComplemented_strongCompl

/-- The strong complement of `(isStronglyComplemented_orbitClosure U).strongCompl` is
`orbitClosure U`. -/
theorem strongCompl_strongCompl_orbitClosure {R : Type*} [Rack R] (U : _root_.Subrack R) :
    (isStronglyComplemented_strongCompl_orbitClosure U).strongCompl = orbitClosure U :=
  _root_.Subrack.strongCompl_strongCompl (isStronglyComplemented_orbitClosure U)

/-- Two-link chain complementation theorem: if `Q''` is strongly complemented in `Q'` and `Q'` is
strongly complemented in `Q`, then `Q''` is complemented in `Subquandle Q`. -/
theorem isComplemented_of_isStronglyComplementedIn {Q'' Q' : Subquandle Q}
    (hQ'' : _root_.Subrack.IsStronglyComplementedIn Q'' Q')
    (hQ' : _root_.Subrack.IsStronglyComplemented Q') :
    IsComplemented Q'' :=
  ⟨(isStronglyComplemented_orbitClosure Q'').strongCompl,
    isCompl_strongCompl_orbitClosure hQ'' hQ'⟩

/-- A descending chain `c : Fin (n + 1) → Subrack R` of `n` strong-complementation links in `R`,
meaning `c 0 = ⊤` and `(c i.succ).IsStronglyComplementedIn (c i.castSucc)` for every `i : Fin n`
(recalled from `PaperLib.Algebra.Quandle.SubrackComplementation`). -/
abbrev IsStronglyComplementedChain {R : Type*} [Rack R] {n : ℕ}
    (c : Fin (n + 1) → _root_.Subrack R) : Prop :=
  _root_.Subrack.IsStronglyComplementedChain c

/-- Zero-link base case (`c 0 = ⊤`) of finite strong-complementation chain complementation. -/
theorem isComplemented_of_isStronglyComplementedChain_zero {R : Type*} [Rack R]
    {c : Fin 1 → _root_.Subrack R} (hc : _root_.Subrack.IsStronglyComplementedChain c) :
    IsComplemented (c (Fin.last 0)) :=
  _root_.Subrack.isComplemented_of_isStronglyComplementedChain_zero hc

/-- One-link base case ($Q_1 \sqsubset Q$) of finite strong-complementation chain
complementation. -/
theorem isComplemented_of_isStronglyComplementedChain_one {R : Type*} [Rack R]
    {c : Fin 2 → _root_.Subrack R} (hc : _root_.Subrack.IsStronglyComplementedChain c) :
    IsComplemented (c (Fin.last 1)) :=
  _root_.Subrack.isComplemented_of_isStronglyComplementedChain_one hc

/-- Two-link case ($Q_2 \sqsubset Q_1 \sqsubset Q$) of finite strong-complementation chain
complementation, corresponding to the main chain theorem of Section 3.2. -/
theorem isComplemented_of_isStronglyComplementedChain_two
    {c : Fin 3 → Subquandle Q} (hc : _root_.Subrack.IsStronglyComplementedChain c) :
    IsComplemented (c (Fin.last 2)) := by
  obtain ⟨hc0, hcstep⟩ := _root_.Subrack.isStronglyComplementedChain_iff.mp hc
  have h1 : (c 1).IsStronglyComplementedIn (c 0) := hcstep 0
  rw [hc0, _root_.Subrack.isStronglyComplementedIn_top_iff] at h1
  have h2 : (c 2).IsStronglyComplementedIn (c 1) := hcstep 1
  exact isComplemented_of_isStronglyComplementedIn h2 h1

end Chains
end Subrack

namespace Quandle

/-- Open question of Amsberry--Bergquist--Horstkamp--Lee--Yetter (`arXiv:2304.09747v1`, Section 3.2,
lines 469--470), recalled from `PaperLib.Algebra.Quandle.SubrackComplementation`: whether
complementedness is transitive across descending chains of strongly complemented subquandles of
arbitrary finite length `n`. -/
abbrev StronglyComplementedChainConjecture : Prop :=
  _root_.Quandle.StronglyComplementedChainConjecture.{u}

end Quandle

/-! ### 5. Infinite Non-Abelian Non-Involutory `DihedralGroup 0` Chain Witness -/

namespace Quandle
section DihedralChainWitness

private def dihedralRotPredSubquandle (p : ZMod 0 → Prop) :
    Subquandle (_root_.Quandle.Conj (DihedralGroup 0)) where
  carrier := {x | ∃ i : ZMod 0, p i ∧ (x : DihedralGroup 0) = DihedralGroup.r i}
  act_mem' := fun {x y} ⟨i, _, hx⟩ ⟨j, hpj, hy⟩ ↦
    ⟨j, hpj, by
      rw [_root_.Quandle.conj_act_eq_conj, hx, hy, DihedralGroup.inv_r,
        DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_right_comm, add_neg_cancel, zero_add]⟩
  invAct_mem' := fun {x y} ⟨i, _, hx⟩ ⟨j, hpj, hy⟩ ↦
    ⟨j, hpj, by
      rw [_root_.Quandle.conj_invAct_eq, hx, hy, DihedralGroup.inv_r,
        DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_right_comm, neg_add_cancel, zero_add]⟩

private def dihedralReflSubquandle : Subquandle (_root_.Quandle.Conj (DihedralGroup 0)) where
  carrier := {x | ∃ i : ZMod 0, (x : DihedralGroup 0) = DihedralGroup.sr i}
  act_mem' := fun {x y} _ ⟨j, hj⟩ ↦ by
    change ∃ k : ZMod 0,
      ((x ◃ y : _root_.Quandle.Conj (DihedralGroup 0)) : DihedralGroup 0) = DihedralGroup.sr k
    rw [_root_.Quandle.conj_act_eq_conj, hj]
    rcases (x : DihedralGroup 0) with i | i <;>
      { simp only [DihedralGroup.inv_r, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr,
          DihedralGroup.sr_mul_sr]; exact ⟨_, rfl⟩ }
  invAct_mem' := fun {x y} _ ⟨j, hj⟩ ↦ by
    change ∃ k : ZMod 0,
      ((x ◃⁻¹ y : _root_.Quandle.Conj (DihedralGroup 0)) : DihedralGroup 0) = DihedralGroup.sr k
    rw [_root_.Quandle.conj_invAct_eq, hj]
    rcases (x : DihedralGroup 0) with i | i <;>
      { simp only [DihedralGroup.inv_r, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr,
          DihedralGroup.sr_mul_sr]; exact ⟨_, rfl⟩ }

/-- Intended-domain joint non-vacuity witness on the infinite non-abelian non-involutory
conjugation quandle `Quandle.Conj (DihedralGroup 0)`: the rotation subquandle `Q'` and positive
rotation subquandle `Q''` satisfy `⊥ < Q'' < Q' < ⊤`, `Q''.IsStronglyComplementedIn Q'`,
`Q'.IsStronglyComplemented`, `¬ Q''.IsStronglyComplemented`, and `IsComplemented Q''`. -/
theorem exists_infinite_stronglyComplementedIn_chain :
    ∃ (Q : Type) (_ : Quandle Q) (Q' Q'' : Subquandle Q),
      Infinite Q ∧ ¬ Rack.IsConnected Q ∧ ¬ Rack.IsInvolutory Q ∧
        ⊥ < Q'' ∧ Q'' < Q' ∧ Q' < ⊤ ∧
        _root_.Subrack.IsStronglyComplementedIn Q'' Q' ∧
        _root_.Subrack.IsStronglyComplemented Q' ∧
        ¬ _root_.Subrack.IsStronglyComplemented Q'' ∧ IsComplemented Q'' := by
  let Q := _root_.Quandle.Conj (DihedralGroup 0)
  let Q' := dihedralRotPredSubquandle fun _ ↦ True
  let Q'' := dihedralRotPredSubquandle fun n : ℤ ↦ 0 < n
  have hInf : Infinite Q :=
    Infinite.of_injective (fun n : ZMod 0 ↦ (DihedralGroup.r n : Q)) fun _ _ h ↦ by injection h
  have hQ'sc : _root_.Subrack.IsStronglyComplemented Q' := by
    refine _root_.Subrack.isStronglyComplemented_iff_exists.mpr ⟨dihedralReflSubquandle, ?_⟩
    ext x
    change (∃ i : ZMod 0, (x : DihedralGroup 0) = DihedralGroup.sr i) ↔
      ¬ ∃ i : ZMod 0, True ∧ (x : DihedralGroup 0) = DihedralGroup.r i
    cases hgx : (x : DihedralGroup 0) <;> simp
  have hle : Q'' ≤ Q' := fun _ ⟨n, _, hx⟩ ↦ ⟨n, trivial, hx⟩
  have hbot_lt : (⊥ : Subquandle Q) < Q'' := by
    refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
    have hmem : (DihedralGroup.r (1 : ℤ) : Q) ∈ Q'' := ⟨1, by decide, rfl⟩
    rw [← hEq] at hmem; exact hmem
  have hQ''_lt_Q' : Q'' < Q' := by
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    have hmem : (DihedralGroup.r 0 : Q) ∈ Q' := ⟨0, trivial, rfl⟩
    rw [← hEq] at hmem; obtain ⟨n, hn, h0⟩ := hmem
    change DihedralGroup.r (0 : ZMod 0) = DihedralGroup.r n at h0
    rw [DihedralGroup.r.injEq] at h0
    exact absurd (h0.symm ▸ hn : (0 : ℤ) < 0) (lt_irrefl 0)
  have hQ'_lt_top : Q' < ⊤ := by
    refine lt_of_le_of_ne le_top fun hEq ↦ ?_
    have hmem : (DihedralGroup.sr 0 : Q) ∈ (⊤ : Subquandle Q) := trivial
    rw [← hEq] at hmem; obtain ⟨_, _, hi⟩ := hmem
    change DihedralGroup.sr (0 : ZMod 0) = DihedralGroup.r _ at hi; nomatch hi
  have hNotConn : ¬ Rack.IsConnected Q := fun hconn ↦
    ((Rack.IsConnected.isStronglyComplemented_iff hconn Q').mp hQ'sc).elim
      (hbot_lt.trans hQ''_lt_Q').ne' hQ'_lt_top.ne
  have hNotInv : ¬ Rack.IsInvolutory Q := by
    rw [Rack.isInvolutory_iff]; intro hinv
    have h : ((DihedralGroup.r (1 : ℤ) : Q) ◃
        ((DihedralGroup.r (1 : ℤ) : Q) ◃ (DihedralGroup.sr 0 : Q)) : DihedralGroup 0) =
        ((DihedralGroup.sr 0 : Q) : DihedralGroup 0) :=
      hinv (DihedralGroup.r (1 : ℤ) : Q) (DihedralGroup.sr 0 : Q)
    rw [_root_.Quandle.conj_act_eq_conj, _root_.Quandle.conj_act_eq_conj] at h
    change DihedralGroup.r 1 * (DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹) *
        (DihedralGroup.r 1)⁻¹ = DihedralGroup.sr 0 at h
    simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at h
    injection h with hval; exact absurd hval (by decide)
  have hQ''inQ' : _root_.Subrack.IsStronglyComplementedIn Q'' Q' := by
    refine _root_.Subrack.isStronglyComplementedIn_iff.mpr
      ⟨hle, dihedralRotPredSubquandle fun n : ℤ ↦ n ≤ 0, ?_⟩
    ext x
    change (∃ n : ℤ, n ≤ 0 ∧ (x : DihedralGroup 0) = DihedralGroup.r n) ↔
      (∃ i : ZMod 0, True ∧ (x : DihedralGroup 0) = DihedralGroup.r i) ∧
        ¬ ∃ n : ℤ, 0 < n ∧ (x : DihedralGroup 0) = DihedralGroup.r n
    cases hgx : (x : DihedralGroup 0) with
    | sr i => simp
    | r i =>
      change (∃ n : ℤ, n ≤ 0 ∧ DihedralGroup.r i = DihedralGroup.r n) ↔
        (∃ j : ℤ, True ∧ DihedralGroup.r i = DihedralGroup.r j) ∧
          ¬ ∃ n : ℤ, 0 < n ∧ DihedralGroup.r i = DihedralGroup.r n
      simp only [DihedralGroup.r.injEq, true_and]
      refine ⟨fun ⟨n, hn, hin⟩ ↦ ⟨⟨i, rfl⟩, fun ⟨m, hm, him⟩ ↦ ?_⟩,
        fun ⟨_, hnot⟩ ↦ ⟨i, le_of_not_gt fun hi ↦ hnot ⟨i, hi, rfl⟩, rfl⟩⟩
      subst hin; subst him; exact not_lt_of_ge hn hm
  have hNotSC : ¬ _root_.Subrack.IsStronglyComplemented Q'' := fun hsc ↦ by
    let x : Q := DihedralGroup.sr 0
    let y : Q := DihedralGroup.r (1 : ℤ)
    have hx : x ∉ Q'' := by
      rintro ⟨n, _, h⟩; change DihedralGroup.sr 0 = DihedralGroup.r n at h; nomatch h
    have hy : y ∈ Q'' := ⟨1, by decide, rfl⟩
    have hxy : x ◃ y ∉ Q'' := by
      rintro ⟨n, hn, h⟩
      change ((x ◃ y : Q) : DihedralGroup 0) = DihedralGroup.r n at h
      rw [_root_.Quandle.conj_act_eq_conj] at h
      change DihedralGroup.sr 0 * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ =
        DihedralGroup.r n at h
      simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, zero_add,
        DihedralGroup.sr_mul_sr, zero_sub, DihedralGroup.r.injEq] at h
      exact absurd (h.symm ▸ hn : (0 : ℤ) < -1) (by decide)
    have hy_compl := hsc.strongCompl.invAct_mem ((_root_.Subrack.mem_strongCompl hsc).mpr hx)
      ((_root_.Subrack.mem_strongCompl hsc).mpr hxy)
    rw [Rack.invAct_act_eq, _root_.Subrack.mem_strongCompl] at hy_compl; exact hy_compl hy
  exact ⟨Q, inferInstance, Q', Q'', hInf, hNotConn, hNotInv, hbot_lt, hQ''_lt_Q', hQ'_lt_top,
    hQ''inQ', hQ'sc, hNotSC, Subrack.isComplemented_of_isStronglyComplementedIn hQ''inQ' hQ'sc⟩

end DihedralChainWitness
end Quandle

end Papers.arxiv_2304_09747

end
