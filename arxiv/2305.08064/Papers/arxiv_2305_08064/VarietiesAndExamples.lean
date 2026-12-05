module

/- Source paper attribution (adapted work):
   Adapted from: Tim Stokes, "Ehresmann-Schein-Nambooripad theorems for classes of biunary
   semigroups", arXiv:2305.08064 (v1), https://arxiv.org/abs/2305.08064.
   Copyright (c) 2023 Tim Stokes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Mathlib.Basic.PEquiv
public import Mathlib.Basic.Rel
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2305_08064.PrecatSemigroup

import Mathlib.Data.Finset.Insert

/-!
# Varieties, Quasivarieties, and Canonical Models of Biunary Semigroups

Universal-algebraic presentations, structural characterizations, separating finite examples, and
canonical relational and partial-bijection models of biunary semigroups studied by Tim Stokes
(`arXiv:2305.08064v1`, Section 1 and Section 2.2–2.7).

## Main declarations

- **Quasivariety of cat-semigroups**: `Papers.arxiv_2305_08064.precatVariety`,
  `Papers.arxiv_2305_08064.catSemigroupQuasivariety`, `Papers.arxiv_2305_08064.CatQvCarrier`,
  `Papers.arxiv_2305_08064.catQvCon`,
  `Papers.arxiv_2305_08064.not_isCatSemigroup_catQvCon_quotient`,
  `Papers.arxiv_2305_08064.not_exists_biunaryVariety_isCatSemigroup`,
  `Papers.arxiv_2305_08064.isProperQuasivariety_isCatSemigroup`.
- **Congruence & match-up**: `Papers.arxiv_2305_08064.isCatSemigroup_and_isWeakCongruence_iff`,
  `Papers.arxiv_2305_08064.weakCongruenceCatVariety`,
  `Papers.arxiv_2305_08064.congruenceCatVariety`,
  `Papers.arxiv_2305_08064.isMatchUp_of_ranOp_mul_domOp_eq`,
  `Papers.arxiv_2305_08064.IsStrongMatchUp.toIsMatchUp`,
  `Papers.arxiv_2305_08064.not_forall_printed_rightMatchUp_partialFnBiunary_bool`,
  `Papers.arxiv_2305_08064.isCatSemigroup_and_isLeftMatchUp_iff`,
  `Papers.arxiv_2305_08064.isCatSemigroup_and_isRightMatchUp_iff`,
  `Papers.arxiv_2305_08064.isCatSemigroup_and_isMatchUp_iff`,
  `Papers.arxiv_2305_08064.IsDRCSemigroup`,
  `Papers.arxiv_2305_08064.projections_mul_eq_left_iff`,
  `Papers.arxiv_2305_08064.IsEhresmann.toIsDRCSemigroup`,
  `Papers.arxiv_2305_08064.isLocalisable_and_isDRCSemigroup_iff_isEhresmann`,
  `Papers.arxiv_2305_08064.RectBandDRCCarrier`.
- **Strong match-up & semi-localisability**: `Papers.arxiv_2305_08064.ranOp_mul_domOp_eq_iff`,
  `Papers.arxiv_2305_08064.isCatSemigroup_and_isStrongMatchUp_iff`,
  `Papers.arxiv_2305_08064.IsLocalisable.toIsStrongMatchUp`,
  `Papers.arxiv_2305_08064.StrongNotLocCarrier`,
  `Papers.arxiv_2305_08064.not_isLocalisable_strongNotLocCarrier`,
  `Papers.arxiv_2305_08064.isCatSemigroup_and_isLeftMatchUp_and_isProjectionBand_iff`,
  `Papers.arxiv_2305_08064.isLocalisable_tfae`.
- **D-ample, left restriction & models**: `Papers.arxiv_2305_08064.IsDAmple.toIsProjectionBand`,
  `Papers.arxiv_2305_08064.isLeftRestrictionWithRange_iff_leftSemiLocalisable_and_dAmple`,
  `Papers.arxiv_2305_08064.RelBiunary` ($Rel(X)$), `Papers.arxiv_2305_08064.PartialBijBiunary`
  ($I(X)$),
  `Papers.arxiv_2305_08064.DemonicRelBiunary` ($Rel^d(X)$),
  `Papers.arxiv_2305_08064.DemonicRelBiunary.not_isRightCongruence`,
  `Papers.arxiv_2305_08064.DemonicRelBiunary.not_isLocalisable`,
  `Papers.arxiv_2305_08064.DemonicRelBiunary.not_isRightMatchUp`.

## Source correspondence

- `main.tex` (`arXiv:2305.08064v1`):
  - Section 1 (`\label{sec:intro}`, lines 64–95): `Papers.arxiv_2305_08064.RelBiunary`,
    `Papers.arxiv_2305_08064.PartialBijBiunary`.
  - Subsection 2.2 (`\label{catqv}`, lines 196–220):
    `Papers.arxiv_2305_08064.catSemigroupQuasivariety`,
    `Papers.arxiv_2305_08064.CatQvCarrier`, `Papers.arxiv_2305_08064.catQvCon`,
    `Papers.arxiv_2305_08064.not_exists_biunaryVariety_isCatSemigroup`,
    `Papers.arxiv_2305_08064.isProperQuasivariety_isCatSemigroup`.
  - Subsections 2.3–2.4 (`\label{fbv}`,
    lines 222–295): `Papers.arxiv_2305_08064.weakCongruenceCatVariety`,
    `Papers.arxiv_2305_08064.congruenceCatVariety`,
    `Papers.arxiv_2305_08064.isMatchUp_of_ranOp_mul_domOp_eq`,
    `Papers.arxiv_2305_08064.isCatSemigroup_and_isLeftMatchUp_iff`,
    `Papers.arxiv_2305_08064.isCatSemigroup_and_isRightMatchUp_iff`,
    `Papers.arxiv_2305_08064.isCatSemigroup_and_isMatchUp_iff`,
    `Papers.arxiv_2305_08064.IsDRCSemigroup`,
    `Papers.arxiv_2305_08064.IsDRCSemigroup.toIsMatchUp`,
    `Papers.arxiv_2305_08064.projections_mul_eq_left_iff`,
    `Papers.arxiv_2305_08064.IsEhresmann.toIsDRCSemigroup`,
    `Papers.arxiv_2305_08064.isLocalisable_and_isDRCSemigroup_iff_isEhresmann`,
    `Papers.arxiv_2305_08064.RectBandDRCCarrier`.
  - Section 2.5–2.6 (`\label{stronglem}`, lines 297–368):
    `Papers.arxiv_2305_08064.ranOp_mul_domOp_eq_iff`,
    `Papers.arxiv_2305_08064.isCatSemigroup_and_isStrongMatchUp_iff`,
    `Papers.arxiv_2305_08064.StrongNotLocCarrier`,
    `Papers.arxiv_2305_08064.isCatSemigroup_and_isLeftMatchUp_and_isProjectionBand_iff`,
    `Papers.arxiv_2305_08064.isLocalisable_tfae`.
  - Section 2.7 (`\label{Dampleband}`, lines 369–423):
    `Papers.arxiv_2305_08064.IsDAmple.toIsProjectionBand`,
    `Papers.arxiv_2305_08064.isLeftRestrictionWithRange_iff_leftSemiLocalisable_and_dAmple`,
    `Papers.arxiv_2305_08064.DemonicRelBiunary`,
    `Papers.arxiv_2305_08064.DemonicRelBiunary.not_isRightCongruence`,
    `Papers.arxiv_2305_08064.DemonicRelBiunary.not_isLocalisable`,
    `Papers.arxiv_2305_08064.DemonicRelBiunary.not_isRightMatchUp`.

## Formalization Notes

In `arXiv:2305.08064v1`, Definition 2.2 (`main.tex`, line 170) prints $D(R(x)y) = R(x D(R(y)x))$
rather than $D(R(x)y) = R(x D(R(x)y))$. The counterexample
`Papers.arxiv_2305_08064.not_forall_printed_rightMatchUp_partialFnBiunary_bool` refutes the
printed formula in
`PartialFnBiunary Bool`, which satisfies `IsStrongMatchUp` and `IsMatchUp` under the dual law.
-/

public section

namespace Papers.arxiv_2305_08064
universe u v
/-! ### 1. Universal-Algebraic Law Helpers, Precat Variety, and Cat-Semigroup Quasivariety -/
private def val2 {S : Type u} (x y : S) : Fin 2 → S | ⟨0, _⟩ => x | ⟨1, _⟩ => y
private theorem holds_one_iff {S : Type u} [BiunarySemigroup S] {l r : BiunaryTerm (Fin 1)} :
    (⟨l, r⟩ : BiunaryEquation 1).Holds S ↔ ∀ x : S, l.eval (fun _ ↦ x) = r.eval (fun _ ↦ x) := by
  rw [BiunaryEquation.holds_iff]; refine ⟨fun h x ↦ h (fun _ ↦ x), fun h v ↦ ?_⟩
  have hv : v = fun _ ↦ v 0 := funext fun i ↦ congrArg v (Subsingleton.elim i 0)
  rw [hv]; exact h (v 0)
private theorem holds_two_iff {S : Type u} [BiunarySemigroup S] {l r : BiunaryTerm (Fin 2)} :
    (⟨l, r⟩ : BiunaryEquation 2).Holds S ↔ ∀ x y : S, l.eval (val2 x y) = r.eval (val2 x y) := by
  rw [BiunaryEquation.holds_iff]; refine ⟨fun h x y ↦ h (val2 x y), fun h v ↦ ?_⟩
  have hv : v = val2 (v 0) (v 1) := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hv]; exact h (v 0) (v 1)
private def qeqOfEq (e : Σ n : ℕ, BiunaryEquation n) : Σ n : ℕ, BiunaryQuasiEquation n :=
  ⟨e.1, ⟨[], e.2⟩⟩
private theorem holds_qeqOfEq_iff {S : Type u} [BiunarySemigroup S]
    (e : Σ n : ℕ, BiunaryEquation n) : (qeqOfEq e).2.Holds S ↔ e.2.Holds S := by
  simp [qeqOfEq, BiunaryQuasiEquation.holds_iff, BiunaryEquation.holds_iff]
private theorem holds_qeq2_imp_iff {S : Type u} [BiunarySemigroup S]
    {prem conc : BiunaryEquation 2} : (⟨[prem], conc⟩ : BiunaryQuasiEquation 2).Holds S ↔
      ∀ x y : S, prem.lhs.eval (val2 x y) = prem.rhs.eval (val2 x y) →
        conc.lhs.eval (val2 x y) = conc.rhs.eval (val2 x y) := by
  rw [BiunaryQuasiEquation.holds_iff]
  refine ⟨fun h x y hp ↦ h (val2 x y) (by simpa using hp), fun h v hp ↦ ?_⟩
  have hv : v = val2 (v 0) (v 1) := funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hv] at hp ⊢; exact h (v 0) (v 1) (hp prem (List.mem_singleton_self prem))
private def precatLawList : List (Σ n : ℕ, BiunaryEquation n) :=
  [⟨1, ⟨.mul (.dom (.var 0)) (.var 0), .var 0⟩⟩, ⟨1, ⟨.mul (.var 0) (.ran (.var 0)), .var 0⟩⟩,
   ⟨1, ⟨.mul (.dom (.var 0)) (.dom (.var 0)), .dom (.var 0)⟩⟩,
   ⟨1, ⟨.dom (.ran (.var 0)), .ran (.var 0)⟩⟩, ⟨1, ⟨.ran (.dom (.var 0)), .dom (.var 0)⟩⟩]
private def mkVariety (L : List (Σ n : ℕ, BiunaryEquation n)) : BiunaryVariety :=
  ⟨(L.toFinset : Set (Σ n : ℕ, BiunaryEquation n))⟩
private theorem isFinitelyBased_mkVariety (L : List (Σ n : ℕ, BiunaryEquation n)) :
    (mkVariety L).IsFinitelyBased := BiunaryVariety.isFinitelyBased_iff.mpr ⟨L.toFinset, rfl⟩
private theorem mem_mkVariety_iff {S : Type u} [BiunarySemigroup S]
    (L : List (Σ n : ℕ, BiunaryEquation n)) :
    (mkVariety L).Mem S ↔ ∀ law ∈ L, law.2.Holds S := by simp [mkVariety, BiunaryVariety.mem_iff]
private theorem forall_precatLawList_iff {S : Type u} [BiunarySemigroup S] :
    (∀ law ∈ precatLawList, law.2.Holds S) ↔ IsPrecatSemigroup S := by
  simp only [precatLawList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, holds_one_iff, BiunaryTerm.eval_mul, BiunaryTerm.eval_dom, BiunaryTerm.eval_ran,
    BiunaryTerm.eval_var, isPrecatSemigroup_iff]
private theorem mem_var2_iff {S : Type u} [BiunarySemigroup S] (e₁ e₂ : BiunaryEquation 2) :
    (mkVariety (precatLawList ++ [⟨2, e₁⟩, ⟨2, e₂⟩])).Mem S ↔
      IsPrecatSemigroup S ∧ (∀ x y : S, e₁.lhs.eval (val2 x y) = e₁.rhs.eval (val2 x y)) ∧
        (∀ x y : S, e₂.lhs.eval (val2 x y) = e₂.rhs.eval (val2 x y)) := by
  rcases e₁ with ⟨l₁, r₁⟩; rcases e₂ with ⟨l₂, r₂⟩; rw [mem_mkVariety_iff]
  simp only [List.mem_append, or_imp, forall_and, forall_precatLawList_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq, holds_two_iff]
private theorem mem_var3_iff {S : Type u} [BiunarySemigroup S] (e₁ e₂ e₃ : BiunaryEquation 2) :
    (mkVariety (precatLawList ++ [⟨2, e₁⟩, ⟨2, e₂⟩, ⟨2, e₃⟩])).Mem S ↔
      IsPrecatSemigroup S ∧ (∀ x y : S, e₁.lhs.eval (val2 x y) = e₁.rhs.eval (val2 x y)) ∧
        (∀ x y : S, e₂.lhs.eval (val2 x y) = e₂.rhs.eval (val2 x y)) ∧
        (∀ x y : S, e₃.lhs.eval (val2 x y) = e₃.rhs.eval (val2 x y)) := by
  rcases e₁ with ⟨l₁, r₁⟩; rcases e₂ with ⟨l₂, r₂⟩; rcases e₃ with ⟨l₃, r₃⟩; rw [mem_mkVariety_iff]
  simp only [List.mem_append, or_imp, forall_and, forall_precatLawList_iff, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq, holds_two_iff]
private theorem mem_var4_iff {S : Type u} [BiunarySemigroup S] (e₁ e₂ e₃ e₄ : BiunaryEquation 2) :
    (mkVariety (precatLawList ++ [⟨2, e₁⟩, ⟨2, e₂⟩, ⟨2, e₃⟩, ⟨2, e₄⟩])).Mem S ↔
      IsPrecatSemigroup S ∧ (∀ x y : S, e₁.lhs.eval (val2 x y) = e₁.rhs.eval (val2 x y)) ∧
        (∀ x y : S, e₂.lhs.eval (val2 x y) = e₂.rhs.eval (val2 x y)) ∧
        (∀ x y : S, e₃.lhs.eval (val2 x y) = e₃.rhs.eval (val2 x y)) ∧
        (∀ x y : S, e₄.lhs.eval (val2 x y) = e₄.rhs.eval (val2 x y)) := by
  rcases e₁ with ⟨l₁, r₁⟩; rcases e₂ with ⟨l₂, r₂⟩; rcases e₃ with ⟨l₃, r₃⟩; rcases e₄ with ⟨l₄, r₄⟩
  rw [mem_mkVariety_iff]; simp only [List.mem_append, or_imp, forall_and, forall_precatLawList_iff,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq, holds_two_iff]
/-- The finitely based variety of precat-semigroups defined by `(CS1)`–`(CS5)`. -/
def precatVariety : BiunaryVariety := mkVariety precatLawList
/-- `precatVariety` is finitely based. -/
theorem isFinitelyBased_precatVariety : precatVariety.IsFinitelyBased :=
  isFinitelyBased_mkVariety precatLawList
/-- Membership in `precatVariety` characterizes precat-semigroups. -/
@[grind =] theorem mem_precatVariety_iff {S : Type u} [BiunarySemigroup S] :
    precatVariety.Mem S ↔ IsPrecatSemigroup S :=
  (mem_mkVariety_iff precatLawList).trans forall_precatLawList_iff
private def cs6DomLaw : Σ n : ℕ, BiunaryQuasiEquation n :=
  ⟨2, ⟨[⟨.ran (.var 0), .dom (.var 1)⟩], ⟨.dom (.mul (.var 0) (.var 1)), .dom (.var 0)⟩⟩⟩
private def cs6RanLaw : Σ n : ℕ, BiunaryQuasiEquation n :=
  ⟨2, ⟨[⟨.ran (.var 0), .dom (.var 1)⟩], ⟨.ran (.mul (.var 0) (.var 1)), .ran (.var 1)⟩⟩⟩
private def catQuasiLawList : List (Σ n : ℕ, BiunaryQuasiEquation n) :=
  precatLawList.map qeqOfEq ++ [cs6DomLaw, cs6RanLaw]
/-- The finitely based quasivariety of cat-semigroups presented by `(CS1)`–`(CS5)` together with
$R(x) = D(y) \to D(x y) = D(x)$ and $R(x) = D(y) \to R(x y) = R(y)$. -/
def catSemigroupQuasivariety : BiunaryQuasivariety :=
  ⟨(catQuasiLawList.toFinset : Set (Σ n : ℕ, BiunaryQuasiEquation n))⟩
/-- `catSemigroupQuasivariety` is finitely based. -/
theorem isFinitelyBased_catSemigroupQuasivariety : catSemigroupQuasivariety.IsFinitelyBased :=
  BiunaryQuasivariety.isFinitelyBased_iff.mpr ⟨catQuasiLawList.toFinset, rfl⟩
/-- Membership in `catSemigroupQuasivariety` characterizes cat-semigroups. -/
@[grind =] theorem mem_catSemigroupQuasivariety_iff {S : Type u} [BiunarySemigroup S] :
    catSemigroupQuasivariety.Mem S ↔ IsCatSemigroup S := by
  rw [catSemigroupQuasivariety, BiunaryQuasivariety.mem_iff]
  simp only [Finset.mem_coe, List.mem_toFinset, catQuasiLawList, List.mem_append, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨fun h ↦ ?_, fun h law hlaw ↦ ?_⟩
  · have hp : IsPrecatSemigroup S := forall_precatLawList_iff.mp fun e he ↦
      (holds_qeqOfEq_iff e).mp (h (qeqOfEq e) (Or.inl ⟨e, he, rfl⟩))
    have hd := (holds_qeq2_imp_iff (S := S)).mp (h cs6DomLaw (Or.inr (Or.inl rfl)))
    have hr := (holds_qeq2_imp_iff (S := S)).mp (h cs6RanLaw (Or.inr (Or.inr rfl)))
    exact isCatSemigroup_iff.mpr ⟨hp, fun x y hxy ↦ ⟨hd x y hxy, hr x y hxy⟩⟩
  · obtain ⟨hp, hc⟩ := isCatSemigroup_iff.mp h; rcases hlaw with ⟨e, he, rfl⟩ | rfl | rfl
    · exact (holds_qeqOfEq_iff e).mpr (forall_precatLawList_iff.mpr hp e he)
    · exact (holds_qeq2_imp_iff (S := S)).mpr fun x y hxy ↦ (hc hxy).1
    · exact (holds_qeq2_imp_iff (S := S)).mpr fun x y hxy ↦ (hc hxy).2
section UniversalAlgebraClosure
variable {S : Type u} {T : Type v} [BiunarySemigroup S] [BiunarySemigroup T]
/-- Surjective `BiunaryHom` images of precat-semigroups are precat-semigroups. -/
theorem BiunaryHom.isPrecatSemigroup_of_surjective [IsPrecatSemigroup S] (f : BiunaryHom S T)
    (hf : Function.Surjective f) : IsPrecatSemigroup T :=
  mem_precatVariety_iff.mp (precatVariety.of_surjective f hf (mem_precatVariety_iff.mpr ‹_›))
/-- Precat-semigroup structure pulls back along injective `BiunaryHom`s. -/
theorem BiunaryHom.isPrecatSemigroup_of_injective [IsPrecatSemigroup T] (f : BiunaryHom S T)
    (hf : Function.Injective f) : IsPrecatSemigroup S :=
  mem_precatVariety_iff.mp (precatVariety.of_injective f hf (mem_precatVariety_iff.mpr ‹_›))
/-- Cat-semigroup structure pulls back along injective `BiunaryHom`s. -/
theorem BiunaryHom.isCatSemigroup_of_injective [IsCatSemigroup T] (f : BiunaryHom S T)
    (hf : Function.Injective f) : IsCatSemigroup S := mem_catSemigroupQuasivariety_iff.mp
  (catSemigroupQuasivariety.of_injective f hf (mem_catSemigroupQuasivariety_iff.mpr ‹_›))
/-- Any `BiunarySubsemigroup` of a precat-semigroup is a precat-semigroup. -/
instance BiunarySubsemigroup.instIsPrecatSemigroupSubtype [IsPrecatSemigroup S]
    (U : BiunarySubsemigroup S) : IsPrecatSemigroup ↥U :=
  mem_precatVariety_iff.mp (precatVariety.subsemigroup U (mem_precatVariety_iff.mpr ‹_›))
/-- Any `BiunarySubsemigroup` of a cat-semigroup is a cat-semigroup. -/
instance BiunarySubsemigroup.instIsCatSemigroupSubtype [IsCatSemigroup S]
    (U : BiunarySubsemigroup S) : IsCatSemigroup ↥U := mem_catSemigroupQuasivariety_iff.mp
  (catSemigroupQuasivariety.subsemigroup U (mem_catSemigroupQuasivariety_iff.mpr ‹_›))
/-- Any `BiunaryCon` quotient of a precat-semigroup is a precat-semigroup. -/
instance BiunaryCon.instIsPrecatSemigroupQuotient [IsPrecatSemigroup S] (c : BiunaryCon S) :
    IsPrecatSemigroup c.Quotient :=
  mem_precatVariety_iff.mp (precatVariety.quotient c (mem_precatVariety_iff.mpr ‹_›))
/-- Binary products of precat-semigroups are precat-semigroups. -/
instance instProdIsPrecatSemigroup [IsPrecatSemigroup S] [IsPrecatSemigroup T] :
    IsPrecatSemigroup (S × T) := mem_precatVariety_iff.mp
  (precatVariety.prod (mem_precatVariety_iff.mpr ‹_›) (mem_precatVariety_iff.mpr ‹_›))
/-- Binary products of cat-semigroups are cat-semigroups. -/
instance instProdIsCatSemigroup [IsCatSemigroup S] [IsCatSemigroup T] : IsCatSemigroup (S × T) :=
  mem_catSemigroupQuasivariety_iff.mp (catSemigroupQuasivariety.prod
    (mem_catSemigroupQuasivariety_iff.mpr ‹_›) (mem_catSemigroupQuasivariety_iff.mpr ‹_›))
theorem BiunaryEquiv.isPrecatSemigroup_iff (e : BiunaryEquiv S T) :
    IsPrecatSemigroup S ↔ IsPrecatSemigroup T := by
  rw [← mem_precatVariety_iff, ← mem_precatVariety_iff, precatVariety.iff_of_biunaryEquiv e]
theorem BiunaryEquiv.isCatSemigroup_iff (e : BiunaryEquiv S T) :
    IsCatSemigroup S ↔ IsCatSemigroup T := by
  rw [← mem_catSemigroupQuasivariety_iff, ← mem_catSemigroupQuasivariety_iff,
    catSemigroupQuasivariety.iff_of_biunaryEquiv e]
end UniversalAlgebraClosure
/-- Indexed `Pi` products of precat-semigroups are precat-semigroups. -/
instance instPiIsPrecatSemigroup {ι : Type u} {F : ι → Type v} [∀ i, BiunarySemigroup (F i)]
    [∀ i, IsPrecatSemigroup (F i)] : IsPrecatSemigroup (∀ i, F i) :=
  mem_precatVariety_iff.mp (precatVariety.pi fun _ ↦ mem_precatVariety_iff.mpr inferInstance)
/-- Indexed `Pi` products of cat-semigroups are cat-semigroups. -/
instance instPiIsCatSemigroup {ι : Type u} {F : ι → Type v} [∀ i, BiunarySemigroup (F i)]
    [∀ i, IsCatSemigroup (F i)] : IsCatSemigroup (∀ i, F i) := mem_catSemigroupQuasivariety_iff.mp
  (catSemigroupQuasivariety.pi fun _ ↦ mem_catSemigroupQuasivariety_iff.mpr inferInstance)

/-! ### 2. Four-Element Cat-Semigroup Whose Quotient Fails `(CS6)` and Proper Quasivariety -/
private def swap01Opt : Fin 4 → Option (Fin 4)
  | ⟨0, _⟩ => some 1 | ⟨1, _⟩ => some 0 | ⟨2, _⟩ => none | ⟨3, _⟩ => none
private def id01Opt : Fin 4 → Option (Fin 4)
  | ⟨0, _⟩ => some 0 | ⟨1, _⟩ => some 1 | ⟨2, _⟩ => none | ⟨3, _⟩ => none
private def id012Opt : Fin 4 → Option (Fin 4)
  | ⟨0, _⟩ => some 0 | ⟨1, _⟩ => some 1 | ⟨2, _⟩ => some 2 | ⟨3, _⟩ => none
/-- Partial bijection $a \in (\mathrm{Fin}\,4 \simeq.\, \mathrm{Fin}\,4)$ swapping `0` and `1`. -/
def catQvPEquivA : Fin 4 ≃. Fin 4 := ⟨swap01Opt, swap01Opt, by decide⟩
/-- Partial identity $g \in (\mathrm{Fin}\,4 \simeq.\, \mathrm{Fin}\,4)$ on `{0, 1}`. -/
def catQvPEquivG : Fin 4 ≃. Fin 4 := ⟨id01Opt, id01Opt, by decide⟩
/-- Partial identity $e \in (\mathrm{Fin}\,4 \simeq.\, \mathrm{Fin}\,4)$ on `{0, 1, 2}`. -/
def catQvPEquivE : Fin 4 ≃. Fin 4 := ⟨id012Opt, id012Opt, by decide⟩
/-- Full identity $1 \in (\mathrm{Fin}\,4 \simeq.\, \mathrm{Fin}\,4)$. -/
def catQvPEquivOne : Fin 4 ≃. Fin 4 := PEquiv.refl (Fin 4)
/-- The 4-element subset $\{a, g, e, 1\} \subseteq (\mathrm{Fin}\,4 \simeq.\, \mathrm{Fin}\,4)$. -/
def catQvPEquivSet : Set (Fin 4 ≃. Fin 4) :=
  {catQvPEquivA, catQvPEquivG, catQvPEquivE, catQvPEquivOne}
theorem catQvPEquivSet_def :
    catQvPEquivSet = {catQvPEquivA, catQvPEquivG, catQvPEquivE, catQvPEquivOne} := by rfl
@[simp] theorem catQvPEquivA_symm : catQvPEquivA.symm = catQvPEquivA := by rfl
@[simp] theorem catQvPEquivG_symm : catQvPEquivG.symm = catQvPEquivG := by rfl
@[simp] theorem catQvPEquivE_symm : catQvPEquivE.symm = catQvPEquivE := by rfl
@[simp] theorem catQvPEquivOne_symm : catQvPEquivOne.symm = catQvPEquivOne := by rfl
/-- Complete 16-entry `PEquiv.trans` multiplication table on `{a, g, e, 1}`. -/
theorem catQvPEquiv_trans_table :
    let a := catQvPEquivA; let g := catQvPEquivG; let e := catQvPEquivE; let u := catQvPEquivOne
    a.trans a = g ∧ a.trans g = a ∧ a.trans e = a ∧ a.trans u = a ∧
    g.trans a = a ∧ g.trans g = g ∧ g.trans e = g ∧ g.trans u = g ∧
    e.trans a = a ∧ e.trans g = g ∧ e.trans e = e ∧ e.trans u = e ∧
    u.trans a = a ∧ u.trans g = g ∧ u.trans e = e ∧ u.trans u = u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact PEquiv.ext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
/-- `catQvPEquivSet` is closed under left-to-right composition `PEquiv.trans`. -/
theorem catQvPEquivSet_trans_mem {f h : Fin 4 ≃. Fin 4} (hf : f ∈ catQvPEquivSet)
    (hh : h ∈ catQvPEquivSet) : f.trans h ∈ catQvPEquivSet := by
  rcases hf with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
    simp [catQvPEquivSet, catQvPEquiv_trans_table]
/-- `catQvPEquivSet` is commutative under `PEquiv.trans`. -/
theorem catQvPEquivSet_trans_comm {f h : Fin 4 ≃. Fin 4} (hf : f ∈ catQvPEquivSet)
    (hh : h ∈ catQvPEquivSet) : f.trans h = h.trans f := by
  rcases hf with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
    simp [catQvPEquiv_trans_table]
/-- Every element of `catQvPEquivSet` is symmetric (`f.symm = f`). -/
theorem catQvPEquivSet_symm_eq_self {f : Fin 4 ≃. Fin 4} (hf : f ∈ catQvPEquivSet) :
    f.symm = f := by rcases hf with rfl | rfl | rfl | rfl <;> rfl
/-- `catQvPEquivSet` is closed under partial-bijection inversion `PEquiv.symm`. -/
theorem catQvPEquivSet_symm_mem {f : Fin 4 ≃. Fin 4} (hf : f ∈ catQvPEquivSet) :
    f.symm ∈ catQvPEquivSet := by rwa [catQvPEquivSet_symm_eq_self hf]
/-- The 4-element commutative subsemigroup $\{a, g, e, 1\} \subseteq (\mathrm{Fin}\,4 \simeq.\,
\mathrm{Fin}\,4)$ under `PEquiv.trans`, with $D(a) = e$, $R(a) = 1$, and $D(s) = R(s) = s$
otherwise. -/
@[ext] structure CatQvCarrier where
  /-- Underlying partial bijection in `Fin 4 ≃. Fin 4`. -/
  toPEquiv : Fin 4 ≃. Fin 4
  /-- Proof that `toPEquiv` belongs to `{a, g, e, 1}`. -/
  mem_carrier : toPEquiv ∈ catQvPEquivSet
namespace CatQvCarrier
/-- The swap element $a$ of `CatQvCarrier`. -/
def a : CatQvCarrier := ⟨catQvPEquivA, Or.inl rfl⟩
/-- The `{0, 1}` partial identity $g$ of `CatQvCarrier`. -/
def g : CatQvCarrier := ⟨catQvPEquivG, Or.inr (Or.inl rfl)⟩
/-- The `{0, 1, 2}` partial identity $e$ of `CatQvCarrier`. -/
def e : CatQvCarrier := ⟨catQvPEquivE, Or.inr (Or.inr (Or.inl rfl))⟩
/-- The full identity $1$ of `CatQvCarrier`. -/
def one : CatQvCarrier := ⟨catQvPEquivOne, Or.inr (Or.inr (Or.inr rfl))⟩
/-- Every element of `CatQvCarrier` is one of `a`, `g`, `e`, or `one`. -/
theorem eq_a_or_g_or_e_or_one (s : CatQvCarrier) : s = a ∨ s = g ∨ s = e ∨ s = one := by
  rcases s with ⟨_, rfl | rfl | rfl | rfl⟩ <;> simp [a, g, e, one]
/-- Commutative semigroup structure on `CatQvCarrier` inherited from `PEquiv.trans`. -/
instance instCommSemigroup : CommSemigroup CatQvCarrier where
  mul s t := ⟨s.toPEquiv.trans t.toPEquiv, catQvPEquivSet_trans_mem s.2 t.2⟩
  mul_assoc s t u := CatQvCarrier.ext <| PEquiv.trans_assoc s.toPEquiv t.toPEquiv u.toPEquiv
  mul_comm s t := CatQvCarrier.ext <| catQvPEquivSet_trans_comm s.2 t.2
@[simp, grind =] theorem mul_toPEquiv (s t : CatQvCarrier) :
    (s * t).toPEquiv = s.toPEquiv.trans t.toPEquiv := by rfl
/-- Biunary semigroup structure on `CatQvCarrier` with $D(a) = e$ and $R(a) = 1$. -/
instance instBiunarySemigroup : BiunarySemigroup CatQvCarrier :=
  { domOp := fun s ↦ if s.toPEquiv 0 = some 1 then e else s
    ranOp := fun s ↦ if s.toPEquiv 0 = some 1 then one else s }
/-- `CatQvCarrier` has at least two distinct elements. -/
instance instNontrivial : Nontrivial CatQvCarrier := ⟨g, e, fun h ↦ by
  have h2 : catQvPEquivG 2 = catQvPEquivE 2 := congrArg (·.toPEquiv 2) h; revert h2; decide⟩
@[simp, grind =] theorem domOp_a : domOp a = e := by rfl
@[simp, grind =] theorem ranOp_a : ranOp a = one := by rfl
@[simp, grind =] theorem domOp_g : domOp g = g := by rfl
@[simp, grind =] theorem ranOp_g : ranOp g = g := by rfl
@[simp, grind =] theorem domOp_e : domOp e = e := by rfl
@[simp, grind =] theorem ranOp_e : ranOp e = e := by rfl
@[simp, grind =] theorem domOp_one : domOp one = one := by rfl
@[simp, grind =] theorem ranOp_one : ranOp one = one := by rfl
@[simp, grind =] theorem domOp_of_ne_a {s : CatQvCarrier} (hs : s ≠ a) : domOp s = s := by
  rcases eq_a_or_g_or_e_or_one s with rfl | rfl | rfl | rfl <;> first | exact (hs rfl).elim | rfl
@[simp, grind =] theorem ranOp_of_ne_a {s : CatQvCarrier} (hs : s ≠ a) : ranOp s = s := by
  rcases eq_a_or_g_or_e_or_one s with rfl | rfl | rfl | rfl <;> first | exact (hs rfl).elim | rfl
private theorem ext4 {s t : CatQvCarrier} (h0 : s.toPEquiv 0 = t.toPEquiv 0)
    (h1 : s.toPEquiv 1 = t.toPEquiv 1) (h2 : s.toPEquiv 2 = t.toPEquiv 2)
    (h3 : s.toPEquiv 3 = t.toPEquiv 3) : s = t :=
  CatQvCarrier.ext <| PEquiv.ext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
@[simp, grind =] theorem a_mul_a : a * a = g := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem a_mul_g : a * g = a := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem a_mul_e : a * e = a := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem a_mul_one : a * one = a := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem g_mul_a : g * a = a := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem g_mul_g : g * g = g := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem g_mul_e : g * e = g := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem g_mul_one : g * one = g := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem e_mul_a : e * a = a := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem e_mul_g : e * g = g := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem e_mul_e : e * e = e := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem e_mul_one : e * one = e := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem one_mul_a : one * a = a := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem one_mul_g : one * g = g := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem one_mul_e : one * e = e := ext4 rfl rfl rfl rfl
@[simp, grind =] theorem one_mul_one : one * one = one := ext4 rfl rfl rfl rfl
private theorem ne_at {s t : CatQvCarrier} (i : Fin 4) (h : s.toPEquiv i ≠ t.toPEquiv i) :
    s ≠ t := fun hst ↦ h (congrArg (·.toPEquiv i) hst)
private theorem a_ne_g : a ≠ g := ne_at 0 (by decide)
private theorem a_ne_e : a ≠ e := ne_at 0 (by decide)
private theorem a_ne_one : a ≠ one := ne_at 0 (by decide)
private theorem g_ne_e : g ≠ e := ne_at 2 (by decide)
private theorem g_ne_one : g ≠ one := ne_at 2 (by decide)
private theorem e_ne_one : e ≠ one := ne_at 3 (by decide)
/-- `CatQvCarrier` is a precat-semigroup. -/
instance instIsPrecatSemigroup : IsPrecatSemigroup CatQvCarrier := by
  constructor <;> intro s <;> rcases eq_a_or_g_or_e_or_one s with rfl | rfl | rfl | rfl <;> simp
/-- `CatQvCarrier` is a cat-semigroup. -/
instance instIsCatSemigroup : IsCatSemigroup CatQvCarrier where
  domOp_ranOp_mul {s t} hst := by
    rcases eq_a_or_g_or_e_or_one s with rfl | rfl | rfl | rfl <;>
      rcases eq_a_or_g_or_e_or_one t with rfl | rfl | rfl | rfl <;>
      simp_all [g_ne_e, g_ne_one, e_ne_one, Ne.symm g_ne_e, Ne.symm g_ne_one, Ne.symm e_ne_one]
end CatQvCarrier
private def catQvCollapseMulHom : CatQvCarrier →ₙ* CatQvCarrier :=
  ⟨fun x ↦ x * CatQvCarrier.e, fun x y ↦ by
    calc (x * y) * CatQvCarrier.e = (x * y) * (CatQvCarrier.e * CatQvCarrier.e) := by simp
      _ = (x * CatQvCarrier.e) * (y * CatQvCarrier.e) := by
          simp only [mul_assoc, mul_left_comm y CatQvCarrier.e CatQvCarrier.e]⟩
private theorem catQvCollapse_unary {x y : CatQvCarrier}
    (h : x * CatQvCarrier.e = y * CatQvCarrier.e) :
    domOp x * CatQvCarrier.e = domOp y * CatQvCarrier.e ∧
      ranOp x * CatQvCarrier.e = ranOp y * CatQvCarrier.e := by
  rcases CatQvCarrier.eq_a_or_g_or_e_or_one x with rfl | rfl | rfl | rfl <;>
    rcases CatQvCarrier.eq_a_or_g_or_e_or_one y with rfl | rfl | rfl | rfl <;>
    simp_all [CatQvCarrier.a_ne_g, CatQvCarrier.a_ne_e, CatQvCarrier.g_ne_e,
      Ne.symm CatQvCarrier.a_ne_g, Ne.symm CatQvCarrier.a_ne_e, Ne.symm CatQvCarrier.g_ne_e]
/-- The biunary congruence on `CatQvCarrier` collapsing `e` and `one` into `{{a}, {g}, {e, 1}}`. -/
def catQvCon : BiunaryCon CatQvCarrier :=
  ⟨Con.ker catQvCollapseMulHom, fun h ↦ (catQvCollapse_unary h).1,
    fun h ↦ (catQvCollapse_unary h).2⟩
@[simp, grind =] theorem catQvCon_rel_iff {x y : CatQvCarrier} :
    catQvCon x y ↔ x = y ∨ (x ∈ ({CatQvCarrier.e, CatQvCarrier.one} : Set CatQvCarrier) ∧
      y ∈ ({CatQvCarrier.e, CatQvCarrier.one} : Set CatQvCarrier)) := by
  change x * CatQvCarrier.e = y * CatQvCarrier.e ↔ _
  rcases CatQvCarrier.eq_a_or_g_or_e_or_one x with rfl | rfl | rfl | rfl <;>
    rcases CatQvCarrier.eq_a_or_g_or_e_or_one y with rfl | rfl | rfl | rfl <;>
    simp [CatQvCarrier.a_ne_g, CatQvCarrier.a_ne_e, CatQvCarrier.a_ne_one,
      CatQvCarrier.g_ne_e, CatQvCarrier.g_ne_one, CatQvCarrier.e_ne_one,
      Ne.symm CatQvCarrier.a_ne_g, Ne.symm CatQvCarrier.a_ne_e, Ne.symm CatQvCarrier.a_ne_one,
      Ne.symm CatQvCarrier.g_ne_e, Ne.symm CatQvCarrier.g_ne_one, Ne.symm CatQvCarrier.e_ne_one]
/-- The quotient `catQvCon.Quotient` is a precat-semigroup that fails `(CS6)`. -/
theorem not_isCatSemigroup_catQvCon_quotient : ¬ IsCatSemigroup catQvCon.Quotient := by
  intro _; let qA : catQvCon.Quotient := catQvCon.mk CatQvCarrier.a
  have hRD : ranOp qA = domOp qA := by
    rw [← catQvCon.mk.map_ranOp, ← catQvCon.mk.map_domOp, CatQvCarrier.ranOp_a,
      CatQvCarrier.domOp_a, catQvCon.mk_eq_iff, catQvCon_rel_iff]
    exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
  have hge : catQvCon CatQvCarrier.g CatQvCarrier.one := by
    rw [← catQvCon.mk_eq_iff, ← CatQvCarrier.ranOp_g, ← CatQvCarrier.a_mul_a,
      catQvCon.mk.map_ranOp, map_mul, ranOp_mul_of_ranOp_eq_domOp hRD, ← catQvCon.mk.map_ranOp,
      CatQvCarrier.ranOp_a]
  rcases catQvCon_rel_iff.mp hge with h | ⟨hg | hg, _⟩
  · exact CatQvCarrier.g_ne_one h
  · exact CatQvCarrier.g_ne_e hg
  · exact CatQvCarrier.g_ne_one hg
/-- No equational `BiunaryVariety` characterizes the class of cat-semigroups. -/
theorem not_exists_biunaryVariety_isCatSemigroup :
    ¬ ∃ V : BiunaryVariety, ∀ (S : Type) [BiunarySemigroup S], V.Mem S ↔ IsCatSemigroup S :=
  fun ⟨V, hV⟩ ↦ not_isCatSemigroup_catQvCon_quotient
    ((hV catQvCon.Quotient).mp (V.quotient catQvCon ((hV CatQvCarrier).mpr inferInstance)))
/-- Cat-semigroups form a proper finitely based quasivariety of biunary semigroups. -/
theorem isProperQuasivariety_isCatSemigroup :
    (∃ Q : BiunaryQuasivariety, Q.IsFinitelyBased ∧
      ∀ (S : Type) [BiunarySemigroup S], Q.Mem S ↔ IsCatSemigroup S) ∧
    ¬ ∃ V : BiunaryVariety, ∀ (S : Type) [BiunarySemigroup S], V.Mem S ↔ IsCatSemigroup S :=
  ⟨⟨catSemigroupQuasivariety, isFinitelyBased_catSemigroupQuasivariety,
    fun _ _ ↦ mem_catSemigroupQuasivariety_iff⟩, not_exists_biunaryVariety_isCatSemigroup⟩

/-! ### 3. The Congruence Conditions and Their Varieties -/
/-- Weak congruence conditions imply the cat-semigroup quasiequations. -/
theorem isCatSemigroup_and_isWeakCongruence_iff {S : Type u} [BiunarySemigroup S] :
    IsCatSemigroup S ∧ IsWeakCongruence S ↔ IsWeakCongruence S :=
  ⟨And.right, fun _ ↦ ⟨inferInstance, ‹_›⟩⟩
/-- Congruence conditions imply the cat-semigroup quasiequations. -/
theorem isCatSemigroup_and_isCongruence_iff {S : Type u} [BiunarySemigroup S] :
    IsCatSemigroup S ∧ IsCongruence S ↔ IsCongruence S := ⟨And.right, fun _ ↦ ⟨inferInstance, ‹_›⟩⟩
private def leftCongEq : BiunaryEquation 2 :=
  ⟨.dom (.mul (.var 0) (.var 1)), .dom (.mul (.var 0) (.dom (.var 1)))⟩
private def rightCongEq : BiunaryEquation 2 :=
  ⟨.ran (.mul (.var 0) (.var 1)), .ran (.mul (.ran (.var 0)) (.var 1))⟩
private def leftWeakCongEq : BiunaryEquation 2 :=
  ⟨.dom (.mul (.var 0) (.var 1)), .dom (.mul (.var 0) (.dom (.mul (.ran (.var 0)) (.var 1))))⟩
private def rightWeakCongEq : BiunaryEquation 2 :=
  ⟨.ran (.mul (.var 0) (.var 1)), .ran (.mul (.ran (.mul (.var 0) (.dom (.var 1)))) (.var 1))⟩
/-- The finitely based variety of cat-semigroups satisfying the weak congruence conditions. -/
def weakCongruenceCatVariety : BiunaryVariety :=
  mkVariety (precatLawList ++ [⟨2, leftWeakCongEq⟩, ⟨2, rightWeakCongEq⟩])
/-- `weakCongruenceCatVariety` is finitely based. -/
theorem isFinitelyBased_weakCongruenceCatVariety : weakCongruenceCatVariety.IsFinitelyBased :=
  isFinitelyBased_mkVariety _
/-- Membership in `weakCongruenceCatVariety` characterizes cat-semigroups with weak congruence. -/
@[grind =] theorem mem_weakCongruenceCatVariety_iff {S : Type u} [BiunarySemigroup S] :
    weakCongruenceCatVariety.Mem S ↔ IsCatSemigroup S ∧ IsWeakCongruence S := by
  rw [weakCongruenceCatVariety, mem_var2_iff, isCatSemigroup_and_isWeakCongruence_iff,
    isWeakCongruence_iff, isLeftWeakCongruence_iff, isRightWeakCongruence_iff]
  exact ⟨fun ⟨hp, hl, hr⟩ ↦ ⟨⟨hp, hl⟩, hp, hr⟩, fun ⟨⟨hp, hl⟩, _, hr⟩ ↦ ⟨hp, hl, hr⟩⟩
/-- The finitely based variety of cat-semigroups satisfying the congruence conditions. -/
def congruenceCatVariety : BiunaryVariety :=
  mkVariety (precatLawList ++ [⟨2, leftCongEq⟩, ⟨2, rightCongEq⟩])
/-- `congruenceCatVariety` is finitely based. -/
theorem isFinitelyBased_congruenceCatVariety : congruenceCatVariety.IsFinitelyBased :=
  isFinitelyBased_mkVariety _
/-- Membership in `congruenceCatVariety` characterizes cat-semigroups with congruence conditions. -/
@[grind =] theorem mem_congruenceCatVariety_iff {S : Type u} [BiunarySemigroup S] :
    congruenceCatVariety.Mem S ↔ IsCatSemigroup S ∧ IsCongruence S := by
  rw [congruenceCatVariety, mem_var2_iff, isCatSemigroup_and_isCongruence_iff,
    isCongruence_iff, isLeftCongruence_iff, isRightCongruence_iff]
  exact ⟨fun ⟨hp, hl, hr⟩ ↦ ⟨⟨hp, hl⟩, hp, hr⟩, fun ⟨⟨hp, hl⟩, _, hr⟩ ↦ ⟨hp, hl, hr⟩⟩

/-! ### 4. The Match-Up Conditions, Erratum Counterexample, and DRC-Semigroups -/
private theorem isMatchUp_of_ranOp_mul_domOp_eq_precat {S : Type u} [BiunarySemigroup S]
    [IsPrecatSemigroup S] (h : ∀ s t : S, ranOp (s * domOp t) = domOp (ranOp s * t)) :
    IsMatchUp S where
  ranOp_mul_domOp_eq_domOp x y := by
    conv_lhs => rw [← domOp_mul_domOp_self y, ← mul_assoc]; exact h (x * domOp y) y
  domOp_ranOp_mul_eq_ranOp x y := by
    conv_lhs => rw [← ranOp_mul_ranOp_self x, mul_assoc]; exact (h x (ranOp x * y)).symm
/-- Any cat-semigroup satisfying $R(s D(t)) = D(R(s) t)$ satisfies both match-up conditions. -/
theorem isMatchUp_of_ranOp_mul_domOp_eq {S : Type u} [BiunarySemigroup S] [IsCatSemigroup S]
    (h : ∀ s t : S, ranOp (s * domOp t) = domOp (ranOp s * t)) : IsMatchUp S :=
  isMatchUp_of_ranOp_mul_domOp_eq_precat h
/-- The strong match-up conditions imply the match-up conditions. -/
instance (priority := 100) IsStrongMatchUp.toIsMatchUp
    {S : Type u} [BiunarySemigroup S] [IsStrongMatchUp S] : IsMatchUp S :=
  isMatchUp_of_ranOp_mul_domOp_eq_precat ranOp_mul_domOp_eq
/-- Explicit counterexample in `PartialFnBiunary Bool` ($PT(\mathrm{Bool})$) refuting the transposed
formula $D(R(x) y) = R(x D(R(y) x))$, whereas `IsEhresmann`, `IsCatSemigroup`, `IsStrongMatchUp`,
and `IsMatchUp` all hold for `PartialFnBiunary Bool`. -/
theorem not_forall_printed_rightMatchUp_partialFnBiunary_bool :
    ¬ ∀ x y : PartialFnBiunary Bool, domOp (ranOp x * y) = ranOp (x * domOp (ranOp y * x)) := by
  intro h; let x : PartialFnBiunary Bool := ⟨fun b ↦ if b then some false else none⟩
  let y : PartialFnBiunary Bool := ⟨fun b ↦ if b then none else some false⟩
  let z : PartialFnBiunary Bool := ⟨fun _ ↦ none⟩
  have hdy : domOp y = y := by ext b; cases b <;> rfl
  have hdz : domOp z = z := by ext b; cases b <;> rfl
  have hyx : y * x = z := by ext b; cases b <;> rfl
  have hxz : x * z = z := by ext b; cases b <;> rfl
  have hrx : (ranOp x).toFun false = some false := by
    have hx := congrFun (congrArg PartialFnBiunary.toFun (mul_ranOp_self x)) true
    rw [PartialFnBiunary.mul_toFun] at hx; simpa [x] using hx
  have heq := congrFun (congrArg PartialFnBiunary.toFun (h x y)) false
  rw [show ranOp y = y by rw [← hdy, ranOp_domOp, hdy], hyx, hdz, hxz,
    show ranOp z = z by rw [← hdz, ranOp_domOp, hdz]] at heq; simp [hrx, y, z] at heq
/-- Equational characterization of cat-semigroups satisfying the left match-up condition via left
congruence, right weak congruence, and $R(s t) = D(R(s t) R(t))$. -/
theorem isCatSemigroup_and_isLeftMatchUp_iff {S : Type u} [BiunarySemigroup S] :
    (IsCatSemigroup S ∧ IsLeftMatchUp S) ↔
      (IsPrecatSemigroup S ∧ IsLeftCongruence S ∧ IsRightWeakCongruence S ∧
        ∀ s t : S, ranOp (s * t) = domOp (ranOp (s * t) * ranOp t)) := by
  refine ⟨fun ⟨_, _⟩ ↦ ?_, fun ⟨_, hlc, hrwc, hlaw⟩ ↦ ?_⟩
  · refine ⟨inferInstance,
      ⟨fun s t ↦ by rw [← mul_domOp_mul_ranOp_mul_domOp s t]
                    exact domOp_mul_of_ranOp_eq_domOp (ranOp_mul_domOp_eq_domOp s t)⟩,
      ⟨fun s t ↦ by rw [← mul_domOp_mul_ranOp_mul_domOp s t]
                    exact ranOp_mul_of_ranOp_eq_domOp (ranOp_mul_domOp_eq_domOp s t)⟩, fun s t ↦ ?_⟩
    calc ranOp (s * t) = domOp (ranOp (s * t * domOp (ranOp t)) * ranOp t) := by
            conv_lhs => rw [← mul_ranOp_self t, ← mul_assoc, ← domOp_ranOp t]
            exact ranOp_mul_domOp_eq_domOp (s * t) (ranOp t)
      _ = domOp (ranOp (s * t) * ranOp t) := by rw [domOp_ranOp, mul_assoc, mul_ranOp_self]
  · have hwc : IsWeakCongruence S := ⟨hrwc.ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul⟩
    exact ⟨hwc.toIsCatSemigroup, ⟨fun s t ↦ (hlaw s (domOp t)).trans <| by
      rw [ranOp_domOp, ← domOp_mul_eq_domOp_mul_domOp]⟩⟩
/-- Dual equational characterization of cat-semigroups satisfying the right match-up condition via
right congruence, left weak congruence, and $D(s t) = R(D(s) D(s t))$. -/
theorem isCatSemigroup_and_isRightMatchUp_iff {S : Type u} [BiunarySemigroup S] :
    (IsCatSemigroup S ∧ IsRightMatchUp S) ↔
      (IsPrecatSemigroup S ∧ IsRightCongruence S ∧ IsLeftWeakCongruence S ∧
        ∀ s t : S, domOp (s * t) = ranOp (domOp s * domOp (s * t))) := by
  refine ⟨fun ⟨_, _⟩ ↦ ?_, fun ⟨_, hrc, hlwc, hlaw⟩ ↦ ?_⟩
  · refine ⟨inferInstance,
      ⟨fun s t ↦ by rw [← mul_domOp_ranOp_mul_mul_ranOp_mul s t]
                    exact ranOp_mul_of_ranOp_eq_domOp (domOp_ranOp_mul_eq_ranOp s t).symm⟩,
      ⟨fun s t ↦ by rw [← mul_domOp_ranOp_mul_mul_ranOp_mul s t]
                    exact domOp_mul_of_ranOp_eq_domOp (domOp_ranOp_mul_eq_ranOp s t).symm⟩,
      fun s t ↦ ?_⟩
    calc domOp (s * t) = ranOp (domOp s * domOp (ranOp (domOp s) * (s * t))) := by
            conv_lhs => rw [← domOp_mul_self s, mul_assoc, ← ranOp_domOp s]
            exact domOp_ranOp_mul_eq_ranOp (domOp s) (s * t)
      _ = ranOp (domOp s * domOp (s * t)) := by rw [ranOp_domOp, ← mul_assoc, domOp_mul_self]
  · have hwc : IsWeakCongruence S :=
      { toIsLeftWeakCongruence := hlwc
        ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul :=
          hrc.toIsRightWeakCongruence.ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul }
    exact ⟨hwc.toIsCatSemigroup, ⟨fun s t ↦ (hlaw (ranOp s) t).trans <| by
      rw [domOp_ranOp, ← ranOp_mul_eq_ranOp_ranOp_mul]⟩⟩
/-- Equational characterization of cat-semigroups satisfying both match-up conditions via the
congruence conditions, $R(s t) = D(R(s t) R(t))$, and $D(s t) = R(D(s) D(s t))$. -/
theorem isCatSemigroup_and_isMatchUp_iff {S : Type u} [BiunarySemigroup S] :
    (IsCatSemigroup S ∧ IsMatchUp S) ↔ (IsPrecatSemigroup S ∧ IsCongruence S ∧
      (∀ s t : S, ranOp (s * t) = domOp (ranOp (s * t) * ranOp t)) ∧
      (∀ s t : S, domOp (s * t) = ranOp (domOp s * domOp (s * t)))) := by
  refine ⟨fun ⟨hcat, hmu⟩ ↦ ?_, fun ⟨hp, hc, hl, hr⟩ ↦ ?_⟩
  · obtain ⟨hp, hlc, _, hl⟩ := isCatSemigroup_and_isLeftMatchUp_iff.mp ⟨hcat, hmu.toIsLeftMatchUp⟩
    obtain ⟨_, hrc, _, hr⟩ := isCatSemigroup_and_isRightMatchUp_iff.mp ⟨hcat, hmu.toIsRightMatchUp⟩
    exact ⟨hp, isCongruence_iff.mpr ⟨hlc, hrc⟩, hl, hr⟩
  · obtain ⟨hcat, hlmu⟩ := isCatSemigroup_and_isLeftMatchUp_iff.mpr
      ⟨hp, hc.toIsLeftCongruence, hc.toIsRightCongruence.toIsRightWeakCongruence, hl⟩
    obtain ⟨_, hrmu⟩ := isCatSemigroup_and_isRightMatchUp_iff.mpr
      ⟨hp, hc.toIsRightCongruence, hc.toIsLeftCongruence.toIsLeftWeakCongruence, hr⟩
    exact ⟨hcat, isMatchUp_iff.mpr ⟨hlmu, hrmu⟩⟩
private def leftMatchAuxEq : BiunaryEquation 2 :=
  ⟨.ran (.mul (.var 0) (.var 1)), .dom (.mul (.ran (.mul (.var 0) (.var 1))) (.ran (.var 1)))⟩
private def rightMatchAuxEq : BiunaryEquation 2 :=
  ⟨.dom (.mul (.var 0) (.var 1)), .ran (.mul (.dom (.var 0)) (.dom (.mul (.var 0) (.var 1))))⟩
/-- The finitely based variety of cat-semigroups satisfying the left match-up condition. -/
def leftMatchUpCatVariety : BiunaryVariety :=
  mkVariety (precatLawList ++ [⟨2, leftCongEq⟩, ⟨2, rightWeakCongEq⟩, ⟨2, leftMatchAuxEq⟩])
/-- `leftMatchUpCatVariety` is finitely based. -/
theorem isFinitelyBased_leftMatchUpCatVariety : leftMatchUpCatVariety.IsFinitelyBased :=
  isFinitelyBased_mkVariety _
/-- Membership in `leftMatchUpCatVariety` characterizes cat-semigroups with left match-up. -/
@[grind =] theorem mem_leftMatchUpCatVariety_iff {S : Type u} [BiunarySemigroup S] :
    leftMatchUpCatVariety.Mem S ↔ IsCatSemigroup S ∧ IsLeftMatchUp S := by
  rw [leftMatchUpCatVariety, mem_var3_iff, isCatSemigroup_and_isLeftMatchUp_iff,
    isLeftCongruence_iff, isRightWeakCongruence_iff]
  exact ⟨fun ⟨hp, hl, hr, hm⟩ ↦ ⟨hp, ⟨hp, hl⟩, ⟨hp, hr⟩, hm⟩,
    fun ⟨hp, ⟨_, hl⟩, ⟨_, hr⟩, hm⟩ ↦ ⟨hp, hl, hr, hm⟩⟩
/-- The finitely based variety of cat-semigroups satisfying the right match-up condition. -/
def rightMatchUpCatVariety : BiunaryVariety :=
  mkVariety (precatLawList ++ [⟨2, rightCongEq⟩, ⟨2, leftWeakCongEq⟩, ⟨2, rightMatchAuxEq⟩])
/-- `rightMatchUpCatVariety` is finitely based. -/
theorem isFinitelyBased_rightMatchUpCatVariety : rightMatchUpCatVariety.IsFinitelyBased :=
  isFinitelyBased_mkVariety _
/-- Membership in `rightMatchUpCatVariety` characterizes cat-semigroups with right match-up. -/
@[grind =] theorem mem_rightMatchUpCatVariety_iff {S : Type u} [BiunarySemigroup S] :
    rightMatchUpCatVariety.Mem S ↔ IsCatSemigroup S ∧ IsRightMatchUp S := by
  rw [rightMatchUpCatVariety, mem_var3_iff, isCatSemigroup_and_isRightMatchUp_iff,
    isRightCongruence_iff, isLeftWeakCongruence_iff]
  exact ⟨fun ⟨hp, hr, hl, hm⟩ ↦ ⟨hp, ⟨hp, hr⟩, ⟨hp, hl⟩, hm⟩,
    fun ⟨hp, ⟨_, hr⟩, ⟨_, hl⟩, hm⟩ ↦ ⟨hp, hr, hl, hm⟩⟩
/-- The finitely based variety of cat-semigroups satisfying both match-up conditions. -/
def matchUpCatVariety : BiunaryVariety := mkVariety (precatLawList ++
  [⟨2, leftCongEq⟩, ⟨2, rightCongEq⟩, ⟨2, leftMatchAuxEq⟩, ⟨2, rightMatchAuxEq⟩])
/-- `matchUpCatVariety` is finitely based. -/
theorem isFinitelyBased_matchUpCatVariety : matchUpCatVariety.IsFinitelyBased :=
  isFinitelyBased_mkVariety _
/-- Membership in `matchUpCatVariety` characterizes cat-semigroups with both match-up conditions. -/
@[grind =] theorem mem_matchUpCatVariety_iff {S : Type u} [BiunarySemigroup S] :
    matchUpCatVariety.Mem S ↔ IsCatSemigroup S ∧ IsMatchUp S := by
  rw [matchUpCatVariety, mem_var4_iff, isCatSemigroup_and_isMatchUp_iff, isCongruence_iff,
    isLeftCongruence_iff, isRightCongruence_iff]
  exact ⟨fun ⟨hp, hlc, hrc, hl, hr⟩ ↦ ⟨hp, ⟨⟨hp, hlc⟩, hp, hrc⟩, hl, hr⟩,
    fun ⟨hp, ⟨⟨_, hlc⟩, _, hrc⟩, hl, hr⟩ ↦ ⟨hp, hlc, hrc, hl, hr⟩⟩
/-- A *DRC-semigroup* is a precat-semigroup satisfying the left and right congruence conditions
together with the two-sided reduced absorption laws $R(s t) = R(s t) R(t) = R(t) R(s t)$ and
$D(s t) = D(s) D(s t) = D(s t) D(s)$. -/
class IsDRCSemigroup (S : Type u) [BiunarySemigroup S] : Prop extends IsCongruence S where
  /-- Right range absorption law $R(s t) = R(s t) R(t)$. -/
  ranOp_mul_eq_mul_ranOp : ∀ s t : S, ranOp (s * t) = ranOp (s * t) * ranOp t
  /-- Left range absorption law $R(s t) = R(t) R(s t)$. -/
  ranOp_mul_eq_ranOp_mul : ∀ s t : S, ranOp (s * t) = ranOp t * ranOp (s * t)
  /-- Left domain absorption law $D(s t) = D(s) D(s t)$. -/
  domOp_mul_eq_domOp_mul : ∀ s t : S, domOp (s * t) = domOp s * domOp (s * t)
  /-- Right domain absorption law $D(s t) = D(s t) D(s)$. -/
  domOp_mul_eq_mul_domOp : ∀ s t : S, domOp (s * t) = domOp (s * t) * domOp s
export IsDRCSemigroup (ranOp_mul_eq_mul_ranOp ranOp_mul_eq_ranOp_mul domOp_mul_eq_domOp_mul
  domOp_mul_eq_mul_domOp)
theorem isDRCSemigroup_iff {S : Type u} [BiunarySemigroup S] :
    IsDRCSemigroup S ↔ IsCongruence S ∧
      (∀ s t : S, ranOp (s * t) = ranOp (s * t) * ranOp t) ∧
      (∀ s t : S, ranOp (s * t) = ranOp t * ranOp (s * t)) ∧
      (∀ s t : S, domOp (s * t) = domOp s * domOp (s * t)) ∧
      (∀ s t : S, domOp (s * t) = domOp (s * t) * domOp s) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨_, hr₁, hr₂, hd₁, hd₂⟩ ↦ ⟨hr₁, hr₂, hd₁, hd₂⟩⟩
/-- Every DRC-semigroup satisfies both match-up conditions. -/
instance (priority := 100) IsDRCSemigroup.toIsMatchUp
    {S : Type u} [BiunarySemigroup S] [IsDRCSemigroup S] : IsMatchUp S :=
  (isCatSemigroup_and_isMatchUp_iff.mpr ⟨inferInstance, inferInstance,
    fun s t ↦ by rw [← ranOp_mul_eq_mul_ranOp s t, domOp_ranOp],
    fun s t ↦ by rw [← domOp_mul_eq_domOp_mul s t, ranOp_domOp]⟩).2
/-- Every DRC-semigroup is a cat-semigroup satisfying the match-up conditions. -/
theorem isCatSemigroup_and_isMatchUp_of_isDRCSemigroup {S : Type u} [BiunarySemigroup S]
    [IsDRCSemigroup S] : IsCatSemigroup S ∧ IsMatchUp S := ⟨inferInstance, inferInstance⟩
/-- In any DRC-semigroup, `projections S` is reduced ($e f = e \leftrightarrow f e = e$ for all
$e, f \in D(S)$). -/
theorem projections_mul_eq_left_iff {S : Type u} [BiunarySemigroup S] [IsDRCSemigroup S]
    {e f : S} (he : e ∈ projections S) (hf : f ∈ projections S) :
    e * f = e ↔ f * e = e := by
  refine ⟨fun hef ↦ ?_, fun hfe ↦ ?_⟩
  · calc f * e = ranOp f * ranOp (e * f) := by
            rw [ranOp_eq_self_of_mem_projections hf, hef, ranOp_eq_self_of_mem_projections he]
      _ = ranOp (e * f) := (ranOp_mul_eq_ranOp_mul e f).symm
      _ = e := by rw [hef, ranOp_eq_self_of_mem_projections he]
  · calc e * f = domOp (f * e) * domOp f := by
            rw [domOp_eq_self_of_mem_projections hf, hfe, domOp_eq_self_of_mem_projections he]
      _ = domOp (f * e) := (domOp_mul_eq_mul_domOp f e).symm
      _ = e := by rw [hfe, domOp_eq_self_of_mem_projections he]
/-- Every Ehresmann semigroup is a DRC-semigroup. -/
instance (priority := 100) IsEhresmann.toIsDRCSemigroup
    {S : Type u} [BiunarySemigroup S] [IsEhresmann S] : IsDRCSemigroup S where
  ranOp_mul_eq_mul_ranOp s t := by rw [IsLocalisable.ranOp_mul_ranOp, mul_assoc, mul_ranOp_self]
  ranOp_mul_eq_ranOp_mul s t := by
    rw [ranOp_mul_comm t (s * t), IsLocalisable.ranOp_mul_ranOp, mul_assoc, mul_ranOp_self]
  domOp_mul_eq_domOp_mul s t := by rw [IsLocalisable.domOp_mul_domOp, ← mul_assoc, domOp_mul_self]
  domOp_mul_eq_mul_domOp s t := by
    rw [IsEhresmann.domOp_mul_comm (s * t) s, IsLocalisable.domOp_mul_domOp, ← mul_assoc,
      domOp_mul_self]
/-- A biunary semigroup is both localisable and a DRC-semigroup if and only if it is an Ehresmann
semigroup. -/
theorem isLocalisable_and_isDRCSemigroup_iff_isEhresmann {S : Type u} [BiunarySemigroup S] :
    (IsLocalisable S ∧ IsDRCSemigroup S) ↔ IsEhresmann S := by
  refine ⟨fun ⟨hLoc, _⟩ ↦ { toIsLocalisable := hLoc, domOp_mul_comm := fun x y ↦ ?_ },
    fun _ ↦ ⟨inferInstance, inferInstance⟩⟩
  have commProj : ∀ {e f : S}, e ∈ projections S → f ∈ projections S → e * f * (f * e) = e * f :=
    fun {e f} he hf ↦ by
      have hef : e * f ∈ projections S := mul_mem_projections he hf
      have heff : e * f * f = e * f := by
        rw [mul_assoc, (isIdempotentElem_of_mem_projections hf).eq]
      have hfee : e * f * e = e * f := (projections_mul_eq_left_iff hef he).mpr
        (by rw [← mul_assoc, (isIdempotentElem_of_mem_projections he).eq])
      calc e * f * (f * e) = e * f * f * e := (mul_assoc (e * f) f e).symm
        _ = e * f := by rw [heff, hfee]
  have h₁ := commProj (domOp_mem_projections x) (domOp_mem_projections y)
  have h₂ := (projections_mul_eq_left_iff
    (mul_mem_projections (domOp_mem_projections y) (domOp_mem_projections x))
    (mul_mem_projections (domOp_mem_projections x) (domOp_mem_projections y))).mp
    (commProj (domOp_mem_projections y) (domOp_mem_projections x))
  exact h₁.symm.trans h₂
/-- Four-element $2 \times 2$ rectangular-band regular $*$-semigroup on `Bool × Bool` with
`(a, b) * (c, d) = (a, d)`, `domOp (a, b) = (a, a)`, and `ranOp (a, b) = (b, b)`, providing a
non-localisable, non-Ehresmann DRC-semigroup whose projections are reduced. -/
@[ext] structure RectBandDRCCarrier where
  /-- Row index. -/
  fst : Bool
  /-- Column index. -/
  snd : Bool
  deriving DecidableEq
namespace RectBandDRCCarrier
/-- Biunary semigroup structure on `RectBandDRCCarrier`. -/
instance instBiunarySemigroup : BiunarySemigroup RectBandDRCCarrier where
  mul x y := ⟨x.fst, y.snd⟩
  mul_assoc _ _ _ := rfl
  domOp x := ⟨x.fst, x.fst⟩
  ranOp x := ⟨x.snd, x.snd⟩
@[simp, grind =] theorem mul_def (x y : RectBandDRCCarrier) : x * y = ⟨x.fst, y.snd⟩ := rfl
@[simp, grind =] theorem domOp_def (x : RectBandDRCCarrier) : domOp x = ⟨x.fst, x.fst⟩ := rfl
@[simp, grind =] theorem ranOp_def (x : RectBandDRCCarrier) : ranOp x = ⟨x.snd, x.snd⟩ := rfl
/-- `RectBandDRCCarrier` has at least two distinct elements. -/
instance instNontrivial : Nontrivial RectBandDRCCarrier :=
  ⟨⟨false, false⟩, ⟨true, true⟩, by decide⟩
/-- `RectBandDRCCarrier` is a DRC-semigroup. -/
instance instIsDRCSemigroup : IsDRCSemigroup RectBandDRCCarrier where
  domOp_mul_self _ := rfl
  mul_ranOp_self _ := rfl
  domOp_mul_domOp_self _ := rfl
  domOp_ranOp _ := rfl
  ranOp_domOp _ := rfl
  domOp_mul_eq_domOp_mul_domOp _ _ := rfl
  ranOp_mul_eq_ranOp_ranOp_mul _ _ := rfl
  ranOp_mul_eq_mul_ranOp _ _ := rfl
  ranOp_mul_eq_ranOp_mul _ _ := rfl
  domOp_mul_eq_domOp_mul _ _ := rfl
  domOp_mul_eq_mul_domOp _ _ := rfl
/-- `projections RectBandDRCCarrier` is not closed under multiplication. -/
theorem not_isProjectionBand : ¬ IsProjectionBand RectBandDRCCarrier := fun hb ↦ by
  have hm := hb.mul_mem_projections ⟨⟨false, false⟩, rfl⟩ ⟨⟨true, true⟩, rfl⟩
  rw [mem_projections_iff_domOp_eq] at hm; revert hm; decide
/-- `RectBandDRCCarrier` is a DRC-semigroup that is not localisable. -/
theorem not_isLocalisable : ¬ IsLocalisable RectBandDRCCarrier :=
  fun _ ↦ not_isProjectionBand inferInstance
/-- `RectBandDRCCarrier` is a DRC-semigroup that is not Ehresmann. -/
theorem not_isEhresmann : ¬ IsEhresmann RectBandDRCCarrier :=
  fun _ ↦ not_isLocalisable inferInstance
end RectBandDRCCarrier

/-! ### 5. The Strong Match-Up Conditions and Separating Finite Band Example -/
/-- In a cat-semigroup `S`, $R(s D(t)) = D(R(s) t)$ holds iff `S` satisfies the congruence
conditions and $D(e f) = R(e f)$ for all $e, f \in D(S)$. -/
theorem ranOp_mul_domOp_eq_iff {S : Type u} [BiunarySemigroup S] [IsCatSemigroup S] :
    (∀ s t : S, ranOp (s * domOp t) = domOp (ranOp s * t)) ↔
      (IsCongruence S ∧ ∀ e ∈ projections S, ∀ f ∈ projections S, domOp (e * f) = ranOp (e * f)) :=
  ⟨fun h ↦ let ⟨_, hc, _, _⟩ :=
      isCatSemigroup_and_isMatchUp_iff.mp ⟨‹_›, isMatchUp_of_ranOp_mul_domOp_eq h⟩
    ⟨hc, fun e he f hf ↦ by
      rw [← ranOp_eq_self_of_mem_projections he, ← h e f, domOp_eq_self_of_mem_projections hf,
        ranOp_eq_self_of_mem_projections he]⟩,
   fun ⟨hc, hproj⟩ s t ↦ (hc.ranOp_mul_eq_ranOp_ranOp_mul s (domOp t)).trans <|
      (hproj _ (ranOp_mem_projections s) _ (domOp_mem_projections t)).symm.trans
        (hc.domOp_mul_eq_domOp_mul_domOp (ranOp s) t).symm⟩
private theorem forall_projections_domOp_mul_eq_ranOp_iff {S : Type u} [BiunarySemigroup S]
    [IsPrecatSemigroup S] :
    (∀ e ∈ projections S, ∀ f ∈ projections S, domOp (e * f) = ranOp (e * f)) ↔
      ∀ x y : S, domOp (domOp x * domOp y) = ranOp (domOp x * domOp y) :=
  ⟨fun h x y ↦ h (domOp x) (domOp_mem_projections x) (domOp y) (domOp_mem_projections y),
    fun h e he f hf ↦ by
      rw [← domOp_eq_self_of_mem_projections he, ← domOp_eq_self_of_mem_projections hf]
      exact h e f⟩
/-- Equational characterization of cat-semigroups satisfying the strong match-up conditions via
congruence, $D(e f) = R(e f)$ for $e, f \in D(S)$, and $s D(t) R(s) t = s t$. -/
theorem isCatSemigroup_and_isStrongMatchUp_iff {S : Type u} [BiunarySemigroup S] :
    (IsCatSemigroup S ∧ IsStrongMatchUp S) ↔ (IsPrecatSemigroup S ∧ IsCongruence S ∧
      (∀ e ∈ projections S, ∀ f ∈ projections S, domOp (e * f) = ranOp (e * f)) ∧
      ∀ s t : S, s * domOp t * ranOp s * t = s * t) :=
  ⟨fun ⟨_, hsmu⟩ ↦ let ⟨hc, hproj⟩ := ranOp_mul_domOp_eq_iff.mp hsmu.ranOp_mul_domOp_eq
    ⟨inferInstance, hc, hproj, hsmu.mul_domOp_mul_ranOp_mul⟩,
   fun ⟨hp, hc, hproj, hmul⟩ ↦ let _ := hc.toIsCatSemigroup
    ⟨‹_›, { toIsPrecatSemigroup := hp, ranOp_mul_domOp_eq := ranOp_mul_domOp_eq_iff.mpr ⟨hc, hproj⟩
            mul_domOp_mul_ranOp_mul := hmul }⟩⟩
private def projDomEqRanEq : BiunaryEquation 2 :=
  ⟨.dom (.mul (.dom (.var 0)) (.dom (.var 1))), .ran (.mul (.dom (.var 0)) (.dom (.var 1)))⟩
private def strongMatchProdEq : BiunaryEquation 2 :=
  ⟨.mul (.mul (.mul (.var 0) (.dom (.var 1))) (.ran (.var 0))) (.var 1), .mul (.var 0) (.var 1)⟩
/-- The finitely based variety of cat-semigroups satisfying the strong match-up conditions. -/
def strongMatchUpCatVariety : BiunaryVariety := mkVariety (precatLawList ++
  [⟨2, leftCongEq⟩, ⟨2, rightCongEq⟩, ⟨2, projDomEqRanEq⟩, ⟨2, strongMatchProdEq⟩])
/-- `strongMatchUpCatVariety` is finitely based. -/
theorem isFinitelyBased_strongMatchUpCatVariety : strongMatchUpCatVariety.IsFinitelyBased :=
  isFinitelyBased_mkVariety _
/-- Membership in `strongMatchUpCatVariety` characterizes cat-semigroups with strong match-up. -/
@[grind =] theorem mem_strongMatchUpCatVariety_iff {S : Type u} [BiunarySemigroup S] :
    strongMatchUpCatVariety.Mem S ↔ IsCatSemigroup S ∧ IsStrongMatchUp S := by
  rw [strongMatchUpCatVariety, mem_var4_iff, isCatSemigroup_and_isStrongMatchUp_iff,
    isCongruence_iff, isLeftCongruence_iff, isRightCongruence_iff]
  exact ⟨fun ⟨hp, hlc, hrc, hpr, hmp⟩ ↦
      ⟨hp, ⟨⟨hp, hlc⟩, hp, hrc⟩, forall_projections_domOp_mul_eq_ranOp_iff.mpr hpr, hmp⟩,
    fun ⟨hp, ⟨⟨_, hlc⟩, _, hrc⟩, hproj, hmul⟩ ↦
      ⟨hp, hlc, hrc, forall_projections_domOp_mul_eq_ranOp_iff.mp hproj, hmul⟩⟩
/-- Every localisable semigroup satisfies the strong match-up conditions. -/
instance (priority := 100) IsLocalisable.toIsStrongMatchUp
    {S : Type u} [BiunarySemigroup S] [IsLocalisable S] : IsStrongMatchUp S := by
  refine (isCatSemigroup_and_isStrongMatchUp_iff.mpr ⟨inferInstance, inferInstance,
    fun e he f hf ↦ by rw [domOp_mul_of_mem_projections he hf, ranOp_mul_of_mem_projections he hf],
    fun x y ↦ ?_⟩).2
  have hp : IsIdempotentElem (ranOp x * domOp y) := isIdempotentElem_of_mem_projections
    (mul_mem_projections (ranOp_mem_projections x) (domOp_mem_projections y))
  calc x * domOp y * ranOp x * y
      = (x * ranOp x) * domOp y * ranOp x * (domOp y * y) := by rw [mul_ranOp_self, domOp_mul_self]
    _ = x * ((ranOp x * domOp y) * (ranOp x * domOp y)) * y := by simp only [mul_assoc]
    _ = (x * ranOp x) * (domOp y * y) := by rw [hp.eq]; simp only [mul_assoc]
    _ = x * y := by rw [mul_ranOp_self, domOp_mul_self]

/-- Transformation $e : \mathrm{Fin}\,3 \to \mathrm{Fin}\,3$ sending `0 ↦ 0, 1 ↦ 2, 2 ↦ 2`. -/
def strongNotLocMapE : Fin 3 → Fin 3 | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2
/-- Constant transformation $f : \mathrm{Fin}\,3 \to \mathrm{Fin}\,3$ sending all inputs to `1`. -/
def strongNotLocMapF : Fin 3 → Fin 3 := fun _ ↦ 1
/-- Constant transformation $a : \mathrm{Fin}\,3 \to \mathrm{Fin}\,3$ sending all inputs to `2`. -/
def strongNotLocMapA : Fin 3 → Fin 3 := fun _ ↦ 2
/-- The 3-element subset $\{e, f, a\} \subseteq (\mathrm{Fin}\,3 \to \mathrm{Fin}\,3)$. -/
def strongNotLocMapSet : Set (Fin 3 → Fin 3) :=
  {strongNotLocMapE, strongNotLocMapF, strongNotLocMapA}
theorem strongNotLocMapSet_def :
    strongNotLocMapSet = {strongNotLocMapE, strongNotLocMapF, strongNotLocMapA} := by rfl
/-- Complete 9-entry left-to-right composition table on `strongNotLocMapSet`. -/
theorem strongNotLocMap_comp_table :
    let e := strongNotLocMapE; let f := strongNotLocMapF; let a := strongNotLocMapA
    (fun u ↦ e (e u)) = e ∧ (fun u ↦ f (e u)) = f ∧ (fun u ↦ a (e u)) = a ∧
    (fun u ↦ e (f u)) = a ∧ (fun u ↦ f (f u)) = f ∧ (fun u ↦ a (f u)) = a ∧
    (fun u ↦ e (a u)) = a ∧ (fun u ↦ f (a u)) = f ∧ (fun u ↦ a (a u)) = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
/-- `strongNotLocMapSet` is closed under left-to-right transformation composition. -/
theorem strongNotLocMapSet_comp_mem {g h : Fin 3 → Fin 3} (hg : g ∈ strongNotLocMapSet)
    (hh : h ∈ strongNotLocMapSet) : (fun u ↦ h (g u)) ∈ strongNotLocMapSet := by
  rcases hg with rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl <;>
    simp [strongNotLocMapSet, strongNotLocMap_comp_table]
/-- The 3-element transformation band $\{e, f, a\} \subseteq (\mathrm{Fin}\,3 \to \mathrm{Fin}\,3)$
under `(g * h) u = h (g u)`, with $D(a) = R(a) = e$, $D(e) = R(e) = e$, and $D(f) = R(f) = f$. -/
@[ext] structure StrongNotLocCarrier where
  /-- Underlying transformation `Fin 3 → Fin 3`. -/
  toFun : Fin 3 → Fin 3
  /-- Proof that `toFun` belongs to `{e, f, a}`. -/
  mem_carrier : toFun ∈ strongNotLocMapSet
namespace StrongNotLocCarrier
/-- Element $e = (0 \mapsto 0, 1 \mapsto 2, 2 \mapsto 2)$ of `StrongNotLocCarrier`. -/
def e : StrongNotLocCarrier := ⟨strongNotLocMapE, Or.inl rfl⟩
/-- Element $f = (0 \mapsto 1, 1 \mapsto 1, 2 \mapsto 1)$ of `StrongNotLocCarrier`. -/
def f : StrongNotLocCarrier := ⟨strongNotLocMapF, Or.inr (Or.inl rfl)⟩
/-- Element $a = (0 \mapsto 2, 1 \mapsto 2, 2 \mapsto 2)$ of `StrongNotLocCarrier`. -/
def a : StrongNotLocCarrier := ⟨strongNotLocMapA, Or.inr (Or.inr rfl)⟩
/-- Every element of `StrongNotLocCarrier` is `e`, `f`, or `a`. -/
theorem eq_e_or_f_or_a (s : StrongNotLocCarrier) : s = e ∨ s = f ∨ s = a := by
  rcases s with ⟨_, rfl | rfl | rfl⟩ <;> simp [e, f, a]
/-- Biunary semigroup structure on `StrongNotLocCarrier`. -/
instance instBiunarySemigroup : BiunarySemigroup StrongNotLocCarrier where
  mul g h := ⟨fun u ↦ h.toFun (g.toFun u), strongNotLocMapSet_comp_mem g.2 h.2⟩
  mul_assoc _ _ _ := rfl
  domOp s := if s.toFun 0 = 2 then e else s
  ranOp s := if s.toFun 0 = 2 then e else s
/-- `StrongNotLocCarrier` has at least two distinct elements. -/
instance instNontrivial : Nontrivial StrongNotLocCarrier := ⟨e, f, fun h ↦ by
  have h0 : strongNotLocMapE 0 = strongNotLocMapF 0 := congrArg (·.toFun 0) h; revert h0; decide⟩
@[simp, grind =] theorem mul_toFun (g h : StrongNotLocCarrier) (u : Fin 3) :
    (g * h).toFun u = h.toFun (g.toFun u) := by rfl
@[simp, grind =] theorem domOp_e : domOp e = e := by rfl
@[simp, grind =] theorem ranOp_e : ranOp e = e := by rfl
@[simp, grind =] theorem domOp_f : domOp f = f := by rfl
@[simp, grind =] theorem ranOp_f : ranOp f = f := by rfl
@[simp, grind =] theorem domOp_a : domOp a = e := by rfl
@[simp, grind =] theorem ranOp_a : ranOp a = e := by rfl
private theorem ext3 {g h : StrongNotLocCarrier} (h0 : g.toFun 0 = h.toFun 0)
    (h1 : g.toFun 1 = h.toFun 1) (h2 : g.toFun 2 = h.toFun 2) : g = h :=
  StrongNotLocCarrier.ext <| funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
@[simp, grind =] theorem e_mul_e : e * e = e := ext3 rfl rfl rfl
@[simp, grind =] theorem e_mul_f : e * f = f := ext3 rfl rfl rfl
@[simp, grind =] theorem e_mul_a : e * a = a := ext3 rfl rfl rfl
@[simp, grind =] theorem f_mul_e : f * e = a := ext3 rfl rfl rfl
@[simp, grind =] theorem f_mul_f : f * f = f := ext3 rfl rfl rfl
@[simp, grind =] theorem f_mul_a : f * a = a := ext3 rfl rfl rfl
@[simp, grind =] theorem a_mul_e : a * e = a := ext3 rfl rfl rfl
@[simp, grind =] theorem a_mul_f : a * f = f := ext3 rfl rfl rfl
@[simp, grind =] theorem a_mul_a : a * a = a := ext3 rfl rfl rfl
/-- Every element of `StrongNotLocCarrier` is idempotent. -/
theorem mul_self (s : StrongNotLocCarrier) : s * s = s := by
  rcases eq_e_or_f_or_a s with rfl | rfl | rfl <;> simp
/-- `StrongNotLocCarrier` is a precat-semigroup. -/
instance instIsPrecatSemigroup : IsPrecatSemigroup StrongNotLocCarrier := by
  constructor <;> intro s <;> rcases eq_e_or_f_or_a s with rfl | rfl | rfl <;> simp
/-- `StrongNotLocCarrier` satisfies the left and right congruence conditions. -/
instance instIsCongruence : IsCongruence StrongNotLocCarrier := by
  refine { domOp_mul_eq_domOp_mul_domOp := ?_, ranOp_mul_eq_ranOp_ranOp_mul := ?_ } <;>
    intro s t <;> rcases eq_e_or_f_or_a s with rfl | rfl | rfl <;>
    rcases eq_e_or_f_or_a t with rfl | rfl | rfl <;> simp
/-- `StrongNotLocCarrier` is a cat-semigroup. -/
instance instIsCatSemigroup : IsCatSemigroup StrongNotLocCarrier := inferInstance
/-- `StrongNotLocCarrier` satisfies the strong match-up conditions. -/
instance instIsStrongMatchUp : IsStrongMatchUp StrongNotLocCarrier :=
  (isCatSemigroup_and_isStrongMatchUp_iff.mpr ⟨inferInstance, inferInstance,
    forall_projections_domOp_mul_eq_ranOp_iff.mpr fun s t ↦ by
      rcases eq_e_or_f_or_a s with rfl | rfl | rfl <;>
        rcases eq_e_or_f_or_a t with rfl | rfl | rfl <;> simp,
    fun s t ↦ by rcases eq_e_or_f_or_a s with rfl | rfl | rfl <;>
        rcases eq_e_or_f_or_a t with rfl | rfl | rfl <;> simp⟩).2
end StrongNotLocCarrier
/-- `projections StrongNotLocCarrier` (`{e, f}`) fails closure under `*` since `f * e = a`. -/
theorem not_isProjectionBand_strongNotLocCarrier : ¬ IsProjectionBand StrongNotLocCarrier := by
  intro hband
  have hfe : StrongNotLocCarrier.f * StrongNotLocCarrier.e ∈ projections StrongNotLocCarrier :=
    hband.mul_mem_projections ⟨StrongNotLocCarrier.f, by rfl⟩ ⟨StrongNotLocCarrier.e, by rfl⟩
  rw [StrongNotLocCarrier.f_mul_e, mem_projections_iff_domOp_eq, StrongNotLocCarrier.domOp_a] at hfe
  have h0 : strongNotLocMapE 0 = strongNotLocMapA 0 := congrArg (·.toFun 0) hfe; revert h0; decide
/-- `StrongNotLocCarrier` is a non-localisable cat-semigroup satisfying strong match-up. -/
theorem not_isLocalisable_strongNotLocCarrier : ¬ IsLocalisable StrongNotLocCarrier :=
  fun _ ↦ not_isProjectionBand_strongNotLocCarrier inferInstance

/-! ### 6. Semi-Localisable Semigroups and Three-Way Equivalence for Localisability -/
/-- Every left semi-localisable semigroup satisfies the weak congruence conditions. -/
instance (priority := 100) IsLeftSemiLocalisable.toIsWeakCongruence
    {S : Type u} [BiunarySemigroup S] [IsLeftSemiLocalisable S] : IsWeakCongruence S := {}
/-- Every left semi-localisable semigroup is a cat-semigroup. -/
instance (priority := 100) IsLeftSemiLocalisable.toIsCatSemigroup
    {S : Type u} [BiunarySemigroup S] [IsLeftSemiLocalisable S] : IsCatSemigroup S := inferInstance
/-- Every left semi-localisable semigroup satisfies the left match-up condition. -/
instance (priority := 100) IsLeftSemiLocalisable.toIsLeftMatchUp
    {S : Type u} [BiunarySemigroup S] [IsLeftSemiLocalisable S] : IsLeftMatchUp S where
  ranOp_mul_domOp_eq_domOp s t := by
    have hse : ranOp (s * domOp t) = ranOp (s * domOp t) * domOp t :=
      (ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul s (domOp t)).trans <| by
        rw [domOp_domOp, ranOp_mul_of_mem_projections (ranOp_mem_projections _)
          (domOp_mem_projections _)]
    rw [domOp_mul_eq_domOp_mul_domOp, ← hse, domOp_ranOp]
/-- Every right semi-localisable semigroup satisfies the weak congruence conditions. -/
instance (priority := 100) IsRightSemiLocalisable.toIsWeakCongruence
    {S : Type u} [BiunarySemigroup S] [IsRightSemiLocalisable S] : IsWeakCongruence S := {}
/-- Every right semi-localisable semigroup is a cat-semigroup. -/
instance (priority := 100) IsRightSemiLocalisable.toIsCatSemigroup
    {S : Type u} [BiunarySemigroup S] [IsRightSemiLocalisable S] : IsCatSemigroup S := inferInstance
/-- Every right semi-localisable semigroup satisfies the right match-up condition. -/
instance (priority := 100) IsRightSemiLocalisable.toIsRightMatchUp
    {S : Type u} [BiunarySemigroup S] [IsRightSemiLocalisable S] : IsRightMatchUp S where
  domOp_ranOp_mul_eq_ranOp s t := by
    have hes : domOp (ranOp s * t) = ranOp s * domOp (ranOp s * t) :=
      (domOp_mul_eq_domOp_mul_domOp_ranOp_mul (ranOp s) t).trans <| by
        rw [ranOp_ranOp, domOp_mul_of_mem_projections (ranOp_mem_projections _)
          (domOp_mem_projections _)]
    rw [ranOp_mul_eq_ranOp_ranOp_mul, ← hes, ranOp_domOp]
/-- Cat-semigroups satisfying left match-up with a band of projections are precisely the left
semi-localisable semigroups. -/
theorem isCatSemigroup_and_isLeftMatchUp_and_isProjectionBand_iff
    {S : Type u} [BiunarySemigroup S] :
    (IsCatSemigroup S ∧ IsLeftMatchUp S ∧ IsProjectionBand S) ↔ IsLeftSemiLocalisable S :=
  ⟨fun ⟨hcat, hlmu, hb⟩ ↦
    let ⟨_, hlc, hrwc, _⟩ := isCatSemigroup_and_isLeftMatchUp_iff.mp ⟨hcat, hlmu⟩
    isLeftSemiLocalisable_iff.mpr ⟨hlc, hrwc, hb⟩,
   fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩⟩
/-- Cat-semigroups satisfying right match-up with a band of projections are precisely the right
semi-localisable semigroups. -/
theorem isCatSemigroup_and_isRightMatchUp_and_isProjectionBand_iff
    {S : Type u} [BiunarySemigroup S] :
    (IsCatSemigroup S ∧ IsRightMatchUp S ∧ IsProjectionBand S) ↔ IsRightSemiLocalisable S :=
  ⟨fun ⟨hcat, hrmu, hb⟩ ↦
    let ⟨_, hrc, hlwc, _⟩ := isCatSemigroup_and_isRightMatchUp_iff.mp ⟨hcat, hrmu⟩
    isRightSemiLocalisable_iff.mpr ⟨hrc, hlwc, hb⟩,
   fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩⟩
private def projBandEq : BiunaryEquation 2 :=
  ⟨.dom (.mul (.dom (.var 0)) (.dom (.var 1))), .mul (.dom (.var 0)) (.dom (.var 1))⟩
/-- The finitely based variety of left semi-localisable semigroups. -/
def leftSemiLocalisableVariety : BiunaryVariety :=
  mkVariety (precatLawList ++ [⟨2, leftCongEq⟩, ⟨2, rightWeakCongEq⟩, ⟨2, projBandEq⟩])
/-- `leftSemiLocalisableVariety` is finitely based. -/
theorem isFinitelyBased_leftSemiLocalisableVariety : leftSemiLocalisableVariety.IsFinitelyBased :=
  isFinitelyBased_mkVariety _
/-- Membership in `leftSemiLocalisableVariety` characterizes left semi-localisable semigroups. -/
@[grind =] theorem mem_leftSemiLocalisableVariety_iff {S : Type u} [BiunarySemigroup S] :
    leftSemiLocalisableVariety.Mem S ↔ IsLeftSemiLocalisable S := by
  rw [leftSemiLocalisableVariety, mem_var3_iff, isLeftSemiLocalisable_iff, isLeftCongruence_iff,
    isRightWeakCongruence_iff]
  exact ⟨fun ⟨hp, hlc, hrwc, hb⟩ ↦
      ⟨⟨hp, hlc⟩, ⟨hp, hrwc⟩, isProjectionBand_iff_domOp_mul_domOp.mpr hb⟩,
    fun ⟨⟨hp, hlc⟩, ⟨_, hrwc⟩, hb⟩ ↦ ⟨hp, hlc, hrwc, isProjectionBand_iff_domOp_mul_domOp.mp hb⟩⟩
/-- The finitely based variety of right semi-localisable semigroups. -/
def rightSemiLocalisableVariety : BiunaryVariety :=
  mkVariety (precatLawList ++ [⟨2, rightCongEq⟩, ⟨2, leftWeakCongEq⟩, ⟨2, projBandEq⟩])
/-- `rightSemiLocalisableVariety` is finitely based. -/
theorem isFinitelyBased_rightSemiLocalisableVariety : rightSemiLocalisableVariety.IsFinitelyBased :=
  isFinitelyBased_mkVariety _
/-- Membership in `rightSemiLocalisableVariety` characterizes right semi-localisable semigroups. -/
@[grind =] theorem mem_rightSemiLocalisableVariety_iff {S : Type u} [BiunarySemigroup S] :
    rightSemiLocalisableVariety.Mem S ↔ IsRightSemiLocalisable S := by
  rw [rightSemiLocalisableVariety, mem_var3_iff, isRightSemiLocalisable_iff, isRightCongruence_iff,
    isLeftWeakCongruence_iff]
  exact ⟨fun ⟨hp, hrc, hlwc, hb⟩ ↦
      ⟨⟨hp, hrc⟩, ⟨hp, hlwc⟩, isProjectionBand_iff_domOp_mul_domOp.mpr hb⟩,
    fun ⟨⟨hp, hrc⟩, ⟨_, hlwc⟩, hb⟩ ↦ ⟨hp, hrc, hlwc, isProjectionBand_iff_domOp_mul_domOp.mp hb⟩⟩
section LocalisableThreeWay
variable {S : Type u} [BiunarySemigroup S] [IsCatSemigroup S]
theorem isLocalisable_iff_isMatchUp_and_isProjectionBand :
    IsLocalisable S ↔ IsMatchUp S ∧ IsProjectionBand S :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hmu, hb⟩ ↦
    isLocalisable_iff_congruence_and_projectionBand.mpr
      ⟨(isCatSemigroup_and_isMatchUp_iff.mp ⟨‹_›, hmu⟩).2.1, hb⟩⟩
theorem isLocalisable_iff_isStrongMatchUp_and_isProjectionBand :
    IsLocalisable S ↔ IsStrongMatchUp S ∧ IsProjectionBand S :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, hb⟩ ↦
    isLocalisable_iff_isMatchUp_and_isProjectionBand.mpr ⟨inferInstance, hb⟩⟩
theorem isStrongMatchUp_and_isProjectionBand_iff_isMatchUp :
    (IsStrongMatchUp S ∧ IsProjectionBand S) ↔ (IsMatchUp S ∧ IsProjectionBand S) :=
  isLocalisable_iff_isStrongMatchUp_and_isProjectionBand.symm.trans
    isLocalisable_iff_isMatchUp_and_isProjectionBand
/-- Three-way equivalence characterizing localisable cat-semigroups. -/
theorem isLocalisable_tfae : List.TFAE [IsLocalisable S, IsStrongMatchUp S ∧ IsProjectionBand S,
    IsMatchUp S ∧ IsProjectionBand S] := by
  refine List.tfae_of_forall (b := IsLocalisable S) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact isLocalisable_iff_isStrongMatchUp_and_isProjectionBand.symm
  · exact isLocalisable_iff_isMatchUp_and_isProjectionBand.symm
end LocalisableThreeWay
/-! ### 7. D-Ample Semigroups and Left Restriction Semigroups with Range -/

/-- In any D-ample precat-semigroup, the projections `projections S` form a band. -/
instance (priority := 100) IsDAmple.toIsProjectionBand
    {S : Type u} [BiunarySemigroup S] [IsDAmple S] : IsProjectionBand S where
  mul_mem_projections {e f} he hf := by
    rw [mem_projections_iff_domOp_eq]; symm
    calc e * f = e * domOp f := by rw [domOp_eq_self_of_mem_projections hf]
      _ = domOp (e * f) * domOp e := by rw [mul_domOp_eq, domOp_eq_self_of_mem_projections he]
      _ = domOp (domOp (e * f) * e) * domOp (e * f) := mul_domOp_eq (domOp (e * f)) e
      _ = domOp (e * domOp f) * domOp (e * f) := by rw [← mul_domOp_eq e f]
      _ = domOp (e * f) := by rw [domOp_eq_self_of_mem_projections hf, domOp_mul_domOp_self]
/-- Every left restriction semigroup with range satisfies the right weak congruence condition. -/
instance (priority := 100) IsLeftRestrictionWithRange.toIsRightWeakCongruence
    {S : Type u} [BiunarySemigroup S] [IsLeftRestrictionWithRange S] :
    IsRightWeakCongruence S where
  ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul s t := by
    have h1 : ∀ u v : S, (⟨ranOp (u * v), ranOp_mem_projections _⟩ : projections S) ≤
        ⟨ranOp (ranOp u * v), ranOp_mem_projections _⟩ := fun u v ↦ ranOp_le_of_mul_eq_self <| by
      calc u * v * ranOp (ranOp u * v)
          = (u * ranOp u) * v * ranOp (ranOp u * v) := by rw [mul_ranOp_self]
        _ = u * (ranOp u * v * ranOp (ranOp u * v)) := by simp only [mul_assoc]
        _ = u * v := by rw [mul_ranOp_self, ← mul_assoc, mul_ranOp_self]
    have h2 : s * domOp t = s * domOp (t * ranOp (s * t)) := by
      calc s * domOp t = domOp (s * t) * s := mul_domOp_eq s t
        _ = domOp (s * (t * ranOp (s * t))) * s := by rw [← mul_assoc s t, mul_ranOp_self (s * t)]
        _ = s * domOp (t * ranOp (s * t)) := (mul_domOp_eq s (t * ranOp (s * t))).symm
    have h3 : (s * domOp t) * domOp (t * ranOp (s * t)) = s * domOp t := by
      rw [mul_assoc, IsLeftRestriction.domOp_mul_comm, domOp_mul_mul_domOp, ← h2]
    have hle_dom : ranOp (s * domOp t) = ranOp (s * domOp t) * domOp (t * ranOp (s * t)) :=
      projections_le_iff.mp (ranOp_le_of_mul_eq_self (e := ⟨_, domOp_mem_projections _⟩) h3)
    have hle1 : (⟨ranOp (ranOp (s * domOp t) * t), ranOp_mem_projections _⟩ : projections S) ≤
        ⟨ranOp (s * t), ranOp_mem_projections _⟩ := ranOp_le_of_mul_eq_self <| by
      calc (ranOp (s * domOp t) * t) * ranOp (s * t)
          = ranOp (s * domOp t) * (t * domOp (ranOp (s * t))) := by rw [mul_assoc, domOp_ranOp]
        _ = (ranOp (s * domOp t) * domOp (t * ranOp (s * t))) * t := by
              rw [mul_domOp_eq t (ranOp (s * t)), ← mul_assoc]
        _ = ranOp (s * domOp t) * t := by rw [← hle_dom]
    have hle2 : (⟨ranOp (s * t), ranOp_mem_projections _⟩ : projections S) ≤
        ⟨ranOp (ranOp (s * domOp t) * t), ranOp_mem_projections _⟩ := by
      have hst : (s * domOp t) * t = s * t := by rw [mul_assoc, domOp_mul_self]
      simpa [hst] using h1 (s * domOp t) t
    exact (congrArg Subtype.val (le_antisymm hle1 hle2)).symm
/-- Every left restriction semigroup with range is left semi-localisable. -/
instance (priority := 100) IsLeftRestrictionWithRange.toIsLeftSemiLocalisable
    {S : Type u} [BiunarySemigroup S] [IsLeftRestrictionWithRange S] : IsLeftSemiLocalisable S := {}
/-- Left restriction semigroups with range are precisely the left semi-localisable, D-ample
semigroups whose projections form a semilattice. -/
theorem isLeftRestrictionWithRange_iff_leftSemiLocalisable_and_dAmple
    {S : Type u} [BiunarySemigroup S] : IsLeftRestrictionWithRange S ↔
      IsLeftSemiLocalisable S ∧ IsDAmple S ∧ IsProjectionSemilattice S := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩, fun ⟨hlsl, hda, hps⟩ ↦
    isLeftRestrictionWithRange_iff.mpr ⟨hlsl.toIsPrecatSemigroup,
      { domOp_mul_self := domOp_mul_self, domOp_mul_comm := hps.domOp_mul_comm
        domOp_domOp_mul := fun x y ↦
          (domOp_mul_eq_domOp_mul_domOp (domOp x) y).trans (domOp_domOp_mul_domOp x y)
        mul_domOp_eq := hda.mul_domOp_eq }, fun x y ↦ ?_⟩⟩
  calc ranOp (x * y) * ranOp y = ranOp (ranOp (x * y * domOp (ranOp y)) * ranOp y) := by
          rw [← ranOp_ranOp_mul_ranOp, domOp_ranOp, mul_assoc, mul_ranOp_self]
    _ = ranOp (x * y) := by rw [← ranOp_mul_eq_ranOp_ranOp_mul_domOp_mul, mul_assoc, mul_ranOp_self]

/-! ### 8. Canonical Models: $Rel(X)$, $I(X)$, and Demonic Relations $Rel^d(X)$ -/
/-- The biunary semigroup $Rel(X)$ of binary relations on `X` (`SetRel X X`) under angelic
left-to-right relational composition `SetRel.comp`, with domain and range identity relations. -/
@[ext] structure RelBiunary (X : Type u) where
  /-- Underlying binary relation `SetRel X X`. -/
  toSetRel : SetRel X X
namespace RelBiunary
variable {X : Type u}
/-- Biunary semigroup structure on `RelBiunary X` ($Rel(X)$). -/
instance instBiunarySemigroup : BiunarySemigroup (RelBiunary X) where
  mul ρ τ := ⟨ρ.toSetRel.comp τ.toSetRel⟩
  mul_assoc ρ τ υ := congrArg RelBiunary.mk (SetRel.comp_assoc ρ.toSetRel τ.toSetRel υ.toSetRel)
  domOp ρ := ⟨{p : X × X | p.1 = p.2 ∧ p.1 ∈ ρ.toSetRel.dom}⟩
  ranOp ρ := ⟨{p : X × X | p.1 = p.2 ∧ p.1 ∈ ρ.toSetRel.cod}⟩
theorem mul_toSetRel (ρ τ : RelBiunary X) : (ρ * τ).toSetRel = ρ.toSetRel.comp τ.toSetRel := by rfl
theorem domOp_toSetRel (ρ : RelBiunary X) :
    (domOp ρ).toSetRel = {p : X × X | p.1 = p.2 ∧ p.1 ∈ ρ.toSetRel.dom} := by rfl
theorem ranOp_toSetRel (ρ : RelBiunary X) :
    (ranOp ρ).toSetRel = {p : X × X | p.1 = p.2 ∧ p.1 ∈ ρ.toSetRel.cod} := by rfl
@[simp, grind =] theorem mem_mul_toSetRel {ρ τ : RelBiunary X} {x z : X} :
    (x, z) ∈ (ρ * τ).toSetRel ↔ ∃ y : X, (x, y) ∈ ρ.toSetRel ∧ (y, z) ∈ τ.toSetRel := by rfl
@[simp, grind =] theorem mem_domOp_toSetRel {ρ : RelBiunary X} {x y : X} :
    (x, y) ∈ (domOp ρ).toSetRel ↔ x = y ∧ ∃ z : X, (x, z) ∈ ρ.toSetRel := by rfl
@[simp, grind =] theorem mem_ranOp_toSetRel {ρ : RelBiunary X} {x y : X} :
    (x, y) ∈ (ranOp ρ).toSetRel ↔ x = y ∧ ∃ z : X, (z, x) ∈ ρ.toSetRel := by rfl
/-- `RelBiunary X` is nontrivial whenever `X` is nonempty. -/
instance instNontrivial [Nonempty X] : Nontrivial (RelBiunary X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; refine ⟨⟨∅⟩, ⟨SetRel.id⟩, fun h ↦ ?_⟩
  have hx : (x₀, x₀) ∈ ({ toSetRel := ∅ } : RelBiunary X).toSetRel := by rw [h]; exact rfl
  exact hx
/-- `RelBiunary X` ($Rel(X)$) is an Ehresmann semigroup. -/
instance instIsEhresmann : IsEhresmann (RelBiunary X) := by
  refine { domOp_mul_self := ?_, domOp_mul_eq_domOp_mul_domOp := ?_, domOp_mul_domOp := ?_,
           mul_ranOp_self := ?_, ranOp_mul_eq_ranOp_ranOp_mul := ?_, ranOp_mul_ranOp := ?_,
           ranOp_domOp := ?_, domOp_ranOp := ?_, domOp_mul_comm := ?_ } <;>
    intros <;> ext ⟨x, y⟩ <;>
    simp only [mem_mul_toSetRel, mem_domOp_toSetRel, mem_ranOp_toSetRel] <;> grind
/-- `RelBiunary X` ($Rel(X)$) is a DRC-semigroup. -/
instance instIsDRCSemigroup : IsDRCSemigroup (RelBiunary X) := inferInstance
end RelBiunary

/-- The biunary semigroup $I(X)$ of partial bijections on `X` (`X ≃. X`) under left-to-right
composition `PEquiv.trans`, with inverse-semigroup domain $f f^{-1}$ and range $f^{-1} f$. -/
@[ext] structure PartialBijBiunary (X : Type u) where
  /-- Underlying partial equivalence `X ≃. X`. -/
  toPEquiv : X ≃. X
namespace PartialBijBiunary
variable {X : Type u}
/-- Biunary semigroup structure on `PartialBijBiunary X` ($I(X)$). -/
instance instBiunarySemigroup : BiunarySemigroup (PartialBijBiunary X) where
  mul f g := ⟨f.toPEquiv.trans g.toPEquiv⟩
  mul_assoc f g h := congrArg PartialBijBiunary.mk (PEquiv.trans_assoc f.toPEquiv g.toPEquiv
    h.toPEquiv)
  domOp f := ⟨f.toPEquiv.trans f.toPEquiv.symm⟩
  ranOp f := ⟨f.toPEquiv.symm.trans f.toPEquiv⟩
@[simp, grind =] theorem mul_toPEquiv (f g : PartialBijBiunary X) :
    (f * g).toPEquiv = f.toPEquiv.trans g.toPEquiv := by rfl
@[simp, grind =] theorem domOp_toPEquiv (f : PartialBijBiunary X) :
    (domOp f).toPEquiv = f.toPEquiv.trans f.toPEquiv.symm := by rfl
@[simp, grind =] theorem ranOp_toPEquiv (f : PartialBijBiunary X) :
    (ranOp f).toPEquiv = f.toPEquiv.symm.trans f.toPEquiv := by rfl
private theorem ext_some {f g : PartialBijBiunary X}
    (h : ∀ x y : X, f.toPEquiv x = some y ↔ g.toPEquiv x = some y) : f = g := by
  ext x y; exact h x y
private theorem mul_eq_some_iff (f g : PartialBijBiunary X) (x z : X) :
    (f * g).toPEquiv x = some z ↔ ∃ y : X, f.toPEquiv x = some y ∧ g.toPEquiv y = some z :=
  PEquiv.trans_eq_some f.toPEquiv g.toPEquiv x z
private theorem domOp_eq_some_iff (f : PartialBijBiunary X) (x y : X) :
    (domOp f).toPEquiv x = some y ↔ x = y ∧ ∃ z : X, f.toPEquiv x = some z := by
  rw [domOp_toPEquiv, PEquiv.trans_eq_some]
  exact ⟨fun ⟨z, hxz, hzy⟩ ↦ ⟨f.toPEquiv.inj hxz ((f.toPEquiv.eq_some_iff).mp hzy), z, hxz⟩,
    fun ⟨rfl, z, hxz⟩ ↦ ⟨z, hxz, (f.toPEquiv.eq_some_iff).mpr hxz⟩⟩
private theorem ranOp_eq_some_iff (f : PartialBijBiunary X) (y z : X) :
    (ranOp f).toPEquiv y = some z ↔ y = z ∧ ∃ x : X, f.toPEquiv x = some y := by
  rw [ranOp_toPEquiv, PEquiv.trans_eq_some]
  refine ⟨fun ⟨x, hyx, hxz⟩ ↦ ?_, fun ⟨rfl, x, hxy⟩ ↦ ⟨x, (f.toPEquiv.eq_some_iff).mpr hxy, hxy⟩⟩
  have hxy : f.toPEquiv x = some y := (f.toPEquiv.eq_some_iff).mp hyx
  exact ⟨Option.some.inj (hxy.symm.trans hxz), x, hxy⟩
/-- `PartialBijBiunary X` is nontrivial whenever `X` is nonempty. -/
instance instNontrivial [Nonempty X] : Nontrivial (PartialBijBiunary X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; refine ⟨⟨⊥⟩, ⟨PEquiv.refl X⟩, fun h ↦ ?_⟩
  have hx := congrArg (fun f : PartialBijBiunary X ↦ f.toPEquiv x₀) h; simp at hx
/-- `PartialBijBiunary X` ($I(X)$) is an Ehresmann semigroup. -/
instance instIsEhresmann : IsEhresmann (PartialBijBiunary X) := by
  refine { domOp_mul_self := ?_, domOp_mul_eq_domOp_mul_domOp := ?_, domOp_mul_domOp := ?_,
           mul_ranOp_self := ?_, ranOp_mul_eq_ranOp_ranOp_mul := ?_, ranOp_mul_ranOp := ?_,
           ranOp_domOp := ?_, domOp_ranOp := ?_, domOp_mul_comm := ?_ } <;>
    intros <;> refine ext_some fun _ _ ↦ ?_ <;>
    simp only [mul_eq_some_iff, domOp_eq_some_iff, ranOp_eq_some_iff] <;> grind
/-- `PartialBijBiunary X` ($I(X)$) is a left restriction semigroup with range. -/
instance instIsLeftRestrictionWithRange : IsLeftRestrictionWithRange (PartialBijBiunary X) where
  toIsPrecatSemigroup := inferInstance
  domOp_mul_comm := IsEhresmann.domOp_mul_comm
  domOp_domOp_mul f g := (IsLocalisable.domOp_mul_domOp f g).symm
  mul_domOp_eq f g := ext_some fun x z ↦ by simp only [mul_eq_some_iff, domOp_eq_some_iff]; grind
  ranOp_mul_mul_ranOp f g := by rw [IsLocalisable.ranOp_mul_ranOp, mul_assoc, mul_ranOp_self]
end PartialBijBiunary
/-- The 4-element `Subsemigroup` $\{a, g, e, 1\} \subseteq I(\mathrm{Fin}\,4)$ inside
`PartialBijBiunary (Fin 4)`. -/
def catQvSubsemigroup : Subsemigroup (PartialBijBiunary (Fin 4)) :=
  ⟨{f | f.toPEquiv ∈ catQvPEquivSet}, fun hf hg ↦ catQvPEquivSet_trans_mem hf hg⟩
/-- Multiplicative isomorphism identifying `CatQvCarrier` with `catQvSubsemigroup`. -/
def catQvMulEquiv : CatQvCarrier ≃* ↥catQvSubsemigroup :=
  ⟨⟨fun s ↦ ⟨⟨s.toPEquiv⟩, s.mem_carrier⟩, fun s ↦ ⟨s.1.toPEquiv, s.2⟩,
    fun _ ↦ CatQvCarrier.ext rfl, fun _ ↦ Subtype.ext (by ext x; rfl)⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem catQvMulEquiv_apply_toPEquiv (s : CatQvCarrier) :
    (catQvMulEquiv s).1.toPEquiv = s.toPEquiv := by rfl
@[simp, grind =] theorem catQvMulEquiv_symm_apply_toPEquiv (s : ↥catQvSubsemigroup) :
    (catQvMulEquiv.symm s).toPEquiv = s.1.toPEquiv := by rfl

/-- The biunary semigroup $Rel^d(X)$ of binary relations on `X` (`SetRel X X`) equipped with domain,
range, and demonic composition $\rho \circledast \tau =
\{(x, y) \in \rho \circ \tau \mid x \in \mathrm{core}_\rho(\mathrm{dom}(\tau))\}$. -/
@[ext] structure DemonicRelBiunary (X : Type u) where
  /-- Underlying binary relation `SetRel X X`. -/
  toSetRel : SetRel X X
namespace DemonicRelBiunary
variable {X : Type u}
/-- Biunary semigroup structure on `DemonicRelBiunary X` ($Rel^d(X)$) under demonic composition. -/
instance instBiunarySemigroup : BiunarySemigroup (DemonicRelBiunary X) where
  mul ρ τ := ⟨{p ∈ ρ.toSetRel.comp τ.toSetRel | p.1 ∈ ρ.toSetRel.core τ.toSetRel.dom}⟩
  mul_assoc ρ τ υ := congrArg DemonicRelBiunary.mk <| Set.ext fun ⟨x, w⟩ ↦ by
    simp only [Set.mem_ofPred_eq, SetRel.mem_comp, SetRel.mem_core, SetRel.mem_dom]
    refine ⟨fun ⟨⟨z, ⟨⟨y, hxy, hyz⟩, hxS⟩, hzw⟩, hxT⟩ ↦
        ⟨⟨y, hxy, ⟨z, hyz, hzw⟩, fun ⦃z'⦄ hyz' ↦ hxT ⟨⟨y, hxy, hyz'⟩, hxS⟩⟩, fun ⦃y'⦄ hxy' ↦
          let ⟨z', hyz'⟩ := hxS hxy'; let ⟨w', hzw'⟩ := hxT ⟨⟨y', hxy', hyz'⟩, hxS⟩
          ⟨w', ⟨z', hyz', hzw'⟩, fun ⦃z''⦄ hyz'' ↦ hxT ⟨⟨y', hxy', hyz''⟩, hxS⟩⟩⟩,
      fun ⟨⟨y, hxy, ⟨z, hyz, hzw⟩, _⟩, hxST⟩ ↦
        have hxS : ∀ ⦃y'⦄, (x, y') ∈ ρ.toSetRel → ∃ z', (y', z') ∈ τ.toSetRel := fun ⦃y'⦄ hxy' ↦
          let ⟨_, ⟨z', hyz', _⟩, _⟩ := hxST hxy'; ⟨z', hyz'⟩
        ⟨⟨z, ⟨⟨y, hxy, hyz⟩, hxS⟩, hzw⟩,
          fun ⦃z'⦄ ⟨⟨y', hxy', hyz'⟩, _⟩ ↦ (hxST hxy').choose_spec.2 hyz'⟩⟩
  domOp ρ := ⟨{p : X × X | p.1 = p.2 ∧ p.1 ∈ ρ.toSetRel.dom}⟩
  ranOp ρ := ⟨{p : X × X | p.1 = p.2 ∧ p.1 ∈ ρ.toSetRel.cod}⟩
theorem mul_toSetRel (ρ τ : DemonicRelBiunary X) : (ρ * τ).toSetRel =
    {p ∈ ρ.toSetRel.comp τ.toSetRel | p.1 ∈ ρ.toSetRel.core τ.toSetRel.dom} := by rfl
theorem domOp_toSetRel (ρ : DemonicRelBiunary X) :
    (domOp ρ).toSetRel = {p : X × X | p.1 = p.2 ∧ p.1 ∈ ρ.toSetRel.dom} := by rfl
theorem ranOp_toSetRel (ρ : DemonicRelBiunary X) :
    (ranOp ρ).toSetRel = {p : X × X | p.1 = p.2 ∧ p.1 ∈ ρ.toSetRel.cod} := by rfl
@[simp, grind =] theorem mem_mul_toSetRel {ρ τ : DemonicRelBiunary X} {x y : X} :
    (x, y) ∈ (ρ * τ).toSetRel ↔ (∃ z : X, (x, z) ∈ ρ.toSetRel ∧ (z, y) ∈ τ.toSetRel) ∧
      (∀ z : X, (x, z) ∈ ρ.toSetRel → ∃ w : X, (z, w) ∈ τ.toSetRel) := by
  simp [mul_toSetRel, SetRel.mem_comp, SetRel.mem_core, SetRel.mem_dom]
@[simp, grind =] theorem mem_domOp_toSetRel {ρ : DemonicRelBiunary X} {x y : X} :
    (x, y) ∈ (domOp ρ).toSetRel ↔ x = y ∧ ∃ z : X, (x, z) ∈ ρ.toSetRel := by rfl
@[simp, grind =] theorem mem_ranOp_toSetRel {ρ : DemonicRelBiunary X} {x y : X} :
    (x, y) ∈ (ranOp ρ).toSetRel ↔ x = y ∧ ∃ z : X, (z, x) ∈ ρ.toSetRel := by rfl
/-- `DemonicRelBiunary X` is nontrivial whenever `X` is nonempty. -/
instance instNontrivial [Nonempty X] : Nontrivial (DemonicRelBiunary X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; refine ⟨⟨∅⟩, ⟨SetRel.id⟩, fun h ↦ ?_⟩
  have hx : (x₀, x₀) ∈ ({ toSetRel := ∅ } : DemonicRelBiunary X).toSetRel := by rw [h]; exact rfl
  exact hx
/-- `DemonicRelBiunary X` ($Rel^d(X)$) is a precat-semigroup. -/
instance instIsPrecatSemigroup : IsPrecatSemigroup (DemonicRelBiunary X) := by
  constructor <;> intro ρ <;> ext ⟨x, y⟩ <;>
    simp only [mem_mul_toSetRel, mem_domOp_toSetRel, mem_ranOp_toSetRel] <;> grind
/-- `DemonicRelBiunary X` ($Rel^d(X)$) is a left restriction semigroup with range. -/
instance instIsLeftRestrictionWithRange : IsLeftRestrictionWithRange (DemonicRelBiunary X) := by
  refine { toIsPrecatSemigroup := inferInstance, domOp_mul_comm := ?_, domOp_domOp_mul := ?_,
           mul_domOp_eq := ?_, ranOp_mul_mul_ranOp := ?_ } <;> intro ρ τ <;> ext ⟨x, y⟩ <;>
    simp only [mem_mul_toSetRel, mem_domOp_toSetRel, mem_ranOp_toSetRel] <;> grind
/-- On any nontrivial carrier `X`, `DemonicRelBiunary X` ($Rel^d(X)$) fails the right congruence
condition $R(\rho \circledast \tau) = R(R(\rho) \circledast \tau)$. -/
theorem not_isRightCongruence [Nontrivial X] : ¬ IsRightCongruence (DemonicRelBiunary X) := by
  intro hrc; obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let ρ : DemonicRelBiunary X := ⟨{(x₀, x₀), (x₀, x₁)}⟩; let τ : DemonicRelBiunary X := ⟨{(x₀, x₀)}⟩
  have hmem : (x₀, x₀) ∈ (ranOp (ranOp ρ * τ)).toSetRel := by
    rw [mem_ranOp_toSetRel]; refine ⟨rfl, x₀, ?_⟩; rw [mem_mul_toSetRel]
    exact ⟨⟨x₀, mem_ranOp_toSetRel.mpr ⟨rfl, x₀, Or.inl rfl⟩, rfl⟩,
      fun _ hz ↦ let ⟨hz0, _⟩ := mem_ranOp_toSetRel.mp hz; hz0 ▸ ⟨x₀, rfl⟩⟩
  rw [← hrc.ranOp_mul_eq_ranOp_ranOp_mul ρ τ, mem_ranOp_toSetRel] at hmem
  obtain ⟨_, u, hu⟩ := hmem; obtain ⟨⟨_, huz, _⟩, hcore⟩ := mem_mul_toSetRel.mp hu
  have hu0 : u = x₀ := by rcases huz with h | h <;> exact (Prod.mk.inj h).1
  subst hu0; obtain ⟨_, hw⟩ := hcore x₁ (Or.inr rfl); exact hne (Prod.mk.inj hw).1.symm
/-- On any nontrivial carrier `X`, `DemonicRelBiunary X` ($Rel^d(X)$) is not localisable. -/
theorem not_isLocalisable [Nontrivial X] : ¬ IsLocalisable (DemonicRelBiunary X) :=
  fun _ ↦ not_isRightCongruence (X := X) inferInstance
/-- On any nontrivial carrier `X`, `DemonicRelBiunary X` ($Rel^d(X)$) fails the right match-up
condition (whilst satisfying `IsCatSemigroup` and `IsLeftMatchUp`). -/
theorem not_isRightMatchUp [Nontrivial X] : ¬ IsRightMatchUp (DemonicRelBiunary X) := fun hrmu ↦
  not_isRightCongruence (X := X)
    (isCatSemigroup_and_isRightMatchUp_iff.mp ⟨inferInstance, hrmu⟩).2.1
end DemonicRelBiunary
end Papers.arxiv_2305_08064
