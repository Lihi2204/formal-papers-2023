module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri,
   "Representation and Embedding of Pseudo MV-algebras with Square Roots II. Closures",
   arXiv:2306.06114, https://arxiv.org/abs/2306.06114. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Completeness
public import PaperLib.Algebra.MVAlgebra.Hom
public import PaperLib.Algebra.Order.LatticeGroup.Hom
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Hom
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Defs
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Quotient
public import PaperLib.Algebra.PseudoMVAlgebra.Interval
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Defs
public import Papers.arxiv_2306_06114.StrictClosure
public import Papers.arxiv_2306_06114.StrictIdeals

import PaperLib.Algebra.Order.RepresentableLatticeGroup
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Representable
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Equivalence
import PaperLib.Algebra.PseudoMVAlgebra.Representation.Perfect
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Decomposition
import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.UnitInterval
import Papers.arxiv_2306_06114.RDGEmbedding

/-!
# Square Root Closures of MV-Algebras

This module formalizes square root closures (`IsSquareRootClosure`, `HasSquareRootClosure`) for
Chang MV-algebras, uniqueness up to isomorphism, reflexivity on algebras admitting square roots,
coincidence with strict square root closures when $u/2 \in M$, the Boolean/non-Boolean splitting
condition, and the three-case existence and structure theorem (with the repaired condition
$X(M)_1 = \emptyset$ in Case (ii)); the negative resolution of original Case (ii) and the open
problem via Chang's MV-algebra is formalized in `Papers.arxiv_2306_06114.ChangCounterexample`.

## Main declarations

- `IsSquareRootClosure`, `HasSquareRootClosure`, `isSquareRootClosure_iff_existsUnique_injective`,
  `IsSquareRootClosure.equiv`, `isSquareRootClosure_self_of_isSquareRoot`,
  `isSquareRootClosure_id_of_isBoolean`,
  `not_nonempty_mvEquiv_mvStrictSquareRootClosure_of_isBoolean`: definition, automatic
  preservation of square root inequalities, uniqueness up to isomorphism, and closure on Boolean
  algebras vs non-closure under strict square root closures.
- `isStrictSquareRootClosure_of_isSquareRootClosure_unitInterval`,
  `isStrictSquareRootClosure_of_isSquareRootClosure_of_exists_mvNeg_eq_self`: coincidence of
  square root closures and strict square root closures when $u/2 \in M$.
- `IsBoolNonBoolSplitElement`, `HasBoolNonBoolSplit`: splitting condition characterizing
  direct-factor decomposition into Boolean and Boolean subdirectly irreducible components.
- `isSquareRootClosure_of_booleanPrimeNormalInf_eq_bot`,
  `isSquareRootClosure_of_booleanPrimeNormalIdeals_eq_empty`,
  `isSquareRootClosure_of_isBoolNonBoolSplitElement`, `squareRootClosure_classification`:
  existence and structure theorem for square root closures in Cases (i), (ii) (repaired), and
  (iii).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.06114`, lines 816–1013):
- Definition `\label{n8}` (`main.tex:818-827`), Remark `\label{n9}` (`main.tex:829-840`),
  Theorem `\label{n90}` (`main.tex:842-857`), condition `\eqref{nn12}` (`main.tex:859-867`), and
  Theorem `\label{n10}` (`main.tex:869-1013`, repaired Case (ii)).

## Formalization Notes

Theorem `\label{n10}`(ii) (`main.tex:869-877`) claims that $I_2 = \{0\}$ implies
$\mathbf D(M) \cong \mathbf C(M)$; Case (ii) is formalized here under the repaired hypothesis
$X(M)_1 = \emptyset$ (equivalently $I_1 = M$). See `README.md#formalization-notes` and
`Papers.arxiv_2306_06114.ChangCounterexample`.
-/

public section

open PseudoMVAlgebra UnitIntervalPseudoMV

universe u

namespace Papers.arxiv_2306_06114

section InstanceBridges

private def pmvComp {A B C : Type*} (instA : PseudoMVAlgebra A) (instB : PseudoMVAlgebra B)
    (instC : PseudoMVAlgebra C) (ψ : @PseudoMVHom B C instB instC)
    (φ : @PseudoMVHom A B instA instB) : @PseudoMVHom A C instA instC :=
  @PseudoMVHom.comp A B instA instB C instC ψ φ

private def pmvTrans {A B C : Type*} (instA : PseudoMVAlgebra A) (instB : PseudoMVAlgebra B)
    (instC : PseudoMVAlgebra C) (e₁ : @PseudoMVEquiv A B instA instB)
    (e₂ : @PseudoMVEquiv B C instB instC) : @PseudoMVEquiv A C instA instC :=
  @PseudoMVEquiv.trans A B instA instB C instC e₁ e₂

private def pmvSymm {A B : Type*} (instA : PseudoMVAlgebra A) (instB : PseudoMVAlgebra B)
    (e : @PseudoMVEquiv A B instA instB) : @PseudoMVEquiv B A instB instA :=
  @PseudoMVEquiv.symm A B instA instB e

private def pmvFst (A B : Type*) (instA : PseudoMVAlgebra A) (instB : PseudoMVAlgebra B) :
    @PseudoMVHom (A × B) A (@Prod.instPseudoMVAlgebraProd A B instA instB) instA :=
  @PseudoMVHom.fst A B instA instB

private def pmvSnd (A B : Type*) (instA : PseudoMVAlgebra A) (instB : PseudoMVAlgebra B) :
    @PseudoMVHom (A × B) B (@Prod.instPseudoMVAlgebraProd A B instA instB) instB :=
  @PseudoMVHom.snd A B instA instB

private def pmvProd {A B C : Type*} (instA : PseudoMVAlgebra A) (instB : PseudoMVAlgebra B)
    (instC : PseudoMVAlgebra C) (φ : @PseudoMVHom C A instC instA)
    (ψ : @PseudoMVHom C B instC instB) :
    @PseudoMVHom C (A × B) instC (@Prod.instPseudoMVAlgebraProd A B instA instB) :=
  @PseudoMVHom.prod A B instA instB C instC φ ψ

private def idPseudoMVEquiv {P : Type*} (inst₁ inst₂ : PseudoMVAlgebra P)
    (hadd : ∀ x y : P, @HAdd.hAdd P P P (@instHAdd P inst₁.toAddMonoid.toAdd) x y =
      @HAdd.hAdd P P P (@instHAdd P inst₂.toAddMonoid.toAdd) x y)
    (hL : ∀ x : P, @pNegL P inst₁ x = @pNegL P inst₂ x)
    (hR : ∀ x : P, @pNegR P inst₁ x = @pNegR P inst₂ x) :
    @PseudoMVEquiv P P inst₁ inst₂ :=
  @PseudoMVEquiv.mk P P inst₁ inst₂
    (@AddEquiv.mk P P inst₁.toAddMonoid.toAdd inst₂.toAddMonoid.toAdd (Equiv.refl P) hadd) hL hR

private theorem isSquareRoot_of_idEquiv {P : Type*} (inst₁ inst₂ : PseudoMVAlgebra P)
    (hadd : ∀ x y : P, @HAdd.hAdd P P P (@instHAdd P inst₁.toAddMonoid.toAdd) x y =
      @HAdd.hAdd P P P (@instHAdd P inst₂.toAddMonoid.toAdd) x y)
    (hL : ∀ x : P, @pNegL P inst₁ x = @pNegL P inst₂ x)
    (hR : ∀ x : P, @pNegR P inst₁ x = @pNegR P inst₂ x)
    {r : P → P} (hr : @IsSquareRoot P inst₁ r) : @IsSquareRoot P inst₂ r := by
  let s₁ := @IsSquareRoot.toSquareRoot P inst₁ r hr
  let s₂ := @PseudoMVEquiv.conjSquareRoot P P inst₁ inst₂
    (idPseudoMVEquiv inst₁ inst₂ hadd hL hR) s₁
  have hfun : @DFunLike.coe (@SquareRoot P inst₂) P (fun _ ↦ P)
      (@SquareRoot.instFunLike P inst₂) s₂ = r := funext fun _ ↦ rfl
  exact hfun ▸ s₂.isSquareRoot

private def mvToAddCommEquiv {P : Type*} (instP : PseudoMVAlgebra P)
    (hcomm : ∀ x y : P, @HAdd.hAdd P P P (@instHAdd P instP.toAddMonoid.toAdd) x y =
      @HAdd.hAdd P P P (@instHAdd P instP.toAddMonoid.toAdd) y x) :
    @PseudoMVEquiv P P
      (@MVAlgebra.toPseudoMVAlgebra P (@PseudoMVAlgebra.toMVAlgebraOfAddComm P instP hcomm))
      instP :=
  idPseudoMVEquiv _ instP (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun x ↦ @PseudoMVAlgebra.isSymmetricPseudoMV_of_add_comm P instP hcomm x)

private theorem isSquareRoot_toPseudoMVAlgebra_ofAddComm_iff {P : Type*}
    (instP : PseudoMVAlgebra P)
    (hcomm : ∀ x y : P, @HAdd.hAdd P P P (@instHAdd P instP.toAddMonoid.toAdd) x y =
      @HAdd.hAdd P P P (@instHAdd P instP.toAddMonoid.toAdd) y x) (r : P → P) :
    @IsSquareRoot P instP r ↔
      @IsSquareRoot P
        (@MVAlgebra.toPseudoMVAlgebra P (@PseudoMVAlgebra.toMVAlgebraOfAddComm P instP hcomm))
        r :=
  let instMV := @PseudoMVAlgebra.toMVAlgebraOfAddComm P instP hcomm
  let inst₂ := @MVAlgebra.toPseudoMVAlgebra P instMV
  ⟨fun hr ↦ isSquareRoot_of_idEquiv instP inst₂ (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun x ↦ show @pNegR P instP x = @pNegR P inst₂ x from
        (@PseudoMVAlgebra.isSymmetricPseudoMV_of_add_comm P instP hcomm x).symm) hr,
   fun hr ↦ isSquareRoot_of_idEquiv inst₂ instP (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun x ↦ show @pNegR P inst₂ x = @pNegR P instP x from
        @PseudoMVAlgebra.isSymmetricPseudoMV_of_add_comm P instP hcomm x) hr⟩

private theorem mvStrictSquareRootClosure_add_comm (M : Type u) [MVAlgebra M]
    (x y : mvStrictSquareRootClosure M) : x + y = y + x := by
  change MVAlgebra.mvAdd x y = MVAlgebra.mvAdd y x
  exact MVAlgebra.mvAdd_comm x y

private noncomputable def mvStrictClosureEquiv (M : Type u) [MVAlgebra M] :
    @PseudoMVEquiv (mvStrictSquareRootClosure M) (mvStrictSquareRootClosure M)
      (instPseudoMVAlgebraMVStrictSquareRootClosure M)
      (@MVAlgebra.toPseudoMVAlgebra (mvStrictSquareRootClosure M)
        (instMVAlgebraMVStrictSquareRootClosure M)) :=
  let _ := MVAlgebra.toPseudoMVAlgebra M; let _ := mvUniversalAddCommGroup M
  let _ := mvUniversalIsOrderedAddMonoid M
  let G := dyadicHullSubgroup (UniversalGroup M); let v := dyadicHullUnit (universalUnit M)
  idPseudoMVEquiv _ _
    (fun (x y : UnitIntervalPseudoMV G v) ↦ UnitIntervalPseudoMV.ext <| by
      change (@HAdd.hAdd (UnitIntervalPseudoMV G v) (UnitIntervalPseudoMV G v)
          (UnitIntervalPseudoMV G v)
          (@instHAdd _ UnitIntervalPseudoMV.instPseudoMVAlgebraFact.toAddMonoid.toAdd)
          x y).val = (MVAlgebra.mvAdd x y : UnitIntervalPseudoMV G v).val
      rw [UnitIntervalPseudoMV.val_add, UnitIntervalPseudoMV.val_mvAdd])
    (fun (x : UnitIntervalPseudoMV G v) ↦ UnitIntervalPseudoMV.ext <| by
      change (@pNegL (UnitIntervalPseudoMV G v)
          UnitIntervalPseudoMV.instPseudoMVAlgebraFact x).val =
        (MVAlgebra.mvNeg x : UnitIntervalPseudoMV G v).val
      rw [UnitIntervalPseudoMV.val_pNegL, UnitIntervalPseudoMV.val_mvNeg])
    (fun (x : UnitIntervalPseudoMV G v) ↦ UnitIntervalPseudoMV.ext <| by
      change (@pNegR (UnitIntervalPseudoMV G v)
          UnitIntervalPseudoMV.instPseudoMVAlgebraFact x).val =
        (MVAlgebra.mvNeg x : UnitIntervalPseudoMV G v).val
      rw [UnitIntervalPseudoMV.val_pNegR, UnitIntervalPseudoMV.val_mvNeg,
        sub_eq_add_neg, add_comm])

private theorem isSquareRoot_mvStrictSquareRootClosure (M : Type u) [MVAlgebra M] :
    @IsSquareRoot (mvStrictSquareRootClosure M)
      (@MVAlgebra.toPseudoMVAlgebra _ (instMVAlgebraMVStrictSquareRootClosure M))
      (mvStrictSquareRootClosureRoot M) := by
  let _ := MVAlgebra.toPseudoMVAlgebra M; let _ := mvUniversalAddCommGroup M
  let _ := mvUniversalIsOrderedAddMonoid M
  let G := dyadicHullSubgroup (UniversalGroup M); let v := dyadicHullUnit (universalUnit M)
  exact isSquareRoot_of_idEquiv _ _
    (fun (x y : UnitIntervalPseudoMV G v) ↦ UnitIntervalPseudoMV.ext <| by
      change (@HAdd.hAdd (UnitIntervalPseudoMV G v) (UnitIntervalPseudoMV G v)
          (UnitIntervalPseudoMV G v)
          (@instHAdd _ UnitIntervalPseudoMV.instPseudoMVAlgebraFact.toAddMonoid.toAdd)
          x y).val = (MVAlgebra.mvAdd x y : UnitIntervalPseudoMV G v).val
      rw [UnitIntervalPseudoMV.val_add, UnitIntervalPseudoMV.val_mvAdd])
    (fun (x : UnitIntervalPseudoMV G v) ↦ UnitIntervalPseudoMV.ext <| by
      change (@pNegL (UnitIntervalPseudoMV G v)
          UnitIntervalPseudoMV.instPseudoMVAlgebraFact x).val =
        (MVAlgebra.mvNeg x : UnitIntervalPseudoMV G v).val
      rw [UnitIntervalPseudoMV.val_pNegL, UnitIntervalPseudoMV.val_mvNeg])
    (fun (x : UnitIntervalPseudoMV G v) ↦ UnitIntervalPseudoMV.ext <| by
      change (@pNegR (UnitIntervalPseudoMV G v)
          UnitIntervalPseudoMV.instPseudoMVAlgebraFact x).val =
        (MVAlgebra.mvNeg x : UnitIntervalPseudoMV G v).val
      rw [UnitIntervalPseudoMV.val_pNegR, UnitIntervalPseudoMV.val_mvNeg,
        sub_eq_add_neg, add_comm])
    (isStrictSquareRootClosure_mvStrictSquareRootClosure M).1.isSquareRoot

private theorem mvStrictSquareRootClosureMVHom_injective (M : Type u) [MVAlgebra M] :
    Function.Injective (mvStrictSquareRootClosureMVHom M) := fun _ _ hxy ↦
  (isStrictSquareRootClosure_mvStrictSquareRootClosure M).2.1
    ((mvStrictSquareRootClosureMVHom_apply _).symm.trans
      (hxy.trans (mvStrictSquareRootClosureMVHom_apply _)))

private def mvProdToProdEquiv (A B : Type*) [MVAlgebra A] [MVAlgebra B] :
    @PseudoMVEquiv (A × B) (A × B) (MVAlgebra.toPseudoMVAlgebra (A × B))
      (@Prod.instPseudoMVAlgebraProd A B
        (MVAlgebra.toPseudoMVAlgebra A) (MVAlgebra.toPseudoMVAlgebra B)) :=
  idPseudoMVEquiv _ _ (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem isSquareRoot_prod_mv {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    {rA : A → A} {rB : B → B}
    (hrA : @IsSquareRoot A (MVAlgebra.toPseudoMVAlgebra A) rA)
    (hrB : @IsSquareRoot B (MVAlgebra.toPseudoMVAlgebra B) rB) :
    @IsSquareRoot (A × B) (MVAlgebra.toPseudoMVAlgebra (A × B)) (Prod.map rA rB) := by
  let instA := MVAlgebra.toPseudoMVAlgebra A; let instB := MVAlgebra.toPseudoMVAlgebra B
  exact @isSquareRoot_of_idEquiv (A × B) (@Prod.instPseudoMVAlgebraProd A B instA instB)
    (MVAlgebra.toPseudoMVAlgebra (A × B)) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) _
    ((@Prod.isSquareRoot_prod_iff A B instA instB rA rB).mpr ⟨hrA, hrB⟩)

/-- Canonical Chang `MVAlgebra` instance on `IntervalZero M a` when `M` is an `MVAlgebra`,
inherited from `IntervalZero.instPseudoMVAlgebra`. -/
@[expose, instance_reducible]
def intervalZeroMVAlgebra {M : Type*} [MVAlgebra M] (a : M) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    MVAlgebra (IntervalZero M a) :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  PseudoMVAlgebra.toMVAlgebraOfAddComm (IntervalZero M a) fun x y ↦ IntervalZero.ext <| by
    rw [IntervalZero.val_add, IntervalZero.val_add,
      show x.val + y.val = y.val + x.val from MVAlgebra.mvAdd_comm x.val y.val]

end InstanceBridges

section SquareRootClosureDefsAndRemark

/-- A triple `(D, r, i)` is a *square root closure* of an MV-algebra `M` if `r` is a square root
on `D`, `i : MVHom M D` is injective, and every injective homomorphism `j : MVHom M N` into an
MV-algebra `N` with square root `s` extends uniquely to an injective homomorphism `β : MVHom D N`
with `β.comp i = j` and `∀ x : D, β (r x) ≤ s (β x)`. -/
def IsSquareRootClosure {M D : Type u} [MVAlgebra M] [MVAlgebra D]
    (r : D → D) (i : MVHom M D) : Prop :=
  let _ : PseudoMVAlgebra D := MVAlgebra.toPseudoMVAlgebra D
  IsSquareRoot r ∧ Function.Injective i ∧
    ∀ (N : Type u) [MVAlgebra N] (s : N → N),
      let _ : PseudoMVAlgebra N := MVAlgebra.toPseudoMVAlgebra N
      IsSquareRoot s → ∀ (j : MVHom M N), Function.Injective j →
        ∃! β : MVHom D N, Function.Injective β ∧ β.comp i = j ∧
          ∀ x : D, β (r x) ≤ s (β x)

/-- Definitional `@[simp, grind =]` characterization of `IsSquareRootClosure`. -/
@[simp, grind =]
theorem isSquareRootClosure_iff {M D : Type u} [MVAlgebra M] [MVAlgebra D]
    (r : D → D) (i : MVHom M D) :
    IsSquareRootClosure r i ↔
      let _ : PseudoMVAlgebra D := MVAlgebra.toPseudoMVAlgebra D
      IsSquareRoot r ∧ Function.Injective i ∧
        ∀ (N : Type u) [MVAlgebra N] (s : N → N),
          let _ : PseudoMVAlgebra N := MVAlgebra.toPseudoMVAlgebra N
          IsSquareRoot s → ∀ (j : MVHom M N), Function.Injective j →
            ∃! β : MVHom D N, Function.Injective β ∧ β.comp i = j ∧
              ∀ x : D, β (r x) ≤ s (β x) :=
  Iff.rfl

/-- Every MV-algebra homomorphism automatically satisfies condition (D2) `β (r x) ≤ s (β x)` for
any square roots `r` on the domain and `s` on the codomain. -/
theorem MVHom.map_isSquareRoot_le {D N : Type*} [MVAlgebra D] [MVAlgebra N]
    {r : D → D} {s : N → N}
    (hr : @IsSquareRoot D (MVAlgebra.toPseudoMVAlgebra D) r)
    (hs : @IsSquareRoot N (MVAlgebra.toPseudoMVAlgebra N) s)
    (β : MVHom D N) (x : D) :
    let _ : PseudoMVAlgebra N := MVAlgebra.toPseudoMVAlgebra N
    β (r x) ≤ s (β x) :=
  let _ : PseudoMVAlgebra D := MVAlgebra.toPseudoMVAlgebra D
  let _ : PseudoMVAlgebra N := MVAlgebra.toPseudoMVAlgebra N
  hr.isWeakSquareRoot.map_apply_le hs.isWeakSquareRoot β.toPseudoMVHom x

/-- Equivalent characterization of `IsSquareRootClosure` without the automatic inequality (D2). -/
theorem isSquareRootClosure_iff_existsUnique_injective {M D : Type u} [MVAlgebra M] [MVAlgebra D]
    (r : D → D) (i : MVHom M D) :
    IsSquareRootClosure r i ↔
      let _ : PseudoMVAlgebra D := MVAlgebra.toPseudoMVAlgebra D
      IsSquareRoot r ∧ Function.Injective i ∧
        ∀ (N : Type u) [MVAlgebra N] (s : N → N),
          let _ : PseudoMVAlgebra N := MVAlgebra.toPseudoMVAlgebra N
          IsSquareRoot s → ∀ (j : MVHom M N), Function.Injective j →
            ∃! β : MVHom D N, Function.Injective β ∧ β.comp i = j := by
  rw [isSquareRootClosure_iff]
  refine and_congr_right fun hr ↦ and_congr_right fun _ ↦
    forall_congr' fun N ↦ forall_congr' fun _ ↦ forall_congr' fun s ↦
      forall_congr' fun hs ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦
    ⟨fun ⟨β, ⟨h1, h2, _⟩, huniq⟩ ↦
      ⟨β, ⟨h1, h2⟩, fun γ ⟨g1, g2⟩ ↦ huniq γ ⟨g1, g2, MVHom.map_isSquareRoot_le hr hs γ⟩⟩,
     fun ⟨β, ⟨h1, h2⟩, huniq⟩ ↦
      ⟨β, ⟨h1, h2, MVHom.map_isSquareRoot_le hr hs β⟩, fun γ ⟨g1, g2, _⟩ ↦ huniq γ ⟨g1, g2⟩⟩⟩

section BasicProps

variable {M M₁ M₂ D D₁ D₂ : Type u} [MVAlgebra M] [MVAlgebra M₁] [MVAlgebra M₂]
  [MVAlgebra D] [MVAlgebra D₁] [MVAlgebra D₂]
  {r : D → D} {i : MVHom M D} {r₁ : D₁ → D₁} {i₁ : MVHom M D₁}
  {r₂ : D₂ → D₂} {i₂ : MVHom M D₂}

/-- Projection to the square root witness of a square root closure. -/
theorem IsSquareRootClosure.isSquareRoot (h : IsSquareRootClosure r i) :
    @IsSquareRoot D (MVAlgebra.toPseudoMVAlgebra D) r := h.1

/-- Projection to injectivity of the embedding of a square root closure. -/
theorem IsSquareRootClosure.injective (h : IsSquareRootClosure r i) :
    Function.Injective i := h.2.1

/-- Universal extension property of a square root closure (with condition (D2)). -/
theorem IsSquareRootClosure.existsUnique (h : IsSquareRootClosure r i)
    {N : Type u} [MVAlgebra N] {s : N → N}
    (hs : @IsSquareRoot N (MVAlgebra.toPseudoMVAlgebra N) s)
    (j : MVHom M N) (hj : Function.Injective j) :
    let _ : PseudoMVAlgebra N := MVAlgebra.toPseudoMVAlgebra N
    ∃! β : MVHom D N, Function.Injective β ∧ β.comp i = j ∧
      ∀ x : D, β (r x) ≤ s (β x) :=
  h.2.2 N s hs j hj

/-- Universal extension property of a square root closure (omitting automatic (D2)). -/
theorem IsSquareRootClosure.existsUnique_injective (h : IsSquareRootClosure r i)
    {N : Type u} [MVAlgebra N] {s : N → N}
    (hs : @IsSquareRoot N (MVAlgebra.toPseudoMVAlgebra N) s)
    (j : MVHom M N) (hj : Function.Injective j) :
    ∃! β : MVHom D N, Function.Injective β ∧ β.comp i = j :=
  ((isSquareRootClosure_iff_existsUnique_injective r i).mp h).2.2 N s hs j hj

/-- Any injective endomorphism of a square root closure commuting with `i` equals `MVHom.id D`. -/
theorem IsSquareRootClosure.eq_id_of_comp_eq (h : IsSquareRootClosure r i)
    {f : MVHom D D} (hf_inj : Function.Injective f) (hf_comp : f.comp i = i) :
    f = MVHom.id D := by
  have h1 := h.existsUnique_injective h.isSquareRoot i h.injective
  exact (h1.choose_spec.2 f ⟨hf_inj, hf_comp⟩).trans
    (h1.choose_spec.2 (MVHom.id D) ⟨Function.injective_id, MVHom.id_comp i⟩).symm

/-- Transport of `IsSquareRootClosure` along a codomain isomorphism `D₁ ≃ D₂`. -/
theorem IsSquareRootClosure.of_equiv_right (h : IsSquareRootClosure r₁ i₁)
    (e : MVEquiv D₁ D₂) (hr₂ : @IsSquareRoot D₂ (MVAlgebra.toPseudoMVAlgebra D₂) r₂) :
    IsSquareRootClosure r₂ (e.toMVHom.comp i₁) := by
  rw [isSquareRootClosure_iff_existsUnique_injective]
  refine ⟨hr₂, e.injective.comp h.injective, fun N _ s hs j hj ↦ ?_⟩
  obtain ⟨α, ⟨hα_inj, hα_comp⟩, hα_uniq⟩ := h.existsUnique_injective hs j hj
  refine ⟨α.comp e.symm.toMVHom, ⟨hα_inj.comp e.symm.injective, MVHom.ext fun x ↦ by
      simp [MVHom.comp_apply, ← hα_comp]⟩,
    fun β ⟨hβ_inj, hβ_comp⟩ ↦ ?_⟩
  have hcomp := hα_uniq (β.comp e.toMVHom)
    ⟨hβ_inj.comp e.injective, by rw [MVHom.comp_assoc, hβ_comp]⟩
  exact MVHom.ext fun y ↦ by simpa [MVHom.comp_apply] using DFunLike.congr_fun hcomp (e.symm y)

/-- Transport of `IsSquareRootClosure` along a domain isomorphism `M₁ ≃ M₂`. -/
theorem IsSquareRootClosure.of_equiv_left (e : MVEquiv M₁ M₂)
    {j₂ : MVHom M₂ D} (h : IsSquareRootClosure r j₂) :
    IsSquareRootClosure r (j₂.comp e.toMVHom) := by
  rw [isSquareRootClosure_iff_existsUnique_injective]
  refine ⟨h.isSquareRoot, h.injective.comp e.injective, fun N _ s hs j hj ↦ ?_⟩
  obtain ⟨α, ⟨hα_inj, hα_comp⟩, hα_uniq⟩ :=
    h.existsUnique_injective hs (j.comp e.symm.toMVHom) (hj.comp e.symm.injective)
  refine ⟨α, ⟨hα_inj, MVHom.ext fun x ↦ by
    simpa [MVHom.comp_apply] using DFunLike.congr_fun hα_comp (e x)⟩,
    fun β ⟨hβ_inj, hβ_comp⟩ ↦ hα_uniq β ⟨hβ_inj, MVHom.ext fun y ↦ by
      simpa [MVHom.comp_apply] using DFunLike.congr_fun hβ_comp (e.symm y)⟩⟩

/-- Canonical isomorphism between any two square root closures of the same MV-algebra `M`. -/
noncomputable def IsSquareRootClosure.equiv
    (h₁ : IsSquareRootClosure r₁ i₁) (h₂ : IsSquareRootClosure r₂ i₂) :
    MVEquiv D₁ D₂ := by
  have hα := h₁.existsUnique_injective h₂.isSquareRoot i₂ h₂.injective
  have hβ := h₂.existsUnique_injective h₁.isSquareRoot i₁ h₁.injective
  have hβα : hβ.choose.comp hα.choose = MVHom.id D₁ :=
    h₁.eq_id_of_comp_eq (hβ.choose_spec.1.1.comp hα.choose_spec.1.1)
      (by rw [MVHom.comp_assoc, hα.choose_spec.1.2, hβ.choose_spec.1.2])
  have hαβ : hα.choose.comp hβ.choose = MVHom.id D₂ :=
    h₂.eq_id_of_comp_eq (hα.choose_spec.1.1.comp hβ.choose_spec.1.1)
      (by rw [MVHom.comp_assoc, hβ.choose_spec.1.2, hα.choose_spec.1.2])
  exact
    { toFun := hα.choose, invFun := hβ.choose
      left_inv := fun x ↦ DFunLike.congr_fun hβα x
      right_inv := fun y ↦ DFunLike.congr_fun hαβ y
      map_mvZero' := hα.choose.map_mvZero, map_mvNeg' := hα.choose.map_mvNeg
      map_mvAdd' := hα.choose.map_mvAdd }

/-- The canonical isomorphism between two square root closures commutes with the structural
embeddings. -/
theorem IsSquareRootClosure.equiv_comp
    (h₁ : IsSquareRootClosure r₁ i₁) (h₂ : IsSquareRootClosure r₂ i₂) :
    (h₁.equiv h₂).toMVHom.comp i₁ = i₂ :=
  (h₁.existsUnique_injective h₂.isSquareRoot i₂ h₂.injective).choose_spec.1.2

/-- Pointwise commuting triangle for `IsSquareRootClosure.equiv`. -/
@[simp, grind =]
theorem IsSquareRootClosure.equiv_apply_comp
    (h₁ : IsSquareRootClosure r₁ i₁) (h₂ : IsSquareRootClosure r₂ i₂) (x : M) :
    h₁.equiv h₂ (i₁ x) = i₂ x :=
  DFunLike.congr_fun (h₁.equiv_comp h₂) x

/-- The canonical isomorphism between two square root closures intertwines their square roots. -/
theorem IsSquareRootClosure.equiv_map_root
    (h₁ : IsSquareRootClosure r₁ i₁) (h₂ : IsSquareRootClosure r₂ i₂) (x : D₁) :
    h₁.equiv h₂ (r₁ x) = r₂ (h₁.equiv h₂ x) := by
  let _ : PseudoMVAlgebra D₁ := MVAlgebra.toPseudoMVAlgebra D₁
  let _ : PseudoMVAlgebra D₂ := MVAlgebra.toPseudoMVAlgebra D₂
  let e := h₁.equiv h₂
  have hle1 := MVHom.map_isSquareRoot_le h₁.isSquareRoot h₂.isSquareRoot e.toMVHom x
  have hle2 : e.symm (r₂ (e x)) ≤ r₁ x := by
    simpa [e.symm_apply_apply] using
      MVHom.map_isSquareRoot_le h₂.isSquareRoot h₁.isSquareRoot e.symm.toMVHom (e x)
  have hle2' : r₂ (e x) ≤ e (r₁ x) := by
    simpa [e.apply_symm_apply] using PseudoMVHomClass.monotone e.toMVHom.toPseudoMVHom hle2
  exact le_antisymm hle1 hle2'

/-- Existence of an MV-algebra isomorphism between any two square root closures of `M`. -/
theorem IsSquareRootClosure.nonempty_equiv
    (h₁ : IsSquareRootClosure r₁ i₁) (h₂ : IsSquareRootClosure r₂ i₂) :
    Nonempty (MVEquiv D₁ D₂) := ⟨h₁.equiv h₂⟩

end BasicProps

/-- If an MV-algebra `M` admits a square root `r`, then `(M, r, MVHom.id M)` is a square root
closure of `M`. -/
theorem isSquareRootClosure_self_of_isSquareRoot {M : Type u} [MVAlgebra M] {r : M → M}
    (hr : @IsSquareRoot M (MVAlgebra.toPseudoMVAlgebra M) r) :
    IsSquareRootClosure r (MVHom.id M) := by
  rw [isSquareRootClosure_iff_existsUnique_injective]
  exact ⟨hr, Function.injective_id, fun N _ s _ j hj ↦
    ⟨j, ⟨hj, MVHom.comp_id j⟩, fun β ⟨_, hβ⟩ ↦ by rwa [MVHom.comp_id] at hβ⟩⟩

/-- Every Boolean MV-algebra `M` is its own square root closure via `(M, id, MVHom.id M)`. -/
theorem isSquareRootClosure_id_of_isBoolean {M : Type u} [MVAlgebra M]
    (hM : @IsBooleanPseudoMV M (MVAlgebra.toPseudoMVAlgebra M)) :
    IsSquareRootClosure (id : M → M) (MVHom.id M) :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  isSquareRootClosure_self_of_isSquareRoot (isSquareRoot_id_iff_forall_isBooleanElement.mpr hM)

/-- No nontrivial Boolean MV-algebra is isomorphic to an algebra admitting a strict square root. -/
theorem not_nonempty_pseudoMVEquiv_of_isBoolean_of_isStrictSquareRoot
    {M C : Type*} [MVAlgebra M] [PseudoMVAlgebra C] [Nontrivial M]
    (hM : @IsBooleanPseudoMV M (MVAlgebra.toPseudoMVAlgebra M))
    {r : C → C} (hr : IsStrictSquareRoot r) :
    ¬ Nonempty (@PseudoMVEquiv M C (MVAlgebra.toPseudoMVAlgebra M) _) := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  rintro ⟨e⟩
  exact hM.not_hasStrictSquareRoot ((PseudoMVEquiv.hasStrictSquareRoot_iff e).mpr ⟨r, hr⟩)

/-- No nontrivial Boolean MV-algebra is isomorphic to its strict square root closure
`mvStrictSquareRootClosure M`. -/
theorem not_nonempty_mvEquiv_mvStrictSquareRootClosure_of_isBoolean
    (M : Type u) [MVAlgebra M] [Nontrivial M]
    (hM : @IsBooleanPseudoMV M (MVAlgebra.toPseudoMVAlgebra M)) :
    ¬ Nonempty (MVEquiv M (mvStrictSquareRootClosure M)) := by
  let instPMV := MVAlgebra.toPseudoMVAlgebra M
  let instC := instPseudoMVAlgebraMVStrictSquareRootClosure M
  let instPMV_C := @MVAlgebra.toPseudoMVAlgebra _ (instMVAlgebraMVStrictSquareRootClosure M)
  rintro ⟨e⟩
  exact @not_nonempty_pseudoMVEquiv_of_isBoolean_of_isStrictSquareRoot M
    (mvStrictSquareRootClosure M) _ instC _ hM _
    (isStrictSquareRootClosure_mvStrictSquareRootClosure M).1
    ⟨pmvTrans instPMV instPMV_C instC (MVEquiv.equivPseudoMVEquiv e)
      (pmvSymm instC instPMV_C (mvStrictClosureEquiv M))⟩

/-- Proposition asserting that an MV-algebra `M` admits a square root closure. -/
def HasSquareRootClosure (M : Type u) [MVAlgebra M] : Prop :=
  ∃ (D : Type u) (_ : MVAlgebra D) (r : D → D) (i : MVHom M D), IsSquareRootClosure r i

/-- Definitional `@[simp, grind =]` characterization of `HasSquareRootClosure`. -/
@[simp, grind =]
theorem hasSquareRootClosure_iff (M : Type u) [MVAlgebra M] :
    HasSquareRootClosure M ↔
      ∃ (D : Type u) (_ : MVAlgebra D) (r : D → D) (i : MVHom M D), IsSquareRootClosure r i :=
  Iff.rfl

end SquareRootClosureDefsAndRemark

section TheoremN90HalfUnit

private lemma isStrictSquareRoot_of_exists_pNegL_eq_self {D : Type*} [PseudoMVAlgebra D]
    {r : D → D} (hr : IsSquareRoot r) (hc : ∃ d : D, pNegL d = d) :
    IsStrictSquareRoot r := by
  obtain ⟨d, hd⟩ := hc
  have hle1 : d ≤ r 0 :=
    (hr.isWeakSquareRoot.le_apply_zero_iff d).mpr
      ((congrArg (pMul d) hd.symm).trans (pMul_pNegL_self d))
  exact ⟨hr, le_antisymm hr.isWeakSquareRoot.apply_zero_le_pNegL
    (((pNegL_le_pNegL_iff d (r 0)).mpr hle1).trans (hd.symm ▸ hle1))⟩

/-- Any square root closure of an MV-algebra `M` containing a half-unit `c`
(`MVAlgebra.mvNeg c = c`) is automatically a strict square root closure of `M` (both in the
pseudo MV-algebra sense and via isomorphism with `mvStrictSquareRootClosure M`). -/
theorem isStrictSquareRootClosure_of_isSquareRootClosure_of_exists_mvNeg_eq_self
    {M D : Type u} [MVAlgebra M] [MVAlgebra D] {r : D → D} {i : MVHom M D}
    (hcl : IsSquareRootClosure r i) (hc : ∃ c : M, MVAlgebra.mvNeg c = c) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    let _ : PseudoMVAlgebra D := MVAlgebra.toPseudoMVAlgebra D
    IsStrictSquareRootClosure r i.toPseudoMVHom ∧
      Nonempty (MVEquiv D (mvStrictSquareRootClosure M)) := by
  let instPMV_M := MVAlgebra.toPseudoMVAlgebra M
  let instPMV_D := MVAlgebra.toPseudoMVAlgebra D
  let instC := instPseudoMVAlgebraMVStrictSquareRootClosure M
  let instCMV := instMVAlgebraMVStrictSquareRootClosure M
  let instPMV_C := @MVAlgebra.toPseudoMVAlgebra (mvStrictSquareRootClosure M) instCMV
  obtain ⟨c, hc_eq⟩ := hc
  have hr_strict : @IsStrictSquareRoot D instPMV_D r :=
    isStrictSquareRoot_of_exists_pNegL_eq_self hcl.isSquareRoot ⟨i c, by
      change @pNegL D instPMV_D (i.toPseudoMVHom c) = i.toPseudoMVHom c
      rw [← @map_pNegL _ _ _ instPMV_M instPMV_D _ _ i.toPseudoMVHom]
      exact congrArg i hc_eq⟩
  let eC := mvStrictClosureEquiv M
  let eCinv := pmvSymm instC instPMV_C eC
  let eCinvHom := @PseudoMVEquiv.toPseudoMVHom _ _ instPMV_C instC eCinv
  let sC := mvStrictSquareRootClosureRoot M
  have hclC := isStrictSquareRootClosure_mvStrictSquareRootClosure M
  let jC : MVHom M (mvStrictSquareRootClosure M) := mvStrictSquareRootClosureMVHom M
  obtain ⟨β, ⟨hβ_inj, hβ_comp⟩, _⟩ := hcl.existsUnique_injective
    (isSquareRoot_mvStrictSquareRootClosure M) jC (mvStrictSquareRootClosureMVHom_injective M)
  obtain ⟨α, ⟨hα_inj, hα_comp, _⟩, _⟩ :=
    @mvStrictSquareRootClosure_universal M _ D instPMV_D r hr_strict i.toPseudoMVHom hcl.injective
  let αMV : MVHom (mvStrictSquareRootClosure M) D :=
    @PseudoMVHom.toMVHom _ _ instCMV _ (pmvComp instPMV_C instC instPMV_D α eCinvHom)
  have hα_comp_MV : αMV.comp jC = i := MVHom.ext fun x ↦ by
    change α (jC x) = i x
    rw [mvStrictSquareRootClosureMVHom_apply]
    exact DFunLike.congr_fun hα_comp x
  have hαβ : αMV.comp β = MVHom.id D :=
    hcl.eq_id_of_comp_eq (hα_inj.comp (eCinv.injective.comp hβ_inj))
      (by rw [MVHom.comp_assoc, hβ_comp, hα_comp_MV])
  have hβα_pmv :
      pmvComp instC instPMV_C instC eCinvHom
        (pmvComp instC instPMV_D instPMV_C β.toPseudoMVHom α) =
      @PseudoMVHom.id (mvStrictSquareRootClosure M) instC :=
    @IsStrictSquareRootClosure.eq_id_of_comp_eq M (mvStrictSquareRootClosure M) instPMV_M instC
      sC (mvStrictSquareRootClosureHom M) hclC _ (eCinv.injective.comp (hβ_inj.comp hα_inj)) <| by
      refine @PseudoMVHom.ext _ _ instPMV_M instC _ _ fun x ↦ ?_
      change β (α (mvStrictSquareRootClosureHom M x)) = mvStrictSquareRootClosureHom M x
      have hα_pt : α (mvStrictSquareRootClosureHom M x) = i x :=
        DFunLike.congr_fun hα_comp x
      rw [hα_pt, ← MVHom.comp_apply β i x, hβ_comp, mvStrictSquareRootClosureMVHom_apply]
  have hβα : β.comp αMV = MVHom.id (mvStrictSquareRootClosure M) :=
    MVHom.ext fun y ↦ DFunLike.congr_fun hβα_pmv y
  let eMV : MVEquiv D (mvStrictSquareRootClosure M) :=
    { toFun := β, invFun := αMV
      left_inv := fun x ↦ DFunLike.congr_fun hαβ x
      right_inv := fun y ↦ DFunLike.congr_fun hβα y
      map_mvZero' := β.map_mvZero, map_mvNeg' := β.map_mvNeg, map_mvAdd' := β.map_mvAdd }
  let ePMV : @PseudoMVEquiv (mvStrictSquareRootClosure M) D instC instPMV_D :=
    pmvTrans instC instPMV_C instPMV_D eC (MVEquiv.equivPseudoMVEquiv eMV.symm)
  let ePMVHom := @PseudoMVEquiv.toPseudoMVHom _ _ instC instPMV_D ePMV
  have hePMV_comp :
      pmvComp instPMV_M instC instPMV_D ePMVHom (mvStrictSquareRootClosureHom M) =
      i.toPseudoMVHom := @PseudoMVHom.ext _ _ instPMV_M instPMV_D _ _ fun x ↦ by
    change αMV (mvStrictSquareRootClosureHom M x) = i x
    rw [← mvStrictSquareRootClosureMVHom_apply (M := M)]
    exact DFunLike.congr_fun hα_comp_MV x
  exact ⟨hePMV_comp ▸ @IsStrictSquareRootClosure.of_equiv_right M (mvStrictSquareRootClosure M) D
    instPMV_M instC instPMV_D sC (mvStrictSquareRootClosureHom M) r hclC ePMV hr_strict, ⟨eMV⟩⟩

/-- MV-algebra version of Theorem `\label{n90}` using a half-unit `c` satisfying
`MVAlgebra.mvAdd c c = MVAlgebra.mvOne ∧ MVAlgebra.mvMul c c = MVAlgebra.mvZero`. -/
theorem isStrictSquareRootClosure_of_isSquareRootClosure_of_halfUnit
    {M D : Type u} [MVAlgebra M] [MVAlgebra D] {r : D → D} {i : MVHom M D}
    (hcl : IsSquareRootClosure r i)
    (hc : ∃ c : M, MVAlgebra.mvAdd c c = MVAlgebra.mvOne ∧ MVAlgebra.mvMul c c = MVAlgebra.mvZero) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    let _ : PseudoMVAlgebra D := MVAlgebra.toPseudoMVAlgebra D
    IsStrictSquareRootClosure r i.toPseudoMVHom ∧
      Nonempty (MVEquiv D (mvStrictSquareRootClosure M)) := by
  let instPMV_M := MVAlgebra.toPseudoMVAlgebra M
  obtain ⟨c, hadd, hmul⟩ := hc
  refine isStrictSquareRootClosure_of_isSquareRootClosure_of_exists_mvNeg_eq_self hcl ⟨c, ?_⟩
  have h1 : @LE.le M instPMV_M.toLE c (MVAlgebra.mvNeg c) := by
    rw [← @MVAlgebra.pNegL_toPseudoMVAlgebra M _ c,
      ← @PseudoMVAlgebra.pMul_eq_zero_iff_le_pNegL M instPMV_M]; exact hmul
  have h2 : @LE.le M instPMV_M.toLE (MVAlgebra.mvNeg c) c := by
    rw [@PseudoMVAlgebra.le_iff_pNegL_add_eq_one M instPMV_M,
      @MVAlgebra.pNegL_toPseudoMVAlgebra M _, MVAlgebra.mvNeg_neg]; exact hadd
  exact le_antisymm h2 h1

/-- Theorem `\label{n90}` (`main.tex:842-857`): if `M = UnitIntervalPseudoMV G u` over an abelian
unital $\ell$-group `(G, u)` contains $u/2$ (`∃ c : G, 2 • c = u`), then every square root closure
`(D, r, i)` of `M` is a strict square root closure of `M` and is isomorphic to
`mvStrictSquareRootClosure M`. -/
theorem isStrictSquareRootClosure_of_isSquareRootClosure_unitInterval
    {G : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)]
    (_hu : Order.IsStrongOrderUnit u) (h2u : ∃ c : G, 2 • c = u)
    {D : Type u} [MVAlgebra D] {r : D → D}
    {i : MVHom (UnitIntervalPseudoMV G u) D} (hcl : IsSquareRootClosure r i) :
    let _ : PseudoMVAlgebra (UnitIntervalPseudoMV G u) := MVAlgebra.toPseudoMVAlgebra _
    let _ : PseudoMVAlgebra D := MVAlgebra.toPseudoMVAlgebra D
    IsStrictSquareRootClosure r i.toPseudoMVHom ∧
      Nonempty (@PseudoMVEquiv D (mvStrictSquareRootClosure (UnitIntervalPseudoMV G u))
        (MVAlgebra.toPseudoMVAlgebra D)
        (instPseudoMVAlgebraMVStrictSquareRootClosure (UnitIntervalPseudoMV G u))) := by
  obtain ⟨c, hc⟩ := h2u
  have hc0 : 0 ≤ c :=
    (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (by decide : 0 < 2)).mp
      (by rw [nsmul_zero, hc]; exact Fact.out)
  have hcu : c ≤ u := by rw [← hc, two_nsmul]; exact le_add_of_nonneg_left hc0
  let cM : UnitIntervalPseudoMV G u := ⟨c, hc0, hcu⟩
  have hcM_neg : MVAlgebra.mvNeg cM = cM := UnitIntervalPseudoMV.ext <| by
    rw [UnitIntervalPseudoMV.val_mvNeg]
    change u - c = c
    rw [← hc, two_nsmul, add_sub_cancel_right]
  obtain ⟨hstr, ⟨eMV⟩⟩ :=
    isStrictSquareRootClosure_of_isSquareRootClosure_of_exists_mvNeg_eq_self hcl ⟨cM, hcM_neg⟩
  let M := UnitIntervalPseudoMV G u
  let instC := instPseudoMVAlgebraMVStrictSquareRootClosure M
  let instPMV_C := @MVAlgebra.toPseudoMVAlgebra _ (instMVAlgebraMVStrictSquareRootClosure M)
  exact ⟨hstr, ⟨pmvTrans (MVAlgebra.toPseudoMVAlgebra D) instPMV_C instC
    (MVEquiv.equivPseudoMVEquiv eMV) (pmvSymm instC instPMV_C (mvStrictClosureEquiv M))⟩⟩

end TheoremN90HalfUnit

section SplittingConditionNN12

/-- Splitting condition `\eqref{nn12}` for an element `a : M`: the canonical quotient product
`f : M → (I₁.Quotient × I₂.Quotient)` sends `a` to `(1, 0)`. -/
def IsBoolNonBoolSplitElement {M : Type*} [MVAlgebra M] (a : M) : Prop :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  let f := PseudoMVHom.prod (booleanPrimeNormalInf M).quotientMkHom
    (nonBooleanPrimeNormalInf M).quotientMkHom
  f a = (1, 0)

/-- Definitional `@[simp, grind =]` characterization of `IsBoolNonBoolSplitElement`. -/
@[simp, grind =]
theorem isBoolNonBoolSplitElement_iff {M : Type*} [MVAlgebra M] (a : M) :
    IsBoolNonBoolSplitElement a ↔
      let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
      (booleanPrimeNormalInf M).quotientMk a = 1 ∧
        (nonBooleanPrimeNormalInf M).quotientMk a = 0 := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  exact Prod.ext_iff

/-- Condition `\eqref{nn12}` (`main.tex:859-867`): existence of `a : M` with
`(a/I₁, a/I₂) = (1, 0)`. -/
def HasBoolNonBoolSplit (M : Type*) [MVAlgebra M] : Prop :=
  ∃ a : M, IsBoolNonBoolSplitElement a

/-- Definitional `@[simp, grind =]` characterization of `HasBoolNonBoolSplit`. -/
@[simp, grind =]
theorem hasBoolNonBoolSplit_iff (M : Type*) [MVAlgebra M] :
    HasBoolNonBoolSplit M ↔ ∃ a : M, IsBoolNonBoolSplitElement a := Iff.rfl

section SplitProps

variable {M : Type*} [MVAlgebra M]

private lemma splitMap_injective :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    Function.Injective (PseudoMVHom.prod (booleanPrimeNormalInf M).quotientMkHom
      (nonBooleanPrimeNormalInf M).quotientMkHom) := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  rw [PseudoMVHom.injective_iff_ker_eq_bot,
    ← inf_booleanPrimeNormalInf_nonBooleanPrimeNormalInf_of_isRepresentable
      (MVAlgebra.isRepresentablePseudoMV M)]
  ext x
  simp only [PseudoMVHom.mem_ker, PseudoMVIdeal.mem_inf, PseudoMVHom.prod_apply, Prod.mk_eq_zero,
    PseudoMVIdeal.quotientMkHom_apply, PseudoMVIdeal.quotientMk_eq_zero_iff]

/-- Any element satisfying `\eqref{nn12}` is Boolean. -/
theorem IsBoolNonBoolSplitElement.isBooleanElement {a : M} (ha : IsBoolNonBoolSplitElement a) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    IsBooleanElement a := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  rw [isBoolNonBoolSplitElement_iff] at ha
  rw [isBooleanElement_iff]
  apply splitMap_injective
  rw [map_add]
  exact Prod.ext (by simp [ha.1, add_one_eq_one]) (by simp [ha.2])

/-- Uniqueness of the splitting element `a` satisfying `\eqref{nn12}`. -/
theorem IsBoolNonBoolSplitElement.unique {a b : M} (ha : IsBoolNonBoolSplitElement a)
    (hb : IsBoolNonBoolSplitElement b) : a = b := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  rw [isBoolNonBoolSplitElement_iff] at ha hb
  exact splitMap_injective (Prod.ext (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm))

/-- If `a` satisfies `\eqref{nn12}`, then `nonBooleanPrimeNormalInf M = principal a`. -/
theorem IsBoolNonBoolSplitElement.nonBooleanPrimeNormalInf_eq_principal {a : M}
    (ha : IsBoolNonBoolSplitElement a) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    nonBooleanPrimeNormalInf M = PseudoMVIdeal.principal a := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  have ha_mem : a ∈ nonBooleanPrimeNormalInf M :=
    ((nonBooleanPrimeNormalInf M).quotientMk_eq_zero_iff).mp
      ((isBoolNonBoolSplitElement_iff a).mp ha).2
  refine le_antisymm (fun x hx ↦ ?_) (PseudoMVIdeal.principal_le_iff.mpr ha_mem)
  rw [PseudoMVIdeal.mem_principal_iff_le_of_isBooleanElement ha.isBooleanElement]
  have hx0 : (nonBooleanPrimeNormalInf M).quotientMk x = 0 :=
    ((nonBooleanPrimeNormalInf M).quotientMk_eq_zero_iff).mpr hx
  exact inf_eq_left.mp <| splitMap_injective <| by
    rw [map_inf]
    exact Prod.ext (by simp [((isBoolNonBoolSplitElement_iff a).mp ha).1])
      (by simp [hx0, ((isBoolNonBoolSplitElement_iff a).mp ha).2])

/-- If `a` satisfies `\eqref{nn12}`, then `booleanPrimeNormalInf M = principal (pNegL a)`. -/
theorem IsBoolNonBoolSplitElement.booleanPrimeNormalInf_eq_principal_pNegL {a : M}
    (ha : IsBoolNonBoolSplitElement a) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    booleanPrimeNormalInf M = PseudoMVIdeal.principal (pNegL a) := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  have ha1 := ((isBoolNonBoolSplitElement_iff a).mp ha).1
  have ha2 := ((isBoolNonBoolSplitElement_iff a).mp ha).2
  have hna_mem : pNegL a ∈ booleanPrimeNormalInf M := by
    rw [← (booleanPrimeNormalInf M).quotientMk_eq_zero_iff,
      (booleanPrimeNormalInf M).quotientMk_pNegL, ha1, pNegL_one_eq_zero]
  refine le_antisymm (fun x hx ↦ ?_) (PseudoMVIdeal.principal_le_iff.mpr hna_mem)
  rw [PseudoMVIdeal.mem_principal_iff_le_of_isBooleanElement ha.isBooleanElement.pNegL]
  have hx0 : (booleanPrimeNormalInf M).quotientMk x = 0 :=
    ((booleanPrimeNormalInf M).quotientMk_eq_zero_iff).mpr hx
  exact inf_eq_left.mp <| splitMap_injective <| by
    rw [map_inf, map_pNegL]
    exact Prod.ext (by simp [hx0, ha1, pNegL_one_eq_zero]) (by simp [ha2, pNegL_zero])

private def quotientPrincipalPNegLEquiv {b : M}
    (hb : @IsBooleanElement M (MVAlgebra.toPseudoMVAlgebra M) b)
    (I : @PseudoMVIdeal M (MVAlgebra.toPseudoMVAlgebra M))
    [@PseudoMVIdeal.IsNormalClass M (MVAlgebra.toPseudoMVAlgebra M) I]
    (hI : I = @PseudoMVIdeal.principal M (MVAlgebra.toPseudoMVAlgebra M)
      (@pNegL M (MVAlgebra.toPseudoMVAlgebra M) b)) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    PseudoMVEquiv I.Quotient (IntervalZero M b) := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  let π₁ : PseudoMVHom M (IntervalZero M b) :=
    (PseudoMVHom.fst _ _).comp hb.prodIntervalZeroEquiv.toPseudoMVHom
  have hle : I ≤ π₁.ker := fun x hx ↦ by
    rw [hI, PseudoMVIdeal.mem_principal_iff_le_of_isBooleanElement hb.pNegL] at hx
    rw [PseudoMVHom.mem_ker]; apply IntervalZero.ext
    change x ⊓ b = 0
    have h0 : x ⊓ b ≤ pNegL b ⊓ b := inf_le_inf_right b hx
    rwa [inf_comm (pNegL b) b, (isBooleanElement_iff_inf_pNegL_eq_zero b).mp hb,
      PseudoMVAlgebra.le_zero_iff] at h0
  let fwd := I.quotientLift π₁ hle
  refine
    { toFun := fwd, invFun := fun y ↦ I.quotientMk y.val
      left_inv := fun q ↦ I.quotient_induction_on q fun x ↦ by
        rw [PseudoMVIdeal.quotientLift_quotientMk]
        change I.quotientMk (x ⊓ b) = I.quotientMk x
        have hdecomp : x = (x ⊓ b) + (x ⊓ pNegL b) := by
          have h := hb.prodIntervalZeroEquiv.symm_apply_apply x
          rw [IsBooleanElement.prodIntervalZeroEquiv_symm_apply,
            IsBooleanElement.fst_val_prodIntervalZeroEquiv,
            IsBooleanElement.snd_val_prodIntervalZeroEquiv] at h
          exact h.symm
        conv_rhs => rw [hdecomp]
        have h0 : I.quotientMk (x ⊓ pNegL b) = 0 :=
          (I.quotientMk_eq_zero_iff).mpr <| by
            rw [hI, PseudoMVIdeal.mem_principal_iff_le_of_isBooleanElement hb.pNegL]
            exact inf_le_right
        rw [PseudoMVIdeal.quotientMk_add, h0, add_zero]
      right_inv := fun y ↦ IntervalZero.ext <| by
        rw [PseudoMVIdeal.quotientLift_quotientMk]; exact inf_eq_left.mpr y.val_le
      map_add' := map_add fwd, map_pNegL' := map_pNegL fwd, map_pNegR' := map_pNegR fwd }

/-- Canonical isomorphism `M / I₁ ≃ IntervalZero M a` for a splitting element `a`. -/
def IsBoolNonBoolSplitElement.quotientBooleanPrimeNormalInfEquiv {a : M}
    (ha : IsBoolNonBoolSplitElement a) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    PseudoMVEquiv (booleanPrimeNormalInf M).Quotient (IntervalZero M a) :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  quotientPrincipalPNegLEquiv ha.isBooleanElement (booleanPrimeNormalInf M)
    ha.booleanPrimeNormalInf_eq_principal_pNegL

/-- Canonical isomorphism `M / I₂ ≃ IntervalZero M (pNegL a)` for a splitting element `a`. -/
def IsBoolNonBoolSplitElement.quotientNonBooleanPrimeNormalInfEquiv {a : M}
    (ha : IsBoolNonBoolSplitElement a) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    PseudoMVEquiv (nonBooleanPrimeNormalInf M).Quotient (IntervalZero M (pNegL a)) :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  quotientPrincipalPNegLEquiv ha.isBooleanElement.pNegL (nonBooleanPrimeNormalInf M) <| by
    rw [ha.nonBooleanPrimeNormalInf_eq_principal, MVAlgebra.pNegL_toPseudoMVAlgebra,
      MVAlgebra.pNegL_toPseudoMVAlgebra, MVAlgebra.mvNeg_neg]

/-- For a splitting element `a`, the factor `IntervalZero M a` is Boolean. -/
theorem IsBoolNonBoolSplitElement.isBooleanPseudoMV_intervalZero {a : M}
    (ha : IsBoolNonBoolSplitElement a) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    IsBooleanPseudoMV (IntervalZero M a) :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  (IsBooleanPseudoMV.iff_of_equiv ha.quotientBooleanPrimeNormalInfEquiv).mp <|
    (isBooleanIdeal_iff_quotient_isBooleanPseudoMV (booleanPrimeNormalInf M)).mp
      (isBooleanIdeal_booleanPrimeNormalInf M)

/-- For a splitting element `a`, the factor `IntervalZero M (pNegL a)` is Boolean subdirectly
irreducible. -/
theorem IsBoolNonBoolSplitElement.isBooleanSubdirectlyIrreducible_intervalZero_pNegL {a : M}
    (ha : IsBoolNonBoolSplitElement a) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    IsBooleanSubdirectlyIrreducible (IntervalZero M (pNegL a)) :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  (IsBooleanSubdirectlyIrreducible.iff_of_equiv
    ha.quotientNonBooleanPrimeNormalInfEquiv).mp
      (isBooleanSubdirectlyIrreducible_quotient_nonBooleanPrimeNormalInf
        (MVAlgebra.isRepresentablePseudoMV M))

/-- For a splitting element `a`, `IntervalZero M (pNegL a)` has no Boolean prime normal ideals. -/
theorem IsBoolNonBoolSplitElement.booleanPrimeNormalIdeals_intervalZero_pNegL_eq_empty {a : M}
    (ha : IsBoolNonBoolSplitElement a) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    booleanPrimeNormalIdeals (IntervalZero M (pNegL a)) = ∅ := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  refine Set.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ ?_
  let π₂ : PseudoMVHom M (IntervalZero M (pNegL a)) :=
    (PseudoMVHom.snd _ _).comp ha.isBooleanElement.prodIntervalZeroEquiv.toPseudoMVHom
  have hmem : pNegL a ∈ Q.comap π₂ :=
    mem_booleanPrimeNormalInf.mp
      (ha.booleanPrimeNormalInf_eq_principal_pNegL.symm ▸ PseudoMVIdeal.mem_principal_self _)
      _ (comap_mem_booleanPrimeNormalIdeals π₂ hQ)
  have h1 : (1 : IntervalZero M (pNegL a)) ∈ Q := by
    rwa [PseudoMVIdeal.mem_comap, show π₂ (pNegL a) = 1 from IntervalZero.ext (inf_idem _)] at hmem
  exact hQ.1.ne_top ((PseudoMVIdeal.eq_top_iff_one_mem Q).mpr h1)

end SplitProps

end SplittingConditionNN12

section TheoremN10Classification

/-- Equivalence `booleanPrimeNormalIdeals M = ∅ ↔ booleanPrimeNormalInf M = ⊤`. -/
theorem booleanPrimeNormalIdeals_eq_empty_iff_booleanPrimeNormalInf_eq_top
    (M : Type*) [PseudoMVAlgebra M] :
    booleanPrimeNormalIdeals M = ∅ ↔ booleanPrimeNormalInf M = ⊤ := by
  refine ⟨fun h ↦ by rw [booleanPrimeNormalInf_def, h, sInf_empty], fun h ↦ ?_⟩
  exact Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦
    hP.1.ne_top (eq_top_iff.mpr (h ▸ sInf_le hP))

/-- Theorem `\label{n10}` Case (i) (`main.tex:872, 880-881`): if `booleanPrimeNormalInf M = ⊥`,
then `M` is Boolean and `(M, id, MVHom.id M)` is a square root closure of `M`. -/
theorem isBooleanPseudoMV_of_booleanPrimeNormalInf_eq_bot {M : Type u} [MVAlgebra M]
    (hI1 : @booleanPrimeNormalInf M (MVAlgebra.toPseudoMVAlgebra M) = ⊥) :
    @IsBooleanPseudoMV M (MVAlgebra.toPseudoMVAlgebra M) := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  rw [isBooleanPseudoMV_iff_forall_inf_pNegL]
  intro x
  have hx := (isBooleanIdeal_booleanPrimeNormalInf M).2 x
  rwa [hI1, PseudoMVIdeal.mem_bot] at hx

/-- Theorem `\label{n10}` Case (i) (`main.tex:872, 880-881`): when `booleanPrimeNormalInf M = ⊥`,
`(M, id, MVHom.id M)` is a square root closure of `M`. -/
theorem isSquareRootClosure_of_booleanPrimeNormalInf_eq_bot {M : Type u} [MVAlgebra M]
    (hI1 : @booleanPrimeNormalInf M (MVAlgebra.toPseudoMVAlgebra M) = ⊥) :
    IsSquareRootClosure (id : M → M) (MVHom.id M) :=
  isSquareRootClosure_id_of_isBoolean (isBooleanPseudoMV_of_booleanPrimeNormalInf_eq_bot hI1)

/-- Key strictness lemma for repaired Case (ii): if `booleanPrimeNormalIdeals M = ∅` and
`j : MVHom M N` is a homomorphism into an MV-algebra `N` with square root `s`, then `s` is
necessarily strict. -/
theorem isStrictSquareRoot_of_booleanPrimeNormalIdeals_eq_empty {M N : Type*}
    [MVAlgebra M] [MVAlgebra N]
    (hEmpty : @booleanPrimeNormalIdeals M (MVAlgebra.toPseudoMVAlgebra M) = ∅)
    {s : N → N} (hs : @IsSquareRoot N (MVAlgebra.toPseudoMVAlgebra N) s)
    (j : MVHom M N) :
    @IsStrictSquareRoot N (MVAlgebra.toPseudoMVAlgebra N) s := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  let _ : PseudoMVAlgebra N := MVAlgebra.toPseudoMVAlgebra N
  let v := booleanSquareRootPart s
  let πv : PseudoMVHom N (IntervalZero N v) :=
    (PseudoMVHom.fst _ _).comp
      hs.isBooleanElement_booleanSquareRootPart.prodIntervalZeroEquiv.toPseudoMVHom
  have _ : Subsingleton (IntervalZero N v) :=
    subsingleton_of_isBooleanPseudoMV_of_booleanPrimeNormalIdeals_eq_empty hEmpty
      hs.isBooleanElement_intervalZero_booleanSquareRootPart (πv.comp j.toPseudoMVHom)
  have hv0 : v = 0 := by
    have h10 := congrArg IntervalZero.val
      (Subsingleton.elim (1 : IntervalZero N v) (0 : IntervalZero N v))
    simpa [IntervalZero.val_one, IntervalZero.val_zero] using h10
  exact hs.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero.mpr hv0

/-- Theorem `\label{n10}` Case (ii) (repaired, `main.tex:873, 883-947`): whenever
`booleanPrimeNormalIdeals M = ∅`, `mvStrictSquareRootClosure M` is a square root closure of `M`. -/
theorem isSquareRootClosure_of_booleanPrimeNormalIdeals_eq_empty {M : Type u} [MVAlgebra M]
    (hEmpty : @booleanPrimeNormalIdeals M (MVAlgebra.toPseudoMVAlgebra M) = ∅) :
    IsSquareRootClosure (mvStrictSquareRootClosureRoot M) (mvStrictSquareRootClosureMVHom M) := by
  let instPMV_M := MVAlgebra.toPseudoMVAlgebra M
  let instC := instPseudoMVAlgebraMVStrictSquareRootClosure M
  let instCMV := instMVAlgebraMVStrictSquareRootClosure M
  let instPMV_C := @MVAlgebra.toPseudoMVAlgebra (mvStrictSquareRootClosure M) instCMV
  let eC := mvStrictClosureEquiv M
  let eCinv := pmvSymm instC instPMV_C eC
  let eCHom := @PseudoMVEquiv.toPseudoMVHom _ _ instC instPMV_C eC
  let eCinvHom := @PseudoMVEquiv.toPseudoMVHom _ _ instPMV_C instC eCinv
  have hclC := isStrictSquareRootClosure_mvStrictSquareRootClosure M
  rw [isSquareRootClosure_iff_existsUnique_injective]
  refine ⟨isSquareRoot_mvStrictSquareRootClosure M, mvStrictSquareRootClosureMVHom_injective M,
    fun N _ s hs j hj ↦ ?_⟩
  let instPMV_N := MVAlgebra.toPseudoMVAlgebra N
  have hs_strict : @IsStrictSquareRoot N instPMV_N s :=
    isStrictSquareRoot_of_booleanPrimeNormalIdeals_eq_empty hEmpty hs j
  obtain ⟨α, ⟨hα_inj, hα_comp, _⟩, hα_uniq⟩ :=
    @mvStrictSquareRootClosure_universal M _ N instPMV_N s hs_strict j.toPseudoMVHom hj
  let β : MVHom (mvStrictSquareRootClosure M) N :=
    @PseudoMVHom.toMVHom _ _ instCMV _ (pmvComp instPMV_C instC instPMV_N α eCinvHom)
  refine ⟨β, ⟨hα_inj.comp eCinv.injective, MVHom.ext fun x ↦ ?_⟩, fun γ ⟨hγ_inj, hγ_comp⟩ ↦ ?_⟩
  · change α (mvStrictSquareRootClosureMVHom M x) = j x
    rw [mvStrictSquareRootClosureMVHom_apply]; exact DFunLike.congr_fun hα_comp x
  · let γ' : @PseudoMVHom (mvStrictSquareRootClosure M) N instC instPMV_N :=
      pmvComp instC instPMV_C instPMV_N γ.toPseudoMVHom eCHom
    have hγ' : γ' = α := hα_uniq γ' ⟨hγ_inj.comp eC.injective,
      @PseudoMVHom.ext _ _ instPMV_M instPMV_N _ _ fun x ↦ by
        change γ (mvStrictSquareRootClosureHom M x) = j x
        rw [← mvStrictSquareRootClosureMVHom_apply (M := M)]
        exact DFunLike.congr_fun hγ_comp x,
      @PseudoMVHom.map_strictSquareRoot (mvStrictSquareRootClosure M) N instC instPMV_N
        (mvStrictSquareRootClosureRoot M) s hclC.1 hs_strict γ'⟩
    exact MVHom.ext fun y ↦ DFunLike.congr_fun hγ' y

/-- Equivalent form of Theorem `\label{n10}` Case (ii) (repaired) with
`booleanPrimeNormalInf M = ⊤`. -/
theorem isSquareRootClosure_of_booleanPrimeNormalInf_eq_top {M : Type u} [MVAlgebra M]
    (hI1 : @booleanPrimeNormalInf M (MVAlgebra.toPseudoMVAlgebra M) = ⊤) :
    IsSquareRootClosure (mvStrictSquareRootClosureRoot M) (mvStrictSquareRootClosureMVHom M) :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  isSquareRootClosure_of_booleanPrimeNormalIdeals_eq_empty
    ((booleanPrimeNormalIdeals_eq_empty_iff_booleanPrimeNormalInf_eq_top M).mpr hI1)

section CaseIII

/-- Structural inclusion `M → [0, a] × C([0, a⁻])` for a splitting element `a : M`. -/
@[expose] noncomputable def splitClosureInclusion {M : Type u} [MVAlgebra M] {a : M}
    (ha : IsBoolNonBoolSplitElement a) :
    @MVHom M
      (@IntervalZero M (MVAlgebra.toPseudoMVAlgebra M) a ×
        @mvStrictSquareRootClosure
          (@IntervalZero M (MVAlgebra.toPseudoMVAlgebra M)
            (@pNegL M (MVAlgebra.toPseudoMVAlgebra M) a))
          (intervalZeroMVAlgebra (@pNegL M (MVAlgebra.toPseudoMVAlgebra M) a)))
      _ (@MVAlgebra.instMVAlgebraProd _ _ (intervalZeroMVAlgebra a)
          (@instMVAlgebraMVStrictSquareRootClosure _
            (intervalZeroMVAlgebra (@pNegL M (MVAlgebra.toPseudoMVAlgebra M) a)))) :=
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  let _ : MVAlgebra (IntervalZero M a) := intervalZeroMVAlgebra a
  let _ : MVAlgebra (IntervalZero M (pNegL a)) := intervalZeroMVAlgebra (pNegL a)
  let mkProj (b : M) (hb : IsBooleanElement b) :
      @MVHom M (IntervalZero M b) _ (intervalZeroMVAlgebra b) :=
    let _ : MVAlgebra (IntervalZero M b) := intervalZeroMVAlgebra b
    { toFun := fun x ↦ ⟨x ⊓ b, inf_le_right⟩
      map_mvZero' := IntervalZero.ext (inf_eq_left.mpr (zero_le b))
      map_mvNeg' := fun x ↦ IntervalZero.ext <| by
        change MVAlgebra.mvNeg x ⊓ b =
          (@pNegL (IntervalZero M b) IntervalZero.instPseudoMVAlgebra ⟨x ⊓ b, inf_le_right⟩).val
        rw [IntervalZero.val_pNegL, hb.pMul_eq_inf_left, ← MVAlgebra.pNegL_toPseudoMVAlgebra,
          pNegL_inf, inf_sup_left, (isBooleanElement_iff_inf_pNegL_eq_zero b).mp hb,
          sup_eq_left.mpr (zero_le _), inf_comm]
      map_mvAdd' := fun x y ↦ IntervalZero.ext <| by
        have h := congrArg (fun p ↦ p.1.val) (map_add hb.prodIntervalZeroEquiv.toPseudoMVHom x y)
        change (x + y) ⊓ b =
          (⟨x ⊓ b, inf_le_right⟩ + ⟨y ⊓ b, inf_le_right⟩ : IntervalZero M b).val
        rw [IntervalZero.val_add_of_isBooleanElement hb]
        simp only [PseudoMVEquiv.toPseudoMVHom_apply] at h
        rw [IsBooleanElement.fst_val_prodIntervalZeroEquiv, Prod.fst_add,
          IntervalZero.val_add_of_isBooleanElement hb,
          IsBooleanElement.fst_val_prodIntervalZeroEquiv,
          IsBooleanElement.fst_val_prodIntervalZeroEquiv] at h
        dsimp only
        exact h }
  let haB := ha.isBooleanElement
  MVHom.prod (mkProj a haB)
    ((mvStrictSquareRootClosureMVHom (IntervalZero M (pNegL a))).comp
      (mkProj (pNegL a) haB.pNegL))

/-- Unapplied definitional unfolding of `splitClosureInclusion`. -/
theorem splitClosureInclusion_def {M : Type u} [MVAlgebra M] {a : M}
    (ha : IsBoolNonBoolSplitElement a) :
    ⇑(splitClosureInclusion ha) = fun x : M ↦
      (@IntervalZero.mk M (MVAlgebra.toPseudoMVAlgebra M) a
          (@Min.min M (MVAlgebra.toPseudoMVAlgebra M).toMin x a)
          (@inf_le_right M (MVAlgebra.toPseudoMVAlgebra M).toSemilatticeInf x a),
        @mvStrictSquareRootClosureMVHom _
          (intervalZeroMVAlgebra (@pNegL M (MVAlgebra.toPseudoMVAlgebra M) a))
          (@IntervalZero.mk M (MVAlgebra.toPseudoMVAlgebra M)
            (@pNegL M (MVAlgebra.toPseudoMVAlgebra M) a)
            (@Min.min M (MVAlgebra.toPseudoMVAlgebra M).toMin x
              (@pNegL M (MVAlgebra.toPseudoMVAlgebra M) a))
            (@inf_le_right M (MVAlgebra.toPseudoMVAlgebra M).toSemilatticeInf x
              (@pNegL M (MVAlgebra.toPseudoMVAlgebra M) a)))) :=
  rfl

/-- Pointwise evaluation formula for `splitClosureInclusion`. -/
@[simp]
theorem splitClosureInclusion_apply {M : Type u} [MVAlgebra M] {a : M}
    (ha : IsBoolNonBoolSplitElement a) (x : M) :
    splitClosureInclusion ha x =
      (@IntervalZero.mk M (MVAlgebra.toPseudoMVAlgebra M) a
          (@Min.min M (MVAlgebra.toPseudoMVAlgebra M).toMin x a)
          (@inf_le_right M (MVAlgebra.toPseudoMVAlgebra M).toSemilatticeInf x a),
        @mvStrictSquareRootClosureMVHom _
          (intervalZeroMVAlgebra (@pNegL M (MVAlgebra.toPseudoMVAlgebra M) a))
          (@IntervalZero.mk M (MVAlgebra.toPseudoMVAlgebra M)
            (@pNegL M (MVAlgebra.toPseudoMVAlgebra M) a)
            (@Min.min M (MVAlgebra.toPseudoMVAlgebra M).toMin x
              (@pNegL M (MVAlgebra.toPseudoMVAlgebra M) a))
            (@inf_le_right M (MVAlgebra.toPseudoMVAlgebra M).toSemilatticeInf x
              (@pNegL M (MVAlgebra.toPseudoMVAlgebra M) a)))) :=
  rfl

private lemma intervalZero_add_comm {M : Type*} [MVAlgebra M] (b : M) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    ∀ x y : IntervalZero M b, x + y = y + x := fun x y ↦
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  IntervalZero.ext <| by
    rw [IntervalZero.val_add, IntervalZero.val_add,
      show x.val + y.val = y.val + x.val from MVAlgebra.mvAdd_comm x.val y.val]

private lemma split_booleanSquareRootPart_le {M N : Type*} [MVAlgebra M] [MVAlgebra N] {a : M}
    (ha : IsBoolNonBoolSplitElement a) {s : N → N}
    (hs : @IsSquareRoot N (MVAlgebra.toPseudoMVAlgebra N) s)
    {j : MVHom M N} (hj : Function.Injective j) :
    let instPMV_M := MVAlgebra.toPseudoMVAlgebra M
    let instPMV_N := MVAlgebra.toPseudoMVAlgebra N
    @LE.le N instPMV_N.toLE (j (@pNegL M instPMV_M a))
      (@pNegL N instPMV_N (@booleanSquareRootPart N instPMV_N s)) := by
  let instPMV_M := MVAlgebra.toPseudoMVAlgebra M
  let instPMV_N := MVAlgebra.toPseudoMVAlgebra N
  have hmemI1 : @pNegL M instPMV_M a ∈ @booleanPrimeNormalInf M instPMV_M := by
    rw [ha.booleanPrimeNormalInf_eq_principal_pNegL]; exact PseudoMVIdeal.mem_principal_self _
  have hpull := (@booleanPrimeNormalInf_eq_comap_inf_of_injective M N instPMV_M instPMV_N
    MVAlgebra.mvAdd_comm j.toPseudoMVHom hj).le hmemI1
  rw [PseudoMVIdeal.mem_comap, PseudoMVIdeal.mem_inf,
    @booleanPrimeNormalInf_eq_principal_pNegL N instPMV_N (MVAlgebra.isRepresentablePseudoMV N)
      s hs] at hpull
  exact (PseudoMVIdeal.mem_principal_iff_le_of_isBooleanElement
    hs.isBooleanElement_booleanSquareRootPart.pNegL).mp hpull.1

private lemma split_descend_isStrictSquareRoot {N : Type*} [MVAlgebra N] {s : N → N}
    (hs : @IsSquareRoot N (MVAlgebra.toPseudoMVAlgebra N) s)
    {e₂ : N} (he₂B : @IsBooleanElement N (MVAlgebra.toPseudoMVAlgebra N) e₂)
    (hv_le : @LE.le N (MVAlgebra.toPseudoMVAlgebra N).toLE e₂
      (@pNegL N (MVAlgebra.toPseudoMVAlgebra N) (@booleanSquareRootPart N
        (MVAlgebra.toPseudoMVAlgebra N) s))) :
    let instPMV_N := MVAlgebra.toPseudoMVAlgebra N
    let instNe₂ : PseudoMVAlgebra (IntervalZero N e₂) := IntervalZero.instPseudoMVAlgebra
    let πe₂ : @PseudoMVHom N (IntervalZero N e₂) instPMV_N instNe₂ :=
      pmvComp instPMV_N _ instNe₂
        (pmvFst (IntervalZero N e₂) (IntervalZero N (@pNegL N instPMV_N e₂)) instNe₂ _)
        he₂B.prodIntervalZeroEquiv.toPseudoMVHom
    let hsurj : Function.Surjective πe₂ :=
      fun y ↦ ⟨y.val, IntervalZero.ext (inf_eq_left.mpr y.val_le)⟩
    @IsStrictSquareRoot (IntervalZero N e₂) instNe₂
      (@descendSquareRootMap (@PseudoMVHom N (IntervalZero N e₂) instPMV_N instNe₂) N
        (IntervalZero N e₂) _ s πe₂ hsurj) := by
  let instPMV_N := MVAlgebra.toPseudoMVAlgebra N
  let instNe₂ : PseudoMVAlgebra (IntervalZero N e₂) := IntervalZero.instPseudoMVAlgebra
  let πe₂ : @PseudoMVHom N (IntervalZero N e₂) instPMV_N instNe₂ :=
    pmvComp instPMV_N _ instNe₂
      (pmvFst (IntervalZero N e₂) (IntervalZero N (@pNegL N instPMV_N e₂)) instNe₂ _)
      he₂B.prodIntervalZeroEquiv.toPseudoMVHom
  have hsurj : Function.Surjective πe₂ :=
    fun y ↦ ⟨y.val, IntervalZero.ext (inf_eq_left.mpr y.val_le)⟩
  let t := @descendSquareRootMap (@PseudoMVHom N (IntervalZero N e₂) instPMV_N instNe₂) N
    (IntervalZero N e₂) _ s πe₂ hsurj
  have ht_sq : @IsSquareRoot (IntervalZero N e₂) instNe₂ t :=
    hs.isSquareRoot_descendSquareRootMap hsurj
  rw [@IsSquareRoot.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero _ instNe₂ t ht_sq]
  apply IntervalZero.ext
  have h0eq : t (πe₂ 0) = πe₂ (s 0) := hs.descendSquareRootMap_apply_map hsurj 0
  rw [map_zero πe₂] at h0eq
  have hb_eq : @booleanSquareRootPart (IntervalZero N e₂) instNe₂ t =
      πe₂ (@booleanSquareRootPart N instPMV_N s) := by
    rw [booleanSquareRootPart_def, h0eq, ← map_pNegL πe₂, ← map_pMul πe₂]; rfl
  rw [hb_eq]
  change @booleanSquareRootPart N instPMV_N s ⊓ e₂ = 0
  have h0 : @booleanSquareRootPart N instPMV_N s ⊓ e₂ ≤
      @booleanSquareRootPart N instPMV_N s ⊓
        @pNegL N instPMV_N (@booleanSquareRootPart N instPMV_N s) := inf_le_inf_left _ hv_le
  rwa [(isBooleanElement_iff_inf_pNegL_eq_zero _).mp hs.isBooleanElement_booleanSquareRootPart,
    PseudoMVAlgebra.le_zero_iff] at h0

private lemma inf_add_inf_pNegL {M : Type*} [MVAlgebra M] {a : M}
    (ha : @IsBooleanElement M (MVAlgebra.toPseudoMVAlgebra M) a) (x : M) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    x ⊓ a + x ⊓ pNegL a = x := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  have h := ha.prodIntervalZeroEquiv.symm_apply_apply x
  rwa [IsBooleanElement.prodIntervalZeroEquiv_symm_apply,
    IsBooleanElement.fst_val_prodIntervalZeroEquiv,
    IsBooleanElement.snd_val_prodIntervalZeroEquiv] at h

/-- Theorem `\label{n10}` Case (iii) (`main.tex:874, 950-1013`): for any splitting element
`a : M`, `IntervalZero M a × mvStrictSquareRootClosure (IntervalZero M (pNegL a))` is a square
root closure of `M`. -/
theorem isSquareRootClosure_of_isBoolNonBoolSplitElement {M : Type u} [MVAlgebra M] {a : M}
    (ha : IsBoolNonBoolSplitElement a) :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    let _ : MVAlgebra (IntervalZero M a) := intervalZeroMVAlgebra a
    let _ : MVAlgebra (IntervalZero M (pNegL a)) := intervalZeroMVAlgebra (pNegL a)
    IsSquareRootClosure
      (Prod.map id (mvStrictSquareRootClosureRoot (IntervalZero M (pNegL a))))
      (splitClosureInclusion ha) := by
  let instPMV_M := MVAlgebra.toPseudoMVAlgebra M
  let instA : PseudoMVAlgebra (IntervalZero M a) := IntervalZero.instPseudoMVAlgebra
  let instB : PseudoMVAlgebra (IntervalZero M (pNegL a)) := IntervalZero.instPseudoMVAlgebra
  let instMVA : MVAlgebra (IntervalZero M a) := intervalZeroMVAlgebra a
  let instMVB : MVAlgebra (IntervalZero M (pNegL a)) := intervalZeroMVAlgebra (pNegL a)
  let C := @mvStrictSquareRootClosure (IntervalZero M (pNegL a)) instMVB
  let instC : PseudoMVAlgebra C :=
    @instPseudoMVAlgebraMVStrictSquareRootClosure (IntervalZero M (pNegL a)) instMVB
  let instCMV : MVAlgebra C :=
    @instMVAlgebraMVStrictSquareRootClosure (IntervalZero M (pNegL a)) instMVB
  let instProd := @MVAlgebra.instMVAlgebraProd (IntervalZero M a) C instMVA instCMV
  let rC := @mvStrictSquareRootClosureRoot (IntervalZero M (pNegL a)) instMVB
  let iB := @mvStrictSquareRootClosureMVHom (IntervalZero M (pNegL a)) instMVB
  let iProd := splitClosureInclusion ha
  have haB := ha.isBooleanElement
  have hclB := @isStrictSquareRootClosure_mvStrictSquareRootClosure
    (IntervalZero M (pNegL a)) instMVB
  have hiB_inj : Function.Injective iB :=
    @mvStrictSquareRootClosureMVHom_injective (IntervalZero M (pNegL a)) instMVB
  have hA_sq : @IsSquareRoot (IntervalZero M a)
      (@MVAlgebra.toPseudoMVAlgebra (IntervalZero M a) instMVA) id :=
    (isSquareRoot_toPseudoMVAlgebra_ofAddComm_iff instA (intervalZero_add_comm a) id).mp <|
      (@isSquareRoot_id_iff_forall_isBooleanElement (IntervalZero M a) instA).mpr
        ha.isBooleanPseudoMV_intervalZero
  have hrC_sq : @IsSquareRoot C (@MVAlgebra.toPseudoMVAlgebra C instCMV) rC :=
    @isSquareRoot_mvStrictSquareRootClosure (IntervalZero M (pNegL a)) instMVB
  have hrProd_sq : @IsSquareRoot (IntervalZero M a × C)
      (@MVAlgebra.toPseudoMVAlgebra _ instProd) (Prod.map id rC) :=
    @isSquareRoot_prod_mv (IntervalZero M a) C instMVA instCMV id rC hA_sq hrC_sq
  have hiProd_inj : Function.Injective iProd := fun x y hxy ↦
    haB.prodIntervalZeroEquiv.injective
      (Prod.ext (congrArg (@Prod.fst (IntervalZero M a) C) hxy)
        (hiB_inj (congrArg (@Prod.snd (IntervalZero M a) C) hxy)))
  rw [isSquareRootClosure_iff_existsUnique_injective]
  refine ⟨hrProd_sq, hiProd_inj, fun N _ s hs j hj ↦ ?_⟩
  let instPMV_N := MVAlgebra.toPseudoMVAlgebra N
  let e₂ := j (@pNegL M instPMV_M a)
  have he₂_eq : e₂ = @pNegL N instPMV_N (j a) := j.map_mvNeg a
  have he₁B : @IsBooleanElement N instPMV_N (j a) := haB.map j.toPseudoMVHom
  have he₂B : @IsBooleanElement N instPMV_N e₂ := he₂_eq ▸ he₁B.pNegL
  let instNe₂ : PseudoMVAlgebra (IntervalZero N e₂) := IntervalZero.instPseudoMVAlgebra
  let πe₂ : @PseudoMVHom N (IntervalZero N e₂) instPMV_N instNe₂ :=
    pmvComp instPMV_N _ instNe₂
      (pmvFst (IntervalZero N e₂) (IntervalZero N (@pNegL N instPMV_N e₂)) instNe₂ _)
      he₂B.prodIntervalZeroEquiv.toPseudoMVHom
  have hπe₂_surj : Function.Surjective πe₂ :=
    fun y ↦ ⟨y.val, IntervalZero.ext (inf_eq_left.mpr y.val_le)⟩
  let t : IntervalZero N e₂ → IntervalZero N e₂ :=
    @descendSquareRootMap (@PseudoMVHom N (IntervalZero N e₂) instPMV_N instNe₂) N
      (IntervalZero N e₂) _ s πe₂ hπe₂_surj
  have ht_strict : @IsStrictSquareRoot (IntervalZero N e₂) instNe₂ t :=
    split_descend_isStrictSquareRoot hs he₂B (split_booleanSquareRootPart_le ha hs hj)
  let instPMV_B' := @MVAlgebra.toPseudoMVAlgebra (IntervalZero M (pNegL a)) instMVB
  let j₂MV : @PseudoMVHom (IntervalZero M (pNegL a)) (IntervalZero N e₂) instPMV_B' instNe₂ :=
    pmvComp instPMV_B' instB instNe₂ (intervalZeroMap j.toPseudoMVHom haB.pNegL)
      (@PseudoMVEquiv.toPseudoMVHom _ _ instPMV_B' instB
        (mvToAddCommEquiv instB (intervalZero_add_comm (pNegL a))))
  have hj₂_inj : Function.Injective j₂MV :=
    fun _ _ hxy ↦ IntervalZero.ext (hj (congrArg IntervalZero.val hxy))
  obtain ⟨α₂, ⟨hα₂_inj, hα₂_comp, _⟩, hα₂_uniq⟩ :=
    @mvStrictSquareRootClosure_universal (IntervalZero M (pNegL a)) instMVB
      (IntervalZero N e₂) instNe₂ t ht_strict j₂MV hj₂_inj
  let eC := @mvStrictClosureEquiv (IntervalZero M (pNegL a)) instMVB
  let eCinv := pmvSymm instC (@MVAlgebra.toPseudoMVAlgebra C instCMV) eC
  let eCinvHom :=
    @PseudoMVEquiv.toPseudoMVHom _ _ (@MVAlgebra.toPseudoMVAlgebra C instCMV) instC eCinv
  let eN12 : @PseudoMVEquiv (IntervalZero N e₂) (IntervalZero N (@pNegL N instPMV_N (j a)))
      instNe₂ IntervalZero.instPseudoMVAlgebra :=
    { toFun := fun y ↦ ⟨y.val, y.val_le.trans_eq he₂_eq⟩
      invFun := fun y ↦ ⟨y.val, y.val_le.trans_eq he₂_eq.symm⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun x y ↦ IntervalZero.ext <| by
        rw [IntervalZero.val_add_of_isBooleanElement he₁B.pNegL,
          IntervalZero.val_add_of_isBooleanElement he₂B]
      map_pNegL' := fun x ↦ IntervalZero.ext <| by
        rw [IntervalZero.val_pNegL, IntervalZero.val_pNegL]
        exact congrArg (fun z ↦ @pMul N instPMV_N z (@pNegL N instPMV_N x.val)) he₂_eq
      map_pNegR' := fun x ↦ IntervalZero.ext <| by
        rw [IntervalZero.val_pNegR, IntervalZero.val_pNegR]
        exact congrArg (fun z ↦ @pMul N instPMV_N (@pNegR N instPMV_N x.val) z) he₂_eq }
  let α : MVHom (IntervalZero M a × C) N :=
    let instPMV_A := @MVAlgebra.toPseudoMVAlgebra (IntervalZero M a) instMVA
    let instPMV_C := @MVAlgebra.toPseudoMVAlgebra C instCMV
    let α₁ : @PseudoMVHom (IntervalZero M a) (IntervalZero N (j a)) instPMV_A
        IntervalZero.instPseudoMVAlgebra :=
      pmvComp instPMV_A instA _ (intervalZeroMap j.toPseudoMVHom haB)
        (@PseudoMVEquiv.toPseudoMVHom _ _ instPMV_A instA
          (mvToAddCommEquiv instA (intervalZero_add_comm a)))
    let α₂' := pmvComp instPMV_C instNe₂ _ eN12.toPseudoMVHom
      (pmvComp instPMV_C instC instNe₂ α₂ eCinvHom)
    let instPMV_AB := @Prod.instPseudoMVAlgebraProd (IntervalZero M a) C instPMV_A instPMV_C
    let αProd := pmvProd _ _ instPMV_AB
      (pmvComp instPMV_AB instPMV_A _ α₁ (pmvFst (IntervalZero M a) C instPMV_A instPMV_C))
      (pmvComp instPMV_AB instPMV_C _ α₂' (pmvSnd (IntervalZero M a) C instPMV_A instPMV_C))
    let αPMV := pmvComp (@MVAlgebra.toPseudoMVAlgebra _ instProd) instPMV_AB instPMV_N
      (pmvComp instPMV_AB _ instPMV_N he₁B.prodIntervalZeroEquiv.symm.toPseudoMVHom αProd)
      (@PseudoMVEquiv.toPseudoMVHom _ _ (@MVAlgebra.toPseudoMVAlgebra _ instProd) instPMV_AB
        (@mvProdToProdEquiv (IntervalZero M a) C instMVA instCMV))
    @PseudoMVHom.toMVHom _ _ instProd _ αPMV
  have hα_inj : Function.Injective α := fun p q hpq ↦ by
    have h := he₁B.prodIntervalZeroEquiv.symm.injective hpq
    exact Prod.ext
      (IntervalZero.ext (hj (congrArg IntervalZero.val (congrArg Prod.fst h))))
      (eCinv.injective (hα₂_inj (eN12.injective (congrArg Prod.snd h))))
  have hα_comp : α.comp iProd = j := MVHom.ext fun x ↦ by
    have hsum : α (iProd x) = j (x ⊓ a) + (α₂ (@mvStrictSquareRootClosureHom
        (IntervalZero M (pNegL a)) instMVB ⟨x ⊓ pNegL a, inf_le_right⟩)).val :=
      IsBooleanElement.prodIntervalZeroEquiv_symm_apply he₁B _
    have hα₂_pt := DFunLike.congr_fun hα₂_comp ⟨x ⊓ pNegL a, inf_le_right⟩
    rw [PseudoMVHom.comp_apply] at hα₂_pt
    rw [MVHom.comp_apply, hsum, hα₂_pt]
    change j.toPseudoMVHom (x ⊓ a) + j.toPseudoMVHom (x ⊓ pNegL a) = j.toPseudoMVHom x
    rw [← map_add j.toPseudoMVHom, inf_add_inf_pNegL haB x]
  refine ⟨α, ⟨hα_inj, hα_comp⟩, fun β ⟨hβ_inj, hβ_comp⟩ ↦ ?_⟩
  have hβ_fst : ∀ x : IntervalZero M a, β (x, (0 : C)) = j x.val := fun x ↦ by
    have hx0 : (⟨x.val ⊓ pNegL a, inf_le_right⟩ : IntervalZero M (pNegL a)) =
        @MVAlgebra.mvZero _ instMVB :=
      IntervalZero.ext <| le_antisymm
        ((inf_le_inf_right _ x.val_le).trans_eq
          ((isBooleanElement_iff_inf_pNegL_eq_zero a).mp haB)) (zero_le _)
    have hix : iProd x.val = (x, (0 : C)) := Prod.ext (IntervalZero.ext (inf_eq_left.mpr x.val_le))
      (by change iB ⟨x.val ⊓ pNegL a, inf_le_right⟩ = (0 : C); rw [hx0, iB.map_mvZero]; rfl)
    rw [← hix, ← MVHom.comp_apply β iProd x.val, hβ_comp]
  have hiProd_na : iProd (@pNegL M instPMV_M a) = ((0 : IntervalZero M a), (1 : C)) := by
    dsimp only [iProd]
    rw [splitClosureInclusion_apply]
    refine Prod.ext (IntervalZero.ext <| by
        change @pNegL M instPMV_M a ⊓ a = 0
        rw [inf_comm]; exact (isBooleanElement_iff_inf_pNegL_eq_zero a).mp haB)
      (by
        have h1eq : (⟨@pNegL M instPMV_M a ⊓ @pNegL M instPMV_M a, inf_le_right⟩ :
            IntervalZero M (pNegL a)) = @MVAlgebra.mvOne _ instMVB := by
          rw [MVAlgebra.mvOne_def]
          refine IntervalZero.ext ?_
          change @pNegL M instPMV_M a ⊓ @pNegL M instPMV_M a =
            (@pNegL (IntervalZero M (@pNegL M instPMV_M a)) instB 0).val
          rw [@inf_idem M _ (@pNegL M instPMV_M a), IntervalZero.val_pNegL,
            IntervalZero.val_zero, pNegL_zero, pMul_one]
        change iB _ = (1 : C)
        rw [h1eq, iB.map_mvOne]
        exact UnitIntervalPseudoMV.ext
          (UnitIntervalPseudoMV.val_mvOne.trans UnitIntervalPseudoMV.val_one.symm))
  have hβ_snd_le : ∀ y : C, @LE.le N instPMV_N.toLE (β ((0 : IntervalZero M a), y)) e₂ := fun y ↦ by
    have hleC : @LE.le (IntervalZero M a × C) (@MVAlgebra.toPseudoMVAlgebra _ instProd).toLE
        ((0 : IntervalZero M a), y) ((0 : IntervalZero M a), (1 : C)) := by
      rw [@PseudoMVAlgebra.le_iff_pNegL_add_eq_one _ (@MVAlgebra.toPseudoMVAlgebra _ instProd)]
      have h1C : (1 : C) = @MVAlgebra.mvOne C instCMV :=
        UnitIntervalPseudoMV.ext
          (UnitIntervalPseudoMV.val_one.trans UnitIntervalPseudoMV.val_mvOne.symm)
      exact Prod.ext
        (by
          change MVAlgebra.mvAdd (MVAlgebra.mvNeg (@MVAlgebra.mvZero _ instMVA))
            (@MVAlgebra.mvZero _ instMVA) = MVAlgebra.mvOne
          rw [MVAlgebra.mvAdd_zero, ← MVAlgebra.mvOne_def])
        (by
          change MVAlgebra.mvAdd (MVAlgebra.mvNeg y) (1 : C) = MVAlgebra.mvOne
          rw [h1C, MVAlgebra.mvAdd_one])
    have hmono := @PseudoMVHomClass.monotone _ (IntervalZero M a × C) N
      (@MVAlgebra.toPseudoMVAlgebra _ instProd) instPMV_N _ _ β.toPseudoMVHom _ _ hleC
    change β ((0 : IntervalZero M a), y) ≤ β ((0 : IntervalZero M a), (1 : C)) at hmono
    rwa [← hiProd_na, ← MVHom.comp_apply β iProd, hβ_comp] at hmono
  have hmulC : ∀ y : C, ((0 : IntervalZero M a), @pNegL C instC y) =
      @MVAlgebra.mvMul (IntervalZero M a × C) instProd ((0 : IntervalZero M a), (1 : C))
        (MVAlgebra.mvNeg ((0 : IntervalZero M a), y)) := fun y ↦ by
    rw [MVAlgebra.mvMul_def]
    refine Prod.ext ?_ ?_
    · change (0 : IntervalZero M a) = @MVAlgebra.mvNeg (IntervalZero M a) instMVA
          (MVAlgebra.mvAdd (MVAlgebra.mvNeg (@MVAlgebra.mvZero _ instMVA))
            (MVAlgebra.mvNeg (MVAlgebra.mvNeg (@MVAlgebra.mvZero _ instMVA))))
      rw [MVAlgebra.mvNeg_neg, ← MVAlgebra.mvOne_def, MVAlgebra.mvOne_mvAdd, MVAlgebra.mvNeg_one]
      rfl
    · have h1C : (1 : C) = @MVAlgebra.mvOne C instCMV :=
        UnitIntervalPseudoMV.ext
          (UnitIntervalPseudoMV.val_one.trans UnitIntervalPseudoMV.val_mvOne.symm)
      change @pNegL C instC y = MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg (1 : C))
        (MVAlgebra.mvNeg (MVAlgebra.mvNeg y)))
      rw [h1C, MVAlgebra.mvNeg_one, MVAlgebra.mvNeg_neg, MVAlgebra.zero_mvAdd]
      rfl
  have hβmul : ∀ u v : IntervalZero M a × C,
      β (@pMul _ (@MVAlgebra.toPseudoMVAlgebra _ instProd) u v) = @pMul N instPMV_N (β u) (β v) :=
    fun u v ↦ @map_pMul _ (IntervalZero M a × C) N
      (@MVAlgebra.toPseudoMVAlgebra _ instProd) instPMV_N _ _ β.toPseudoMVHom u v
  let β₂ : @PseudoMVHom C (IntervalZero N e₂) instC instNe₂ :=
    { toFun := fun y ↦ ⟨β ((0 : IntervalZero M a), y), hβ_snd_le y⟩
      map_zero' := IntervalZero.ext (β.map_mvZero)
      map_add' := fun y₁ y₂ ↦ IntervalZero.ext <| by
        rw [IntervalZero.val_add_of_isBooleanElement he₂B]
        have hsum : ((0 : IntervalZero M a), y₁ + y₂) =
            @MVAlgebra.mvAdd (IntervalZero M a × C) instProd
              ((0 : IntervalZero M a), y₁) ((0 : IntervalZero M a), y₂) :=
          Prod.ext (MVAlgebra.mvAdd_zero (@MVAlgebra.mvZero _ instMVA)).symm rfl
        change β ((0 : IntervalZero M a), y₁ + y₂) = _
        rw [hsum, β.map_mvAdd]; rfl
      map_pNegL' := fun y ↦ IntervalZero.ext <| by
        rw [IntervalZero.val_pNegL]
        change β ((0 : IntervalZero M a), @pNegL C instC y) =
          @pMul N instPMV_N e₂ (@pNegL N instPMV_N (β ((0 : IntervalZero M a), y)))
        rw [hmulC y, ← @MVAlgebra.pMul_toPseudoMVAlgebra (IntervalZero M a × C) instProd,
          hβmul, ← hiProd_na, ← MVHom.comp_apply β iProd, hβ_comp, β.map_mvNeg]; rfl
      map_pNegR' := fun y ↦ IntervalZero.ext <| by
        rw [IntervalZero.val_pNegR]
        change β ((0 : IntervalZero M a), @pNegR C instC y) =
          @pMul N instPMV_N (@pNegR N instPMV_N (β ((0 : IntervalZero M a), y))) e₂
        have hsymC : @pNegR C instC y = @pNegL C instC y :=
          (@PseudoMVAlgebra.isSymmetricPseudoMV_of_add_comm C instC
            (mvStrictSquareRootClosure_add_comm (IntervalZero M (pNegL a))) y).symm
        have hsymN : @pNegR N instPMV_N (β ((0 : IntervalZero M a), y)) =
            @pNegL N instPMV_N (β ((0 : IntervalZero M a), y)) :=
          (MVAlgebra.isSymmetricPseudoMV N _).symm
        rw [hsymC, hsymN, ← he₂B.pMul_comm, hmulC y,
          ← @MVAlgebra.pMul_toPseudoMVAlgebra (IntervalZero M a × C) instProd,
          hβmul, ← hiProd_na, ← MVHom.comp_apply β iProd, hβ_comp, β.map_mvNeg]; rfl }
  have hβ₂_inj : Function.Injective β₂ := fun x₁ x₂ hy ↦
    congrArg Prod.snd
      (hβ_inj (show β ((0 : IntervalZero M a), x₁) = β ((0 : IntervalZero M a), x₂) from
        congrArg IntervalZero.val hy))
  have hβ₂_comp : pmvComp instPMV_B' instC instNe₂ β₂
      (@mvStrictSquareRootClosureHom (IntervalZero M (pNegL a)) instMVB) = j₂MV := by
    refine @PseudoMVHom.ext _ _ instPMV_B' instNe₂ _ _ fun b ↦ IntervalZero.ext <| ?_
    change β ((0 : IntervalZero M a), iB b) = j b.val
    have hib : iProd b.val = ((0 : IntervalZero M a), iB b) := by
      dsimp only [iProd]
      rw [splitClosureInclusion_apply]
      exact Prod.ext
        (IntervalZero.ext <| le_antisymm
          ((inf_le_inf_right a b.val_le).trans_eq
            (by rw [inf_comm]; exact (isBooleanElement_iff_inf_pNegL_eq_zero a).mp haB))
          (zero_le _))
        (congrArg iB (IntervalZero.ext (inf_eq_left.mpr b.val_le)))
    rw [← hib, ← MVHom.comp_apply β iProd b.val, hβ_comp]
  have hβ₂_eq : β₂ = α₂ := hα₂_uniq β₂ ⟨hβ₂_inj, hβ₂_comp,
    @PseudoMVHom.map_strictSquareRoot C (IntervalZero N e₂) instC instNe₂ rC t
      hclB.1 ht_strict β₂⟩
  exact MVHom.ext fun p ↦ by
    have hp_sum : p = @MVAlgebra.mvAdd (IntervalZero M a × C) instProd
        (p.1, (0 : C)) ((0 : IntervalZero M a), p.2) :=
      Prod.ext (MVAlgebra.mvAdd_zero p.1).symm (MVAlgebra.zero_mvAdd p.2).symm
    have hα_sum : α p = j p.1.val + (α₂ p.2).val :=
      IsBooleanElement.prodIntervalZeroEquiv_symm_apply he₁B _
    calc
      β p = β (@MVAlgebra.mvAdd (IntervalZero M a × C) instProd
          (p.1, (0 : C)) ((0 : IntervalZero M a), p.2)) := congrArg β hp_sum
      _ = β (p.1, (0 : C)) + β ((0 : IntervalZero M a), p.2) := β.map_mvAdd _ _
      _ = j p.1.val + (β₂ p.2).val := by rw [hβ_fst p.1]; rfl
      _ = j p.1.val + (α₂ p.2).val := by rw [hβ₂_eq]
      _ = α p := hα_sum.symm

/-- Existence of a square root closure whenever `HasBoolNonBoolSplit M` holds. -/
theorem hasSquareRootClosure_of_hasBoolNonBoolSplit {M : Type u} [MVAlgebra M]
    (hsplit : HasBoolNonBoolSplit M) : HasSquareRootClosure M := by
  obtain ⟨a, ha⟩ := hsplit
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  let _ : MVAlgebra (IntervalZero M a) := intervalZeroMVAlgebra a
  let _ : MVAlgebra (IntervalZero M (pNegL a)) := intervalZeroMVAlgebra (pNegL a)
  exact ⟨IntervalZero M a × mvStrictSquareRootClosure (IntervalZero M (pNegL a)),
    inferInstance, _, _, isSquareRootClosure_of_isBoolNonBoolSplitElement ha⟩

end CaseIII

/-- Combined Theorem `\label{n10}` (`main.tex:869-1013`, repaired Case (ii)):
(i) `I₁ = ⊥` implies `M` is Boolean and `IsSquareRootClosure id (MVHom.id M)`;
(ii) `X(M)₁ = ∅` implies `mvStrictSquareRootClosure M` is a square root closure of `M`;
(iii) `I₁ ≠ ⊥`, `I₂ ≠ ⊥`, and `\eqref{nn12}` imply `∃ a ∉ {0, 1}` witnessing `\eqref{nn12}` such
that `[0, a] × C([0, a⁻])` is a square root closure of `M`. -/
theorem squareRootClosure_classification {M : Type u} [MVAlgebra M] :
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
    (booleanPrimeNormalInf M = ⊥ →
      IsBooleanPseudoMV M ∧ IsSquareRootClosure (id : M → M) (MVHom.id M)) ∧
    (booleanPrimeNormalIdeals M = ∅ →
      IsSquareRootClosure (mvStrictSquareRootClosureRoot M) (mvStrictSquareRootClosureMVHom M)) ∧
    (booleanPrimeNormalInf M ≠ ⊥ → nonBooleanPrimeNormalInf M ≠ ⊥ → HasBoolNonBoolSplit M →
      ∃ (a : M) (ha : IsBoolNonBoolSplitElement a), a ≠ 0 ∧ a ≠ 1 ∧
        let _ : MVAlgebra (IntervalZero M a) := intervalZeroMVAlgebra a
        let _ : MVAlgebra (IntervalZero M (pNegL a)) := intervalZeroMVAlgebra (pNegL a)
        IsSquareRootClosure
          (Prod.map id (mvStrictSquareRootClosureRoot (IntervalZero M (pNegL a))))
          (splitClosureInclusion ha)) := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  refine ⟨fun hI1 ↦ ⟨isBooleanPseudoMV_of_booleanPrimeNormalInf_eq_bot hI1,
      isSquareRootClosure_of_booleanPrimeNormalInf_eq_bot hI1⟩,
    fun hEmpty ↦ isSquareRootClosure_of_booleanPrimeNormalIdeals_eq_empty hEmpty,
    fun hI1 hI2 ⟨a, ha⟩ ↦ ?_⟩
  refine ⟨a, ha, ?_, ?_, isSquareRootClosure_of_isBoolNonBoolSplitElement ha⟩
  · rintro rfl
    exact hI2 (ha.nonBooleanPrimeNormalInf_eq_principal.trans PseudoMVIdeal.principal_zero)
  · rintro rfl
    exact hI1 (ha.booleanPrimeNormalInf_eq_principal_pNegL.trans
      (by rw [pNegL_one_eq_zero, PseudoMVIdeal.principal_zero]))

end TheoremN10Classification

end Papers.arxiv_2306_06114
