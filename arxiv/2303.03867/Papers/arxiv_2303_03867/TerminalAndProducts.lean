module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Boccali, Andrea Laretto, Fosco
   Loregian, Stefano Luneia, "Completeness for categories of generalized automata",
   arXiv:2303.03867, https://arxiv.org/abs/2303.03867, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2023.20. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.Endofunctor.Iterate
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Papers.arxiv_2303_03867.PullbackAndLimits

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Dynamics, Terminal Objects, and Products of $F$-Mealy Machines

Formalization of Construction 3.2, Claim 3.4, the
discrete-limits half of Theorem 3.6, and Remark 3.7 for `F`-Mealy machines
from Guido Boccali, Andrea Laretto, Fosco Loregian, and Stefano Luneia, *Completeness for
categories of generalized automata* (`arXiv:2303.03867`, `DOI:10.4230/LIPIcs.CALCO.2023.20`). The
parallel development for `F`-Moore machines (Remark 3.3 and the `F`-Moore parts of Claim 3.4 and
Theorem 3.6) lives in `Papers.arxiv_2303_03867.MooreTerminalAndProducts`.

When `F : K ⥤ K` admits a right adjoint `R : K ⥤ K` (`adj : F ⊣ R`), iterating `adj` yields
`adjIter adj n : F.iter n ⊣ R.iter n`. For any `F`-Mealy machine `(E, d, s)`, iterating `d`
defines the `(n + 1)`-st skip maps `s_{n+1} : (F.iter (n + 1)).obj E ⟶ O`, whose mates assemble
into the dynamics morphism into `O_∞ = ∏ᶜ (fun n : ℕ ↦ (R.iter (n + 1)).obj O)` (yielding an
equivalence between families of skip maps and morphisms `E ⟶ O_∞`). When `K` admits countable
products, `O_∞` carries a canonical `F`-Mealy machine structure that is terminal; when `K`
additionally admits binary products, `FMealyMachine F O` is equivalent to coalgebras for
`A ↦ R.obj O ⨯ R.obj A` and `O_∞` realizes the terminal coalgebra; when `K` admits pullbacks,
binary products (and hence all finite products) of `F`-Mealy machines are constructed as pullbacks
over `O_∞`.

## Main declarations

- `Papers.arxiv_2303_03867.adjIter`: iterated adjunction `F.iter n ⊣ R.iter n` induced by
  `adj : F ⊣ R`.
- `Papers.arxiv_2303_03867.FMealyMachine.skipMap`,
  `Papers.arxiv_2303_03867.FMealyMachine.mateSkipMap`,
  `Papers.arxiv_2303_03867.FMealyMachine.dynamicsMap`,
  `Papers.arxiv_2303_03867.FMealyMachine.skipMapFamilyEquivDynamics`,
  `Papers.arxiv_2303_03867.FMealyMachine.skipMapFamilyEquivDynamics_skipMap`: `(n + 1)`-st skip
  maps, dynamics morphism into `∏ᶜ (fun n : ℕ ↦ (R.iter (n + 1)).obj O)`, and the equivalence
  between skip-map families and morphisms into `O_∞`.
- `Papers.arxiv_2303_03867.FMealyMachine.terminalObj`,
  `Papers.arxiv_2303_03867.FMealyMachine.terminalHom_existsUnique`,
  `Papers.arxiv_2303_03867.FMealyMachine.isTerminalTerminalObj`: Claim 3.4 and Remark 3.7
  establishing terminal objects in `FMealyMachine F O`.
- `Papers.arxiv_2303_03867.FMealyMachine.binaryProdObj`,
  `Papers.arxiv_2303_03867.FMealyMachine.isLimitBinaryProdCone`,
  `Papers.arxiv_2303_03867.FMealyMachine.hasFiniteProducts_of_hasCountableProducts_hasPullbacks`:
  Theorem 3.6 (`\label{limcolim}`, discrete limits) constructing binary and finite products of
  `F`-Mealy machines via pullbacks over `O_∞`.
- `Papers.arxiv_2303_03867.FMealyMachine.mealyStepFunctor`,
  `Papers.arxiv_2303_03867.FMealyMachine.equivCoalgebraStepFunctor`,
  `Papers.arxiv_2303_03867.FMealyMachine.isTerminal_toCoalgebra_terminalObj`: equivalence
  between `FMealyMachine F O` and `Endofunctor.Coalgebra (mealyStepFunctor R O)` showing
  `terminalObj adj O` realizes the terminal coalgebra of `A ↦ R O × R A`.

## Source correspondence

- Construction 3.2 (`\label{nth_skip}`, equation `\label{sheeft}`, `main-pearl.tex:301`):
  `adjIter`, `FMealyMachine.skipMap`, `FMealyMachine.mateSkipMap`, `FMealyMachine.dynamicsMap`,
  `FMealyMachine.skipMapFamilyEquivDynamics`,
  `FMealyMachine.skipMapFamilyEquivDynamics_skipMap`.
- Claim 3.4, Theorem 3.6 (`\label{limcolim}`, item `\ref{to_1}`), and
  Remark 3.7 (`main-pearl.tex:452-459`): `FMealyMachine.terminalObj`,
  `FMealyMachine.terminalHom_existsUnique`, `FMealyMachine.isTerminalTerminalObj`.
- Theorem 3.6 (`\label{limcolim}`, item `\ref{to_2}`, equation `\label{its_a_pb}`):
  `FMealyMachine.binaryProdObj`, `FMealyMachine.isLimitBinaryProdCone`,
  `FMealyMachine.hasFiniteProducts_of_hasCountableProducts_hasPullbacks`.
- Section 1 (`main-pearl.tex:115`) and Proof of Theorem 3.6 (`main-pearl.tex:364`):
  `FMealyMachine.mealyStepFunctor`, `FMealyMachine.equivCoalgebraStepFunctor`,
  `FMealyMachine.isTerminal_toCoalgebra_terminalObj`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_03867

open CategoryTheory CategoryTheory.Limits
open PaperLib.CategoryTheory.Functor (iter iterSuccIso' iterSuccIso'_zero_inv_app
  iterSuccIso'_succ_inv_app iter_succ_map)
open PaperLib.CategoryTheory.Endofunctor.Algebra (iterFunctor iterFunctor_zero_obj_str
  iterFunctor_succ_obj_str)

universe v u

section IteratedAdjunction

variable {K : Type u} [Category.{v} K] {F R : K ⥤ K}

/-- Iterating an adjunction `adj : F ⊣ R` `n` times produces `F.iter n ⊣ R.iter n`
(Construction 3.2). -/
def adjIter (adj : F ⊣ R) : ∀ n : ℕ, iter F n ⊣ iter R n
  | 0 => Adjunction.id
  | n + 1 => ((adjIter adj n).comp adj).ofNatIsoRight (iterSuccIso' R n).symm

@[simp]
lemma adjIter_zero (adj : F ⊣ R) : adjIter adj 0 = Adjunction.id := rfl

lemma adjIter_succ_homEquiv (adj : F ⊣ R) (n : ℕ) (X Y : K)
    (g : (iter F (n + 1)).obj X ⟶ Y) :
    (adjIter adj (n + 1)).homEquiv X Y g =
      (adjIter adj n).homEquiv X (R.obj Y) (adj.homEquiv ((iter F n).obj X) Y g) ≫
        (iterSuccIso' R n).inv.app Y := by
  let g' : (iter F n ⋙ F).obj X ⟶ Y := g
  change (((adjIter adj n).comp adj).ofNatIsoRight (iterSuccIso' R n).symm).homEquiv X Y g' =
    (adjIter adj n).homEquiv X (R.obj Y) (adj.homEquiv ((iter F n).obj X) Y g') ≫
      (iterSuccIso' R n).inv.app Y
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv,
    Equiv.trans_apply, Iso.symm_hom]

lemma adjIter_succ_homEquiv_left (adj : F ⊣ R) (m : ℕ) (X Y : K)
    (g : (iter F (m + 1)).obj X ⟶ Y) :
    (adjIter adj (m + 1)).homEquiv X Y g =
      adj.homEquiv X ((iter R m).obj Y)
        ((adjIter adj m).homEquiv (F.obj X) Y ((iterSuccIso' F m).inv.app X ≫ g)) := by
  induction m generalizing X Y with
  | zero =>
    rw [adjIter_succ_homEquiv, adjIter_zero, iterSuccIso'_zero_inv_app,
      iterSuccIso'_zero_inv_app]
    let g' : F.obj ((iter F 0).obj X) ⟶ Y := g
    have h0 :
        (Adjunction.id.homEquiv X (R.obj Y)) ((adj.homEquiv ((iter F 0).obj X) Y) g') =
        (adj.homEquiv X Y) g := by
      let k : (𝟭 K).obj X ⟶ (𝟭 K).obj (R.obj Y) := (adj.homEquiv ((iter F 0).obj X) Y) g'
      change (Adjunction.id.homEquiv X (R.obj Y)) k = k
      rw [Adjunction.homEquiv_unit, Adjunction.id_unit, NatTrans.id_app, Functor.id_map]
      exact Category.id_comp k
    have h1 :
        (Adjunction.id.homEquiv (F.obj X) Y) (𝟙 (F.obj X) ≫ g) = g := by
      rw [Adjunction.homEquiv_unit, Adjunction.id_unit, NatTrans.id_app, Functor.id_map]
      exact (Category.id_comp _).trans (Category.id_comp g)
    exact ((congrArg (· ≫ 𝟙 (R.obj Y)) h0).trans (Category.comp_id _)).trans
      (congrArg (adj.homEquiv X Y) h1).symm
  | succ m ih =>
    let g' : F.obj ((iter F (m + 1)).obj X) ⟶ Y := g
    change (adjIter adj (m + 1 + 1)).homEquiv X Y g' =
      adj.homEquiv X ((iter R (m + 1)).obj Y)
        ((adjIter adj (m + 1)).homEquiv (F.obj X) Y ((iterSuccIso' F (m + 1)).inv.app X ≫ g'))
    rw [adjIter_succ_homEquiv, ih X (R.obj Y) (adj.homEquiv ((iter F (m + 1)).obj X) Y g'),
      iterSuccIso'_succ_inv_app]
    have hnatR :
        adj.homEquiv X ((iter R m).obj (R.obj Y))
          ((adjIter adj m).homEquiv (F.obj X) (R.obj Y)
            ((iterSuccIso' F m).inv.app X ≫ adj.homEquiv ((iter F (m + 1)).obj X) Y g')) ≫
          R.map ((iterSuccIso' R m).inv.app Y) =
        adj.homEquiv X ((iter R (m + 1)).obj Y)
          (((adjIter adj m).homEquiv (F.obj X) (R.obj Y)
            ((iterSuccIso' F m).inv.app X ≫ adj.homEquiv ((iter F (m + 1)).obj X) Y g')) ≫
            (iterSuccIso' R m).inv.app Y) :=
      (adj.homEquiv_naturality_right _ ((iterSuccIso' R m).inv.app Y)).symm
    have hnatL :
        (iterSuccIso' F m).inv.app X ≫ adj.homEquiv ((iter F (m + 1)).obj X) Y g' =
          adj.homEquiv ((iter F m).obj (F.obj X)) Y
            (F.map ((iterSuccIso' F m).inv.app X) ≫ g') :=
      (adj.homEquiv_naturality_left ((iterSuccIso' F m).inv.app X) g').symm
    have hinner :
        ((adjIter adj m).homEquiv (F.obj X) (R.obj Y)
          ((iterSuccIso' F m).inv.app X ≫ adj.homEquiv ((iter F (m + 1)).obj X) Y g')) ≫
          (iterSuccIso' R m).inv.app Y =
        (adjIter adj (m + 1)).homEquiv (F.obj X) Y
          ((iterSuccIso' F (m + 1)).inv.app X ≫ g') :=
      ((congrArg (fun k ↦ (adjIter adj m).homEquiv (F.obj X) (R.obj Y) k ≫
        (iterSuccIso' R m).inv.app Y) hnatL).trans
        (adjIter_succ_homEquiv adj m (F.obj X) Y
          (F.map ((iterSuccIso' F m).inv.app X) ≫ g')).symm).trans
        (congrArg (fun k ↦ (adjIter adj (m + 1)).homEquiv (F.obj X) Y (k ≫ g'))
          (iterSuccIso'_succ_inv_app F m X).symm)
    exact hnatR.trans (congrArg (adj.homEquiv X ((iter R (m + 1)).obj Y)) hinner)

end IteratedAdjunction

section IteratedAlgebraHelper

variable {K : Type u} [Category.{v} K] (F : K ⥤ K)

/-- The `n`-fold iterated algebra structure morphism `(F.iter n).obj A.a ⟶ A.a` of an
`F`-algebra `A`, intertwined with `F.iterSuccIso' n`. -/
lemma iterFunctor_str_iterSuccIso'_inv (A : Endofunctor.Algebra F) (n : ℕ) :
    (iterSuccIso' F n).inv.app A.a ≫
      ((iterFunctor F (n + 1)).obj A).str =
    (iter F n).map A.str ≫ ((iterFunctor F n).obj A).str := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [iterSuccIso'_succ_inv_app, iterFunctor_succ_obj_str,
      iterFunctor_succ_obj_str, iter_succ_map]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ A.str) ((F.map_comp _ _).symm.trans (congrArg F.map ih))).trans
        ((congrArg (· ≫ A.str) (F.map_comp _ _)).trans (Category.assoc _ _ _)))

end IteratedAlgebraHelper

namespace FMealyMachine

variable {K : Type u} [Category.{v} K] {F R : K ⥤ K} {O : K}

section SkipAndDynamics

/-- The `(n + 1)`-st skip map `s_{n+1} : (F.iter (n + 1)).obj M.carrier ⟶ O` of an `F`-Mealy
machine `M` (Construction 3.2). -/
def skipMap (M : FMealyMachine F O) (n : ℕ) : (iter F (n + 1)).obj M.carrier ⟶ O :=
  F.map ((iterFunctor F n).obj ((toAlgebra F O).obj M)).str ≫ M.out

@[simp]
lemma skipMap_zero (M : FMealyMachine F O) : M.skipMap 0 = M.out := by
  rw [skipMap, iterFunctor_zero_obj_str]
  change F.map (𝟙 M.carrier) ≫ M.out = M.out
  rw [F.map_id]
  exact Category.id_comp M.out

lemma skipMap_succ (M : FMealyMachine F O) (n : ℕ) :
    M.skipMap (n + 1) =
      F.map (F.map ((iterFunctor F n).obj ((toAlgebra F O).obj M)).str ≫
        M.next) ≫ M.out :=
  rfl

lemma skipMap_iterSuccIso'_inv (M : FMealyMachine F O) (n : ℕ) :
    (iterSuccIso' F (n + 1)).inv.app M.carrier ≫ M.skipMap (n + 1) =
      (iter F (n + 1)).map M.next ≫ M.skipMap n := by
  dsimp only [skipMap]
  rw [iterSuccIso'_succ_inv_app, iter_succ_map]
  have h1 := iterFunctor_str_iterSuccIso'_inv F ((toAlgebra F O).obj M) n
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ M.out) ((F.map_comp _ _).symm.trans (congrArg F.map h1))).trans
      ((congrArg (· ≫ M.out) (F.map_comp _ _)).trans (Category.assoc _ _ _)))

/-- The mate `\bar{s}_{n+1} : M.carrier ⟶ (R.iter (n + 1)).obj O` of the `(n + 1)`-st skip map
under `adj : F ⊣ R` (Construction 3.2). -/
def mateSkipMap (adj : F ⊣ R) (M : FMealyMachine F O) (n : ℕ) :
    M.carrier ⟶ (iter R (n + 1)).obj O :=
  (adjIter adj (n + 1)).homEquiv M.carrier O (M.skipMap n)

@[simp]
lemma mateSkipMap_zero (adj : F ⊣ R) (M : FMealyMachine F O) :
    M.mateSkipMap adj 0 = adj.homEquiv M.carrier O M.out := by
  rw [mateSkipMap, adjIter_succ_homEquiv, adjIter_zero, iterSuccIso'_zero_inv_app]
  have h0 :
      (Adjunction.id.homEquiv M.carrier (R.obj O))
        ((adj.homEquiv ((iter F 0).obj M.carrier) O) (M.skipMap 0)) =
      (adj.homEquiv M.carrier O) (M.skipMap 0) := by
    let k : (𝟭 K).obj M.carrier ⟶ (𝟭 K).obj (R.obj O) :=
      (adj.homEquiv ((iter F 0).obj M.carrier) O) (M.skipMap 0)
    change (Adjunction.id.homEquiv M.carrier (R.obj O)) k = k
    rw [Adjunction.homEquiv_unit, Adjunction.id_unit, NatTrans.id_app, Functor.id_map]
    exact Category.id_comp k
  exact ((congrArg (· ≫ 𝟙 (R.obj O)) h0).trans (Category.comp_id _)).trans
    (congrArg (adj.homEquiv M.carrier O) (skipMap_zero M))

lemma mateSkipMap_succ (adj : F ⊣ R) (M : FMealyMachine F O) (n : ℕ) :
    M.mateSkipMap adj (n + 1) =
      adj.homEquiv M.carrier ((iter R (n + 1)).obj O) (M.next ≫ M.mateSkipMap adj n) := by
  dsimp only [mateSkipMap]
  rw [adjIter_succ_homEquiv_left, skipMap_iterSuccIso'_inv, Adjunction.homEquiv_naturality_left]

lemma mateSkipMap_natural (adj : F ⊣ R) {M N : FMealyMachine F O} (f : M ⟶ N) (n : ℕ) :
    f.hom ≫ N.mateSkipMap adj n = M.mateSkipMap adj n := by
  induction n with
  | zero =>
    rw [mateSkipMap_zero, mateSkipMap_zero]
    exact (adj.homEquiv_naturality_left f.hom N.out).symm.trans
      (congrArg (adj.homEquiv M.carrier O) f.out_comm)
  | succ n ih =>
    rw [mateSkipMap_succ, mateSkipMap_succ]
    refine (adj.homEquiv_naturality_left f.hom (N.next ≫ N.mateSkipMap adj n)).symm.trans ?_
    refine congrArg (adj.homEquiv M.carrier ((iter R (n + 1)).obj O)) ?_
    rw [← Category.assoc, f.next_comm, Category.assoc, ih]

variable [HasCountableProducts K]

/-- The infinite dynamics morphism `\bar{s}_∞ : M.carrier ⟶ ∏ᶜ (fun n : ℕ ↦ (R.iter (n + 1)).obj O)`
collecting all mates of skip maps of `M` (Construction 3.2). -/
noncomputable def dynamicsMap (adj : F ⊣ R) (M : FMealyMachine F O) :
    M.carrier ⟶ ∏ᶜ fun n : ℕ ↦ (iter R (n + 1)).obj O :=
  Pi.lift fun n ↦ M.mateSkipMap adj n

@[reassoc]
lemma dynamicsMap_π (adj : F ⊣ R) (M : FMealyMachine F O) (n : ℕ) :
    M.dynamicsMap adj ≫ Pi.π (fun k : ℕ ↦ (iter R (k + 1)).obj O) n = M.mateSkipMap adj n :=
  limit.lift_π _ (Discrete.mk n)

@[reassoc (attr := simp)]
lemma dynamicsMap_natural (adj : F ⊣ R) {M N : FMealyMachine F O} (f : M ⟶ N) :
    f.hom ≫ N.dynamicsMap adj = M.dynamicsMap adj := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, dynamicsMap_π, dynamicsMap_π, mateSkipMap_natural]

/-- Bijection between families of `(n + 1)`-st skip maps `(F.iter (n + 1)).obj E ⟶ O` and
morphisms `E ⟶ ∏ᶜ (fun n : ℕ ↦ (R.iter (n + 1)).obj O)` (Construction 3.2,
`main-pearl.tex:301`). -/
noncomputable def skipMapFamilyEquivDynamics (adj : F ⊣ R) (E : K) :
    (∀ n : ℕ, (iter F (n + 1)).obj E ⟶ O) ≃ (E ⟶ ∏ᶜ fun n : ℕ ↦ (iter R (n + 1)).obj O) where
  toFun s := Pi.lift fun n ↦ (adjIter adj (n + 1)).homEquiv E O (s n)
  invFun g n := ((adjIter adj (n + 1)).homEquiv E O).symm (g ≫ Pi.π _ n)
  left_inv s := by
    funext n
    dsimp only
    rw [Pi.lift_comp_π]
    exact ((adjIter adj (n + 1)).homEquiv E O).symm_apply_apply (s n)
  right_inv g := by
    apply Pi.hom_ext
    intro n
    dsimp only
    rw [Pi.lift_comp_π]
    exact ((adjIter adj (n + 1)).homEquiv E O).apply_symm_apply (g ≫ Pi.π _ n)

lemma skipMapFamilyEquivDynamics_skipMap (adj : F ⊣ R) (M : FMealyMachine F O) :
    skipMapFamilyEquivDynamics adj M.carrier M.skipMap = M.dynamicsMap adj :=
  rfl

end SkipAndDynamics

section TerminalObject

variable [HasCountableProducts K]

/-- Shift morphism `dBar : ∏ᶜ (fun n : ℕ ↦ (R.iter (n + 1)).obj O) ⟶ R.obj (∏ᶜ ...)`
whose `n`-th component is the `(n + 1)`-st product projection. -/
noncomputable def terminalObjShift (adj : F ⊣ R) (O : K) :
    (∏ᶜ fun n : ℕ ↦ (iter R (n + 1)).obj O) ⟶
      R.obj (∏ᶜ fun n : ℕ ↦ (iter R (n + 1)).obj O) :=
  let _ : R.IsRightAdjoint := adj.isRightAdjoint
  let fam : ℕ → K := fun n ↦ (iter R (n + 1)).obj O
  (isLimitOfPreserves R (limit.isLimit (Discrete.functor fam))).lift
    { pt := ∏ᶜ fam
      π := Discrete.natTrans fun j ↦ Pi.π fam (j.as + 1) }

/-- The terminal `F`-Mealy machine `(O_∞, d_∞, s_∞)` on
`O_∞ = ∏ᶜ (fun n : ℕ ↦ (R.iter (n + 1)).obj O)` (Claim 3.4,
and Theorem 3.6, item `\ref{to_1}`). -/
noncomputable def terminalObj (adj : F ⊣ R) (O : K) : FMealyMachine F O :=
  let fam : ℕ → K := fun n ↦ (iter R (n + 1)).obj O
  let O_inf : K := ∏ᶜ fam
  { carrier := O_inf
    next := (adj.homEquiv O_inf O_inf).symm (terminalObjShift adj O)
    out := (adj.homEquiv O_inf O).symm (Pi.π fam 0) }

@[reassoc]
lemma homEquiv_terminalObj_next_π (adj : F ⊣ R) (O : K) (n : ℕ) :
    adj.homEquiv (terminalObj adj O).carrier (terminalObj adj O).carrier (terminalObj adj O).next ≫
      R.map (Pi.π (fun k : ℕ ↦ (iter R (k + 1)).obj O) n) =
    Pi.π (fun k : ℕ ↦ (iter R (k + 1)).obj O) (n + 1) := by
  let _ : R.IsRightAdjoint := adj.isRightAdjoint
  let fam : ℕ → K := fun k ↦ (iter R (k + 1)).obj O
  have hnext : (terminalObj adj O).next =
      (adj.homEquiv (∏ᶜ fam) (∏ᶜ fam)).symm (terminalObjShift adj O) := rfl
  change adj.homEquiv (∏ᶜ fam) (∏ᶜ fam) (terminalObj adj O).next ≫
    R.map (Pi.π fam n) = Pi.π fam (n + 1)
  rw [hnext, Equiv.apply_symm_apply]
  exact (isLimitOfPreserves R (limit.isLimit (Discrete.functor fam))).fac _ (Discrete.mk n)

@[simp]
lemma homEquiv_terminalObj_out (adj : F ⊣ R) (O : K) :
    adj.homEquiv (terminalObj adj O).carrier O (terminalObj adj O).out =
      Pi.π (fun k : ℕ ↦ (iter R (k + 1)).obj O) 0 := by
  let fam : ℕ → K := fun k ↦ (iter R (k + 1)).obj O
  exact Equiv.apply_symm_apply (adj.homEquiv (∏ᶜ fam) O) (Pi.π fam 0)

lemma terminalHom_next_comm_aux (adj : F ⊣ R) (M : FMealyMachine F O) :
    F.map (M.dynamicsMap adj) ≫ (terminalObj adj O).next =
      M.next ≫ M.dynamicsMap adj := by
  let _ : R.IsRightAdjoint := adj.isRightAdjoint
  let d : M.carrier ⟶ (terminalObj adj O).carrier := M.dynamicsMap adj
  change F.map d ≫ (terminalObj adj O).next = M.next ≫ d
  apply (adj.homEquiv M.carrier (terminalObj adj O).carrier).injective
  apply (isLimitOfPreserves R
    (limit.isLimit (Discrete.functor fun k : ℕ ↦ (iter R (k + 1)).obj O))).hom_ext
  intro ⟨n⟩
  let πn : (terminalObj adj O).carrier ⟶ (iter R (n + 1)).obj O :=
    Pi.π (fun k : ℕ ↦ (iter R (k + 1)).obj O) n
  have hL :
      adj.homEquiv M.carrier (terminalObj adj O).carrier
        (F.map d ≫ (terminalObj adj O).next) ≫ R.map πn =
      M.mateSkipMap adj (n + 1) := by
    have h1 :
        adj.homEquiv M.carrier (terminalObj adj O).carrier
          (F.map d ≫ (terminalObj adj O).next) ≫ R.map πn =
        (d ≫ adj.homEquiv (terminalObj adj O).carrier (terminalObj adj O).carrier
          (terminalObj adj O).next) ≫ R.map πn :=
      congrArg (· ≫ R.map πn) (adj.homEquiv_naturality_left d (terminalObj adj O).next)
    have h2 :
        (d ≫ adj.homEquiv (terminalObj adj O).carrier (terminalObj adj O).carrier
          (terminalObj adj O).next) ≫ R.map πn =
        d ≫ Pi.π (fun k : ℕ ↦ (iter R (k + 1)).obj O) (n + 1) :=
      (Category.assoc _ _ _).trans (congrArg (d ≫ ·) (homEquiv_terminalObj_next_π adj O n))
    exact h1.trans (h2.trans (dynamicsMap_π adj M (n + 1)))
  have hR :
      adj.homEquiv M.carrier (terminalObj adj O).carrier
        (M.next ≫ d) ≫ R.map πn =
      M.mateSkipMap adj (n + 1) := by
    have h1 :
        adj.homEquiv M.carrier (terminalObj adj O).carrier (M.next ≫ d) ≫ R.map πn =
        adj.homEquiv M.carrier ((iter R (n + 1)).obj O) ((M.next ≫ d) ≫ πn) :=
      (adj.homEquiv_naturality_right (M.next ≫ d) πn).symm
    have h2 :
        adj.homEquiv M.carrier ((iter R (n + 1)).obj O) ((M.next ≫ d) ≫ πn) =
        adj.homEquiv M.carrier ((iter R (n + 1)).obj O) (M.next ≫ M.mateSkipMap adj n) :=
      congrArg (adj.homEquiv M.carrier ((iter R (n + 1)).obj O))
        ((Category.assoc _ _ _).trans (congrArg (M.next ≫ ·) (dynamicsMap_π adj M n)))
    exact h1.trans (h2.trans (mateSkipMap_succ adj M n).symm)
  exact hL.trans hR.symm

lemma terminalHom_out_comm_aux (adj : F ⊣ R) (M : FMealyMachine F O) :
    F.map (M.dynamicsMap adj) ≫ (terminalObj adj O).out = M.out := by
  let d : M.carrier ⟶ (terminalObj adj O).carrier := M.dynamicsMap adj
  change F.map d ≫ (terminalObj adj O).out = M.out
  apply (adj.homEquiv M.carrier O).injective
  have h1 :
      adj.homEquiv M.carrier O (F.map d ≫ (terminalObj adj O).out) =
      d ≫ Pi.π (fun k : ℕ ↦ (iter R (k + 1)).obj O) 0 :=
    (adj.homEquiv_naturality_left d (terminalObj adj O).out).trans
      (congrArg (d ≫ ·) (homEquiv_terminalObj_out adj O))
  exact h1.trans ((dynamicsMap_π adj M 0).trans (mateSkipMap_zero adj M))

/-- The canonical morphism `M ⟶ terminalObj adj O` induced by the dynamics map `M.dynamicsMap adj`
(diagram `\eqref{terminality_of_O}`). -/
noncomputable def terminalHom (adj : F ⊣ R) (M : FMealyMachine F O) :
    M ⟶ terminalObj adj O :=
  { hom := M.dynamicsMap adj
    next_comm := terminalHom_next_comm_aux adj M
    out_comm := terminalHom_out_comm_aux adj M }

@[simp]
lemma terminalHom_hom (adj : F ⊣ R) (M : FMealyMachine F O) :
    (terminalHom adj M).hom = M.dynamicsMap adj :=
  rfl

lemma terminalHom_uniq (adj : F ⊣ R) (M : FMealyMachine F O) (h : M ⟶ terminalObj adj O) :
    h = terminalHom adj M := by
  apply hom_ext
  apply Pi.hom_ext
  intro n
  rw [terminalHom_hom, dynamicsMap_π]
  induction n with
  | zero =>
    have h1 :
        h.hom ≫ Pi.π (fun k : ℕ ↦ (iter R (k + 1)).obj O) 0 =
        adj.homEquiv M.carrier O (F.map h.hom ≫ (terminalObj adj O).out) :=
      (congrArg (h.hom ≫ ·) (homEquiv_terminalObj_out adj O).symm).trans
        (adj.homEquiv_naturality_left h.hom (terminalObj adj O).out).symm
    exact h1.trans ((congrArg (adj.homEquiv M.carrier O) h.out_comm).trans
      (mateSkipMap_zero adj M).symm)
  | succ n ih =>
    let πn : (terminalObj adj O).carrier ⟶ (iter R (n + 1)).obj O :=
      Pi.π (fun k : ℕ ↦ (iter R (k + 1)).obj O) n
    have hnext :
        adj.homEquiv M.carrier (terminalObj adj O).carrier
          (F.map h.hom ≫ (terminalObj adj O).next) ≫ R.map πn =
        adj.homEquiv M.carrier (terminalObj adj O).carrier
          (M.next ≫ h.hom) ≫ R.map πn :=
      congrArg (fun g ↦ adj.homEquiv M.carrier (terminalObj adj O).carrier g ≫
        R.map πn) h.next_comm
    have hL :
        adj.homEquiv M.carrier (terminalObj adj O).carrier
          (F.map h.hom ≫ (terminalObj adj O).next) ≫ R.map πn =
        h.hom ≫ Pi.π (fun k : ℕ ↦ (iter R (k + 1)).obj O) (n + 1) := by
      have h1 :
          adj.homEquiv M.carrier (terminalObj adj O).carrier
            (F.map h.hom ≫ (terminalObj adj O).next) ≫ R.map πn =
          (h.hom ≫ adj.homEquiv (terminalObj adj O).carrier (terminalObj adj O).carrier
            (terminalObj adj O).next) ≫ R.map πn :=
        congrArg (· ≫ R.map πn) (adj.homEquiv_naturality_left h.hom (terminalObj adj O).next)
      exact h1.trans
        ((Category.assoc _ _ _).trans (congrArg (h.hom ≫ ·) (homEquiv_terminalObj_next_π adj O n)))
    have hR :
        adj.homEquiv M.carrier (terminalObj adj O).carrier
          (M.next ≫ h.hom) ≫ R.map πn =
        M.mateSkipMap adj (n + 1) := by
      have h1 :
          adj.homEquiv M.carrier (terminalObj adj O).carrier (M.next ≫ h.hom) ≫ R.map πn =
          adj.homEquiv M.carrier ((iter R (n + 1)).obj O) ((M.next ≫ h.hom) ≫ πn) :=
        (adj.homEquiv_naturality_right (M.next ≫ h.hom) πn).symm
      have h2 :
          adj.homEquiv M.carrier ((iter R (n + 1)).obj O) ((M.next ≫ h.hom) ≫ πn) =
          adj.homEquiv M.carrier ((iter R (n + 1)).obj O) (M.next ≫ M.mateSkipMap adj n) :=
        congrArg (adj.homEquiv M.carrier ((iter R (n + 1)).obj O))
          ((Category.assoc _ _ _).trans (congrArg (M.next ≫ ·) ih))
      exact h1.trans (h2.trans (mateSkipMap_succ adj M n).symm)
    exact hL.symm.trans (hnext.trans hR)

/-- `terminalObj adj O` is terminal in `FMealyMachine F O` (Claim 3.4). -/
noncomputable def isTerminalTerminalObj (adj : F ⊣ R) (O : K) :
    IsTerminal (terminalObj adj O) :=
  IsTerminal.ofUniqueHom (fun M ↦ terminalHom adj M) (fun M h ↦ terminalHom_uniq adj M h)

/-- Explicit existential-uniqueness formulation of terminality of `terminalObj adj O`
(Remark 3.7, `main-pearl.tex:452-459`). -/
theorem terminalHom_existsUnique (adj : F ⊣ R) (M : FMealyMachine F O) :
    ∃! u : M.carrier ⟶ (terminalObj adj O).carrier,
      F.map u ≫ (terminalObj adj O).next = M.next ≫ u ∧
        F.map u ≫ (terminalObj adj O).out = M.out := by
  refine ⟨(terminalHom adj M).hom,
    ⟨(terminalHom adj M).next_comm, (terminalHom adj M).out_comm⟩, ?_⟩
  rintro u ⟨hnext, hout⟩
  exact congrArg Hom.hom (terminalHom_uniq adj M { hom := u, next_comm := hnext, out_comm := hout })

end TerminalObject

section BinaryProducts

variable [HasCountableProducts K] [HasPullbacks K]

lemma binaryProdNext_compat (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    (F.map (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) ≫ M₁.next) ≫
      M₁.dynamicsMap adj =
    (F.map (pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) ≫ M₂.next) ≫
      M₂.dynamicsMap adj :=
  (Category.assoc _ _ _).trans
    ((congrArg (F.map _ ≫ ·) (terminalHom_next_comm_aux adj M₁).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (terminalObj adj O).next) (F.map_comp _ _).symm).trans
          ((congrArg (fun g ↦ F.map g ≫ (terminalObj adj O).next) pullback.condition).trans
            ((congrArg (· ≫ (terminalObj adj O).next) (F.map_comp _ _)).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (F.map _ ≫ ·) (terminalHom_next_comm_aux adj M₂)).trans
                  (Category.assoc _ _ _).symm)))))))

/-- Transition morphism `F.obj P ⟶ P` on the pullback `P` of `M₁.dynamicsMap adj` and
`M₂.dynamicsMap adj` in `FMealyMachine F O`. -/
noncomputable def binaryProdNext (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    F.obj (pullback (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) ⟶
      pullback (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) :=
  pullback.lift
    (F.map (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) ≫ M₁.next)
    (F.map (pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) ≫ M₂.next)
    (binaryProdNext_compat adj M₁ M₂)

/-- Binary product of two `F`-Mealy machines `M₁` and `M₂`, constructed on the pullback
`pullback (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)` over `O_∞` (Theorem 3.6, item `\ref{to_2}`,
equation `\label{its_a_pb}`). -/
@[reducible]
noncomputable def binaryProdObj (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    FMealyMachine F O where
  carrier := pullback (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)
  next := binaryProdNext adj M₁ M₂
  out := F.map (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) ≫ M₁.out

/-- First projection from `binaryProdObj adj M₁ M₂` to `M₁`. -/
noncomputable def binaryProdFst (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    binaryProdObj adj M₁ M₂ ⟶ M₁ where
  hom := pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)
  next_comm := (pullback.lift_fst _ _ _).symm
  out_comm := rfl

/-- Second projection from `binaryProdObj adj M₁ M₂` to `M₂`. -/
noncomputable def binaryProdSnd (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    binaryProdObj adj M₁ M₂ ⟶ M₂ where
  hom := pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)
  next_comm := (pullback.lift_snd _ _ _).symm
  out_comm :=
    (congrArg (F.map (pullback.snd _ _) ≫ ·) (terminalHom_out_comm_aux adj M₂).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (terminalObj adj O).out)
          ((F.map_comp _ _).symm.trans
            ((congrArg F.map pullback.condition.symm).trans (F.map_comp _ _)))).trans
          ((Category.assoc _ _ _).trans
            (congrArg (F.map (pullback.fst _ _) ≫ ·) (terminalHom_out_comm_aux adj M₁)))))

omit [HasPullbacks K] in
lemma binaryProdLift_compat (adj : F ⊣ R) {Z M₁ M₂ : FMealyMachine F O}
    (u : Z ⟶ M₁) (v : Z ⟶ M₂) :
    u.hom ≫ M₁.dynamicsMap adj = v.hom ≫ M₂.dynamicsMap adj := by
  have hu : u.hom ≫ M₁.dynamicsMap adj = Z.dynamicsMap adj :=
    (congrArg (u.hom ≫ ·) (terminalHom_hom adj M₁)).symm.trans
      ((congrArg Hom.hom (terminalHom_uniq adj Z (u ≫ terminalHom adj M₁))).trans
        (terminalHom_hom adj Z))
  have hv : v.hom ≫ M₂.dynamicsMap adj = Z.dynamicsMap adj :=
    (congrArg (v.hom ≫ ·) (terminalHom_hom adj M₂)).symm.trans
      ((congrArg Hom.hom (terminalHom_uniq adj Z (v ≫ terminalHom adj M₂))).trans
        (terminalHom_hom adj Z))
  exact hu.trans hv.symm

/-- Universal mediating morphism `Z ⟶ binaryProdObj adj M₁ M₂` for a cone `(u, v)` over
`(M₁, M₂)` in `FMealyMachine F O`. -/
noncomputable def binaryProdLift (adj : F ⊣ R) {Z M₁ M₂ : FMealyMachine F O}
    (u : Z ⟶ M₁) (v : Z ⟶ M₂) : Z ⟶ binaryProdObj adj M₁ M₂ where
  hom := pullback.lift u.hom v.hom (binaryProdLift_compat adj u v)
  next_comm := by
    apply pullback.hom_ext
    · have hfst : (binaryProdObj adj M₁ M₂).next ≫ pullback.fst _ _ =
          F.map (pullback.fst _ _) ≫ M₁.next := pullback.lift_fst _ _ _
      rw [Category.assoc, hfst, ← F.map_comp_assoc, pullback.lift_fst,
        u.next_comm, Category.assoc, pullback.lift_fst]
    · have hsnd : (binaryProdObj adj M₁ M₂).next ≫ pullback.snd _ _ =
          F.map (pullback.snd _ _) ≫ M₂.next := pullback.lift_snd _ _ _
      rw [Category.assoc, hsnd, ← F.map_comp_assoc, pullback.lift_snd,
        v.next_comm, Category.assoc, pullback.lift_snd]
  out_comm := by
    change F.map (pullback.lift u.hom v.hom (binaryProdLift_compat adj u v)) ≫
      F.map (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) ≫ M₁.out = Z.out
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ M₁.out)
        ((F.map_comp _ _).symm.trans (congrArg F.map (pullback.lift_fst _ _ _)))).trans
        u.out_comm)

/-- The binary product fan `(binaryProdObj adj M₁ M₂, binaryProdFst, binaryProdSnd)` in
`FMealyMachine F O` is a limit cone (Theorem 3.6, item `\ref{to_2}`). -/
noncomputable def isLimitBinaryProdCone (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    IsLimit (BinaryFan.mk (binaryProdFst adj M₁ M₂) (binaryProdSnd adj M₁ M₂)) :=
  BinaryFan.IsLimit.mk
    (BinaryFan.mk (binaryProdFst adj M₁ M₂) (binaryProdSnd adj M₁ M₂))
    (fun u v ↦ binaryProdLift adj u v)
    (fun u _ ↦ by
      rw [BinaryFan.mk_fst]
      exact hom_ext (pullback.lift_fst _ _ _))
    (fun _ v ↦ by
      rw [BinaryFan.mk_snd]
      exact hom_ext (pullback.lift_snd _ _ _))
    (fun u v m hm₁ hm₂ ↦ by
      rw [BinaryFan.mk_fst] at hm₁
      rw [BinaryFan.mk_snd] at hm₂
      have hlift1 : (binaryProdLift adj u v).hom ≫ pullback.fst _ _ = u.hom :=
        pullback.lift_fst _ _ _
      have hlift2 : (binaryProdLift adj u v).hom ≫ pullback.snd _ _ = v.hom :=
        pullback.lift_snd _ _ _
      exact hom_ext (pullback.hom_ext
        ((congrArg Hom.hom hm₁).trans hlift1.symm)
        ((congrArg Hom.hom hm₂).trans hlift2.symm)))

/-- Theorem 3.6 (`\label{limcolim}`, discrete limits): if `F : K ⥤ K` is a left adjoint and
`K` admits countable products and pullbacks, then `FMealyMachine F O` admits all finite
products (including a terminal object). -/
theorem hasFiniteProducts_of_hasCountableProducts_hasPullbacks (adj : F ⊣ R) (O : K) :
    HasFiniteProducts (FMealyMachine F O) := by
  have _ : HasTerminal (FMealyMachine F O) := (isTerminalTerminalObj adj O).hasTerminal
  have _ : ∀ M₁ M₂ : FMealyMachine F O, HasLimit (pair M₁ M₂) :=
    fun M₁ M₂ ↦ ⟨⟨_, isLimitBinaryProdCone adj M₁ M₂⟩⟩
  have _ : HasBinaryProducts (FMealyMachine F O) :=
    ⟨fun D ↦ hasLimit_of_iso (diagramIsoPair D).symm⟩
  exact hasFiniteProducts_of_has_binary_and_terminal

end BinaryProducts

section TerminalCoalgebra

/-- The endofunctor `A ↦ R.obj O ⨯ R.obj A` whose coalgebras are equivalent to `F`-Mealy
machines of output `O` when `F ⊣ R` (`main-pearl.tex:115, 364`). -/
@[simps]
noncomputable def mealyStepFunctor [HasBinaryProducts K] (R : K ⥤ K) (O : K) : K ⥤ K where
  obj A := R.obj O ⨯ R.obj A
  map f := Limits.prod.map (𝟙 (R.obj O)) (R.map f)
  map_id _ := by
    rw [R.map_id, Limits.prod.map_id_id]
  map_comp _ _ := by
    rw [R.map_comp, Limits.prod.map_id_comp]

/-- Equivalence of categories between `FMealyMachine F O` and
`Endofunctor.Coalgebra (mealyStepFunctor R O)` induced by `adj : F ⊣ R`
(`main-pearl.tex:115, 364`). -/
noncomputable def equivCoalgebraStepFunctor [HasBinaryProducts K] (adj : F ⊣ R) (O : K) :
    FMealyMachine F O ≌ Endofunctor.Coalgebra (mealyStepFunctor R O) :=
  let toCoalg : FMealyMachine F O ⥤ Endofunctor.Coalgebra (mealyStepFunctor R O) :=
    { obj := fun M ↦
        { V := M.carrier
          str := Limits.prod.lift
            (adj.homEquiv M.carrier O M.out)
            (adj.homEquiv M.carrier M.carrier M.next) }
      map := fun {M N} f ↦
        { f := f.hom
          h := by
            let sM := Limits.prod.lift
              (adj.homEquiv M.carrier O M.out)
              (adj.homEquiv M.carrier M.carrier M.next)
            let sN := Limits.prod.lift
              (adj.homEquiv N.carrier O N.out)
              (adj.homEquiv N.carrier N.carrier N.next)
            change sM ≫ Limits.prod.map (𝟙 (R.obj O)) (R.map f.hom) = f.hom ≫ sN
            apply Limits.prod.hom_ext
            · rw [Category.assoc, Limits.prod.map_fst, ← Category.assoc, Limits.prod.lift_fst,
                Category.comp_id, Category.assoc, Limits.prod.lift_fst]
              exact (congrArg (adj.homEquiv M.carrier O) f.out_comm.symm).trans
                (adj.homEquiv_naturality_left f.hom N.out)
            · rw [Category.assoc, Limits.prod.map_snd, ← Category.assoc, Limits.prod.lift_snd,
                Category.assoc, Limits.prod.lift_snd]
              exact (adj.homEquiv_naturality_right M.next f.hom).symm.trans
                ((congrArg (adj.homEquiv M.carrier N.carrier) f.next_comm.symm).trans
                  (adj.homEquiv_naturality_left f.hom N.next)) }
      map_id _ := by
        apply Endofunctor.Coalgebra.ext
        rw [Endofunctor.Coalgebra.id_f]
        exact id_hom _
      map_comp _ _ := by
        apply Endofunctor.Coalgebra.ext
        rw [Endofunctor.Coalgebra.comp_f]
        exact comp_hom _ _ }
  let ofCoalg : Endofunctor.Coalgebra (mealyStepFunctor R O) ⥤ FMealyMachine F O :=
    { obj := fun C ↦
        { carrier := C.V
          next := (adj.homEquiv C.V C.V).symm (C.str ≫ Limits.prod.snd)
          out := (adj.homEquiv C.V O).symm (C.str ≫ Limits.prod.fst) }
      map := fun {C₀ C₁} g ↦
        { hom := g.f
          next_comm := by
            let s₀ : C₀.V ⟶ R.obj O ⨯ R.obj C₀.V := C₀.str
            let s₁ : C₁.V ⟶ R.obj O ⨯ R.obj C₁.V := C₁.str
            change F.map g.f ≫ (adj.homEquiv C₁.V C₁.V).symm (s₁ ≫ Limits.prod.snd) =
              (adj.homEquiv C₀.V C₀.V).symm (s₀ ≫ Limits.prod.snd) ≫ g.f
            apply (adj.homEquiv C₀.V C₁.V).injective
            rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply,
              adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
            have h : (s₀ ≫ Limits.prod.map (𝟙 (R.obj O)) (R.map g.f)) ≫ Limits.prod.snd =
                (g.f ≫ s₁) ≫ Limits.prod.snd :=
              congrArg (· ≫ Limits.prod.snd) g.h
            rw [Category.assoc, Limits.prod.map_snd, ← Category.assoc s₀, Category.assoc g.f] at h
            exact h.symm
          out_comm := by
            let s₀ : C₀.V ⟶ R.obj O ⨯ R.obj C₀.V := C₀.str
            let s₁ : C₁.V ⟶ R.obj O ⨯ R.obj C₁.V := C₁.str
            change F.map g.f ≫ (adj.homEquiv C₁.V O).symm (s₁ ≫ Limits.prod.fst) =
              (adj.homEquiv C₀.V O).symm (s₀ ≫ Limits.prod.fst)
            apply (adj.homEquiv C₀.V O).injective
            rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            have h : (s₀ ≫ Limits.prod.map (𝟙 (R.obj O)) (R.map g.f)) ≫ Limits.prod.fst =
                (g.f ≫ s₁) ≫ Limits.prod.fst :=
              congrArg (· ≫ Limits.prod.fst) g.h
            rw [Category.assoc, Limits.prod.map_fst, Category.comp_id, Category.assoc] at h
            exact h.symm }
      map_id _ := hom_ext (Endofunctor.Coalgebra.id_f _)
      map_comp _ _ := hom_ext (Endofunctor.Coalgebra.comp_f _ _) }
  let unitApp : ∀ M : FMealyMachine F O, M ≅ (toCoalg ⋙ ofCoalg).obj M := fun M ↦
    isoMk (Iso.refl M.carrier)
      (by
        let sM := Limits.prod.lift
          (adj.homEquiv M.carrier O M.out)
          (adj.homEquiv M.carrier M.carrier M.next)
        change F.map (𝟙 M.carrier) ≫ (adj.homEquiv M.carrier M.carrier).symm
            (sM ≫ Limits.prod.snd) =
          M.next ≫ 𝟙 M.carrier
        rw [F.map_id, Category.id_comp, Category.comp_id, Limits.prod.lift_snd,
          Equiv.symm_apply_apply])
      (by
        let sM := Limits.prod.lift
          (adj.homEquiv M.carrier O M.out)
          (adj.homEquiv M.carrier M.carrier M.next)
        change F.map (𝟙 M.carrier) ≫ (adj.homEquiv M.carrier O).symm
            (sM ≫ Limits.prod.fst) = M.out
        rw [F.map_id, Category.id_comp, Limits.prod.lift_fst, Equiv.symm_apply_apply])
  let unit : 𝟭 (FMealyMachine F O) ≅ toCoalg ⋙ ofCoalg :=
    NatIso.ofComponents unitApp fun {M N} f ↦ by
      apply hom_ext
      rw [comp_hom, comp_hom]
      change f.hom ≫ 𝟙 N.carrier = 𝟙 M.carrier ≫ f.hom
      exact (Category.comp_id f.hom).trans (Category.id_comp f.hom).symm
  let counitApp : ∀ C : Endofunctor.Coalgebra (mealyStepFunctor R O),
      (ofCoalg ⋙ toCoalg).obj C ≅ C := fun C ↦
    Endofunctor.Coalgebra.isoMk (Iso.refl C.V)
      (by
        let s : C.V ⟶ R.obj O ⨯ R.obj C.V := C.str
        change Limits.prod.lift
              (adj.homEquiv C.V O ((adj.homEquiv C.V O).symm (s ≫ Limits.prod.fst)))
              (adj.homEquiv C.V C.V ((adj.homEquiv C.V C.V).symm (s ≫ Limits.prod.snd))) ≫
            Limits.prod.map (𝟙 (R.obj O)) (R.map (𝟙 C.V)) =
          𝟙 C.V ≫ s
        rw [R.map_id, Limits.prod.map_id_id, Category.comp_id, Category.id_comp]
        apply Limits.prod.hom_ext
        · rw [Limits.prod.lift_fst, Equiv.apply_symm_apply]
        · rw [Limits.prod.lift_snd, Equiv.apply_symm_apply])
  let counit : ofCoalg ⋙ toCoalg ≅ 𝟭 (Endofunctor.Coalgebra (mealyStepFunctor R O)) :=
    NatIso.ofComponents counitApp fun {C₀ C₁} g ↦ by
      apply Endofunctor.Coalgebra.ext
      rw [Endofunctor.Coalgebra.comp_f, Endofunctor.Coalgebra.comp_f]
      change g.f ≫ 𝟙 C₁.V = 𝟙 C₀.V ≫ g.f
      exact (Category.comp_id g.f).trans (Category.id_comp g.f).symm
  { functor := toCoalg
    inverse := ofCoalg
    unitIso := unit
    counitIso := counit
    functor_unitIso_comp := fun M ↦ by
      apply Endofunctor.Coalgebra.ext
      rw [Endofunctor.Coalgebra.comp_f, Endofunctor.Coalgebra.id_f]
      change 𝟙 M.carrier ≫ 𝟙 M.carrier = 𝟙 M.carrier
      exact Category.id_comp (𝟙 M.carrier) }

/-- Under `equivCoalgebraStepFunctor adj O`, the terminal `F`-Mealy machine `terminalObj adj O`
realizes the terminal coalgebra of `A ↦ R.obj O ⨯ R.obj A` (`main-pearl.tex:115, 364`). -/
noncomputable def isTerminal_toCoalgebra_terminalObj
    [HasCountableProducts K] [HasBinaryProducts K] (adj : F ⊣ R) (O : K) :
    IsTerminal ((equivCoalgebraStepFunctor adj O).functor.obj (terminalObj adj O)) := by
  let e := equivCoalgebraStepFunctor adj O
  refine IsTerminal.ofUniqueHom
    (fun C ↦ e.counitInv.app C ≫ e.functor.map (terminalHom adj (e.inverse.obj C)))
    (fun C f ↦ ?_)
  have hf : e.inverse.map f ≫ e.unitInv.app (terminalObj adj O) =
      terminalHom adj (e.inverse.obj C) :=
    terminalHom_uniq adj (e.inverse.obj C) _
  let f' : C.V ⟶ (terminalObj adj O).carrier := f.f
  let d : C.V ⟶ (terminalObj adj O).carrier := (e.inverse.obj C).dynamicsMap adj
  have hhom : f' ≫ 𝟙 (terminalObj adj O).carrier = d := congrArg Hom.hom hf
  rw [Category.comp_id] at hhom
  apply Endofunctor.Coalgebra.ext
  rw [Endofunctor.Coalgebra.comp_f]
  change f' = 𝟙 C.V ≫ d
  rw [Category.id_comp]
  exact hhom

end TerminalCoalgebra

end FMealyMachine

end Papers.arxiv_2303_03867
