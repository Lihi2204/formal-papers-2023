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

public import PaperLib.CategoryTheory.Monad.Endofunctor.BarrLifting
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Monad.Algebra
public import Papers.arxiv_2303_03867.MooreTerminalAndProducts

/-!
# Adjoints to Behaviour Functors and Input Processes

Formalization of Subsection 3.1, Theorem 3.8,
and Remark 3.9 of Guido Boccali, Andrea Laretto, Fosco Loregian, and Stefano Luneia,
*Completeness for categories of generalized automata* (`arXiv:2303.03867`,
`DOI:10.4230/LIPIcs.CALCO.2023.20`).

We formalize the notion of an *input process* (`F : K ⥤ K` whose endofunctor-algebra forgetful
functor `Endofunctor.Algebra.forget F` admits a left adjoint), construct the behaviour functor
`B : FMooreMachine F O ⥤ Over ((toAlgebra F O).obj (terminalObj adj O))` and its realization
left adjoint `L`, establish the adjunction `L ⊣ B` (Theorem 3.8), and
derive the two-step chain of adjunctions from `Over (terminalObj adj O).carrier` through
`Over ((toAlgebra F O).obj (terminalObj adj O))` to `FMooreMachine F O` when `F` is an input
process (Remark 3.9, using Mathlib's `CategoryTheory.Over.postAdjunctionRight`). Finally, we
instantiate all hypotheses on the concrete category of binary-alphabet automata in `Type`, and
formalize the observations of Footnote 6: being an input process and admitting an adjoint are
independent (`constBoolFunctor` and `fintypeProdBoolFunctor`), and the monad claim holds for
Eilenberg–Moore monad algebras `T.Algebra` (`Monad.adj`) rather than unconstrained endofunctor
algebras `Endofunctor.Algebra (T : K ⥤ K)` (`CategoryTheory.powersetMonad`).

## Main declarations

- `Papers.arxiv_2303_03867.IsInputProcess`: predicate asserting that
  `Endofunctor.Algebra.forget F` is a right adjoint (i.e., free `F`-algebras exist).
- `Papers.arxiv_2303_03867.FMooreMachine.behaviourFunctor`,
  `Papers.arxiv_2303_03867.FMooreMachine.realizationFunctor`,
  `Papers.arxiv_2303_03867.FMooreMachine.realizationAdjBehaviour`: Theorem 3.8 establishing
  `L ⊣ B` between `Over ((toAlgebra F O).obj (terminalObj adj O))` and `FMooreMachine F O`.
- `Papers.arxiv_2303_03867.localOverLeft`,
  `Papers.arxiv_2303_03867.localOverRight`,
  `Papers.arxiv_2303_03867.localOverAdjunction`,
  `Papers.arxiv_2303_03867.FMooreMachine.inputProcessBehaviourChainAdj`,
  `Papers.arxiv_2303_03867.FMooreMachine.isRightAdjoint_behaviour_comp_postForget`: Remark 3.9
  inducing the local slice adjunction `\tilde{G} ⊣ \tilde{U}` via `Over.postAdjunctionRight` and
  composing it with `L ⊣ B` for any input process `F`.
- `Papers.arxiv_2303_03867.boolInputEndofunctor`,
  `Papers.arxiv_2303_03867.boolInputAdj`,
  `Papers.arxiv_2303_03867.boolInput_isInputProcess`,
  `Papers.arxiv_2303_03867.boolAutomataWitness`: non-trivial intended-domain witness in
  `Type` jointly inhabiting all hypotheses of Theorems 3.6 and 3.8 and Remark 3.9.
- `Papers.arxiv_2303_03867.constBoolFunctor`,
  `Papers.arxiv_2303_03867.constBoolFunctor_isInputProcess`,
  `Papers.arxiv_2303_03867.not_isLeftAdjoint_constBoolFunctor`,
  `Papers.arxiv_2303_03867.fintypeProdBoolFunctor`,
  `Papers.arxiv_2303_03867.fintypeProdBoolFunctor_isLeftAdjoint`,
  `Papers.arxiv_2303_03867.not_isInputProcess_fintypeProdBoolFunctor`: independence witnesses
  for Subsection 3.1, Footnote 6 (input process without a right adjoint vs. left adjoint that is
  not an input process).
- `Papers.arxiv_2303_03867.not_isInputProcess_powersetMonad`,
  `Papers.arxiv_2303_03867.monad_forget_isRightAdjoint`: counterexample (on
  `CategoryTheory.powersetMonad : Monad (Type u)`) and sharp repair for Subsection 3.1, Footnote 6.

## Source correspondence

- Subsection 3.1, definition of input process: `IsInputProcess`.
- Theorem 3.8: `FMooreMachine.behaviourFunctor`,
  `FMooreMachine.realizationFunctor`, `FMooreMachine.realizationAdjBehaviour`.
- Remark 3.9: `localOverLeft`, `localOverRight`, `localOverAdjunction`,
  `FMooreMachine.inputProcessBehaviourChainAdj`,
  `FMooreMachine.isRightAdjoint_behaviour_comp_postForget`.

## Formalization notes

- Subsection 3.1, Footnote 6 (`main-pearl.tex:466`) of
  `arXiv:2303.03867v1` states that being an input process and admitting an adjoint are independent,
  and that every monad `T` is an input process (i.e., `Endofunctor.Algebra.forget T` has a left
  adjoint). Independence is witnessed by `constBoolFunctor` (an input process that is not a left
  adjoint) and `fintypeProdBoolFunctor` on `FintypeCat.{0}` (a left adjoint that is not an input
  process). For the monad statement, `CategoryTheory.powersetMonad` is a monad on `Type u` whose
  endofunctor-algebra forgetful functor has no left adjoint (`not_isInputProcess_powersetMonad`, by
  Lambek's lemma and Cantor's theorem); the free-forgetful adjunction holds instead for
  Eilenberg–Moore monad algebras `T.Algebra` (`monad_forget_isRightAdjoint`).
-/

@[expose] public section

namespace Papers.arxiv_2303_03867

open CategoryTheory CategoryTheory.Limits
open PaperLib.CategoryTheory.Functor (iter)

universe v u v₁ u₁

section InputProcesses

variable {K : Type u} [Category.{v} K]

/-- An endofunctor `F : K ⥤ K` is an *input process* if the forgetful functor
`Endofunctor.Algebra.forget F : Endofunctor.Algebra F ⥤ K` admits a left adjoint
(Subsection 3.1). -/
def IsInputProcess (F : K ⥤ K) : Prop :=
  (Endofunctor.Algebra.forget F).IsRightAdjoint

end InputProcesses

section LocalSliceAdjunction

variable {K : Type u} [Category.{v} K] {H : Type u₁} [Category.{v₁} H]

/-- The local slice right adjoint `\tilde{U} : Over A ⥤ Over (U.obj A)` induced by an adjunction
`a : G ⊣ U` at an object `A : H`, given by `Over.post U` (Remark 3.9). -/
abbrev localOverRight {G : K ⥤ H} {U : H ⥤ K} (_a : G ⊣ U) (A : H) : Over A ⥤ Over (U.obj A) :=
  Over.post U

/-- The local slice left adjoint `\tilde{G} : Over (U.obj A) ⥤ Over A` induced by an adjunction
`a : G ⊣ U` at an object `A : H`, given by `Over.post G ⋙ Over.map (a.counit.app A)`
(Remark 3.9). -/
abbrev localOverLeft {G : K ⥤ H} {U : H ⥤ K} (a : G ⊣ U) (A : H) :
    Over (U.obj A) ⥤ Over A :=
  Over.post G ⋙ Over.map (a.counit.app A)

/-- Remark 3.9: every adjunction `a : G ⊣ U` induces a local slice adjunction
`localOverLeft a A ⊣ localOverRight a A` between `Over (U.obj A)` and `Over A`,
instantiating `CategoryTheory.Over.postAdjunctionRight`. -/
def localOverAdjunction {G : K ⥤ H} {U : H ⥤ K} (a : G ⊣ U) (A : H) :
    localOverLeft a A ⊣ localOverRight a A :=
  Over.postAdjunctionRight a

end LocalSliceAdjunction

namespace FMooreMachine

variable {K : Type u} [Category.{v} K] {F R : K ⥤ K}

section BehaviourAdjunction

variable [HasCountableProducts K] (adj : F ⊣ R) (O : K)

/-- The behaviour functor `B : FMooreMachine F O ⥤ Over ((toAlgebra F O).obj (terminalObj adj O))`
sending each `F`-Moore machine `M` to its canonical `F`-algebra homomorphism
`(toAlgebra F O).map (terminalHom adj M)` into `(O_∞, d_∞)` (Theorem 3.8). -/
@[simps]
noncomputable def behaviourFunctor :
    FMooreMachine F O ⥤ Over ((toAlgebra F O).obj (terminalObj adj O)) where
  obj M := Over.mk ((toAlgebra F O).map (terminalHom adj M))
  map {M N} f := Over.homMk ((toAlgebra F O).map f) (by
    dsimp only [Over.mk_left, Over.mk_hom]
    rw [← Functor.map_comp, ← terminalHom_uniq adj M (f ≫ terminalHom adj N)])

/-- The realization functor `L : Over ((toAlgebra F O).obj (terminalObj adj O)) ⥤ FMooreMachine F O`
equipping an `F`-algebra `A` over `(O_∞, d_∞)` via `u : A ⟶ (O_∞, d_∞)` with output
`u.f ≫ (terminalObj adj O).out` (Theorem 3.8). -/
noncomputable def realizationFunctor :
    Over ((toAlgebra F O).obj (terminalObj adj O)) ⥤ FMooreMachine F O where
  obj X :=
    { carrier := X.left.a
      next := X.left.str
      out := X.hom.f ≫ (terminalObj adj O).out }
  map {X Y} g :=
    { hom := g.left.f
      next_comm := g.left.h
      out_comm := (Category.assoc _ _ _).symm.trans
        (congrArg (fun h ↦ h.f ≫ (terminalObj adj O).out) (Over.w g)) }

/-- Helper equivalence for Theorem 3.8: for an `F`-algebra homomorphism
`φ : X.left ⟶ (toAlgebra F O).obj M`, commutativity
`φ.f ≫ M.out = X.hom.f ≫ (terminalObj adj O).out` with outputs is equivalent to commutativity
`φ ≫ (toAlgebra F O).map (terminalHom adj M) = X.hom` with the behaviour morphism into
`(O_∞, d_∞)`. -/
lemma realization_hom_comm_iff (X : Over ((toAlgebra F O).obj (terminalObj adj O)))
    (M : FMooreMachine F O) (φ : X.left ⟶ (toAlgebra F O).obj M) :
    φ.f ≫ M.out = X.hom.f ≫ (terminalObj adj O).out ↔
      φ ≫ (toAlgebra F O).map (terminalHom adj M) = X.hom := by
  let φf : X.left.a ⟶ M.carrier := φ.f
  have φh : F.map φf ≫ M.next = X.left.str ≫ φf := φ.h
  let xhomf : X.left.a ⟶ (terminalObj adj O).carrier := X.hom.f
  have xhomh : F.map xhomf ≫ (terminalObj adj O).next = X.left.str ≫ xhomf := X.hom.h
  constructor
  · intro hout
    apply Endofunctor.Algebra.ext
    apply Pi.hom_ext
    intro n
    have hstep : ∀ m : ℕ, φf ≫ M.mateSkipMap adj m =
        xhomf ≫ Pi.π (fun k : ℕ ↦ (iter R k).obj O) m := by
      intro m
      induction m with
      | zero =>
        rw [mateSkipMap_zero, ← terminalObj_out adj O]
        exact hout
      | succ m ih =>
        let πm1 : (terminalObj adj O).carrier ⟶ R.obj ((iter R m).obj O) :=
          Pi.π (fun k : ℕ ↦ (iter R k).obj O) (m + 1)
        let lhs := xhomf ≫ πm1
        let πm : (terminalObj adj O).carrier ⟶ (iter R m).obj O :=
          Pi.π (fun k : ℕ ↦ (iter R k).obj O) m
        have hu0 := congrArg (fun g ↦ adj.homEquiv X.left.a (terminalObj adj O).carrier g ≫
          R.map πm) xhomh
        rw [Adjunction.homEquiv_naturality_left, Category.assoc, homEquiv_terminalObj_next_π]
          at hu0
        have hu : lhs =
            (adj.homEquiv X.left.a (terminalObj adj O).carrier) (X.left.str ≫ xhomf) ≫ R.map πm :=
          hu0
        have ih' : φf ≫ M.mateSkipMap adj m = xhomf ≫ πm := ih
        rw [Adjunction.homEquiv_naturality_right, Category.assoc, ← R.map_comp, ← ih', R.map_comp,
          ← Category.assoc, ← Adjunction.homEquiv_naturality_right, ← φh,
          Adjunction.homEquiv_naturality_left] at hu
        have hstep_m : φf ≫ M.mateSkipMap adj (m + 1) =
            (φf ≫ adj.homEquiv M.carrier M.carrier M.next) ≫ R.map (M.mateSkipMap adj m) :=
          (congrArg (φf ≫ ·) ((mateSkipMap_succ adj M m).trans
            (Adjunction.homEquiv_naturality_right adj M.next (M.mateSkipMap adj m)))).trans
            (Category.assoc _ _ _).symm
        exact hstep_m.trans hu.symm
    exact (Category.assoc _ _ _).trans
      ((congrArg (φf ≫ ·) (dynamicsMap_π adj M n)).trans (hstep n))
  · intro hbeh
    have hf : φf ≫ M.dynamicsMap adj = xhomf :=
      congrArg Endofunctor.Algebra.Hom.f hbeh
    exact (congrArg (φf ≫ ·) (terminalHom adj M).out_comm).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (terminalObj adj O).out) hf))

/-- Theorem 3.8: the behaviour functor `behaviourFunctor adj O` admits
`realizationFunctor adj O` as a left adjoint. -/
noncomputable def realizationAdjBehaviour :
    realizationFunctor adj O ⊣ behaviourFunctor adj O :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X M ↦
        { toFun := fun φ ↦
            let φAlg : X.left ⟶ (toAlgebra F O).obj M := { f := φ.hom, h := φ.next_comm }
            Over.homMk φAlg ((realization_hom_comm_iff adj O X M φAlg).mp φ.out_comm)
          invFun := fun ψ ↦
            { hom := ψ.left.f
              next_comm := ψ.left.h
              out_comm := (realization_hom_comm_iff adj O X M ψ.left).mpr (Over.w ψ) }
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ by
            ext
            rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ by
        ext
        rfl }

/-- Remark 3.9: when `F : K ⥤ K` is an input process with free-algebra adjunction
`a : G ⊣ Endofunctor.Algebra.forget F`, composing the local slice adjunction with
`realizationAdjBehaviour adj O` yields an adjunction between `Over (terminalObj adj O).carrier`
and `FMooreMachine F O`. -/
noncomputable def inputProcessBehaviourChainAdj
    {G : K ⥤ Endofunctor.Algebra F} (a : G ⊣ Endofunctor.Algebra.forget F) :
    localOverLeft a ((toAlgebra F O).obj (terminalObj adj O)) ⋙ realizationFunctor adj O ⊣
      behaviourFunctor adj O ⋙ localOverRight a ((toAlgebra F O).obj (terminalObj adj O)) :=
  (localOverAdjunction a ((toAlgebra F O).obj (terminalObj adj O))).comp
    (realizationAdjBehaviour adj O)

/-- Remark 3.9 (`Prop`-level statement): when `F : K ⥤ K` is an input process, the composite
`behaviourFunctor adj O ⋙ Over.post (Endofunctor.Algebra.forget F)` is a right adjoint. -/
theorem isRightAdjoint_behaviour_comp_postForget (hF : IsInputProcess F) :
    (behaviourFunctor adj O ⋙ Over.post (Endofunctor.Algebra.forget F)).IsRightAdjoint := by
  obtain ⟨G, ⟨a⟩⟩ := hF
  exact ⟨⟨_, ⟨inputProcessBehaviourChainAdj adj O a⟩⟩⟩

end BehaviourAdjunction

end FMooreMachine

section NonVacuityWitness

/-- Concrete binary-alphabet input endofunctor `(· × Bool) : Type ⥤ Type`. -/
abbrev boolInputEndofunctor : Type ⥤ Type where
  obj X := X × Bool
  map f := TypeCat.ofHom fun p ↦ (f p.1, p.2)

/-- Concrete right adjoint `(Bool → ·) : Type ⥤ Type` to `boolInputEndofunctor`. -/
def boolCoinputEndofunctor : Type ⥤ Type where
  obj Y := Bool → Y
  map g := TypeCat.ofHom fun h b ↦ g (h b)

/-- Currying adjunction `boolInputEndofunctor ⊣ boolCoinputEndofunctor` in `Type`. -/
def boolInputAdj : boolInputEndofunctor ⊣ boolCoinputEndofunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ TypeCat.ofHom fun x b ↦ f (x, b)
          invFun := fun g ↦ TypeCat.ofHom fun p ↦ g p.1 p.2
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Free `(· × Bool)`-algebra extension on `List Bool × X`. -/
def boolFreeAlgebraEval {X A : Type} (str : A × Bool → A) (f : X → A) : List Bool × X → A
  | ([], x) => f x
  | (b :: ws, x) => str (boolFreeAlgebraEval str f (ws, x), b)

lemma boolFreeAlgebraEval_uniq {X A : Type} (str : A × Bool → A) (f : X → A)
    (φ : List Bool × X → A) (h0 : ∀ x, φ ([], x) = f x)
    (hs : ∀ (b : Bool) (ws : List Bool) (x : X), φ (b :: ws, x) = str (φ (ws, x), b)) :
    φ = boolFreeAlgebraEval str f := by
  funext ⟨ws, x⟩
  induction ws with
  | nil =>
    simp only [boolFreeAlgebraEval]
    exact h0 x
  | cons b ws ih =>
    simp only [boolFreeAlgebraEval]
    rw [hs, ih]

/-- Free `(· × Bool)`-algebra functor `Type ⥤ Endofunctor.Algebra boolInputEndofunctor`. -/
abbrev boolFreeAlgebraFunctor : Type ⥤ Endofunctor.Algebra boolInputEndofunctor where
  obj X :=
    { a := List Bool × X
      str := TypeCat.ofHom fun ⟨(ws, x), b⟩ ↦ (b :: ws, x) }
  map f :=
    { f := TypeCat.ofHom fun (ws, x) ↦ (ws, f x)
      h := TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨⟨_, _⟩, _⟩ ↦ rfl)) }

/-- Universal extension of a map `f : X ⟶ A.a` to a `boolInputEndofunctor`-algebra homomorphism. -/
def boolFreeAlgebraHom {X : Type} {A : Endofunctor.Algebra boolInputEndofunctor}
    (f : X ⟶ A.a) : boolFreeAlgebraFunctor.obj X ⟶ A where
  f := TypeCat.ofHom (boolFreeAlgebraEval A.str f)
  h := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨ws, x⟩, b⟩
    rw [CategoryTheory.types_comp_apply, CategoryTheory.types_comp_apply]
    simp only [TypeCat.ofHom_apply, boolFreeAlgebraEval]

/-- `boolInputEndofunctor` is an input process in `Type` (`IsInputProcess boolInputEndofunctor`). -/
theorem boolInput_isInputProcess : IsInputProcess boolInputEndofunctor :=
  ⟨⟨boolFreeAlgebraFunctor, ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun X A ↦
        { toFun := fun g ↦ TypeCat.ofHom fun x ↦ g.f ([], x)
          invFun := boolFreeAlgebraHom
          left_inv := fun g ↦ by
            apply Endofunctor.Algebra.Hom.ext
            apply ConcreteCategory.hom_ext
            intro p
            dsimp only [boolFreeAlgebraHom]
            have gh : boolInputEndofunctor.map g.f ≫ A.str =
                (boolFreeAlgebraFunctor.obj X).str ≫ g.f := g.h
            have hstep : ∀ (b : Bool) (ws : List Bool) (x : X),
                g.f (b :: ws, x) = A.str (g.f (ws, x), b) := fun b ws x ↦
              (congrArg (fun k ↦ k ((ws, x), b)) gh).symm
            exact (congrFun (boolFreeAlgebraEval_uniq A.str (fun x ↦ g.f ([], x)) g.f
              (fun _ ↦ rfl) hstep) p).symm
          right_inv := fun _ ↦ by
            apply ConcreteCategory.hom_ext
            intro x
            dsimp only [boolFreeAlgebraHom]
            simp only [TypeCat.ofHom_apply, boolFreeAlgebraEval]
            rfl }
      homEquiv_naturality_left_symm := fun {X' X A} k f ↦ by
        apply Endofunctor.Algebra.Hom.ext
        apply ConcreteCategory.hom_ext
        rintro ⟨ws, x⟩
        dsimp only [Equiv.coe_fn_symm_mk]
        induction ws with
        | nil =>
          change (boolFreeAlgebraHom (k ≫ f)).f ([], x) =
            (boolFreeAlgebraFunctor.map k ≫ boolFreeAlgebraHom f).f ([], x)
          dsimp only [boolFreeAlgebraHom, Endofunctor.Algebra.comp_f]
          rw [CategoryTheory.types_comp_apply]
          simp only [TypeCat.ofHom_apply, boolFreeAlgebraEval]
          rfl
        | cons b ws ih =>
          have hlhs :
              (boolFreeAlgebraHom (k ≫ f)).f (b :: ws, x) =
                A.str ((boolFreeAlgebraHom (k ≫ f)).f (ws, x), b) := by
            dsimp only [boolFreeAlgebraHom]
            simp only [TypeCat.ofHom_apply, boolFreeAlgebraEval]
          have hrhs :
              (boolFreeAlgebraFunctor.map k ≫ boolFreeAlgebraHom f).f (b :: ws, x) =
                A.str ((boolFreeAlgebraFunctor.map k ≫ boolFreeAlgebraHom f).f (ws, x), b) := by
            dsimp only [boolFreeAlgebraHom, Endofunctor.Algebra.comp_f]
            rw [CategoryTheory.types_comp_apply, CategoryTheory.types_comp_apply]
            simp only [TypeCat.ofHom_apply, boolFreeAlgebraEval]
          exact hlhs.trans ((congrArg (fun z ↦ A.str (z, b)) ih).trans hrhs.symm)
      homEquiv_naturality_right := fun _ _ ↦ rfl }⟩⟩⟩

/-- Concrete non-triviality check: the hypotheses of Theorems 3.6 and 3.8 and Remark 3.9 are
jointly satisfied by `(boolInputEndofunctor, boolCoinputEndofunctor, Bool)` in `Type`, yielding
finite products in `FMealyMachine` and `FMooreMachine`, the realization-behaviour adjunction,
`IsInputProcess boolInputEndofunctor`, and right-adjointness of
`behaviourFunctor boolInputAdj Bool ⋙ Over.post (Endofunctor.Algebra.forget boolInputEndofunctor)`.
-/
theorem boolAutomataWitness :
    HasFiniteProducts (FMealyMachine boolInputEndofunctor Bool) ∧
      HasFiniteProducts (FMooreMachine boolInputEndofunctor Bool) ∧
      Nonempty (FMooreMachine.realizationFunctor boolInputAdj Bool ⊣
        FMooreMachine.behaviourFunctor boolInputAdj Bool) ∧
      IsInputProcess boolInputEndofunctor ∧
      (FMooreMachine.behaviourFunctor boolInputAdj Bool ⋙
        Over.post (Endofunctor.Algebra.forget boolInputEndofunctor)).IsRightAdjoint :=
  ⟨FMealyMachine.hasFiniteProducts_of_hasCountableProducts_hasPullbacks boolInputAdj Bool,
   FMooreMachine.hasFiniteProducts_of_hasCountableProducts_hasPullbacks boolInputAdj Bool,
   ⟨FMooreMachine.realizationAdjBehaviour boolInputAdj Bool⟩,
   boolInput_isInputProcess,
   FMooreMachine.isRightAdjoint_behaviour_comp_postForget boolInputAdj Bool
     boolInput_isInputProcess⟩

end NonVacuityWitness

section Footnote6Notes

/-- Constant `Bool` endofunctor on `Type`, used to witness an input process that is not a left
adjoint (Subsection 3.1, Footnote 6). -/
def constBoolFunctor : Type ⥤ Type where
  obj _ := Bool
  map _ := TypeCat.ofHom id

/-- `constBoolFunctor` is an input process in `Type`: its free algebra on `X` is
`(X ⊕ Bool, Sum.inr)`. -/
theorem constBoolFunctor_isInputProcess : IsInputProcess constBoolFunctor := by
  let G : Type ⥤ Endofunctor.Algebra constBoolFunctor :=
    { obj := fun X ↦ { a := X ⊕ Bool, str := TypeCat.ofHom Sum.inr }
      map := fun f ↦
        { f := TypeCat.ofHom (Sum.map f id)
          h := TypeCat.Hom.ext (TypeCat.Fun.ext rfl) }
      map_id := fun _ ↦ Endofunctor.Algebra.Hom.ext (by
        apply ConcreteCategory.hom_ext
        rintro (_ | _) <;> rfl)
      map_comp := fun _ _ ↦ Endofunctor.Algebra.Hom.ext (by
        apply ConcreteCategory.hom_ext
        rintro (_ | _) <;> rfl) }
  refine ⟨⟨G, ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun X A ↦
        { toFun := fun g ↦ TypeCat.ofHom (fun x ↦ g.f (Sum.inl x))
          invFun := fun k ↦
            { f := TypeCat.ofHom (Sum.elim k A.str)
              h := TypeCat.Hom.ext (TypeCat.Fun.ext rfl) }
          left_inv := fun g ↦ by
            apply Endofunctor.Algebra.Hom.ext
            apply ConcreteCategory.hom_ext
            rintro (x | b)
            · rfl
            · exact congrArg (fun m ↦ m b) g.h
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by
        apply Endofunctor.Algebra.Hom.ext
        apply ConcreteCategory.hom_ext
        rintro (x | b) <;> rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }⟩⟩⟩

/-- `constBoolFunctor` is not a left adjoint, since any left adjoint preserves the initial object
`PEmpty` whereas `constBoolFunctor.obj PEmpty = Bool` is nonempty. -/
theorem not_isLeftAdjoint_constBoolFunctor : ¬ constBoolFunctor.IsLeftAdjoint := by
  rintro ⟨⟨R, ⟨a⟩⟩⟩
  exact ((a.homEquiv PEmpty PEmpty).symm (TypeCat.ofHom PEmpty.elim) true).elim

/-- The endofunctor `(· × Bool)` on `FintypeCat.{0}`, used to witness a left adjoint that is not
an input process (Subsection 3.1, Footnote 6). -/
def fintypeProdBoolFunctor : FintypeCat.{0} ⥤ FintypeCat.{0} where
  obj X := FintypeCat.of (X × Bool)
  map f := FintypeCat.homMk fun p ↦ (f p.1, p.2)

/-- `fintypeProdBoolFunctor` is a left adjoint on `FintypeCat.{0}`, with right adjoint
`Y ↦ (Bool → Y)`. -/
theorem fintypeProdBoolFunctor_isLeftAdjoint : fintypeProdBoolFunctor.IsLeftAdjoint := by
  let R : FintypeCat.{0} ⥤ FintypeCat.{0} :=
    { obj := fun Y ↦ FintypeCat.of (Bool → Y)
      map := fun g ↦ FintypeCat.homMk fun h b ↦ g (h b) }
  refine ⟨⟨R, ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ FintypeCat.homMk fun x b ↦ f (x, b)
          invFun := fun g ↦ FintypeCat.homMk fun p ↦ g p.1 p.2
          left_inv := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl
          right_inv := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl }⟩⟩⟩

/-- `fintypeProdBoolFunctor` is not an input process on `FintypeCat.{0}`: a free algebra
`G.obj (FintypeCat.of PUnit)` on a singleton would surject onto `(Fin (n + 1), (k, _) ↦ k + 1)`
for `n = Fintype.card I.a`, contradicting finiteness of `I.a`. -/
theorem not_isInputProcess_fintypeProdBoolFunctor : ¬ IsInputProcess fintypeProdBoolFunctor := by
  rintro ⟨⟨G, ⟨a⟩⟩⟩
  let I : Endofunctor.Algebra fintypeProdBoolFunctor := G.obj (FintypeCat.of PUnit)
  let _ : Fintype I.a := FintypeCat.fintype
  let n : ℕ := Fintype.card I.a
  let A : Endofunctor.Algebra fintypeProdBoolFunctor :=
    { a := FintypeCat.of (Fin (n + 1))
      str := FintypeCat.homMk fun p ↦ p.1 + 1 }
  let h0 : FintypeCat.of PUnit ⟶ A.a := FintypeCat.homMk (Y := A.a) fun _ ↦ (0 : Fin (n + 1))
  let φ : I ⟶ A := (a.homEquiv (FintypeCat.of PUnit) A).symm h0
  let s : ℕ → I.a := Nat.rec (a.unit.app (FintypeCat.of PUnit) PUnit.unit)
    (fun _ y ↦ I.str (y, true))
  have hunit : (a.unit.app (FintypeCat.of PUnit) ≫ φ.f) = h0 :=
    (a.homEquiv (FintypeCat.of PUnit) A).apply_symm_apply h0
  have hs : ∀ (k : ℕ) (hk : k < n + 1), φ.f (s k) = (⟨k, hk⟩ : Fin (n + 1)) := by
    intro k hk
    induction k with
    | zero =>
      exact congrArg (fun m ↦ m PUnit.unit) hunit
    | succ k ih =>
      have hstep : φ.f (I.str (s k, true)) = A.str (φ.f (s k), true) :=
        (congrArg (fun m ↦ m (s k, true)) φ.h).symm
      have ihk : φ.f (s k) = (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (n + 1)) :=
        ih (Nat.lt_of_succ_lt hk)
      change φ.f (I.str (s k, true)) = ⟨k + 1, hk⟩
      rw [hstep, ihk]
      refine Fin.ext ?_
      change ((⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (n + 1)) + 1).val = k + 1
      rw [Fin.val_add,
        show ((1 : Fin (n + 1)) : ℕ) = 1 from
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left 1 k) hk),
        Nat.mod_eq_of_lt hk]
  have hsurj : Function.Surjective (fun x : I.a ↦ (φ.f x : Fin (n + 1))) :=
    fun k ↦ ⟨s k.val, hs k.val k.isLt⟩
  have hle : n + 1 ≤ n := by
    simpa [n, Fintype.card_fin] using
      @Fintype.card_le_of_surjective I.a (Fin (n + 1)) FintypeCat.fintype inferInstance _ hsurj
  omega

/-- Counterexample to Subsection 3.1, Footnote 6 of `arXiv:2303.03867v1`: the powerset monad
`CategoryTheory.powersetMonad : Monad (Type u)` is not an input process in the sense of
Definition `\label{roba_naude}` (`Endofunctor.Algebra.forget CategoryTheory.powersetMonad` admits
no left adjoint), because an initial endofunctor algebra `(I, α : Set I ⟶ I)` would yield an
isomorphism `Set I ≅ I` by Lambek's lemma, contradicting Cantor's theorem. -/
theorem not_isInputProcess_powersetMonad :
    ¬ IsInputProcess (PaperLib.CategoryTheory.powersetMonad.{u} : Type u ⥤ Type u) := by
  rintro ⟨⟨G, ⟨a⟩⟩⟩
  let F : Type u ⥤ Type u := (PaperLib.CategoryTheory.powersetMonad.{u} : Type u ⥤ Type u)
  let I : Endofunctor.Algebra F := G.obj PEmpty.{u + 1}
  have huniq : ∀ (A : Endofunctor.Algebra F) (u v : I ⟶ A), u = v := by
    intro A u v
    apply (a.homEquiv PEmpty.{u + 1} A).injective
    ext x
    cases x
  let fold : I ⟶ { a := F.obj I.a, str := F.map I.str } :=
    (a.homEquiv PEmpty.{u + 1} { a := F.obj I.a, str := F.map I.str }).symm
      (TypeCat.ofHom PEmpty.elim)
  let unfold : { a := F.obj I.a, str := F.map I.str } ⟶ I :=
    { f := I.str, h := rfl }
  have hleft : fold.f ≫ I.str = 𝟙 I.a :=
    congrArg Endofunctor.Algebra.Hom.f (huniq I (fold ≫ unfold) (𝟙 I))
  have hright_mor : I.str ≫ fold.f = 𝟙 (F.obj I.a) := by
    have fh : F.map fold.f ≫ F.map I.str = I.str ≫ fold.f := fold.h
    exact fh.symm.trans ((F.map_comp _ _).symm.trans ((congrArg F.map hleft).trans (F.map_id I.a)))
  have hright : ∀ t : Set I.a, fold.f (I.str t) = t := fun t ↦
    congrArg (fun k ↦ k t) hright_mor
  let S : Set I.a := {x : I.a | ∀ s : Set I.a, I.str s = x → x ∉ s}
  have hdiag : (I.str S ∈ S) ↔ (I.str S ∉ S) :=
    ⟨fun hmem ↦ hmem S rfl, fun hnmem s hs hmem_s ↦ by
      have hsS : s = S := (hright s).symm.trans ((congrArg fold.f hs).trans (hright S))
      exact hnmem (hsS ▸ hmem_s)⟩
  by_cases hmem : I.str S ∈ S
  · exact hdiag.mp hmem hmem
  · exact hmem (hdiag.mpr hmem)

/-- Sharp repair for Subsection 3.1, Footnote 6: for every monad `T : Monad K`, the forgetful
functor `T.forget : T.Algebra ⥤ K` from the category of Eilenberg–Moore `T`-algebras admits the
free `T`-algebra functor `T.free` as a left adjoint (`Monad.adj T`). -/
theorem monad_forget_isRightAdjoint {K : Type u} [Category.{v} K] (T : Monad K) :
    T.forget.IsRightAdjoint :=
  ⟨⟨T.free, ⟨Monad.adj T⟩⟩⟩

end Footnote6Notes

end Papers.arxiv_2303_03867
