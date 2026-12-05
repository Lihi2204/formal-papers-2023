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

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Papers.arxiv_2303_03867.ColimitsAndConnectedLimits
public import Papers.arxiv_2303_03867.MooreTerminalAndProducts

/-!
# Arbitrary Products and Completeness for $F$-Automata

Formalization of the arbitrary-product construction via wide pullbacks over `O_∞` (Proof of
Theorem 3.6, `main-pearl.tex:379`), the wide-pullback-of-`P_n` intersection
characterization of the binary-product carrier (`\eqref{another_pinfty}`,
`main-pearl.tex:381-385`), finite completeness, and full small completeness (Abstract,
`main-pearl.tex:89`; Theorem 3.6) for `FMealyMachine F O` and `FMooreMachine F O` of Guido
Boccali, Andrea Laretto, Fosco Loregian, and Stefano Luneia, *Completeness for categories of
generalized automata* (`arXiv:2303.03867`, `DOI:10.4230/LIPIcs.CALCO.2023.20`).

## Main declarations

- `Papers.arxiv_2303_03867.FMealyMachine.wideProdObj`,
  `Papers.arxiv_2303_03867.FMealyMachine.isLimitWideProdFan`,
  `Papers.arxiv_2303_03867.FMealyMachine.hasProductsOfShape_of_widePullbacks`:
  `I`-indexed products of `F`-Mealy machines via wide pullbacks over `O_∞`.
- `Papers.arxiv_2303_03867.FMealyMachine.hasFiniteLimits_of_hasCountableProducts_hasPullbacks`,
  `Papers.arxiv_2303_03867.FMealyMachine.hasLimitsOfSize_of_isLeftAdjoint`: finite and full
  small completeness of `FMealyMachine F O` when `F` is a left adjoint.
- `Papers.arxiv_2303_03867.FMealyMachine.binaryProdPn`,
  `Papers.arxiv_2303_03867.FMealyMachine.binaryProdPnToProd`,
  `Papers.arxiv_2303_03867.FMealyMachine.instMono_binaryProdPnToProd`,
  `Papers.arxiv_2303_03867.FMealyMachine.binaryProdCarrierIsoWidePullbackPn`:
  wide-pullback-of-`P_n` intersection characterization (`\eqref{another_pinfty}`) of the
  binary-product carrier for `F`-Mealy machines.
- `Papers.arxiv_2303_03867.FMooreMachine.wideProdObj`,
  `Papers.arxiv_2303_03867.FMooreMachine.isLimitWideProdFan`,
  `Papers.arxiv_2303_03867.FMooreMachine.hasProductsOfShape_of_widePullbacks`,
  `Papers.arxiv_2303_03867.FMooreMachine.hasFiniteLimits_of_hasCountableProducts_hasPullbacks`,
  `Papers.arxiv_2303_03867.FMooreMachine.hasLimitsOfSize_of_isLeftAdjoint`: arbitrary products,
  finite completeness, and full small completeness of `FMooreMachine F O`.
- `Papers.arxiv_2303_03867.FMooreMachine.binaryProdPn`,
  `Papers.arxiv_2303_03867.FMooreMachine.binaryProdPnToProd`,
  `Papers.arxiv_2303_03867.FMooreMachine.instMono_binaryProdPnToProd`,
  `Papers.arxiv_2303_03867.FMooreMachine.binaryProdCarrierIsoWidePullbackPn`:
  wide-pullback-of-`P_n` intersection characterization (`\eqref{another_pinfty}`) of the
  binary-product carrier for `F`-Moore machines.
- `Papers.arxiv_2303_03867.type_completeness_witness`: concrete non-vacuity check in `Type 0`
  for the identity endofunctor.
- `Papers.arxiv_2303_03867.prodBoolTypeFunctor`,
  `Papers.arxiv_2303_03867.expBoolTypeFunctor`,
  `Papers.arxiv_2303_03867.prodBoolTypeAdj`,
  `Papers.arxiv_2303_03867.prodBool_completeness_witness`: non-identity endofunctor
  completeness witness for `(· × Bool) ⊣ (Bool → ·)` on `Type 0`, exhibiting non-isomorphic
  `F`-Mealy and `F`-Moore machines.

## Source correspondence

- Abstract (`main-pearl.tex:89`) & Theorem 3.6 (`\label{limcolim}`, `main-pearl.tex:379`):
  `FMealyMachine.wideProdObj`, `FMealyMachine.hasProductsOfShape_of_widePullbacks`,
  `FMealyMachine.hasFiniteLimits_of_hasCountableProducts_hasPullbacks`,
  `FMealyMachine.hasLimitsOfSize_of_isLeftAdjoint`, `FMooreMachine.wideProdObj`,
  `FMooreMachine.hasProductsOfShape_of_widePullbacks`,
  `FMooreMachine.hasFiniteLimits_of_hasCountableProducts_hasPullbacks`,
  `FMooreMachine.hasLimitsOfSize_of_isLeftAdjoint`.
- Proof of Theorem 3.6 (`\eqref{another_pinfty}`, `main-pearl.tex:381-385`):
  `FMealyMachine.binaryProdPn`, `FMealyMachine.binaryProdPnToProd`,
  `FMealyMachine.instMono_binaryProdPnToProd`,
  `FMealyMachine.binaryProdCarrierIsoWidePullbackPn`,
  `FMooreMachine.binaryProdPn`, `FMooreMachine.binaryProdPnToProd`,
  `FMooreMachine.instMono_binaryProdPnToProd`,
  `FMooreMachine.binaryProdCarrierIsoWidePullbackPn`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_03867

open CategoryTheory CategoryTheory.Limits
open PaperLib.CategoryTheory.Functor (iter)

universe w v u

section ArbitraryProductsAndCompleteness

variable {K : Type u} [Category.{v} K] {F R : K ⥤ K} {O : K}

namespace FMealyMachine

section WideProducts

variable {I : Type w} [HasCountableProducts K] (adj : F ⊣ R) (f : I → FMealyMachine F O)
variable [HasWidePullback (∏ᶜ fun n : ℕ ↦ (iter R (n + 1)).obj O)
  (fun i ↦ (f i).carrier) (fun i ↦ (f i).dynamicsMap adj)]

private lemma wideProdNext_compat :
    ∀ i : I,
      (F.map (WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i) ≫ (f i).next) ≫
        (f i).dynamicsMap adj =
      F.map (WidePullback.base (fun j ↦ (f j).dynamicsMap adj)) ≫ (terminalObj adj O).next := by
  intro i
  exact (Category.assoc _ _ _).trans
    ((congrArg (F.map _ ≫ ·) (terminalHom_next_comm_aux adj (f i)).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (terminalObj adj O).next) (F.map_comp _ _).symm).trans
          (congrArg (fun g ↦ F.map g ≫ (terminalObj adj O).next)
            (WidePullback.π_arrow (fun j ↦ (f j).dynamicsMap adj) i)))))

/-- Transition morphism `F.obj P ⟶ P` on the wide pullback `P` of `(f i).dynamicsMap adj` over
`terminalObj adj O` in `FMealyMachine F O`. -/
noncomputable def wideProdNext :
    F.obj (widePullback (∏ᶜ fun n : ℕ ↦ (iter R (n + 1)).obj O)
      (fun i ↦ (f i).carrier) (fun i ↦ (f i).dynamicsMap adj)) ⟶
      widePullback (∏ᶜ fun n : ℕ ↦ (iter R (n + 1)).obj O)
        (fun i ↦ (f i).carrier) (fun i ↦ (f i).dynamicsMap adj) :=
  WidePullback.lift
    (F.map (WidePullback.base (fun i ↦ (f i).dynamicsMap adj)) ≫ (terminalObj adj O).next)
    (fun i ↦ F.map (WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i) ≫ (f i).next)
    (wideProdNext_compat adj f)

/-- `I`-indexed product of `F`-Mealy machines `f : I → FMealyMachine F O`, constructed as the
wide pullback of `(f i).dynamicsMap adj` over `terminalObj adj O` (Theorem 3.6). -/
@[expose] noncomputable def wideProdObj : FMealyMachine F O where
  carrier := widePullback (∏ᶜ fun n : ℕ ↦ (iter R (n + 1)).obj O)
    (fun i ↦ (f i).carrier) (fun i ↦ (f i).dynamicsMap adj)
  next := wideProdNext adj f
  out := F.map (WidePullback.base (fun i ↦ (f i).dynamicsMap adj)) ≫ (terminalObj adj O).out

@[simp]
lemma wideProdObj_out :
    (wideProdObj adj f).out =
      F.map (WidePullback.base (fun i ↦ (f i).dynamicsMap adj)) ≫ (terminalObj adj O).out :=
  rfl

@[reassoc]
lemma wideProdObj_next_base :
    (wideProdObj adj f).next ≫ WidePullback.base (fun i ↦ (f i).dynamicsMap adj) =
      F.map (WidePullback.base (fun i ↦ (f i).dynamicsMap adj)) ≫ (terminalObj adj O).next :=
  WidePullback.lift_base (fun i ↦ (f i).dynamicsMap adj) _ _ _

@[reassoc]
lemma wideProdObj_next_π (i : I) :
    (wideProdObj adj f).next ≫ WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i =
      F.map (WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i) ≫ (f i).next :=
  WidePullback.lift_π (fun j ↦ (f j).dynamicsMap adj) _ _ _ i

/-- `i`-th product projection from `wideProdObj adj f` to `f i` in `FMealyMachine F O`. -/
@[expose] noncomputable def wideProdProj (i : I) : wideProdObj adj f ⟶ f i where
  hom := WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i
  next_comm := (wideProdObj_next_π adj f i).symm
  out_comm :=
    (congrArg (F.map _ ≫ ·) (terminalHom_out_comm_aux adj (f i)).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (terminalObj adj O).out) (F.map_comp _ _).symm).trans
          (congrArg (fun g ↦ F.map g ≫ (terminalObj adj O).out)
            (WidePullback.π_arrow (fun j ↦ (f j).dynamicsMap adj) i))))

@[simp]
lemma wideProdProj_hom (i : I) :
    (wideProdProj adj f i).hom = WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i :=
  rfl

omit [HasWidePullback (∏ᶜ fun n : ℕ ↦ (iter R (n + 1)).obj O)
  (fun i ↦ (f i).carrier) (fun i ↦ (f i).dynamicsMap adj)] in
lemma wideProdLift_compat {Z : FMealyMachine F O} (u : ∀ i : I, Z ⟶ f i) (i : I) :
    (u i).hom ≫ (f i).dynamicsMap adj = Z.dynamicsMap adj := by
  have hi : u i ≫ terminalHom adj (f i) = terminalHom adj Z :=
    terminalHom_uniq adj Z (u i ≫ terminalHom adj (f i))
  exact congrArg Hom.hom hi

/-- Universal mediating morphism `Z ⟶ wideProdObj adj f` for a family of morphisms
`u : ∀ i : I, Z ⟶ f i` in `FMealyMachine F O`. -/
@[expose] noncomputable def wideProdLift {Z : FMealyMachine F O} (u : ∀ i : I, Z ⟶ f i) :
    Z ⟶ wideProdObj adj f where
  hom := WidePullback.lift (Z.dynamicsMap adj) (fun i ↦ (u i).hom) (wideProdLift_compat adj f u)
  next_comm := by
    apply WidePullback.hom_ext
    · intro i
      have h1 :
          WidePullback.lift (Z.dynamicsMap adj) (fun i ↦ (u i).hom)
              (wideProdLift_compat adj f u) ≫
            WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i = (u i).hom :=
        WidePullback.lift_π (fun j ↦ (f j).dynamicsMap adj) _ _ _ i
      exact (Category.assoc _ _ _).trans
        ((congrArg (F.map _ ≫ ·) (wideProdObj_next_π adj f i)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (f i).next) ((F.map_comp _ _).symm.trans (congrArg F.map h1))).trans
              ((u i).next_comm.trans
                ((congrArg (Z.next ≫ ·) h1.symm).trans (Category.assoc _ _ _).symm)))))
    · have h1 :
          WidePullback.lift (Z.dynamicsMap adj) (fun i ↦ (u i).hom)
              (wideProdLift_compat adj f u) ≫
            WidePullback.base (fun i ↦ (f i).dynamicsMap adj) =
          Z.dynamicsMap adj :=
        WidePullback.lift_base (fun i ↦ (f i).dynamicsMap adj) _ _ _
      exact (Category.assoc _ _ _).trans
        ((congrArg (F.map _ ≫ ·) (wideProdObj_next_base adj f)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (terminalObj adj O).next)
              ((F.map_comp _ _).symm.trans (congrArg F.map h1))).trans
              ((terminalHom_next_comm_aux adj Z).trans
                ((congrArg (Z.next ≫ ·) h1.symm).trans
                  (Category.assoc _ _ _).symm)))))
  out_comm := by
    have h1 :
        WidePullback.lift (Z.dynamicsMap adj) (fun i ↦ (u i).hom)
            (wideProdLift_compat adj f u) ≫
          WidePullback.base (fun i ↦ (f i).dynamicsMap adj) =
        Z.dynamicsMap adj :=
      WidePullback.lift_base (fun i ↦ (f i).dynamicsMap adj) _ _ _
    exact (congrArg (F.map _ ≫ ·) (wideProdObj_out adj f)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (terminalObj adj O).out)
          ((F.map_comp _ _).symm.trans (congrArg F.map h1))).trans
          (terminalHom_out_comm_aux adj Z)))

@[simp]
lemma wideProdLift_hom {Z : FMealyMachine F O} (u : ∀ i : I, Z ⟶ f i) :
    (wideProdLift adj f u).hom =
      WidePullback.lift (Z.dynamicsMap adj) (fun i ↦ (u i).hom) (wideProdLift_compat adj f u) :=
  rfl

/-- The product fan `(wideProdObj adj f, wideProdProj adj f)` in `FMealyMachine F O` is a limit
cone (Theorem 3.6). -/
noncomputable def isLimitWideProdFan :
    IsLimit (Fan.mk (wideProdObj adj f) (wideProdProj adj f)) :=
  Fan.IsLimit.mk
    (Fan.mk (wideProdObj adj f) (wideProdProj adj f))
    (fun s ↦ wideProdLift adj f s.proj)
    (fun s i ↦ hom_ext (WidePullback.lift_π (fun j ↦ (f j).dynamicsMap adj) _ _ _ i))
    (fun s m hm ↦ by
      apply hom_ext
      apply WidePullback.hom_ext
      · intro i
        rw [wideProdLift_hom, WidePullback.lift_π (fun j ↦ (f j).dynamicsMap adj) _ _ _ i]
        exact congrArg Hom.hom (hm i)
      · rw [wideProdLift_hom, WidePullback.lift_base (fun j ↦ (f j).dynamicsMap adj) _ _ _]
        have hmterm : m ≫ terminalHom adj (wideProdObj adj f) = terminalHom adj s.pt :=
          terminalHom_uniq adj s.pt (m ≫ terminalHom adj (wideProdObj adj f))
        have hcomp :
            m.hom ≫ (wideProdObj adj f).dynamicsMap adj = s.pt.dynamicsMap adj :=
          congrArg Hom.hom hmterm
        have hbase :
            (wideProdObj adj f).dynamicsMap adj =
              WidePullback.base (fun j ↦ (f j).dynamicsMap adj) := by
          let b : wideProdObj adj f ⟶ terminalObj adj O :=
            { hom := WidePullback.base (fun j ↦ (f j).dynamicsMap adj)
              next_comm := (wideProdObj_next_base adj f).symm
              out_comm := rfl }
          exact (congrArg Hom.hom (terminalHom_uniq adj (wideProdObj adj f) b)).symm
        exact hbase ▸ hcomp)

end WideProducts

/-- Theorem 3.6: if `F : K ⥤ K` is a left adjoint (`adj : F ⊣ R`) and `K`
admits countable products and wide pullbacks of shape `I`, then `FMealyMachine F O` admits
`I`-indexed products. -/
theorem hasProductsOfShape_of_widePullbacks
    (I : Type w) [HasCountableProducts K] [HasLimitsOfShape (WidePullbackShape I) K]
    (adj : F ⊣ R) (O : K) :
    HasProductsOfShape I (FMealyMachine F O) :=
  ⟨fun D ↦ by
    let F' : I → FMealyMachine F O := fun i ↦ D.obj ⟨i⟩
    have : HasWidePullback (∏ᶜ fun n : ℕ ↦ (iter R (n + 1)).obj O)
        (fun i : I ↦ (F' i).carrier) (fun i : I ↦ (F' i).dynamicsMap adj) :=
      HasLimitsOfShape.has_limit _
    have : HasLimit (Discrete.functor F') :=
      ⟨⟨_, isLimitWideProdFan adj F'⟩⟩
    exact hasLimit_of_iso (F := Discrete.functor F') (G := D)
      (Discrete.natIsoFunctor (F := D)).symm⟩

/-- Theorem 3.6 (`\label{limcolim}`, finite completeness): if `F : K ⥤ K` is a left adjoint and
`K` admits countable products, pullbacks, and equalizers, then `FMealyMachine F O` is finitely
complete. -/
theorem hasFiniteLimits_of_hasCountableProducts_hasPullbacks
    [HasCountableProducts K] [HasPullbacks K] [HasEqualizers K] (adj : F ⊣ R) (O : K) :
    HasFiniteLimits (FMealyMachine F O) := by
  have _ : HasFiniteProducts (FMealyMachine F O) :=
    hasFiniteProducts_of_hasCountableProducts_hasPullbacks adj O
  have _ : HasEqualizers (FMealyMachine F O) :=
    hasLimitsOfShape_of_isConnected F O WalkingParallelPair
  exact hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- Theorem 3.6 (`\label{limcolim}`, completeness): if `F : K ⥤ K` is a left adjoint and `K`
admits all `w`-small limits, then `FMealyMachine F O` admits all `w`-small limits. -/
theorem hasLimitsOfSize_of_isLeftAdjoint
    [F.IsLeftAdjoint] [HasLimitsOfSize.{w, w} K] :
    HasLimitsOfSize.{w, w} (FMealyMachine F O) := by
  let adj : F ⊣ F.rightAdjoint := Adjunction.ofIsLeftAdjoint F
  have _ : HasLimitsOfSize.{0, 0} K := hasLimitsOfSizeOfUnivLE.{w, w, 0, 0} K
  have _ : HasCountableProducts K := ⟨fun _ _ ↦ inferInstance⟩
  have _ : HasProducts.{w} (FMealyMachine F O) :=
    fun I ↦ hasProductsOfShape_of_widePullbacks I adj O
  have _ : HasEqualizers (FMealyMachine F O) :=
    hasLimitsOfShape_of_isConnected F O WalkingParallelPair
  exact has_limits_of_hasEqualizers_and_products

section BinaryProdIntersection

/-- The `n`-th finite-stage pullback `P_n` of the mate skip maps `M₁.mateSkipMap adj n` and
`M₂.mateSkipMap adj n` (`\eqref{another_pinfty}`, `main-pearl.tex:381-385`). -/
@[expose] noncomputable def binaryProdPn [HasPullbacks K] (adj : F ⊣ R)
    (M₁ M₂ : FMealyMachine F O) (n : ℕ) : K :=
  pullback (M₁.mateSkipMap adj n) (M₂.mateSkipMap adj n)

/-- Canonical morphism `P_n ⟶ M₁.carrier ⨯ M₂.carrier` induced by the pullback projections of
`binaryProdPn adj M₁ M₂ n` (`\eqref{another_pinfty}`). -/
@[expose] noncomputable def binaryProdPnToProd [HasPullbacks K] [HasBinaryProducts K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) (n : ℕ) :
    binaryProdPn adj M₁ M₂ n ⟶ M₁.carrier ⨯ M₂.carrier :=
  prod.lift (pullback.fst _ _) (pullback.snd _ _)

/-- First product projection of `binaryProdPnToProd adj M₁ M₂ n`. -/
@[reassoc]
lemma binaryProdPnToProd_fst [HasPullbacks K] [HasBinaryProducts K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) (n : ℕ) :
    binaryProdPnToProd adj M₁ M₂ n ≫ prod.fst =
      pullback.fst (M₁.mateSkipMap adj n) (M₂.mateSkipMap adj n) :=
  prod.lift_fst _ _

/-- Second product projection of `binaryProdPnToProd adj M₁ M₂ n`. -/
@[reassoc]
lemma binaryProdPnToProd_snd [HasPullbacks K] [HasBinaryProducts K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) (n : ℕ) :
    binaryProdPnToProd adj M₁ M₂ n ≫ prod.snd =
      pullback.snd (M₁.mateSkipMap adj n) (M₂.mateSkipMap adj n) :=
  prod.lift_snd _ _

/-- Each canonical morphism `binaryProdPnToProd adj M₁ M₂ n : P_n ⟶ M₁.carrier ⨯ M₂.carrier`
is a monomorphism, presenting `widePullback` as an intersection (`\eqref{another_pinfty}`). -/
instance instMono_binaryProdPnToProd [HasPullbacks K] [HasBinaryProducts K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) (n : ℕ) :
    Mono (binaryProdPnToProd adj M₁ M₂ n) where
  right_cancellation {Z} f g h := by
    apply pullback.hom_ext
    · have hfst : (f ≫ binaryProdPnToProd adj M₁ M₂ n) ≫ prod.fst =
          (g ≫ binaryProdPnToProd adj M₁ M₂ n) ≫ prod.fst :=
        congrArg (· ≫ prod.fst) h
      rwa [Category.assoc, Category.assoc, binaryProdPnToProd_fst] at hfst
    · have hsnd : (f ≫ binaryProdPnToProd adj M₁ M₂ n) ≫ prod.snd =
          (g ≫ binaryProdPnToProd adj M₁ M₂ n) ≫ prod.snd :=
        congrArg (· ≫ prod.snd) h
      rwa [Category.assoc, Category.assoc, binaryProdPnToProd_snd] at hsnd

private lemma binaryProdPullback_mateSkip_comm [HasCountableProducts K] [HasPullbacks K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) (n : ℕ) :
    pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) ≫ M₁.mateSkipMap adj n =
      pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) ≫ M₂.mateSkipMap adj n := by
  rw [← dynamicsMap_π adj M₁ n, ← dynamicsMap_π adj M₂ n,
    ← Category.assoc, ← Category.assoc, pullback.condition]

private lemma widePullbackPn_dynamics_comm [HasCountableProducts K] [HasPullbacks K]
    [HasBinaryProducts K] [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    (WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.fst) ≫ M₁.dynamicsMap adj =
      (WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.snd) ≫ M₂.dynamicsMap adj := by
  apply Pi.hom_ext
  intro n
  have hL :
      ((WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.fst) ≫
          M₁.dynamicsMap adj) ≫ Pi.π _ n =
        WidePullback.π (binaryProdPnToProd adj M₁ M₂) n ≫
          pullback.fst (M₁.mateSkipMap adj n) (M₂.mateSkipMap adj n) ≫
            M₁.mateSkipMap adj n := by
    rw [Category.assoc, dynamicsMap_π, Category.assoc,
      ← WidePullback.π_arrow (binaryProdPnToProd adj M₁ M₂) n,
      Category.assoc, binaryProdPnToProd_fst_assoc]
  have hR :
      ((WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.snd) ≫
          M₂.dynamicsMap adj) ≫ Pi.π _ n =
        WidePullback.π (binaryProdPnToProd adj M₁ M₂) n ≫
          pullback.snd (M₁.mateSkipMap adj n) (M₂.mateSkipMap adj n) ≫
            M₂.mateSkipMap adj n := by
    rw [Category.assoc, dynamicsMap_π, Category.assoc,
      ← WidePullback.π_arrow (binaryProdPnToProd adj M₁ M₂) n,
      Category.assoc, binaryProdPnToProd_snd_assoc]
  exact hL.trans ((congrArg (_ ≫ ·) pullback.condition).trans hR.symm)

private noncomputable def binaryProdToPn [HasCountableProducts K] [HasPullbacks K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) (n : ℕ) :
    (binaryProdObj adj M₁ M₂).carrier ⟶ binaryProdPn adj M₁ M₂ n :=
  pullback.lift
    (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj))
    (pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj))
    (binaryProdPullback_mateSkip_comm adj M₁ M₂ n)

private noncomputable def binaryProdToWidePullbackPn
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    (binaryProdObj adj M₁ M₂).carrier ⟶
      widePullback (M₁.carrier ⨯ M₂.carrier) (binaryProdPn adj M₁ M₂)
        (binaryProdPnToProd adj M₁ M₂) :=
  WidePullback.lift
    (prod.lift (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj))
      (pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)))
    (binaryProdToPn adj M₁ M₂)
    (fun n ↦ by
      apply prod.hom_ext
      · rw [Category.assoc, binaryProdPnToProd_fst, prod.lift_fst]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc, binaryProdPnToProd_snd, prod.lift_snd]
        exact pullback.lift_snd _ _ _)

private noncomputable def widePullbackPnToBinaryProd
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    widePullback (M₁.carrier ⨯ M₂.carrier) (binaryProdPn adj M₁ M₂)
        (binaryProdPnToProd adj M₁ M₂) ⟶
      (binaryProdObj adj M₁ M₂).carrier :=
  pullback.lift
    (WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.fst)
    (WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.snd)
    (widePullbackPn_dynamics_comm adj M₁ M₂)

private lemma binaryProdToWidePullbackPn_base
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    binaryProdToWidePullbackPn adj M₁ M₂ ≫ WidePullback.base (binaryProdPnToProd adj M₁ M₂) =
      prod.lift (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj))
        (pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) :=
  WidePullback.lift_base _ _ _ _

private lemma widePullbackPnToBinaryProd_fst
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    widePullbackPnToBinaryProd adj M₁ M₂ ≫
        pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) =
      WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.fst :=
  pullback.lift_fst _ _ _

private lemma widePullbackPnToBinaryProd_snd
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    widePullbackPnToBinaryProd adj M₁ M₂ ≫
        pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) =
      WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.snd :=
  pullback.lift_snd _ _ _

/-- Characterization `\eqref{another_pinfty}` (`main-pearl.tex:381-385`): the carrier `P_∞` of
`binaryProdObj adj M₁ M₂` is isomorphic to the wide pullback (intersection) of the finite-stage
pullbacks `binaryProdPn adj M₁ M₂ n` over `M₁.carrier ⨯ M₂.carrier`. -/
noncomputable def binaryProdCarrierIsoWidePullbackPn
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    (binaryProdObj adj M₁ M₂).carrier ≅
      widePullback (M₁.carrier ⨯ M₂.carrier) (binaryProdPn adj M₁ M₂)
        (binaryProdPnToProd adj M₁ M₂) where
  hom := binaryProdToWidePullbackPn adj M₁ M₂
  inv := widePullbackPnToBinaryProd adj M₁ M₂
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, widePullbackPnToBinaryProd_fst, ← Category.assoc,
        binaryProdToWidePullbackPn_base, prod.lift_fst, Category.id_comp]
    · rw [Category.assoc, widePullbackPnToBinaryProd_snd, ← Category.assoc,
        binaryProdToWidePullbackPn_base, prod.lift_snd, Category.id_comp]
  inv_hom_id := by
    have hbase :
        (widePullbackPnToBinaryProd adj M₁ M₂ ≫ binaryProdToWidePullbackPn adj M₁ M₂) ≫
            WidePullback.base (binaryProdPnToProd adj M₁ M₂) =
          𝟙 _ ≫ WidePullback.base (binaryProdPnToProd adj M₁ M₂) := by
      apply prod.hom_ext
      · rw [Category.id_comp, Category.assoc (widePullbackPnToBinaryProd adj M₁ M₂),
          binaryProdToWidePullbackPn_base, Category.assoc, prod.lift_fst,
          widePullbackPnToBinaryProd_fst]
      · rw [Category.id_comp, Category.assoc (widePullbackPnToBinaryProd adj M₁ M₂),
          binaryProdToWidePullbackPn_base, Category.assoc, prod.lift_snd,
          widePullbackPnToBinaryProd_snd]
    apply WidePullback.hom_ext
    · intro n
      apply (cancel_mono (binaryProdPnToProd adj M₁ M₂ n)).mp
      rw [Category.assoc _ _ (binaryProdPnToProd adj M₁ M₂ n), Category.assoc (𝟙 _),
        WidePullback.π_arrow]
      exact hbase
    · exact hbase

/-- Base projection of `(binaryProdCarrierIsoWidePullbackPn adj M₁ M₂).hom`. -/
@[reassoc]
lemma binaryProdCarrierIsoWidePullbackPn_hom_base
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    (binaryProdCarrierIsoWidePullbackPn adj M₁ M₂).hom ≫
        WidePullback.base (binaryProdPnToProd adj M₁ M₂) =
      prod.lift (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj))
        (pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) :=
  binaryProdToWidePullbackPn_base adj M₁ M₂

/-- First pullback projection of `(binaryProdCarrierIsoWidePullbackPn adj M₁ M₂).inv`. -/
@[reassoc]
lemma binaryProdCarrierIsoWidePullbackPn_inv_fst
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    (binaryProdCarrierIsoWidePullbackPn adj M₁ M₂).inv ≫
        pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) =
      WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.fst :=
  widePullbackPnToBinaryProd_fst adj M₁ M₂

/-- Second pullback projection of `(binaryProdCarrierIsoWidePullbackPn adj M₁ M₂).inv`. -/
@[reassoc]
lemma binaryProdCarrierIsoWidePullbackPn_inv_snd
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMealyMachine F O) :
    (binaryProdCarrierIsoWidePullbackPn adj M₁ M₂).inv ≫
        pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) =
      WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.snd :=
  widePullbackPnToBinaryProd_snd adj M₁ M₂

end BinaryProdIntersection

end FMealyMachine

namespace FMooreMachine

section WideProducts

variable {I : Type w} [HasCountableProducts K] (adj : F ⊣ R) (f : I → FMooreMachine F O)
variable [HasWidePullback (∏ᶜ fun n : ℕ ↦ (iter R n).obj O)
  (fun i ↦ (f i).carrier) (fun i ↦ (f i).dynamicsMap adj)]

private lemma wideProdNext_compat :
    ∀ i : I,
      (F.map (WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i) ≫ (f i).next) ≫
        (f i).dynamicsMap adj =
      F.map (WidePullback.base (fun j ↦ (f j).dynamicsMap adj)) ≫ (terminalObj adj O).next := by
  intro i
  exact (Category.assoc _ _ _).trans
    ((congrArg (F.map _ ≫ ·) (terminalHom_next_comm adj (f i))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (terminalObj adj O).next) (F.map_comp _ _).symm).trans
          (congrArg (fun g ↦ F.map g ≫ (terminalObj adj O).next)
            (WidePullback.π_arrow (fun j ↦ (f j).dynamicsMap adj) i)))))

/-- Transition morphism `F.obj P ⟶ P` on the wide pullback `P` of `(f i).dynamicsMap adj` over
`terminalObj adj O` in `FMooreMachine F O`. -/
noncomputable def wideProdNext :
    F.obj (widePullback (∏ᶜ fun n : ℕ ↦ (iter R n).obj O)
      (fun i ↦ (f i).carrier) (fun i ↦ (f i).dynamicsMap adj)) ⟶
      widePullback (∏ᶜ fun n : ℕ ↦ (iter R n).obj O)
        (fun i ↦ (f i).carrier) (fun i ↦ (f i).dynamicsMap adj) :=
  WidePullback.lift
    (F.map (WidePullback.base (fun i ↦ (f i).dynamicsMap adj)) ≫ (terminalObj adj O).next)
    (fun i ↦ F.map (WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i) ≫ (f i).next)
    (wideProdNext_compat adj f)

/-- `I`-indexed product of `F`-Moore machines `f : I → FMooreMachine F O`, constructed as the
wide pullback of `(f i).dynamicsMap adj` over `terminalObj adj O` (Theorem 3.6). -/
@[reducible, expose] noncomputable def wideProdObj : FMooreMachine F O where
  carrier := widePullback (∏ᶜ fun n : ℕ ↦ (iter R n).obj O)
    (fun i ↦ (f i).carrier) (fun i ↦ (f i).dynamicsMap adj)
  next := wideProdNext adj f
  out := WidePullback.base (fun i ↦ (f i).dynamicsMap adj) ≫ (terminalObj adj O).out

@[simp]
lemma wideProdObj_out :
    (wideProdObj adj f).out =
      WidePullback.base (fun i ↦ (f i).dynamicsMap adj) ≫ (terminalObj adj O).out :=
  rfl

@[reassoc]
lemma wideProdObj_next_base :
    (wideProdObj adj f).next ≫ WidePullback.base (fun i ↦ (f i).dynamicsMap adj) =
      F.map (WidePullback.base (fun i ↦ (f i).dynamicsMap adj)) ≫ (terminalObj adj O).next :=
  WidePullback.lift_base (fun i ↦ (f i).dynamicsMap adj) _ _ _

@[reassoc]
lemma wideProdObj_next_π (i : I) :
    (wideProdObj adj f).next ≫ WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i =
      F.map (WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i) ≫ (f i).next :=
  WidePullback.lift_π (fun j ↦ (f j).dynamicsMap adj) _ _ _ i

/-- `i`-th product projection from `wideProdObj adj f` to `f i` in `FMooreMachine F O`. -/
@[expose] noncomputable def wideProdProj (i : I) : wideProdObj adj f ⟶ f i where
  hom := WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i
  next_comm := (wideProdObj_next_π adj f i).symm
  out_comm :=
    (congrArg (WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i ≫ ·)
      (terminalHom_out_comm adj (f i)).symm).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (terminalObj adj O).out)
          (WidePullback.π_arrow (fun j ↦ (f j).dynamicsMap adj) i)))

@[simp]
lemma wideProdProj_hom (i : I) :
    (wideProdProj adj f i).hom = WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i :=
  rfl

omit [HasWidePullback (∏ᶜ fun n : ℕ ↦ (iter R n).obj O)
  (fun i ↦ (f i).carrier) (fun i ↦ (f i).dynamicsMap adj)] in
lemma wideProdLift_compat {Z : FMooreMachine F O} (u : ∀ i : I, Z ⟶ f i) (i : I) :
    (u i).hom ≫ (f i).dynamicsMap adj = Z.dynamicsMap adj := by
  have hi : u i ≫ terminalHom adj (f i) = terminalHom adj Z :=
    terminalHom_uniq adj Z (u i ≫ terminalHom adj (f i))
  exact congrArg Hom.hom hi

/-- Universal mediating morphism `Z ⟶ wideProdObj adj f` for a family of morphisms
`u : ∀ i : I, Z ⟶ f i` in `FMooreMachine F O`. -/
@[expose] noncomputable def wideProdLift {Z : FMooreMachine F O} (u : ∀ i : I, Z ⟶ f i) :
    Z ⟶ wideProdObj adj f where
  hom := WidePullback.lift (Z.dynamicsMap adj) (fun i ↦ (u i).hom) (wideProdLift_compat adj f u)
  next_comm := by
    apply WidePullback.hom_ext
    · intro i
      have h1 :
          WidePullback.lift (Z.dynamicsMap adj) (fun i ↦ (u i).hom)
              (wideProdLift_compat adj f u) ≫
            WidePullback.π (fun j ↦ (f j).dynamicsMap adj) i = (u i).hom :=
        WidePullback.lift_π (fun j ↦ (f j).dynamicsMap adj) _ _ _ i
      exact (Category.assoc _ _ _).trans
        ((congrArg (F.map _ ≫ ·) (wideProdObj_next_π adj f i)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (f i).next) ((F.map_comp _ _).symm.trans (congrArg F.map h1))).trans
              ((u i).next_comm.trans
                ((congrArg (Z.next ≫ ·) h1.symm).trans (Category.assoc _ _ _).symm)))))
    · have h1 :
          WidePullback.lift (Z.dynamicsMap adj) (fun i ↦ (u i).hom)
              (wideProdLift_compat adj f u) ≫
            WidePullback.base (fun i ↦ (f i).dynamicsMap adj) =
          Z.dynamicsMap adj :=
        WidePullback.lift_base (fun i ↦ (f i).dynamicsMap adj) _ _ _
      exact (Category.assoc _ _ _).trans
        ((congrArg (F.map _ ≫ ·) (wideProdObj_next_base adj f)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (terminalObj adj O).next)
              ((F.map_comp _ _).symm.trans (congrArg F.map h1))).trans
              ((terminalHom_next_comm adj Z).symm.trans
                ((congrArg (Z.next ≫ ·) h1.symm).trans
                  (Category.assoc _ _ _).symm)))))
  out_comm := by
    have h1 :
        WidePullback.lift (Z.dynamicsMap adj) (fun i ↦ (u i).hom)
            (wideProdLift_compat adj f u) ≫
          WidePullback.base (fun i ↦ (f i).dynamicsMap adj) =
        Z.dynamicsMap adj :=
      WidePullback.lift_base (fun i ↦ (f i).dynamicsMap adj) _ _ _
    exact (congrArg (WidePullback.lift (Z.dynamicsMap adj) (fun i ↦ (u i).hom)
        (wideProdLift_compat adj f u) ≫ ·) (wideProdObj_out adj f)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (terminalObj adj O).out) h1).trans
          (terminalHom_out_comm adj Z)))

@[simp]
lemma wideProdLift_hom {Z : FMooreMachine F O} (u : ∀ i : I, Z ⟶ f i) :
    (wideProdLift adj f u).hom =
      WidePullback.lift (Z.dynamicsMap adj) (fun i ↦ (u i).hom) (wideProdLift_compat adj f u) :=
  rfl

/-- The product fan `(wideProdObj adj f, wideProdProj adj f)` in `FMooreMachine F O` is a limit
cone (Theorem 3.6). -/
noncomputable def isLimitWideProdFan :
    IsLimit (Fan.mk (wideProdObj adj f) (wideProdProj adj f)) :=
  Fan.IsLimit.mk
    (Fan.mk (wideProdObj adj f) (wideProdProj adj f))
    (fun s ↦ wideProdLift adj f s.proj)
    (fun s i ↦ hom_ext (WidePullback.lift_π (fun j ↦ (f j).dynamicsMap adj) _ _ _ i))
    (fun s m hm ↦ by
      apply hom_ext
      apply WidePullback.hom_ext
      · intro i
        rw [wideProdLift_hom, WidePullback.lift_π (fun j ↦ (f j).dynamicsMap adj) _ _ _ i]
        exact congrArg Hom.hom (hm i)
      · rw [wideProdLift_hom, WidePullback.lift_base (fun j ↦ (f j).dynamicsMap adj) _ _ _]
        have hmterm : m ≫ terminalHom adj (wideProdObj adj f) = terminalHom adj s.pt :=
          terminalHom_uniq adj s.pt (m ≫ terminalHom adj (wideProdObj adj f))
        have hcomp :
            m.hom ≫ (wideProdObj adj f).dynamicsMap adj = s.pt.dynamicsMap adj :=
          congrArg Hom.hom hmterm
        have hbase :
            (wideProdObj adj f).dynamicsMap adj =
              WidePullback.base (fun j ↦ (f j).dynamicsMap adj) := by
          let b : wideProdObj adj f ⟶ terminalObj adj O :=
            { hom := WidePullback.base (fun j ↦ (f j).dynamicsMap adj)
              next_comm := (wideProdObj_next_base adj f).symm
              out_comm := rfl }
          exact (congrArg Hom.hom (terminalHom_uniq adj (wideProdObj adj f) b)).symm
        exact hbase ▸ hcomp)

end WideProducts

/-- Theorem 3.6: if `F : K ⥤ K` is a left adjoint (`adj : F ⊣ R`) and `K`
admits countable products and wide pullbacks of shape `I`, then `FMooreMachine F O` admits
`I`-indexed products. -/
theorem hasProductsOfShape_of_widePullbacks
    (I : Type w) [HasCountableProducts K] [HasLimitsOfShape (WidePullbackShape I) K]
    (adj : F ⊣ R) (O : K) :
    HasProductsOfShape I (FMooreMachine F O) :=
  ⟨fun D ↦ by
    let F' : I → FMooreMachine F O := fun i ↦ D.obj ⟨i⟩
    have : HasWidePullback (∏ᶜ fun n : ℕ ↦ (iter R n).obj O)
        (fun i : I ↦ (F' i).carrier) (fun i : I ↦ (F' i).dynamicsMap adj) :=
      HasLimitsOfShape.has_limit _
    have : HasLimit (Discrete.functor F') :=
      ⟨⟨_, isLimitWideProdFan adj F'⟩⟩
    exact hasLimit_of_iso (F := Discrete.functor F') (G := D)
      (Discrete.natIsoFunctor (F := D)).symm⟩

/-- Theorem 3.6 (`\label{limcolim}`, finite completeness): if `F : K ⥤ K` is a left adjoint and
`K` admits countable products, pullbacks, and equalizers, then `FMooreMachine F O` is finitely
complete. -/
theorem hasFiniteLimits_of_hasCountableProducts_hasPullbacks
    [HasCountableProducts K] [HasPullbacks K] [HasEqualizers K] (adj : F ⊣ R) (O : K) :
    HasFiniteLimits (FMooreMachine F O) := by
  have _ : HasFiniteProducts (FMooreMachine F O) :=
    hasFiniteProducts_of_hasCountableProducts_hasPullbacks adj O
  have _ : HasEqualizers (FMooreMachine F O) :=
    hasLimitsOfShape_of_isConnected F O WalkingParallelPair
  exact hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- Theorem 3.6 (`\label{limcolim}`, completeness): if `F : K ⥤ K` is a left adjoint and `K`
admits all `w`-small limits, then `FMooreMachine F O` admits all `w`-small limits. -/
theorem hasLimitsOfSize_of_isLeftAdjoint
    [F.IsLeftAdjoint] [HasLimitsOfSize.{w, w} K] :
    HasLimitsOfSize.{w, w} (FMooreMachine F O) := by
  let adj : F ⊣ F.rightAdjoint := Adjunction.ofIsLeftAdjoint F
  have _ : HasLimitsOfSize.{0, 0} K := hasLimitsOfSizeOfUnivLE.{w, w, 0, 0} K
  have _ : HasCountableProducts K := ⟨fun _ _ ↦ inferInstance⟩
  have _ : HasProducts.{w} (FMooreMachine F O) :=
    fun I ↦ hasProductsOfShape_of_widePullbacks I adj O
  have _ : HasEqualizers (FMooreMachine F O) :=
    hasLimitsOfShape_of_isConnected F O WalkingParallelPair
  exact has_limits_of_hasEqualizers_and_products

section BinaryProdIntersection

/-- The `n`-th finite-stage pullback `P_n` of the mate skip maps `M₁.mateSkipMap adj n` and
`M₂.mateSkipMap adj n` (`\eqref{another_pinfty}`, `main-pearl.tex:381-385`). -/
@[expose] noncomputable def binaryProdPn [HasPullbacks K] (adj : F ⊣ R)
    (M₁ M₂ : FMooreMachine F O) (n : ℕ) : K :=
  pullback (M₁.mateSkipMap adj n) (M₂.mateSkipMap adj n)

/-- Canonical morphism `P_n ⟶ M₁.carrier ⨯ M₂.carrier` induced by the pullback projections of
`binaryProdPn adj M₁ M₂ n` (`\eqref{another_pinfty}`). -/
@[expose] noncomputable def binaryProdPnToProd [HasPullbacks K] [HasBinaryProducts K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) (n : ℕ) :
    binaryProdPn adj M₁ M₂ n ⟶ M₁.carrier ⨯ M₂.carrier :=
  prod.lift (pullback.fst _ _) (pullback.snd _ _)

/-- First product projection of `binaryProdPnToProd adj M₁ M₂ n`. -/
@[reassoc]
lemma binaryProdPnToProd_fst [HasPullbacks K] [HasBinaryProducts K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) (n : ℕ) :
    binaryProdPnToProd adj M₁ M₂ n ≫ prod.fst =
      pullback.fst (M₁.mateSkipMap adj n) (M₂.mateSkipMap adj n) :=
  prod.lift_fst _ _

/-- Second product projection of `binaryProdPnToProd adj M₁ M₂ n`. -/
@[reassoc]
lemma binaryProdPnToProd_snd [HasPullbacks K] [HasBinaryProducts K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) (n : ℕ) :
    binaryProdPnToProd adj M₁ M₂ n ≫ prod.snd =
      pullback.snd (M₁.mateSkipMap adj n) (M₂.mateSkipMap adj n) :=
  prod.lift_snd _ _

/-- Each canonical morphism `binaryProdPnToProd adj M₁ M₂ n : P_n ⟶ M₁.carrier ⨯ M₂.carrier`
is a monomorphism, presenting `widePullback` as an intersection (`\eqref{another_pinfty}`). -/
instance instMono_binaryProdPnToProd [HasPullbacks K] [HasBinaryProducts K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) (n : ℕ) :
    Mono (binaryProdPnToProd adj M₁ M₂ n) where
  right_cancellation {Z} f g h := by
    apply pullback.hom_ext
    · have hfst : (f ≫ binaryProdPnToProd adj M₁ M₂ n) ≫ prod.fst =
          (g ≫ binaryProdPnToProd adj M₁ M₂ n) ≫ prod.fst :=
        congrArg (· ≫ prod.fst) h
      rwa [Category.assoc, Category.assoc, binaryProdPnToProd_fst] at hfst
    · have hsnd : (f ≫ binaryProdPnToProd adj M₁ M₂ n) ≫ prod.snd =
          (g ≫ binaryProdPnToProd adj M₁ M₂ n) ≫ prod.snd :=
        congrArg (· ≫ prod.snd) h
      rwa [Category.assoc, Category.assoc, binaryProdPnToProd_snd] at hsnd

private lemma binaryProdPullback_mateSkip_comm [HasCountableProducts K] [HasPullbacks K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) (n : ℕ) :
    pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) ≫ M₁.mateSkipMap adj n =
      pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) ≫ M₂.mateSkipMap adj n := by
  rw [← dynamicsMap_π adj M₁ n, ← dynamicsMap_π adj M₂ n,
    ← Category.assoc, ← Category.assoc, pullback.condition]

private lemma widePullbackPn_dynamics_comm [HasCountableProducts K] [HasPullbacks K]
    [HasBinaryProducts K] [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    (WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.fst) ≫ M₁.dynamicsMap adj =
      (WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.snd) ≫ M₂.dynamicsMap adj := by
  apply Pi.hom_ext
  intro n
  have hL :
      ((WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.fst) ≫
          M₁.dynamicsMap adj) ≫ Pi.π _ n =
        WidePullback.π (binaryProdPnToProd adj M₁ M₂) n ≫
          pullback.fst (M₁.mateSkipMap adj n) (M₂.mateSkipMap adj n) ≫
            M₁.mateSkipMap adj n := by
    rw [Category.assoc, dynamicsMap_π, Category.assoc,
      ← WidePullback.π_arrow (binaryProdPnToProd adj M₁ M₂) n,
      Category.assoc, binaryProdPnToProd_fst_assoc]
  have hR :
      ((WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.snd) ≫
          M₂.dynamicsMap adj) ≫ Pi.π _ n =
        WidePullback.π (binaryProdPnToProd adj M₁ M₂) n ≫
          pullback.snd (M₁.mateSkipMap adj n) (M₂.mateSkipMap adj n) ≫
            M₂.mateSkipMap adj n := by
    rw [Category.assoc, dynamicsMap_π, Category.assoc,
      ← WidePullback.π_arrow (binaryProdPnToProd adj M₁ M₂) n,
      Category.assoc, binaryProdPnToProd_snd_assoc]
  exact hL.trans ((congrArg (_ ≫ ·) pullback.condition).trans hR.symm)

private noncomputable def binaryProdToPn [HasCountableProducts K] [HasPullbacks K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) (n : ℕ) :
    (binaryProdObj adj M₁ M₂).carrier ⟶ binaryProdPn adj M₁ M₂ n :=
  pullback.lift
    (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj))
    (pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj))
    (binaryProdPullback_mateSkip_comm adj M₁ M₂ n)

private noncomputable def binaryProdToWidePullbackPn
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    (binaryProdObj adj M₁ M₂).carrier ⟶
      widePullback (M₁.carrier ⨯ M₂.carrier) (binaryProdPn adj M₁ M₂)
        (binaryProdPnToProd adj M₁ M₂) :=
  WidePullback.lift
    (prod.lift (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj))
      (pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)))
    (binaryProdToPn adj M₁ M₂)
    (fun n ↦ by
      apply prod.hom_ext
      · rw [Category.assoc, binaryProdPnToProd_fst, prod.lift_fst]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc, binaryProdPnToProd_snd, prod.lift_snd]
        exact pullback.lift_snd _ _ _)

private noncomputable def widePullbackPnToBinaryProd
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    widePullback (M₁.carrier ⨯ M₂.carrier) (binaryProdPn adj M₁ M₂)
        (binaryProdPnToProd adj M₁ M₂) ⟶
      (binaryProdObj adj M₁ M₂).carrier :=
  pullback.lift
    (WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.fst)
    (WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.snd)
    (widePullbackPn_dynamics_comm adj M₁ M₂)

private lemma binaryProdToWidePullbackPn_base
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    binaryProdToWidePullbackPn adj M₁ M₂ ≫ WidePullback.base (binaryProdPnToProd adj M₁ M₂) =
      prod.lift (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj))
        (pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) :=
  WidePullback.lift_base _ _ _ _

private lemma widePullbackPnToBinaryProd_fst
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    widePullbackPnToBinaryProd adj M₁ M₂ ≫
        pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) =
      WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.fst :=
  pullback.lift_fst _ _ _

private lemma widePullbackPnToBinaryProd_snd
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    widePullbackPnToBinaryProd adj M₁ M₂ ≫
        pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) =
      WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.snd :=
  pullback.lift_snd _ _ _

/-- Characterization `\eqref{another_pinfty}` (`main-pearl.tex:381-385`): the carrier `P_∞` of
`binaryProdObj adj M₁ M₂` is isomorphic to the wide pullback (intersection) of the finite-stage
pullbacks `binaryProdPn adj M₁ M₂ n` over `M₁.carrier ⨯ M₂.carrier`. -/
noncomputable def binaryProdCarrierIsoWidePullbackPn
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    (binaryProdObj adj M₁ M₂).carrier ≅
      widePullback (M₁.carrier ⨯ M₂.carrier) (binaryProdPn adj M₁ M₂)
        (binaryProdPnToProd adj M₁ M₂) where
  hom := binaryProdToWidePullbackPn adj M₁ M₂
  inv := widePullbackPnToBinaryProd adj M₁ M₂
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, widePullbackPnToBinaryProd_fst, ← Category.assoc,
        binaryProdToWidePullbackPn_base, prod.lift_fst, Category.id_comp]
    · rw [Category.assoc, widePullbackPnToBinaryProd_snd, ← Category.assoc,
        binaryProdToWidePullbackPn_base, prod.lift_snd, Category.id_comp]
  inv_hom_id := by
    have hbase :
        (widePullbackPnToBinaryProd adj M₁ M₂ ≫ binaryProdToWidePullbackPn adj M₁ M₂) ≫
            WidePullback.base (binaryProdPnToProd adj M₁ M₂) =
          𝟙 _ ≫ WidePullback.base (binaryProdPnToProd adj M₁ M₂) := by
      apply prod.hom_ext
      · rw [Category.id_comp, Category.assoc (widePullbackPnToBinaryProd adj M₁ M₂),
          binaryProdToWidePullbackPn_base, Category.assoc, prod.lift_fst,
          widePullbackPnToBinaryProd_fst]
      · rw [Category.id_comp, Category.assoc (widePullbackPnToBinaryProd adj M₁ M₂),
          binaryProdToWidePullbackPn_base, Category.assoc, prod.lift_snd,
          widePullbackPnToBinaryProd_snd]
    apply WidePullback.hom_ext
    · intro n
      apply (cancel_mono (binaryProdPnToProd adj M₁ M₂ n)).mp
      rw [Category.assoc _ _ (binaryProdPnToProd adj M₁ M₂ n), Category.assoc (𝟙 _),
        WidePullback.π_arrow]
      exact hbase
    · exact hbase

/-- Base projection of `(binaryProdCarrierIsoWidePullbackPn adj M₁ M₂).hom`. -/
@[reassoc]
lemma binaryProdCarrierIsoWidePullbackPn_hom_base
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    (binaryProdCarrierIsoWidePullbackPn adj M₁ M₂).hom ≫
        WidePullback.base (binaryProdPnToProd adj M₁ M₂) =
      prod.lift (pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj))
        (pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj)) :=
  binaryProdToWidePullbackPn_base adj M₁ M₂

/-- First pullback projection of `(binaryProdCarrierIsoWidePullbackPn adj M₁ M₂).inv`. -/
@[reassoc]
lemma binaryProdCarrierIsoWidePullbackPn_inv_fst
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    (binaryProdCarrierIsoWidePullbackPn adj M₁ M₂).inv ≫
        pullback.fst (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) =
      WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.fst :=
  widePullbackPnToBinaryProd_fst adj M₁ M₂

/-- Second pullback projection of `(binaryProdCarrierIsoWidePullbackPn adj M₁ M₂).inv`. -/
@[reassoc]
lemma binaryProdCarrierIsoWidePullbackPn_inv_snd
    [HasCountableProducts K] [HasPullbacks K] [HasBinaryProducts K]
    [HasLimitsOfShape (WidePullbackShape ℕ) K]
    (adj : F ⊣ R) (M₁ M₂ : FMooreMachine F O) :
    (binaryProdCarrierIsoWidePullbackPn adj M₁ M₂).inv ≫
        pullback.snd (M₁.dynamicsMap adj) (M₂.dynamicsMap adj) =
      WidePullback.base (binaryProdPnToProd adj M₁ M₂) ≫ prod.snd :=
  widePullbackPnToBinaryProd_snd adj M₁ M₂

end BinaryProdIntersection

end FMooreMachine

end ArbitraryProductsAndCompleteness

section NonVacuity

/-- Non-vacuity check for Theorem 3.6: `FMealyMachine (Functor.id (Type 0))`
and `FMooreMachine (Functor.id (Type 0))` admit all small limits. -/
theorem type_completeness_witness (O : Type 0) :
    Nonempty (HasLimitsOfSize.{0, 0} (FMealyMachine (Functor.id (Type 0)) O)) ∧
      Nonempty (HasLimitsOfSize.{0, 0} (FMooreMachine (Functor.id (Type 0)) O)) :=
  let _ : (Functor.id (Type 0)).IsLeftAdjoint := Adjunction.id.isLeftAdjoint
  let _ : HasLimitsOfSize.{0, 0} (Type 0) := Types.hasLimitsOfSize.{0, 0}
  ⟨⟨FMealyMachine.hasLimitsOfSize_of_isLeftAdjoint⟩,
   ⟨FMooreMachine.hasLimitsOfSize_of_isLeftAdjoint⟩⟩

/-- Non-identity product endofunctor `(· × Bool) : Type 0 ⥤ Type 0`. -/
@[expose] def prodBoolTypeFunctor : Type 0 ⥤ Type 0 where
  obj X := X × Bool
  map f := TypeCat.ofHom fun p ↦ (f p.1, p.2)

/-- Exponentiation endofunctor `(Bool → ·) : Type 0 ⥤ Type 0`, right adjoint to
`prodBoolTypeFunctor`. -/
@[expose] def expBoolTypeFunctor : Type 0 ⥤ Type 0 where
  obj Y := Bool → Y
  map g := TypeCat.ofHom fun h b ↦ g (h b)

/-- Currying adjunction `prodBoolTypeFunctor ⊣ expBoolTypeFunctor` on `Type 0`. -/
def prodBoolTypeAdj : prodBoolTypeFunctor ⊣ expBoolTypeFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ TypeCat.ofHom fun x b ↦ f (x, b)
          invFun := fun g ↦ TypeCat.ofHom fun p ↦ g p.1 p.2
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- Non-vacuity check for Theorem 3.6 on a non-identity endofunctor:
`FMealyMachine prodBoolTypeFunctor Bool` and `FMooreMachine prodBoolTypeFunctor Bool` admit all
small limits via `(· × Bool) ⊣ (Bool → ·)`, and each category contains non-isomorphic machines.
-/
theorem prodBool_completeness_witness :
    Nonempty (HasLimitsOfSize.{0, 0} (FMealyMachine prodBoolTypeFunctor Bool)) ∧
      Nonempty (HasLimitsOfSize.{0, 0} (FMooreMachine prodBoolTypeFunctor Bool)) ∧
      (∃ M₁ M₂ : FMealyMachine prodBoolTypeFunctor Bool, IsEmpty (M₁ ≅ M₂)) ∧
      (∃ N₁ N₂ : FMooreMachine prodBoolTypeFunctor Bool, IsEmpty (N₁ ≅ N₂)) := by
  let _ : prodBoolTypeFunctor.IsLeftAdjoint := prodBoolTypeAdj.isLeftAdjoint
  let _ : HasLimitsOfSize.{0, 0} (Type 0) := Types.hasLimitsOfSize.{0, 0}
  refine ⟨⟨FMealyMachine.hasLimitsOfSize_of_isLeftAdjoint⟩,
    ⟨FMooreMachine.hasLimitsOfSize_of_isLeftAdjoint⟩, ?_, ?_⟩
  · refine ⟨⟨Bool, TypeCat.ofHom fun p ↦ xor p.1 p.2, TypeCat.ofHom fun _ ↦ true⟩,
      ⟨Bool, TypeCat.ofHom fun p ↦ xor p.1 p.2, TypeCat.ofHom fun _ ↦ false⟩,
      ⟨fun e ↦ ?_⟩⟩
    exact Bool.false_ne_true (congrArg (fun f ↦ f (false, false)) e.hom.out_comm)
  · refine ⟨⟨Bool, TypeCat.ofHom fun p ↦ xor p.1 p.2, TypeCat.ofHom fun _ ↦ true⟩,
      ⟨Bool, TypeCat.ofHom fun p ↦ xor p.1 p.2, TypeCat.ofHom fun _ ↦ false⟩,
      ⟨fun e ↦ ?_⟩⟩
    exact Bool.false_ne_true (congrArg (fun f ↦ f false) e.hom.out_comm)

end NonVacuity

end Papers.arxiv_2303_03867
