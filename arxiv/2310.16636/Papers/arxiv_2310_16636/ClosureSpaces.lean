module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Janelidze, Manuela Sobral, "Strict
   monadic topology II: descent for closure spaces", arXiv:2310.16636,
   https://arxiv.org/abs/2310.16636v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_16636/README.md.
-/

public import PaperLib.Topology.ClosureSpace.Basic
public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.DescentMorphism
public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.TopologicalFunctor
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Closure Spaces and Morphisms in $\mathbf{CLS}$

Formalizes Sections 1 and 2 of George Janelidze and Manuela Sobral, *"Strict monadic topology II:
descent for closure spaces"* (`arXiv:2310.16636v1`):

- The category `ClosureSpaceCat.{u}` ($\mathbf{CLS}$) of closure spaces and closure-preserving
  maps, together with its faithful forgetful functor
  `ClosureSpaceCat.forget : ClosureSpaceCat.{u} ⥤ Type u` and proof that `forget` is a topological
  functor (`CategoryTheory.IsTopologicalFunctor`), yielding completeness, cocompleteness, and
  preservation of limits and colimits.
- Pullbacks and coequalizers in $\mathbf{CLS}$ (Propositions 2.1 and 2.2) and the characterization
  of regular epimorphisms (Corollary 2.3).
- Multi-way characterizations of morphisms, closed maps, and open maps in $\mathbf{CLS}$
  (Propositions 2.4, 2.5, and 2.6).
- The transfinite ordinal sequence $p_\lambda(X)$ and transfinite closure $p_\infty(X)$, together
  with the transfinite characterization of regular epimorphisms (Proposition 2.7).
- The pullback closure formula $\overline{Z} = \pi_1^{-1}(\overline{\pi_1(Z)}) \cap
  \pi_2^{-1}(\overline{\pi_2(Z)})$ (Proposition 2.8), subspace closure spaces $S_B$ and pullback
  stability along subset inclusions (Proposition 2.9), and the 4-way characterization of
  pullback-stable regular epimorphisms / descent morphisms in $\mathbf{CLS}$ (Proposition 2.10).

## Main declarations

- `ClosureSpaceCat`, `ClosureSpaceCat.of`, `ClosureSpaceCat.forget`,
  `ClosureSpaceCat.instIsTopologicalFunctorForget`: the category $\mathbf{CLS}$ and topological
  forgetful functor.
- `ClosureSpaceCat.isPullback_iff_cls`, `ClosureSpaceCat.pullbackObj`,
  `ClosureSpaceCat.isPullback_pullbackObj`: pullback characterization and canonical fiber product
  (Proposition 2.1).
- `ClosureSpaceCat.isColimit_cofork_iff_cls`, `ClosureSpaceCat.isRegularEpi_iff_cls`:
  coequalizer and regular epimorphism characterizations (Proposition 2.2 and Corollary 2.3).
- `ClosureSpaceCat.hom_tfae_cls`, `ClosureSpaceCat.isClosedMap_tfae_cls`,
  `ClosureSpaceCat.isOpenMap_tfae_cls`: morphism, closed-map, and open-map characterizations
  (Propositions 2.4–2.6).
- `ClosureSpaceCat.transfiniteStep`, `ClosureSpaceCat.transfiniteClosure`,
  `ClosureSpaceCat.isRegularEpi_tfae_transfinite`: transfinite regular-epimorphism criterion
  (Proposition 2.7).
- `ClosureSpaceCat.closure_pullbackObj_eq`, `ClosureSpaceCat.subspaceObj`,
  `ClosureSpaceCat.isPullback_subspace_inclusion`, `ClosureSpaceCat.isDescentMorphism_tfae_cls`:
  pullback closure formula, subspace pullbacks, and descent-morphism characterization
  (Propositions 2.8–2.10).

## Source correspondence

- `main.tex`, Section 1 (lines 76–96):
  `ClosureSpace`, `ClosureSpace.closure`, `ClosureSpace.equivClosureOperator`.
- `main.tex`, Section 2 (lines 97–267):
  - Category $\mathbf{CLS}$ and topological forgetful functor: `ClosureSpaceCat`,
    `ClosureSpaceCat.forget`, `ClosureSpaceCat.instIsTopologicalFunctorForget`.
  - Proposition 2.1: `ClosureSpaceCat.isPullback_iff_cls`, `ClosureSpaceCat.pullbackObj`,
    `ClosureSpaceCat.isPullback_pullbackObj`.
  - Proposition 2.2: `ClosureSpaceCat.isColimit_cofork_iff_cls`.
  - Corollary 2.3: `ClosureSpaceCat.isRegularEpi_iff_cls`.
  - Proposition 2.4: `ClosureSpaceCat.hom_tfae_cls`.
  - Proposition 2.5: `ClosureSpaceCat.isClosedMap_tfae_cls`.
  - Proposition 2.6: `ClosureSpaceCat.isOpenMap_tfae_cls`.
  - Proposition 2.7: `ClosureSpaceCat.transfiniteStep`, `ClosureSpaceCat.transfiniteClosure`,
    `ClosureSpaceCat.isRegularEpi_tfae_transfinite`.
  - Proposition 2.8: `ClosureSpaceCat.closure_pullbackObj_eq`.
  - Proposition 2.9: `ClosureSpaceCat.subspaceObj`,
    `ClosureSpaceCat.isPullback_subspace_inclusion`.
  - Proposition 2.10: `ClosureSpaceCat.isDescentMorphism_tfae_cls`.

## Formalization Notes

- `main.tex` (lines 185–186, 208) defines the transfinite union
  $p_\infty(X) = \bigcup_\lambda p_\lambda(X)$ including $\lambda = 0$ ($p_0(X) = X$) and claims
  $p_\infty(X) \subseteq p(E)$ so that $\overline{X} \subseteq p_\infty(X)$ forces surjectivity in
  Proposition 2.7. For $p : \emptyset \to \mathrm{PUnit}$, $\overline{X} = \bigcup_\lambda
  p_\lambda(X) = X$ for all $X$ while $p_\infty(B) \not\subseteq p(E)$ and $p$ is not surjective
  (`ClosureSpaceCat.prop_2_7_zero_indexed_counterexample`); `ClosureSpaceCat.transfiniteClosure`
  takes the union over positive steps $\bigcup_\lambda p_{\lambda+1}(X)$.
- Proposition 2.10(d) in `main.tex` (line 240) states that
  $p(\overline{p^{-1}(X)})$ is closed for every $X \subseteq B$ without requiring $p$ to be
  surjective; `ClosureSpaceCat.prop_2_10_d_counterexample` constructs a non-surjective morphism
  satisfying (d) that is not a descent morphism, and `ClosureSpaceCat.isDescentMorphism_tfae_cls`
  includes `Function.Surjective (ClosureSpaceCat.toFun p)` in (d).
-/

@[expose] public section

namespace Papers.arxiv_2310_16636

open CategoryTheory CategoryTheory.Limits ClosureSpace PaperLib.CategoryTheory

universe u v

/-- The category $\mathbf{CLS}$ of closure spaces in universe `u` and closure-preserving maps. -/
structure ClosureSpaceCat : Type (u + 1) where
  /-- Underlying carrier set of the closure space. -/
  carrier : Type u
  /-- Closure space structure on `carrier`. -/
  [str : ClosureSpace carrier]

attribute [instance] ClosureSpaceCat.str

namespace ClosureSpaceCat

instance : CoeSort ClosureSpaceCat.{u} (Type u) := ⟨ClosureSpaceCat.carrier⟩

/-- Construct an object of `ClosureSpaceCat` from a type equipped with `[ClosureSpace α]`. -/
def of (α : Type u) [ClosureSpace α] : ClosureSpaceCat.{u} := ⟨α⟩

@[simp]
lemma of_carrier (α : Type u) [ClosureSpace α] : (of α : Type u) = α := rfl

/-- Extensionality for objects of `ClosureSpaceCat` sharing the same carrier type. -/
theorem ext {X Y : ClosureSpaceCat.{u}} (hcarrier : X.carrier = Y.carrier)
    (hstr : ∀ s : Set X.carrier, ClosureSpace.IsClosed s ↔
      ClosureSpace.IsClosed (hcarrier ▸ s)) : X = Y := by
  cases X with | mk cX =>
  cases Y with | mk cY =>
  dsimp at hcarrier
  subst hcarrier
  congr
  exact ClosureSpace.ext hstr

instance : Category.{u} ClosureSpaceCat.{u} where
  Hom X Y := ClosureMap X Y
  id X := ClosureMap.id X
  comp f g := g.comp f
  id_comp _ := ClosureMap.id_comp _
  comp_id _ := ClosureMap.comp_id _
  assoc _ _ _ := ClosureMap.comp_assoc _ _ _

/-- Underlying function of a morphism in `ClosureSpaceCat.{u}`. -/
def toFun {X Y : ClosureSpaceCat.{u}} (f : X ⟶ Y) : X → Y := (f : ClosureMap X Y).toFun

@[ext]
theorem hom_ext {X Y : ClosureSpaceCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, toFun f x = toFun g x) :
    f = g := by
  cases f
  cases g
  congr
  exact funext h

@[simp]
lemma toFun_mk {X Y : ClosureSpaceCat.{u}} (f : X → Y) (hf : IsClosureMap f) :
    toFun (⟨f, hf⟩ : X ⟶ Y) = f := rfl

@[simp]
lemma toFun_id (X : ClosureSpaceCat.{u}) : toFun (𝟙 X : X ⟶ X) = id := rfl

@[simp]
lemma toFun_comp {X Y Z : ClosureSpaceCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toFun (f ≫ g) = toFun g ∘ toFun f := rfl

lemma toFun_isClosureMap {X Y : ClosureSpaceCat.{u}} (f : X ⟶ Y) :
    IsClosureMap (toFun f) := f.isClosureMap'

/-- Underlying-set forgetful functor `U : CLS ⥤ Type u`. -/
def forget : ClosureSpaceCat.{u} ⥤ Type u where
  obj X := X
  map f := TypeCat.ofHom (toFun f)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
lemma forget_map {X Y : ClosureSpaceCat.{u}} (f : X ⟶ Y) :
    forget.map f = TypeCat.ofHom (toFun f) := rfl

instance : forget.{u}.Faithful where
  map_injective h := hom_ext fun x ↦ congrArg (fun φ : forget.obj _ ⟶ forget.obj _ ↦ φ x) h

/-- The initial closure space structure on `x : Type u` induced by a source `f i : x → B i`. -/
@[instance_reducible]
def initialSourceStr {ι : Sort*} {x : Type u} {B : ι → ClosureSpaceCat.{u}}
    (f : ∀ i : ι, x → B i) : ClosureSpace x :=
  ⨅ i : ι, induced (f i) (B i).str

lemma isClosed_initialSourceStr_iff {ι : Sort*} {x : Type u} {B : ι → ClosureSpaceCat.{u}}
    (f : ∀ i : ι, x → B i) (s : Set x) :
    @ClosureSpace.IsClosed x (initialSourceStr f) s ↔
      ∃ 𝒮 : Set (Set x),
        (∀ u ∈ 𝒮, ∃ (i : ι) (t : Set (B i)), ClosureSpace.IsClosed t ∧ f i ⁻¹' t = u) ∧
        s = ⋂₀ 𝒮 := by
  change @ClosureSpace.IsClosed x (⨅ i : ι, induced (f i) (B i).str) s ↔ _
  rw [isClosed_iInf_iff]
  simp only [isClosed_induced_iff, eq_comm]

/-- `(of x, rfl, a)` is an initial source lift in `ClosureSpaceCat.{u}` for `f`. -/
theorem isInitialSourceLift_initialSourceStr {ι : Sort*} {x : Type u}
    {B : ι → ClosureSpaceCat.{u}} (f : ∀ i : ι, x ⟶ forget.obj (B i)) :
    IsInitialSourceLift forget.{u} f (@of x (initialSourceStr (fun i (z : x) ↦ f i z))) rfl
      (fun i ↦ @ClosureMap.mk x (B i) (initialSourceStr (fun j (z : x) ↦ f j z)) (B i).str
        (fun z : x ↦ f i z) (fun t ht ↦
          iInf_le (fun j ↦ induced (fun z : x ↦ f j z) (B j).str) i _ ⟨t, ht, rfl⟩)) := by
  let f₀ : ∀ i : ι, x → B i := fun i (z : x) ↦ f i z
  refine (isInitialSourceLift_iff _ _ _ _ _).mpr ⟨(isSourceLifting_iff _ _ _ _ _).mpr (fun _ ↦ by
    ext z; rfl), fun C g ↦ ⟨fun ⟨h, hh⟩ i ↦ ⟨h ≫ ⟨f₀ i, ?_⟩, ?_⟩, fun hg ↦ ?_⟩⟩
  · intro t ht
    exact iInf_le (fun j ↦ induced (f₀ j) (B j).str) i _ ⟨t, ht, rfl⟩
  · rw [← hh]
    ext z
    rfl
  · refine ⟨⟨g, ?_⟩, by ext z; rfl⟩
    intro s hs
    obtain ⟨𝒮, h𝒮, rfl⟩ := (isClosed_initialSourceStr_iff (fun i (z : x) ↦ f i z) (s : Set x)).mp hs
    have hcl : @ClosureSpace.IsClosed C C.str (⋂ u ∈ 𝒮, (g : C → x) ⁻¹' u) := by
      refine isClosed_biInter fun u hu ↦ ?_
      obtain ⟨i, t, ht, rfl⟩ := h𝒮 u hu
      obtain ⟨w, hw⟩ := hg i
      have hwg : ∀ z : C, toFun w z = f₀ i (g z) := fun z ↦
        congrArg (fun φ : forget.obj C ⟶ forget.obj (B i) ↦ φ z) hw
      have hpre_eq : (g : C → x) ⁻¹' ((fun z : x ↦ f i z) ⁻¹' t) = (toFun w) ⁻¹' t := by
        ext z
        exact (congrArg (· ∈ t) (hwg z)).symm.to_iff
      exact hpre_eq ▸ toFun_isClosureMap w t ht
    have hpre_sInter : (g : C → x) ⁻¹' ⋂₀ 𝒮 = ⋂ u ∈ 𝒮, (g : C → x) ⁻¹' u := Set.preimage_sInter
    exact hpre_sInter ▸ hcl

/-- Uniqueness of initial source lifts in `ClosureSpaceCat.{u}`: any initial source lift has
the exact closed sets of `initialSourceStr f`. -/
theorem eq_of_isInitialSourceLift_cls {ι : Sort*} {x : Type u}
    {B : ι → ClosureSpaceCat.{u}} (f : ∀ i : ι, x ⟶ forget.obj (B i))
    (A₀ : ClosureSpaceCat.{u}) (e : forget.obj A₀ = x) (a : ∀ i : ι, A₀ ⟶ B i)
    (h : IsInitialSourceLift forget.{u} f A₀ e a) :
    A₀ = @of x (initialSourceStr (fun i (z : x) ↦ f i z)) := by
  let f₀ : ∀ i : ι, x → B i := fun i (z : x) ↦ f i z
  cases A₀ with | mk cA =>
  dsimp [forget] at e
  subst e
  congr
  refine ClosureSpace.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · have hmap : ∀ i (z : cA), toFun (a i) z = f₀ i z := fun i z ↦
      congrArg (fun φ : cA ⟶ forget.obj (B i) ↦ φ z) (h.map_eq i)
    have hg : ∀ i, ∃ w : @of cA (initialSourceStr f₀) ⟶ B i,
        forget.map w = TypeCat.ofHom (id : cA → cA) ≫ forget.map (a i) := fun i ↦ by
      refine ⟨@ClosureMap.mk cA (B i) (initialSourceStr f₀) (B i).str (f₀ i) (fun t ht ↦ ?_), ?_⟩
      · exact iInf_le (fun j ↦ induced (f₀ j) (B j).str) i _ ⟨t, ht, rfl⟩
      · ext z
        exact (hmap i z).symm
    obtain ⟨k, hk⟩ := h.exists_lift (C := @of cA (initialSourceStr f₀)) (TypeCat.ofHom id) hg
    have hkid : ∀ z : cA, toFun k z = z := fun z ↦
      congrArg (fun φ : cA ⟶ cA ↦ φ z) hk
    have hpre := toFun_isClosureMap k s hs
    have hpre_eq : (fun z : cA ↦ toFun k z) ⁻¹' s = s := by
      ext z
      exact (congrArg (· ∈ s) (hkid z)).to_iff
    change @ClosureSpace.IsClosed cA (initialSourceStr f₀) ((fun z : cA ↦ toFun k z) ⁻¹' s) at hpre
    rw [hpre_eq] at hpre
    exact hpre
  · obtain ⟨𝒮, h𝒮, rfl⟩ := (isClosed_initialSourceStr_iff f₀ (s : Set cA)).mp hs
    refine ClosureSpace.isClosed_sInter 𝒮 fun u hu ↦ ?_
    obtain ⟨i, t, ht, rfl⟩ := h𝒮 u hu
    have hmap : toFun (a i) = f₀ i :=
      funext fun z ↦ congrArg (fun φ : cA ⟶ forget.obj (B i) ↦ φ z) (h.map_eq i)
    rw [← hmap]
    exact toFun_isClosureMap (a i) t ht

/-- The forgetful functor `U : CLS ⥤ Type u` is a strict topological functor. -/
instance instIsTopologicalFunctorForget : IsTopologicalFunctor forget.{u} where
  toFaithful := inferInstance
  exists_unique_initialSourceLift {ι x B} f := by
    refine ⟨⟨@of x (initialSourceStr (fun i (z : x) ↦ f i z)), rfl, _,
      isInitialSourceLift_initialSourceStr f⟩, ?_⟩
    intro A₁ A₂ e₁ e₂ a₁ a₂ h₁ h₂
    exact (eq_of_isInitialSourceLift_cls f A₁ e₁ a₁ h₁).trans
      (eq_of_isInitialSourceLift_cls f A₂ e₂ a₂ h₂).symm

noncomputable instance : HasLimitsOfSize.{u, u} ClosureSpaceCat.{u} :=
  IsTopologicalFunctor.hasLimitsOfSize forget.{u}

noncomputable instance : PreservesLimitsOfSize.{u, u} forget.{u} :=
  IsTopologicalFunctor.preservesLimitsOfSize forget.{u}

noncomputable instance : HasColimitsOfSize.{u, u} ClosureSpaceCat.{u} :=
  IsTopologicalFunctor.hasColimitsOfSize forget.{u}

noncomputable instance : PreservesColimitsOfSize.{u, u} forget.{u} :=
  IsTopologicalFunctor.preservesColimitsOfSize forget.{u}

/-! ### Pullbacks and coequalizers in $\mathbf{CLS}$ (Propositions 2.1–2.2, Corollary 2.3) -/

section PullbacksAndCoequalizers

/-- Underlying subtype of the fiber product $E \times_B A = \{(e, a) \in E \times A \mid
p(e) = \alpha(a)\}$. -/
abbrev PullbackCarrier {E A B : ClosureSpaceCat.{u}} (p : E ⟶ B) (α : A ⟶ B) : Type u :=
  {q : E × A // toFun p q.1 = toFun α q.2}

/-- Explicit fiber product $E \times_B A = \{(e, a) \in E \times A \mid p(e) = \alpha(a)\}$ in
$\mathbf{CLS}$ equipped with the initial closure space structure from the projections. -/
abbrev pullbackObj {E A B : ClosureSpaceCat.{u}} (p : E ⟶ B) (α : A ⟶ B) : ClosureSpaceCat.{u} :=
  @of (PullbackCarrier p α)
    (induced (fun q : PullbackCarrier p α ↦ q.1.1) E.str ⊓
      induced (fun q : PullbackCarrier p α ↦ q.1.2) A.str)

/-- First projection $\pi_1 : E \times_B A \to E$. -/
def pullbackObjFst {E A B : ClosureSpaceCat.{u}} (p : E ⟶ B) (α : A ⟶ B) :
    pullbackObj p α ⟶ E :=
  ⟨fun q : PullbackCarrier p α ↦ q.1.1,
    fun s hs ↦ inf_le_left (b := induced (fun q : PullbackCarrier p α ↦ q.1.2) A.str) _
      ⟨s, hs, rfl⟩⟩

/-- Second projection $\pi_2 : E \times_B A \to A$. -/
def pullbackObjSnd {E A B : ClosureSpaceCat.{u}} (p : E ⟶ B) (α : A ⟶ B) :
    pullbackObj p α ⟶ A :=
  ⟨fun q : PullbackCarrier p α ↦ q.1.2,
    fun s hs ↦ inf_le_right (a := induced (fun q : PullbackCarrier p α ↦ q.1.1) E.str) _
      ⟨s, hs, rfl⟩⟩

@[simp]
lemma pullbackObjFst_apply {E A B : ClosureSpaceCat.{u}} (p : E ⟶ B) (α : A ⟶ B)
    (q : pullbackObj p α) : toFun (pullbackObjFst p α) q = q.1.1 := rfl

@[simp]
lemma pullbackObjSnd_apply {E A B : ClosureSpaceCat.{u}} (p : E ⟶ B) (α : A ⟶ B)
    (q : pullbackObj p α) : toFun (pullbackObjSnd p α) q = q.1.2 := rfl

lemma pullbackObj_condition {E A B : ClosureSpaceCat.{u}} (p : E ⟶ B) (α : A ⟶ B) :
    pullbackObjFst p α ≫ p = pullbackObjSnd p α ≫ α := by
  ext (q : PullbackCarrier p α); exact q.2

/-- Closed subsets of `pullbackObj p α` are precisely $\pi_1^{-1}(E') \cap \pi_2^{-1}(A')$ for
closed $E' \subseteq E$ and closed $A' \subseteq A$ (Proposition 2.1). -/
theorem isClosed_pullbackObj_iff {E A B : ClosureSpaceCat.{u}} (p : E ⟶ B) (α : A ⟶ B)
    (Z : Set (pullbackObj p α)) :
    ClosureSpace.IsClosed Z ↔
      ∃ (E' : Set E) (A' : Set A),
        ClosureSpace.IsClosed E' ∧ ClosureSpace.IsClosed A' ∧
        Z = (toFun (pullbackObjFst p α)) ⁻¹' E' ∩ (toFun (pullbackObjSnd p α)) ⁻¹' A' := by
  refine (@ClosureSpace.isClosed_inf_iff (PullbackCarrier p α)
    (induced (fun q : PullbackCarrier p α ↦ q.1.1) E.str)
    (induced (fun q : PullbackCarrier p α ↦ q.1.2) A.str) Z).trans ?_
  constructor
  · rintro ⟨E₀, A₀, hE₀, hA₀, rfl⟩
    obtain ⟨E', hE', rfl⟩ := hE₀
    obtain ⟨A', hA', rfl⟩ := hA₀
    exact ⟨E', A', hE', hA', rfl⟩
  · rintro ⟨E', A', hE', hA', rfl⟩
    exact ⟨_, _, ⟨E', hE', rfl⟩, ⟨A', hA', rfl⟩, rfl⟩

/-- `pullbackObj p α` with `pullbackObjFst p α` and `pullbackObjSnd p α` is a pullback square in
`ClosureSpaceCat.{u}` (Proposition 2.1). -/
theorem isPullback_pullbackObj {E A B : ClosureSpaceCat.{u}} (p : E ⟶ B) (α : A ⟶ B) :
    IsPullback (pullbackObjFst p α) (pullbackObjSnd p α) p α where
  w := pullbackObj_condition p α
  isLimit' := ⟨PullbackCone.IsLimit.mk (pullbackObj_condition p α)
    (fun s ↦ ⟨fun x ↦ (⟨(toFun s.fst x, toFun s.snd x), by
        change toFun (s.fst ≫ p) x = toFun (s.snd ≫ α) x
        rw [s.condition]⟩ : PullbackCarrier p α), by
      intro Z hZ
      rw [isClosed_pullbackObj_iff] at hZ
      obtain ⟨E', A', hE', hA', rfl⟩ := hZ
      exact (toFun_isClosureMap s.fst E' hE').inter (toFun_isClosureMap s.snd A' hA')⟩)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun s m hm₁ hm₂ ↦ by
      ext x
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · change toFun (m ≫ pullbackObjFst p α) x = toFun s.fst x; rw [hm₁]
      · change toFun (m ≫ pullbackObjSnd p α) x = toFun s.snd x; rw [hm₂])⟩

/-- **Proposition 2.1**: A commutative square in $\mathbf{CLS}$ is a pullback diagram if and only
if its underlying square in $\mathbf{Sets}$ is a pullback and $\mathcal{C}_D =
\{\pi_1^{-1}(E') \cap \pi_2^{-1}(A') \mid E' \in \mathcal{C}_E,\; A' \in \mathcal{C}_A\}$. -/
theorem isPullback_iff_cls {D A E B : ClosureSpaceCat.{u}}
    (π₁ : D ⟶ E) (π₂ : D ⟶ A) (p : E ⟶ B) (α : A ⟶ B) :
    IsPullback π₁ π₂ p α ↔
      IsPullback (forget.map π₁) (forget.map π₂) (forget.map p) (forget.map α) ∧
        ∀ Z : Set D, ClosureSpace.IsClosed Z ↔ ∃ (E' : Set E) (A' : Set A),
          ClosureSpace.IsClosed E' ∧ ClosureSpace.IsClosed A' ∧
          Z = (toFun π₁) ⁻¹' E' ∩ (toFun π₂) ⁻¹' A' := by
  constructor
  · intro hpb
    refine ⟨hpb.map forget, fun Z ↦ ?_⟩
    let iso : D ≅ pullbackObj p α :=
      hpb.isoPullback ≪≫ (isPullback_pullbackObj p α).isoPullback.symm
    have hiso₁ : iso.hom ≫ pullbackObjFst p α = π₁ := by
      simp [iso, IsPullback.isoPullback_hom_fst]
    have hiso₂ : iso.hom ≫ pullbackObjSnd p α = π₂ := by
      simp [iso, IsPullback.isoPullback_hom_snd]
    constructor
    · intro hZ
      have hZ' : ClosureSpace.IsClosed ((toFun iso.inv) ⁻¹' Z) :=
        toFun_isClosureMap iso.inv Z hZ
      rw [isClosed_pullbackObj_iff] at hZ'
      obtain ⟨E', A', hE', hA', hEq⟩ := hZ'
      refine ⟨E', A', hE', hA', ?_⟩
      have hpre := congrArg (fun W : Set (pullbackObj p α) ↦ (toFun iso.hom) ⁻¹' W) hEq
      have hL : (toFun iso.hom) ⁻¹' ((toFun iso.inv) ⁻¹' Z) = Z := by
        ext x
        change toFun (iso.hom ≫ iso.inv) x ∈ Z ↔ x ∈ Z
        simp
      rw [hL, Set.preimage_inter] at hpre
      have h1 : (toFun iso.hom) ⁻¹' ((toFun (pullbackObjFst p α)) ⁻¹' E') = (toFun π₁) ⁻¹' E' := by
        ext x; change toFun (iso.hom ≫ pullbackObjFst p α) x ∈ E' ↔ _; rw [hiso₁]; rfl
      have h2 : (toFun iso.hom) ⁻¹' ((toFun (pullbackObjSnd p α)) ⁻¹' A') = (toFun π₂) ⁻¹' A' := by
        ext x; change toFun (iso.hom ≫ pullbackObjSnd p α) x ∈ A' ↔ _; rw [hiso₂]; rfl
      rw [h1, h2] at hpre
      exact hpre
    · rintro ⟨E', A', hE', hA', rfl⟩
      exact (toFun_isClosureMap π₁ E' hE').inter (toFun_isClosureMap π₂ A' hA')
  · rintro ⟨hset, hclosed⟩
    let hpbObjSet := (isPullback_pullbackObj p α).map forget
    let cD : PullbackCone (forget.map p) (forget.map α) :=
      PullbackCone.mk (forget.map π₁) (forget.map π₂) hset.w
    let cObj : PullbackCone (forget.map p) (forget.map α) :=
      PullbackCone.mk (forget.map (pullbackObjFst p α)) (forget.map (pullbackObjSnd p α))
        hpbObjSet.w
    let toObj : forget.obj D ⟶ forget.obj (pullbackObj p α) := hpbObjSet.isLimit.lift cD
    let fromObj : forget.obj (pullbackObj p α) ⟶ forget.obj D := hset.isLimit.lift cObj
    have hto₁ : toObj ≫ forget.map (pullbackObjFst p α) = forget.map π₁ :=
      hpbObjSet.isLimit.fac cD WalkingCospan.left
    have hto₂ : toObj ≫ forget.map (pullbackObjSnd p α) = forget.map π₂ :=
      hpbObjSet.isLimit.fac cD WalkingCospan.right
    have hfrom₁ : fromObj ≫ forget.map π₁ = forget.map (pullbackObjFst p α) :=
      hset.isLimit.fac cObj WalkingCospan.left
    have hfrom₂ : fromObj ≫ forget.map π₂ = forget.map (pullbackObjSnd p α) :=
      hset.isLimit.fac cObj WalkingCospan.right
    have htf : toObj ≫ fromObj = 𝟙 (forget.obj D) :=
      PullbackCone.IsLimit.hom_ext hset.isLimit
        (by
          change (toObj ≫ fromObj) ≫ forget.map π₁ = 𝟙 (forget.obj D) ≫ forget.map π₁
          rw [Category.assoc, hfrom₁, hto₁, Category.id_comp])
        (by
          change (toObj ≫ fromObj) ≫ forget.map π₂ = 𝟙 (forget.obj D) ≫ forget.map π₂
          rw [Category.assoc, hfrom₂, hto₂, Category.id_comp])
    have hft : fromObj ≫ toObj = 𝟙 (forget.obj (pullbackObj p α)) :=
      PullbackCone.IsLimit.hom_ext hpbObjSet.isLimit
        (by
          change (fromObj ≫ toObj) ≫ forget.map (pullbackObjFst p α) =
            𝟙 (forget.obj (pullbackObj p α)) ≫ forget.map (pullbackObjFst p α)
          rw [Category.assoc, hto₁, hfrom₁, Category.id_comp])
        (by
          change (fromObj ≫ toObj) ≫ forget.map (pullbackObjSnd p α) =
            𝟙 (forget.obj (pullbackObj p α)) ≫ forget.map (pullbackObjSnd p α)
          rw [Category.assoc, hto₂, hfrom₂, Category.id_comp])
    have he₁ : ∀ d : D, (toObj d).1.1 = toFun π₁ d := fun d ↦
      congrArg (fun φ : forget.obj D ⟶ forget.obj E ↦ φ d) hto₁
    have he₂ : ∀ d : D, (toObj d).1.2 = toFun π₂ d := fun d ↦
      congrArg (fun φ : forget.obj D ⟶ forget.obj A ↦ φ d) hto₂
    let eCLS : D ≅ pullbackObj p α :=
      { hom := ⟨toObj, fun W hW ↦ by
          rw [isClosed_pullbackObj_iff] at hW
          obtain ⟨E', A', hE', hA', rfl⟩ := hW
          rw [hclosed]
          refine ⟨E', A', hE', hA', ?_⟩
          ext d
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
          · change (toObj d).1.1 ∈ E' at h1; rwa [he₁ d] at h1
          · change (toObj d).1.2 ∈ A' at h2; rwa [he₂ d] at h2
          · change (toObj d).1.1 ∈ E'; rwa [he₁ d]
          · change (toObj d).1.2 ∈ A'; rwa [he₂ d]⟩
        inv := ⟨fromObj, fun Z hZ ↦ by
          rw [hclosed] at hZ
          obtain ⟨E', A', hE', hA', rfl⟩ := hZ
          rw [isClosed_pullbackObj_iff]
          refine ⟨E', A', hE', hA', ?_⟩
          ext q
          have h1 : toFun π₁ (fromObj q) = q.1.1 :=
            congrArg (fun φ : forget.obj (pullbackObj p α) ⟶ forget.obj E ↦ φ q) hfrom₁
          have h2 : toFun π₂ (fromObj q) = q.1.2 :=
            congrArg (fun φ : forget.obj (pullbackObj p α) ⟶ forget.obj A ↦ φ q) hfrom₂
          refine ⟨fun ⟨ha, hb⟩ ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ⟨?_, ?_⟩⟩
          · change toFun π₁ (fromObj q) ∈ E' at ha; rwa [h1] at ha
          · change toFun π₂ (fromObj q) ∈ A' at hb; rwa [h2] at hb
          · change toFun π₁ (fromObj q) ∈ E'; rwa [h1]
          · change toFun π₂ (fromObj q) ∈ A'; rwa [h2]⟩
        hom_inv_id := by ext d; exact congrArg (fun φ : forget.obj D ⟶ forget.obj D ↦ φ d) htf
        inv_hom_id := by
          ext q
          exact congrArg
            (fun φ : forget.obj (pullbackObj p α) ⟶ forget.obj (pullbackObj p α) ↦ φ q) hft }
    have h₁ : eCLS.hom ≫ pullbackObjFst p α = π₁ := by ext d; exact he₁ d
    have h₂ : eCLS.hom ≫ pullbackObjSnd p α = π₂ := by ext d; exact he₂ d
    rw [← h₁, ← h₂]
    refine (isPullback_pullbackObj p α).of_iso eCLS.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (by simp) (by simp)
    · simp [← Category.assoc]
    · simp [← Category.assoc]

private lemma surjective_of_isColimit_cofork_type {F E B : Type u}
    {p₁ p₂ : F ⟶ E} {p : E ⟶ B} {hp : p₁ ≫ p = p₂ ≫ p}
    (hc : IsColimit (Cofork.ofπ p hp)) : Function.Surjective p := by
  classical
  intro b
  let Two := PUnit.{u + 1} ⊕ PUnit.{u + 1}
  let f₁ : B → Two := fun x ↦ if x ∈ Set.range p then Sum.inl ⟨⟩ else Sum.inr ⟨⟩
  let f₂ : B → Two := fun _ ↦ Sum.inl ⟨⟩
  let c₁ : Cofork p₁ p₂ := Cofork.ofπ (TypeCat.ofHom (f₁ ∘ p) : E ⟶ Two) (by
    ext z
    have hpz : p (p₁ z) = p (p₂ z) := congrArg (fun φ : F ⟶ B ↦ φ z) hp
    change f₁ (p (p₁ z)) = f₁ (p (p₂ z))
    rw [hpz])
  have h1 : (TypeCat.ofHom f₁ : B ⟶ Two) = hc.desc c₁ :=
    hc.uniq c₁ (TypeCat.ofHom f₁) (by
      rintro (_ | _)
      · change p₁ ≫ p ≫ (TypeCat.ofHom f₁ : B ⟶ Two) = p₁ ≫ (TypeCat.ofHom (f₁ ∘ p) : E ⟶ Two)
        rfl
      · rfl)
  have h2 : (TypeCat.ofHom f₂ : B ⟶ Two) = hc.desc c₁ :=
    hc.uniq c₁ (TypeCat.ofHom f₂) (by
      rintro (_ | _)
      · change p₁ ≫ p ≫ (TypeCat.ofHom f₂ : B ⟶ Two) = p₁ ≫ (TypeCat.ofHom (f₁ ∘ p) : E ⟶ Two)
        ext z
        change Sum.inl ⟨⟩ = f₁ (p (p₁ z))
        simp [f₁]
      · change p ≫ (TypeCat.ofHom f₂ : B ⟶ Two) = (TypeCat.ofHom (f₁ ∘ p) : E ⟶ Two)
        ext e
        change Sum.inl ⟨⟩ = f₁ (p e)
        simp [f₁])
  have heq : f₁ b = f₂ b :=
    congrArg (fun φ : B ⟶ Two ↦ φ b) (h1.trans h2.symm)
  by_contra hnot
  simp [f₁, f₂, hnot] at heq

/-- **Proposition 2.2**: A cofork $F \rightrightarrows E \xrightarrow{p} B$ in $\mathbf{CLS}$ is a
coequalizer diagram if and only if its $U$-image is a coequalizer diagram in $\mathbf{Sets}$ and
$\mathcal{C}_B = \{B' \subseteq B \mid p^{-1}(B') \in \mathcal{C}_E\}$. -/
theorem isColimit_cofork_iff_cls {F E B : ClosureSpaceCat.{u}}
    (p₁ p₂ : F ⟶ E) (p : E ⟶ B) (hp : p₁ ≫ p = p₂ ≫ p)
    (hp_forget : forget.map p₁ ≫ forget.map p = forget.map p₂ ≫ forget.map p) :
    Nonempty (IsColimit (Cofork.ofπ p hp)) ↔
      Nonempty (IsColimit (Cofork.ofπ (forget.map p) hp_forget)) ∧
        ∀ B' : Set B, ClosureSpace.IsClosed B' ↔ ClosureSpace.IsClosed ((toFun p) ⁻¹' B') := by
  constructor
  · rintro ⟨hc⟩
    let hpres := isColimitOfPreserves forget hc
    let sOf (s : Cofork (forget.map p₁) (forget.map p₂)) :
        Cocone (parallelPair p₁ p₂ ⋙ forget) :=
      { pt := s.pt
        ι :=
          { app := fun j ↦ match j with
              | WalkingParallelPair.zero => forget.map p₁ ≫ s.π
              | WalkingParallelPair.one => s.π
            naturality := fun i j f ↦ by
              rcases f with _ | _ | _
              · simp
              · exact s.condition.symm
              · rcases i with _ | _ <;> exact Category.id_comp _ } }
    have hset_forget : IsColimit (Cofork.ofπ (forget.map p) hp_forget) :=
      Cofork.IsColimit.mk _
        (fun s ↦ hpres.desc (sOf s))
        (fun s ↦ hpres.fac (sOf s) WalkingParallelPair.one)
        (fun s m hm ↦ hpres.uniq (sOf s) m (by
          have hm' : forget.map p ≫ m = s.π := hm
          rintro (_ | _)
          · dsimp [sOf]
            change (forget.map p₁ ≫ forget.map p) ≫ m = forget.map p₁ ≫ s.π
            rw [Category.assoc, hm']
          · exact hm'))
    refine ⟨⟨hset_forget⟩,
      fun B' ↦ ⟨fun hB' ↦ toFun_isClosureMap p B' hB', ?_⟩⟩
    intro hpB'
    let Bco : ClosureSpaceCat.{u} := @of B (coinduced (toFun p) E.str)
    let pfun : E → B := toFun p
    let pco : E ⟶ Bco := ⟨pfun, fun _ hs ↦ hs⟩
    have hpco : p₁ ≫ pco = p₂ ≫ pco := by
      ext x
      exact congrArg (fun f : F ⟶ B ↦ toFun f x) hp
    let g : B ⟶ Bco := hc.desc (Cofork.ofπ pco hpco)
    have hgp : p ≫ g = pco := hc.fac (Cofork.ofπ pco hpco) WalkingParallelPair.one
    have hgid : ∀ b : B, toFun g b = b := by
      have hsurj : Function.Surjective (forget.map p) :=
        surjective_of_isColimit_cofork_type hset_forget
      intro b
      obtain ⟨e, rfl⟩ := hsurj b
      exact congrArg (fun f : E ⟶ Bco ↦ toFun f e) hgp
    have hpre := toFun_isClosureMap g B' hpB'
    have hpre_eq : (toFun g) ⁻¹' B' = B' := by
      ext b
      exact (congrArg (· ∈ B') (hgid b)).to_iff
    rwa [hpre_eq] at hpre
  · rintro ⟨⟨hset⟩, hclosed⟩
    let cSet (s : Cofork p₁ p₂) : Cofork (forget.map p₁) (forget.map p₂) :=
      Cofork.ofπ (forget.map s.π) (by simp only [← Functor.map_comp, s.condition])
    refine ⟨Cofork.IsColimit.mk _
      (fun s ↦ ⟨hset.desc (cSet s), by
        intro Z hZ
        rw [hclosed]
        have hfac : forget.map p ≫ hset.desc (cSet s) = forget.map s.π :=
          hset.fac (cSet s) WalkingParallelPair.one
        have hpre_eq : (fun e : E ↦ (hset.desc (cSet s)) (toFun p e)) ⁻¹' Z =
            (toFun s.π) ⁻¹' Z := by
          ext e
          have he : (hset.desc (cSet s)) (toFun p e) = toFun s.π e :=
            congrArg (fun φ : forget.obj E ⟶ forget.obj s.pt ↦ φ e) hfac
          exact (congrArg (· ∈ Z) he).to_iff
        change ClosureSpace.IsClosed ((fun e : E ↦ (hset.desc (cSet s)) (toFun p e)) ⁻¹' Z)
        rw [hpre_eq]
        exact toFun_isClosureMap s.π Z hZ⟩)
      (fun s ↦ by
        ext e
        exact congrArg (fun φ : forget.obj E ⟶ forget.obj s.pt ↦ φ e)
          (hset.fac (cSet s) WalkingParallelPair.one))
      (fun s m hm ↦ by
        ext b
        have hm' : p ≫ m = s.π := hm
        have huniq := hset.uniq (cSet s) (forget.map m) (by
          rintro (_ | _)
          · change (forget.map p₁ ≫ forget.map p) ≫ forget.map m = forget.map p₁ ≫ forget.map s.π
            rw [Category.assoc, ← Functor.map_comp, hm']
          · exact congrArg forget.map hm')
        exact congrArg (fun φ : forget.obj B ⟶ forget.obj s.pt ↦ φ b) huniq)⟩

/-- **Corollary 2.3**: A morphism $p : E \to B$ in $\mathbf{CLS}$ is a regular epimorphism if and
only if $p$ is surjective and $\mathcal{C}_B = \{B' \subseteq B \mid p^{-1}(B') \in
\mathcal{C}_E\}$. -/
theorem isRegularEpi_iff_cls {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) :
    IsRegularEpi p ↔ Function.Surjective (toFun p) ∧
      ∀ B' : Set B, ClosureSpace.IsClosed B' ↔ ClosureSpace.IsClosed ((toFun p) ⁻¹' B') := by
  constructor
  · intro hreg
    have _ : IsRegularEpi p := hreg
    have heff : EffectiveEpi p := inferInstance
    let hc : IsColimit (Cofork.ofπ p (pullback.cone p p).condition) :=
      isColimitCoforkOfEffectiveEpi p _ (pullback.isLimit p p)
    obtain ⟨⟨hset⟩, hclosed⟩ :=
      (ClosureSpaceCat.isColimit_cofork_iff_cls (pullback.fst p p) (pullback.snd p p) p
        (pullback.cone p p).condition
        (by rw [← Functor.map_comp, pullback.condition (f := p) (g := p), Functor.map_comp])).mp
          ⟨hc⟩
    exact ⟨surjective_of_isColimit_cofork_type hset, hclosed⟩
  · rintro ⟨hsurj, hclosed⟩
    have _ : IsSplitEpi (forget.map p) :=
      ⟨⟨{ section_ := TypeCat.ofHom (Function.surjInv hsurj)
          id := by ext b; exact Function.surjInv_eq hsurj b }⟩⟩
    have heffSet : EffectiveEpi (forget.map p) := inferInstance
    let hpbSet : IsPullback (forget.map (pullback.fst p p)) (forget.map (pullback.snd p p))
        (forget.map p) (forget.map p) :=
      (IsPullback.of_hasPullback p p).map forget
    have hset : Nonempty (IsColimit (Cofork.ofπ (forget.map p) hpbSet.cone.condition)) :=
      ⟨isColimitCoforkOfEffectiveEpi (forget.map p) hpbSet.cone hpbSet.isLimit⟩
    obtain ⟨hc⟩ :=
      (ClosureSpaceCat.isColimit_cofork_iff_cls (pullback.fst p p) (pullback.snd p p) p
        (pullback.condition (f := p) (g := p)) hpbSet.cone.condition).mpr ⟨hset, hclosed⟩
    exact ⟨⟨{ W := pullback p p
              left := pullback.fst p p
              right := pullback.snd p p
              w := pullback.condition
              isColimit := hc }⟩⟩

end PullbacksAndCoequalizers

/-! ### Morphisms, closed maps, and open maps (Propositions 2.4–2.6) -/

section MorphismsClosedOpen

/-- **Proposition 2.4**: Five-way equivalence for a map $p : E \to B$ between closure spaces to be
a morphism in $\mathbf{CLS}$. -/
theorem hom_tfae_cls (E B : ClosureSpaceCat.{u}) (p : E → B) :
    [ IsClosureMap p,
      ∀ X : Set B, ClosureSpace.closure (p ⁻¹' X) ⊆ p ⁻¹' ClosureSpace.closure X,
      ∀ X : Set B, p '' ClosureSpace.closure (p ⁻¹' X) ⊆ ClosureSpace.closure X,
      ∀ Y : Set E, p '' ClosureSpace.closure Y ⊆ ClosureSpace.closure (p '' Y),
      ∀ Y : Set E, ClosureSpace.closure Y ⊆ p ⁻¹' ClosureSpace.closure (p '' Y) ].TFAE :=
  isClosureMap_tfae p

/-- **Proposition 2.5**: Three-way equivalence for a morphism $p : E \to B$ in $\mathbf{CLS}$ to
be a closed map. -/
theorem isClosedMap_tfae_cls {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) :
    [ ClosureSpace.IsClosedMap (toFun p),
      ∀ Y : Set E, ClosureSpace.closure (toFun p '' Y) ⊆ toFun p '' ClosureSpace.closure Y,
      ∀ Y : Set E, toFun p '' ClosureSpace.closure Y =
        ClosureSpace.closure (toFun p '' Y) ].TFAE :=
  (toFun_isClosureMap p).isClosedMap_tfae

/-- **Proposition 2.6**: Four-way equivalence for a morphism $p : E \to B$ in $\mathbf{CLS}$ to
be an open map. -/
theorem isOpenMap_tfae_cls {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) :
    [ ClosureSpace.IsOpenMap (toFun p),
      ∀ X : Set B, ClosureSpace.closure X ⊆
        (toFun p '' (ClosureSpace.closure (toFun p ⁻¹' X))ᶜ)ᶜ,
      ∀ X : Set B, toFun p ⁻¹' ClosureSpace.closure X ⊆ ClosureSpace.closure (toFun p ⁻¹' X),
      ∀ X : Set B, ClosureSpace.closure (toFun p ⁻¹' X) =
        toFun p ⁻¹' ClosureSpace.closure X ].TFAE :=
  (toFun_isClosureMap p).isOpenMap_tfae

end MorphismsClosedOpen

/-! ### Transfinite closure and regular epimorphisms (Proposition 2.7) -/

section TransfiniteClosure

/-- Transfinite sequence $p_\lambda(X) \subseteq B$ defined for a morphism $p : E \to B$ and
$X \subseteq B$ by $p_0(X) = X$, $p_{\lambda+1}(X) = p(\overline{p^{-1}(p_\lambda(X))})$, and
$p_\mu(X) = \bigcup_{\lambda < \mu} p_\lambda(X)$ for limit ordinals $\mu$. -/
noncomputable def transfiniteStep {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) (X : Set B)
    (lam : Ordinal.{u}) : Set B :=
  Ordinal.limitRecOn lam
    X
    (fun _ ih ↦ toFun p '' ClosureSpace.closure (toFun p ⁻¹' ih))
    (fun mu _ ih ↦ ⋃ (k : Ordinal.{u}) (h : k < mu), ih k h)

@[simp]
lemma transfiniteStep_zero {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) (X : Set B) :
    transfiniteStep p X 0 = X :=
  Ordinal.limitRecOn_zero _ _ _

@[simp]
lemma transfiniteStep_add_one {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) (X : Set B)
    (lam : Ordinal.{u}) :
    transfiniteStep p X (lam + 1) =
      toFun p '' ClosureSpace.closure (toFun p ⁻¹' transfiniteStep p X lam) :=
  Ordinal.limitRecOn_add_one lam _ _ _

lemma transfiniteStep_limit {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) (X : Set B)
    {mu : Ordinal.{u}} (hmu : Order.IsSuccLimit mu) :
    transfiniteStep p X mu = ⋃ (k : Ordinal.{u}) (_ : k < mu), transfiniteStep p X k :=
  Ordinal.limitRecOn_limit mu _ _ _ hmu

/-- Positive-index transfinite closure $p_\infty^+(X) = \bigcup_{\lambda} p_{\lambda+1}(X)$ of
$X \subseteq B$ along $p : E \to B$ (which equals $\bigcup_\lambda p_\lambda(X)$ whenever $p$ is
surjective and satisfies $p_\infty^+(X) \subseteq p(E)$ unconditionally). -/
noncomputable def transfiniteClosure {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) (X : Set B) : Set B :=
  ⋃ lam : Ordinal.{u}, transfiniteStep p X (lam + 1)

lemma transfiniteStep_add_one_subset_transfiniteClosure {E B : ClosureSpaceCat.{u}} (p : E ⟶ B)
    (X : Set B) (lam : Ordinal.{u}) :
    transfiniteStep p X (lam + 1) ⊆ transfiniteClosure p X :=
  Set.subset_iUnion (fun k : Ordinal.{u} ↦ transfiniteStep p X (k + 1)) lam

lemma transfiniteStep_add_one_subset_range {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) (X : Set B)
    (lam : Ordinal.{u}) :
    transfiniteStep p X (lam + 1) ⊆ Set.range (toFun p) := by
  rw [transfiniteStep_add_one]
  exact Set.image_subset_range _ _

/-- For every $X \subseteq B$, $p_\infty^+(X) \subseteq p(E)$. -/
theorem transfiniteClosure_subset_range {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) (X : Set B) :
    transfiniteClosure p X ⊆ Set.range (toFun p) :=
  Set.iUnion_subset fun lam ↦ transfiniteStep_add_one_subset_range p X lam

/-- If $p$ is surjective, then $X \subseteq p_1(X)$. -/
lemma subset_transfiniteStep_one_of_surjective {E B : ClosureSpaceCat.{u}} {p : E ⟶ B}
    (hsurj : Function.Surjective (toFun p)) (X : Set B) :
    X ⊆ transfiniteStep p X ((0 : Ordinal.{u}) + 1) := by
  rw [transfiniteStep_add_one, transfiniteStep_zero]
  intro b hb
  obtain ⟨e, rfl⟩ := hsurj b
  exact ⟨e, ClosureSpace.subset_closure hb, rfl⟩

/-- If $p$ is surjective, then $\lambda \le \mu \Rightarrow p_\lambda(X) \subseteq p_\mu(X)$. -/
theorem transfiniteStep_mono_of_surjective {E B : ClosureSpaceCat.{u}} {p : E ⟶ B}
    (hsurj : Function.Surjective (toFun p)) (X : Set B) :
    Monotone (transfiniteStep p X) := by
  have hstep : ∀ lam : Ordinal.{u},
      transfiniteStep p X lam ⊆ transfiniteStep p X (lam + 1) := by
    intro lam
    induction lam using Ordinal.limitRecOn with
    | zero =>
      calc transfiniteStep p X 0 = X := transfiniteStep_zero p X
        _ ⊆ transfiniteStep p X ((0 : Ordinal.{u}) + 1) :=
          subset_transfiniteStep_one_of_surjective hsurj X
    | add_one lam ih =>
      rw [transfiniteStep_add_one, transfiniteStep_add_one]
      exact Set.image_mono (ClosureSpace.closure_mono (Set.preimage_mono ih))
    | limit mu hmu ih =>
      rw [transfiniteStep_limit p X hmu]
      refine Set.iUnion₂_subset fun lam hlam ↦ ?_
      refine (ih lam hlam).trans ?_
      rw [transfiniteStep_add_one, transfiniteStep_add_one]
      refine Set.image_mono (ClosureSpace.closure_mono (Set.preimage_mono ?_))
      rw [transfiniteStep_limit p X hmu]
      exact Set.subset_iUnion₂ (s := fun k (_ : k < mu) ↦ transfiniteStep p X k) lam hlam
  intro a b hab
  induction b using Ordinal.limitRecOn with
  | zero =>
    obtain rfl : a = 0 := nonpos_iff_eq_zero.mp hab
    exact Set.Subset.rfl
  | add_one b ih =>
    rw [← Order.succ_eq_add_one] at hab ⊢
    rcases Order.le_succ_iff_eq_or_le.mp hab with rfl | hle
    · exact Set.Subset.rfl
    · exact (ih hle).trans (by rw [Order.succ_eq_add_one]; exact hstep b)
  | limit mu hmu ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact Set.Subset.rfl
    · rw [transfiniteStep_limit p X hmu]
      exact Set.subset_iUnion₂ (s := fun k (_ : k < mu) ↦ transfiniteStep p X k) a hlt

/-- When `p` is surjective, `transfiniteClosure p X` coincides with `⋃ lam, transfiniteStep p X lam`
and contains `X`. -/
theorem transfiniteClosure_eq_iUnion_of_surjective {E B : ClosureSpaceCat.{u}} {p : E ⟶ B}
    (hsurj : Function.Surjective (toFun p)) (X : Set B) :
    transfiniteClosure p X = ⋃ lam : Ordinal.{u}, transfiniteStep p X lam := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun lam ↦ Set.subset_iUnion _ (lam + 1)) ?_
  refine Set.iUnion_subset fun lam ↦ ?_
  exact (transfiniteStep_mono_of_surjective hsurj X (Order.le_succ lam)).trans
    (transfiniteStep_add_one_subset_transfiniteClosure p X lam)

lemma subset_transfiniteClosure_of_surjective {E B : ClosureSpaceCat.{u}} {p : E ⟶ B}
    (hsurj : Function.Surjective (toFun p)) (X : Set B) :
    X ⊆ transfiniteClosure p X :=
  (subset_transfiniteStep_one_of_surjective hsurj X).trans
    (transfiniteStep_add_one_subset_transfiniteClosure p X 0)

/-- If $p$ is surjective and $p^{-1}(X) \in \mathcal{C}_E$, then $p_\infty^+(X) = X$. -/
theorem transfiniteClosure_eq_of_isClosed_preimage {E B : ClosureSpaceCat.{u}} {p : E ⟶ B}
    (hsurj : Function.Surjective (toFun p)) {X : Set B}
    (hpre : ClosureSpace.IsClosed (toFun p ⁻¹' X)) :
    transfiniteClosure p X = X := by
  rw [transfiniteClosure_eq_iUnion_of_surjective hsurj]
  refine Set.Subset.antisymm (Set.iUnion_subset fun lam ↦ ?_) (by
    have h0 : transfiniteStep p X 0 ⊆ ⋃ lam : Ordinal.{u}, transfiniteStep p X lam :=
      Set.subset_iUnion (transfiniteStep p X) 0
    rwa [transfiniteStep_zero] at h0)
  induction lam using Ordinal.limitRecOn with
  | zero => rw [transfiniteStep_zero]
  | add_one lam ih =>
    rw [transfiniteStep_add_one]
    exact (Set.image_mono (ClosureSpace.closure_mono (Set.preimage_mono ih))).trans
      (by rw [hpre.closure_eq]; exact Set.image_preimage_subset (toFun p) X)
  | limit mu hmu ih =>
    rw [transfiniteStep_limit p X hmu]
    exact Set.iUnion₂_subset ih

/-- Stabilization of `transfiniteStep p X` when `p` is surjective: `p_∞^+(X)` is fixed by `p_1`. -/
theorem image_closure_preimage_transfiniteClosure_of_surjective {E B : ClosureSpaceCat.{u}}
    {p : E ⟶ B} (hsurj : Function.Surjective (toFun p)) (X : Set B) :
    toFun p '' ClosureSpace.closure (toFun p ⁻¹' transfiniteClosure p X) =
      transfiniteClosure p X := by
  have hlim := Cardinal.not_injective_limitation_set (transfiniteStep p X)
  rw [Set.InjOn] at hlim
  push Not at hlim
  obtain ⟨a, _, b, _, heq, hne⟩ := hlim
  have hle : a + 1 ≤ b ∨ b + 1 ≤ a := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact Or.inl (Order.succ_eq_add_one a ▸ Order.succ_le_of_lt hlt)
    · exact False.elim (hne rfl)
    · exact Or.inr (Order.succ_eq_add_one b ▸ Order.succ_le_of_lt hgt)
  have hfix : ∃ lam : Ordinal.{u},
      transfiniteStep p X (lam + 1) = transfiniteStep p X lam := by
    rcases hle with h1 | h2
    · refine ⟨a, Set.Subset.antisymm ?_
        (transfiniteStep_mono_of_surjective hsurj X (Order.le_succ a))⟩
      calc transfiniteStep p X (a + 1)
        _ ⊆ transfiniteStep p X b := transfiniteStep_mono_of_surjective hsurj X h1
        _ = transfiniteStep p X a := heq.symm
    · refine ⟨b, Set.Subset.antisymm ?_
        (transfiniteStep_mono_of_surjective hsurj X (Order.le_succ b))⟩
      calc transfiniteStep p X (b + 1)
        _ ⊆ transfiniteStep p X a := transfiniteStep_mono_of_surjective hsurj X h2
        _ = transfiniteStep p X b := heq
  obtain ⟨lam, hlam⟩ := hfix
  have hconst : ∀ mu : Ordinal.{u},
      lam ≤ mu → transfiniteStep p X mu = transfiniteStep p X lam := by
    intro mu hmu
    induction mu using Ordinal.limitRecOn with
    | zero =>
      obtain rfl : lam = 0 := nonpos_iff_eq_zero.mp hmu
      rfl
    | add_one mu ih =>
      rcases eq_or_lt_of_le hmu with rfl | hlt
      · rfl
      · have hle_mu : lam ≤ mu := Order.le_of_lt_succ (Order.succ_eq_add_one mu ▸ hlt)
        rw [transfiniteStep_add_one, ih hle_mu, ← transfiniteStep_add_one, hlam]
    | limit mu hmuLim ih =>
      rcases eq_or_lt_of_le hmu with rfl | hlt
      · rfl
      · rw [transfiniteStep_limit p X hmuLim]
        refine Set.Subset.antisymm (Set.iUnion₂_subset fun k hk ↦ ?_) ?_
        · rcases le_total k lam with hkl | hlk
          · exact transfiniteStep_mono_of_surjective hsurj X hkl
          · rw [ih k hk hlk]
        · exact Set.subset_iUnion₂ (s := fun k (_ : k < mu) ↦ transfiniteStep p X k) lam hlt
  have hinf : transfiniteClosure p X = transfiniteStep p X lam := by
    rw [transfiniteClosure_eq_iUnion_of_surjective hsurj]
    refine Set.Subset.antisymm (Set.iUnion_subset fun k ↦ ?_)
      (Set.subset_iUnion (transfiniteStep p X) lam)
    rcases le_total k lam with hkl | hlk
    · exact transfiniteStep_mono_of_surjective hsurj X hkl
    · rw [hconst k hlk]
  rw [hinf, ← transfiniteStep_add_one, hlam]

/-- **Proposition 2.7** (with positive-index transfinite closure $p_\infty^+(X) = \bigcup_\lambda
p_{\lambda+1}(X)$): A morphism $p : E \to B$ in $\mathbf{CLS}$ is a regular epimorphism if and
only if $\overline{X} \subseteq p_\infty^+(X)$ for every $X \subseteq B$, if and only if
$\overline{X} = p_\infty^+(X)$ for every $X \subseteq B$. -/
theorem isRegularEpi_tfae_transfinite {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) :
    [ IsRegularEpi p,
      ∀ X : Set B, ClosureSpace.closure X ⊆ transfiniteClosure p X,
      ∀ X : Set B, ClosureSpace.closure X = transfiniteClosure p X ].TFAE := by
  tfae_have 1 → 3 := by
    intro hreg X
    obtain ⟨hsurj, hclosed⟩ := (isRegularEpi_iff_cls p).mp hreg
    have hfix := image_closure_preimage_transfiniteClosure_of_surjective hsurj X
    have hpre_sub : ClosureSpace.closure (toFun p ⁻¹' transfiniteClosure p X) ⊆
        toFun p ⁻¹' transfiniteClosure p X := by
      intro e he
      change toFun p e ∈ transfiniteClosure p X
      rw [← hfix]
      exact ⟨e, he, rfl⟩
    have hpre_closed : ClosureSpace.IsClosed (toFun p ⁻¹' transfiniteClosure p X) :=
      ClosureSpace.isClosed_iff_closure_subset.mpr hpre_sub
    have hinf_closed : ClosureSpace.IsClosed (transfiniteClosure p X) := (hclosed _).mpr hpre_closed
    refine Set.Subset.antisymm
      (ClosureSpace.closure_minimal (subset_transfiniteClosure_of_surjective hsurj X) hinf_closed)
      ?_
    rw [transfiniteClosure_eq_iUnion_of_surjective hsurj]
    refine Set.iUnion_subset fun lam ↦ ?_
    induction lam using Ordinal.limitRecOn with
    | zero => rw [transfiniteStep_zero]; exact ClosureSpace.subset_closure
    | add_one lam ih =>
      rw [transfiniteStep_add_one]
      have h1 : ClosureSpace.closure (toFun p ⁻¹' transfiniteStep p X lam) ⊆
          toFun p ⁻¹' ClosureSpace.closure X := by
        calc ClosureSpace.closure (toFun p ⁻¹' transfiniteStep p X lam)
          _ ⊆ ClosureSpace.closure (toFun p ⁻¹' ClosureSpace.closure X) :=
              ClosureSpace.closure_mono (Set.preimage_mono ih)
          _ ⊆ toFun p ⁻¹' ClosureSpace.closure (ClosureSpace.closure X) :=
              ClosureSpace.isClosureMap_iff_closure_preimage_subset.mp (toFun_isClosureMap p)
                (ClosureSpace.closure X)
          _ = toFun p ⁻¹' ClosureSpace.closure X := by rw [ClosureSpace.closure_closure]
      exact (Set.image_mono h1).trans (Set.image_preimage_subset (toFun p) (ClosureSpace.closure X))
    | limit mu hmu ih =>
      rw [transfiniteStep_limit p X hmu]
      exact Set.iUnion₂_subset ih
  tfae_have 3 → 2 := fun h X ↦ (h X).subset
  tfae_have 2 → 1 := by
    intro hsub
    rw [isRegularEpi_iff_cls]
    have hsurj : Function.Surjective (toFun p) := by
      have hB : (Set.univ : Set B) ⊆ Set.range (toFun p) := by
        calc (Set.univ : Set B) = ClosureSpace.closure Set.univ :=
              ClosureSpace.isClosed_univ.closure_eq.symm
          _ ⊆ transfiniteClosure p Set.univ := hsub Set.univ
          _ ⊆ Set.range (toFun p) := transfiniteClosure_subset_range p Set.univ
      intro b; exact hB trivial
    refine ⟨hsurj, fun X ↦ ⟨fun hX ↦ toFun_isClosureMap p X hX, fun hpre ↦ ?_⟩⟩
    have hinf : transfiniteClosure p X = X :=
      transfiniteClosure_eq_of_isClosed_preimage hsurj hpre
    have hcl : ClosureSpace.closure X ⊆ X := by simpa [hinf] using hsub X
    exact ClosureSpace.isClosed_iff_closure_subset.mpr hcl
  tfae_finish

/-- Regular epimorphisms in $\mathbf{CLS}$ are characterized by $\overline{X} = p_\infty^+(X)$
(Proposition 2.7(a) $\iff$ (c)). -/
theorem isRegularEpi_iff_closure_eq_transfiniteClosure {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) :
    IsRegularEpi p ↔ ∀ X : Set B, ClosureSpace.closure X = transfiniteClosure p X :=
  (isRegularEpi_tfae_transfinite p).out 1 3

/-- Counterexample showing that if the transfinite union includes $\lambda = 0$ (i.e.,
$\bigcup_\lambda p_\lambda(X)$ as written in `main.tex:185`), then
$p : \emptyset \to \mathrm{PUnit}$ satisfies $\overline{X} = \bigcup_\lambda p_\lambda(X)$ for
every $X \subseteq B$ while failing $\bigcup_\lambda p_\lambda(B) \subseteq p(E)$ (`main.tex:186,
208`), surjectivity, and regular-epimorphism status. -/
theorem prop_2_7_zero_indexed_counterexample :
    ∃ (E B : ClosureSpaceCat.{0}) (p : E ⟶ B),
      Nonempty B ∧
      (∀ X : Set B, ClosureSpace.closure X = ⋃ lam : Ordinal.{0}, transfiniteStep p X lam) ∧
      ¬ ((⋃ lam : Ordinal.{0}, transfiniteStep p Set.univ lam) ⊆ Set.range (toFun p)) ∧
      ¬ Function.Surjective (toFun p) ∧
      ¬ IsRegularEpi p := by
  let E : ClosureSpaceCat.{0} := @of PEmpty ⊥
  let B : ClosureSpaceCat.{0} := @of PUnit ⊥
  let p : E ⟶ B := ⟨PEmpty.elim, fun _ _ ↦ trivial⟩
  have hstep_pos : ∀ (X : Set B) (lam : Ordinal.{0}),
      transfiniteStep p X (lam + 1) = ∅ := fun X lam ↦ by
    rw [transfiniteStep_add_one]
    ext b
    simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro e
    exact e.elim
  have hstep_all : ∀ (X : Set B) (lam : Ordinal.{0}),
      transfiniteStep p X lam ⊆ X := by
    intro X lam
    induction lam using Ordinal.limitRecOn with
    | zero => rw [transfiniteStep_zero]
    | add_one lam _ => rw [hstep_pos]; exact Set.empty_subset X
    | limit mu hmu ih => rw [transfiniteStep_limit p X hmu]; exact Set.iUnion₂_subset ih
  have hunion : ∀ X : Set B, (⋃ lam : Ordinal.{0}, transfiniteStep p X lam) = X := fun X ↦
    Set.Subset.antisymm (Set.iUnion_subset (hstep_all X)) (by
      have h0 : transfiniteStep p X 0 ⊆ ⋃ lam : Ordinal.{0}, transfiniteStep p X lam :=
        Set.subset_iUnion (transfiniteStep p X) 0
      rwa [transfiniteStep_zero] at h0)
  refine ⟨E, B, p, ⟨⟨⟩⟩, fun X ↦ ?_, fun hsub ↦ ?_, fun hsurj ↦ ?_, fun hreg ↦ ?_⟩
  · rw [hunion X]
    exact (ClosureSpace.isClosed_bot (s := X)).closure_eq
  · have hmem : PUnit.unit ∈ (⋃ lam : Ordinal.{0}, transfiniteStep p Set.univ lam) := by
      rw [hunion]; trivial
    obtain ⟨e, _⟩ := hsub hmem
    exact e.elim
  · obtain ⟨e, _⟩ := hsurj PUnit.unit
    exact e.elim
  · obtain ⟨hsurj, _⟩ := (isRegularEpi_iff_cls p).mp hreg
    obtain ⟨e, _⟩ := hsurj PUnit.unit
    exact e.elim

end TransfiniteClosure

/-! ### Pullback closure formula, subspaces, and descent morphisms (Propositions 2.8–2.10) -/

section PullbackClosureAndDescent

/-- **Proposition 2.8**: For every subset $Z \subseteq E \times_B A$ of the pullback in
$\mathbf{CLS}$, $\overline{Z} = \pi_1^{-1}(\overline{\pi_1(Z)}) \cap
\pi_2^{-1}(\overline{\pi_2(Z)})$. -/
theorem closure_pullbackObj_eq {E A B : ClosureSpaceCat.{u}} (p : E ⟶ B) (α : A ⟶ B)
    (Z : Set (pullbackObj p α)) :
    ClosureSpace.closure Z =
      toFun (pullbackObjFst p α) ⁻¹' ClosureSpace.closure (toFun (pullbackObjFst p α) '' Z) ∩
      toFun (pullbackObjSnd p α) ⁻¹' ClosureSpace.closure (toFun (pullbackObjSnd p α) '' Z) := by
  have hRHS_closed : ClosureSpace.IsClosed
      (toFun (pullbackObjFst p α) ⁻¹' ClosureSpace.closure (toFun (pullbackObjFst p α) '' Z) ∩
       toFun (pullbackObjSnd p α) ⁻¹' ClosureSpace.closure (toFun (pullbackObjSnd p α) '' Z)) :=
    (toFun_isClosureMap (pullbackObjFst p α) _ ClosureSpace.isClosed_closure).inter
      (toFun_isClosureMap (pullbackObjSnd p α) _ ClosureSpace.isClosed_closure)
  refine Set.Subset.antisymm (ClosureSpace.closure_minimal ?_ hRHS_closed) ?_
  · intro q hq
    exact ⟨ClosureSpace.subset_closure ⟨q, hq, rfl⟩, ClosureSpace.subset_closure ⟨q, hq, rfl⟩⟩
  · intro q ⟨hq1, hq2⟩
    rw [ClosureSpace.closure_eq_biInter, Set.mem_iInter]
    intro W
    rw [Set.mem_iInter]
    intro hW_closed
    rw [Set.mem_iInter]
    intro hZW
    rw [isClosed_pullbackObj_iff] at hW_closed
    obtain ⟨E', A', hE', hA', rfl⟩ := hW_closed
    have hE_sub : ClosureSpace.closure (toFun (pullbackObjFst p α) '' Z) ⊆ E' :=
      ClosureSpace.closure_minimal (by
        rintro _ ⟨q', hq', rfl⟩
        exact (hZW hq').1) hE'
    have hA_sub : ClosureSpace.closure (toFun (pullbackObjSnd p α) '' Z) ⊆ A' :=
      ClosureSpace.closure_minimal (by
        rintro _ ⟨q', hq', rfl⟩
        exact (hZW hq').2) hA'
    exact ⟨hE_sub hq1, hA_sub hq2⟩

/-- Subspace closure space $S_B$ on a subset $S \subseteq B$ equipped with the subspace closure
structure $\mathcal{C}_{S_B} = \{S \cap B' \mid B' \in \mathcal{C}_B\}$. -/
abbrev subspaceObj (B : ClosureSpaceCat.{u}) (S : Set B) : ClosureSpaceCat.{u} :=
  of ↥S

/-- Canonical inclusion morphism $\iota : S_B \to B$ in $\mathbf{CLS}$. -/
def subspaceInclusion (B : ClosureSpaceCat.{u}) (S : Set B) : subspaceObj B S ⟶ B where
  toFun (x : ↥S) := x.1
  isClosureMap' B' hB' := ⟨B', hB', rfl⟩

@[simp]
lemma subspaceInclusion_apply (B : ClosureSpaceCat.{u}) (S : Set B) (x : subspaceObj B S) :
    toFun (subspaceInclusion B S) x = x.1 := rfl

lemma isClosed_subspaceObj_iff (B : ClosureSpaceCat.{u}) (S : Set B) (U : Set (subspaceObj B S)) :
    ClosureSpace.IsClosed U ↔
      ∃ B' : Set B, ClosureSpace.IsClosed B' ∧ U = (Subtype.val : S → B) ⁻¹' B' := Iff.rfl

theorem closure_subspaceObj_eq (B : ClosureSpaceCat.{u}) (S : Set B) (U : Set (subspaceObj B S)) :
    ClosureSpace.closure U =
      (Subtype.val : S → B) ⁻¹' ClosureSpace.closure ((Subtype.val : S → B) '' U) :=
  ClosureSpace.closure_subtype U

/-- Restricted morphism $p' : p^{-1}(S)_E \to S_B$ over a subset $S \subseteq B$. -/
def preimageSubspaceMap {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) (S : Set B) :
    subspaceObj E (toFun p ⁻¹' S) ⟶ subspaceObj B S where
  toFun (e : ↥(toFun p ⁻¹' S)) := ⟨toFun p e.1, e.2⟩
  isClosureMap' U hU := by
    obtain ⟨B', hB', rfl⟩ := hU
    exact ⟨toFun p ⁻¹' B', toFun_isClosureMap p B' hB', rfl⟩

@[simp]
lemma preimageSubspaceMap_apply {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) (S : Set B)
    (e : subspaceObj E (toFun p ⁻¹' S)) :
    (toFun (preimageSubspaceMap p S) e).1 = toFun p e.1 := rfl

/-- **Proposition 2.9**: For a morphism $p : E \to B$ in $\mathbf{CLS}$ and a subset $S \subseteq
B$, the square with `preimageSubspaceMap p S` on top and `subspaceInclusion` on the sides is a
pullback diagram in $\mathbf{CLS}$. -/
theorem isPullback_subspace_inclusion {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) (S : Set B) :
    IsPullback (subspaceInclusion E (toFun p ⁻¹' S)) (preimageSubspaceMap p S) p
      (subspaceInclusion B S) := by
  rw [isPullback_iff_cls]
  refine ⟨?_, fun Z ↦ ?_⟩
  · let c : PullbackCone (forget.map p) (forget.map (subspaceInclusion B S)) :=
      PullbackCone.mk (forget.map (subspaceInclusion E (toFun p ⁻¹' S)))
        (forget.map (preimageSubspaceMap p S)) (by ext e; rfl)
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk c.condition
      (fun s ↦ TypeCat.ofHom fun x ↦ (⟨(s.fst x : E), by
        have h : toFun p (s.fst x) = ((s.snd x : ↥S)).1 :=
          congrArg (fun φ : s.pt ⟶ forget.obj B ↦ φ x) s.condition
        change toFun p (s.fst x) ∈ S
        rw [h]
        exact ((s.snd x : ↥S)).2⟩ : ↥(toFun p ⁻¹' S)))
      (fun _ ↦ by ext x; rfl)
      (fun s ↦ by
        ext x
        apply Subtype.ext
        exact congrArg (fun φ : s.pt ⟶ forget.obj B ↦ φ x) s.condition)
      (fun _ _ hm₁ _ ↦ by
        ext x
        apply Subtype.ext
        exact congrArg (fun φ : _ ⟶ forget.obj E ↦ φ x) hm₁))
  · constructor
    · intro hZ
      obtain ⟨E', hE', rfl⟩ := hZ
      refine ⟨E', Set.univ, hE', ClosureSpace.isClosed_univ, ?_⟩
      exact (Set.inter_univ _).symm
    · rintro ⟨E', U', hE', hU', rfl⟩
      exact (toFun_isClosureMap (subspaceInclusion E (toFun p ⁻¹' S)) E' hE').inter
        (toFun_isClosureMap (preimageSubspaceMap p S) U' hU')

/-- **Proposition 2.10** (repaired with explicit surjectivity in (d)): Four-way characterization
of descent morphisms (= pullback-stable regular epimorphisms) in $\mathbf{CLS}$:
(a) $p$ is a descent morphism (`DescentCategory.IsDescentMorphism p`),
(b) $\overline{X} \subseteq p(\overline{p^{-1}(X)})$ for every $X \subseteq B$,
(c) $\overline{X} = p(\overline{p^{-1}(X)})$ for every $X \subseteq B$,
(d) $p$ is surjective and $p(\overline{p^{-1}(X)})$ is closed for every $X \subseteq B$. -/
theorem isDescentMorphism_tfae_cls {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) :
    [ DescentCategory.IsDescentMorphism p,
      ∀ X : Set B, ClosureSpace.closure X ⊆ toFun p '' ClosureSpace.closure (toFun p ⁻¹' X),
      ∀ X : Set B, ClosureSpace.closure X = toFun p '' ClosureSpace.closure (toFun p ⁻¹' X),
      Function.Surjective (toFun p) ∧
        ∀ X : Set B,
          ClosureSpace.IsClosed (toFun p '' ClosureSpace.closure (toFun p ⁻¹' X)) ].TFAE := by
  tfae_have 1 → 2 := by
    intro hdesc X
    have huniv : UniversalEffectiveEpi p :=
      (DescentCategory.isDescentMorphism_iff_universalEffectiveEpi p).mp hdesc
    let Y : Set E := ClosureSpace.closure (toFun p ⁻¹' X)
    let S : Set B := X ∪ (toFun p '' Y)ᶜ
    have hXS : X ⊆ S := Set.subset_union_left
    let X₀ : Set (subspaceObj B S) := (Subtype.val : S → B) ⁻¹' X
    have hp'_reg : IsRegularEpi (preimageSubspaceMap p S) := by
      have _ : UniversalEffectiveEpi p := huniv
      have _ : EffectiveEpi (preimageSubspaceMap p S) :=
        UniversalEffectiveEpi.effectiveEpi_of_isPullback
          (isPullback_subspace_inclusion p S).flip
      infer_instance
    have hp'_surj : Function.Surjective (toFun (preimageSubspaceMap p S)) :=
      ((isRegularEpi_iff_cls (preimageSubspaceMap p S)).mp hp'_reg).1
    have hp'_step : toFun (preimageSubspaceMap p S) ''
        ClosureSpace.closure (toFun (preimageSubspaceMap p S) ⁻¹' X₀) = X₀ := by
      ext s
      simp only [Set.mem_image]
      constructor
      · rintro ⟨e, he, rfl⟩
        rw [closure_subspaceObj_eq] at he
        have heY : e.1 ∈ Y := by
          refine ClosureSpace.closure_mono ?_ he
          rintro _ ⟨e', he', rfl⟩
          exact he'
        rcases e.2 with hx | hnot
        · exact hx
        · exfalso
          exact hnot ⟨e.1, heY, rfl⟩
      · intro hsX
        obtain ⟨e, he_eq⟩ := hp'_surj s
        have heX : toFun p e.1 ∈ X := by
          have h1 : toFun p e.1 = s.1 := congrArg Subtype.val he_eq
          rwa [h1]
        refine ⟨e, ?_, he_eq⟩
        rw [closure_subspaceObj_eq]
        exact ClosureSpace.subset_closure ⟨e, heX, rfl⟩
    have hp'_inf : transfiniteClosure (preimageSubspaceMap p S) X₀ = X₀ :=
      transfiniteClosure_eq_of_isClosed_preimage hp'_surj
        (ClosureSpace.isClosed_iff_closure_subset.mpr (by
          intro e he
          change toFun (preimageSubspaceMap p S) e ∈ X₀
          rw [← hp'_step]
          exact ⟨e, he, rfl⟩))
    have hcl_X₀ : ClosureSpace.closure X₀ = transfiniteClosure (preimageSubspaceMap p S) X₀ :=
      (isRegularEpi_iff_closure_eq_transfiniteClosure (preimageSubspaceMap p S)).mp hp'_reg X₀
    have hval_X₀ : (Subtype.val : S → B) '' X₀ = X := by
      ext b
      constructor
      · rintro ⟨s, hs, rfl⟩; exact hs
      · intro hb; exact ⟨⟨b, hXS hb⟩, hb, rfl⟩
    have hS_inter : S ∩ ClosureSpace.closure X ⊆ X := by
      intro b ⟨hbS, hbcl⟩
      have hb_sub : (⟨b, hbS⟩ : subspaceObj B S) ∈ ClosureSpace.closure X₀ := by
        rw [closure_subspaceObj_eq, hval_X₀]
        exact hbcl
      rw [hcl_X₀, hp'_inf] at hb_sub
      exact hb_sub
    intro b hbcl
    by_cases hmem : b ∈ toFun p '' Y
    · exact hmem
    · have hbS : b ∈ S := Or.inr hmem
      have hbX : b ∈ X := hS_inter ⟨hbS, hbcl⟩
      have hX_sub : X ⊆ toFun p '' Y := by
        intro x hx
        have hx' : (⟨x, hXS hx⟩ : subspaceObj B S) ∈ X₀ := hx
        rw [← hp'_step] at hx'
        obtain ⟨e, he, h_eq⟩ := hx'
        rw [closure_subspaceObj_eq] at he
        have heY : e.1 ∈ Y := by
          refine ClosureSpace.closure_mono ?_ he
          rintro _ ⟨e', he', rfl⟩
          exact he'
        exact ⟨e.1, heY, congrArg Subtype.val h_eq⟩
      exact hX_sub hbX
  tfae_have 2 → 3 := fun h X ↦
    Set.Subset.antisymm (h X)
      (ClosureSpace.isClosureMap_iff_image_closure_preimage_subset.mp (toFun_isClosureMap p) X)
  tfae_have 3 → 4 := by
    intro h
    refine ⟨fun b ↦ ?_, fun X ↦ by rw [← h X]; exact ClosureSpace.isClosed_closure⟩
    have huniv : (Set.univ : Set B) =
        toFun p '' ClosureSpace.closure (toFun p ⁻¹' Set.univ) := by
      conv_lhs => rw [← ClosureSpace.isClosed_univ.closure_eq]
      exact h Set.univ
    have hb : b ∈ toFun p '' ClosureSpace.closure (toFun p ⁻¹' Set.univ) := huniv ▸ trivial
    obtain ⟨e, _, rfl⟩ := hb
    exact ⟨e, rfl⟩
  tfae_have 4 → 2 := by
    rintro ⟨hsurj, hclosed⟩ X
    refine ClosureSpace.closure_minimal ?_ (hclosed X)
    calc X = toFun p '' (toFun p ⁻¹' X) := (Set.image_preimage_eq X hsurj).symm
      _ ⊆ toFun p '' ClosureSpace.closure (toFun p ⁻¹' X) :=
        Set.image_mono ClosureSpace.subset_closure
  tfae_have 3 → 1 := by
    intro h
    rw [DescentCategory.isDescentMorphism_iff_forall_isPullback_isRegularEpi]
    intro D A π₂ π₁ α hpb
    have hpb' : IsPullback π₁ π₂ p α := hpb.flip
    have hsurj : Function.Surjective (toFun p) := by
      intro b
      have huniv : (Set.univ : Set B) =
          toFun p '' ClosureSpace.closure (toFun p ⁻¹' Set.univ) := by
        conv_lhs => rw [← ClosureSpace.isClosed_univ.closure_eq]
        exact h Set.univ
      have hb : b ∈ toFun p '' ClosureSpace.closure (toFun p ⁻¹' Set.univ) := huniv ▸ trivial
      obtain ⟨e, _, rfl⟩ := hb
      exact ⟨e, rfl⟩
    let iso : D ≅ pullbackObj p α :=
      hpb'.isoPullback ≪≫ (isPullback_pullbackObj p α).isoPullback.symm
    have hiso₂ : iso.hom ≫ pullbackObjSnd p α = π₂ := by
      simp [iso, IsPullback.isoPullback_hom_snd]
    have hreg_snd : IsRegularEpi (pullbackObjSnd p α) :=
      ((isRegularEpi_tfae_transfinite (pullbackObjSnd p α)).out 2 1).mp fun U a haU ↦ by
        let Z : Set (pullbackObj p α) := toFun (pullbackObjSnd p α) ⁻¹' U
        have hα_cl : toFun α a ∈ ClosureSpace.closure (toFun α '' U) :=
          (ClosureSpace.isClosureMap_iff_image_closure_subset.mp (toFun_isClosureMap α) U)
            ⟨a, haU, rfl⟩
        rw [h (toFun α '' U)] at hα_cl
        obtain ⟨e, he_cl, hpe⟩ := hα_cl
        have hfst_img : toFun (pullbackObjFst p α) '' Z = toFun p ⁻¹' (toFun α '' U) := by
          ext x
          simp only [Set.mem_image, Set.mem_preimage, Z, pullbackObjFst_apply, pullbackObjSnd_apply]
          constructor
          · rintro ⟨q, hyU, rfl⟩
            exact ⟨q.1.2, hyU, q.2.symm⟩
          · rintro ⟨y', hyU, hxy⟩
            exact ⟨(⟨(x, y'), hxy.symm⟩ : PullbackCarrier p α), hyU, rfl⟩
        have hsnd_img : toFun (pullbackObjSnd p α) '' Z = U := by
          ext y
          simp only [Set.mem_image, Set.mem_preimage, Z, pullbackObjSnd_apply]
          constructor
          · rintro ⟨q, hyU, rfl⟩; exact hyU
          · intro hyU
            obtain ⟨x, hx⟩ := hsurj (toFun α y)
            exact ⟨(⟨(x, y), hx⟩ : PullbackCarrier p α), hyU, rfl⟩
        have hq_cl : (⟨(e, a), hpe⟩ : pullbackObj p α) ∈ ClosureSpace.closure Z := by
          rw [closure_pullbackObj_eq, hfst_img, hsnd_img]
          exact ⟨he_cl, haU⟩
        refine Set.mem_iUnion.mpr ⟨(0 : Ordinal.{u}), ?_⟩
        rw [transfiniteStep_add_one, transfiniteStep_zero]
        exact ⟨⟨(e, a), hpe⟩, hq_cl, rfl⟩
    obtain ⟨⟨W, g, h₁, hw, hc⟩⟩ := hreg_snd
    have hiso₂' : iso.inv ≫ π₂ = pullbackObjSnd p α := by
      rw [← hiso₂, Iso.inv_hom_id_assoc]
    have hw' : (g ≫ iso.inv) ≫ π₂ = (h₁ ≫ iso.inv) ≫ π₂ := by
      rw [Category.assoc, hiso₂', Category.assoc, hiso₂', hw]
    let s' (s : Cofork (g ≫ iso.inv) (h₁ ≫ iso.inv)) : Cofork g h₁ :=
      Cofork.ofπ (iso.inv ≫ s.π) (by
        have hs := s.condition
        simpa [Category.assoc] using hs)
    refine ⟨⟨W, g ≫ iso.inv, h₁ ≫ iso.inv, hw', ?_⟩⟩
    refine Cofork.IsColimit.mk _
      (fun s ↦ hc.desc (s' s))
      (fun s ↦ by
        have hfac : pullbackObjSnd p α ≫ hc.desc (s' s) = iso.inv ≫ s.π :=
          hc.fac (s' s) WalkingParallelPair.one
        change π₂ ≫ hc.desc (s' s) = s.π
        rw [← hiso₂, Category.assoc, hfac, Iso.hom_inv_id_assoc])
      (fun s m hm ↦ hc.uniq (s' s) m (by
        have hm' : π₂ ≫ m = s.π := hm
        rintro (_ | _)
        · change (g ≫ pullbackObjSnd p α) ≫ m = (g ≫ iso.inv) ≫ s.π
          rw [Category.assoc, ← hiso₂', Category.assoc, hm', ← Category.assoc]
        · change pullbackObjSnd p α ≫ m = iso.inv ≫ s.π
          rw [← hiso₂', Category.assoc, hm']))
  tfae_finish

/-- Characterization of descent morphisms in $\mathbf{CLS}$ by
$\overline{X} \subseteq p(\overline{p^{-1}(X)})$ (Proposition 2.10(a) $\iff$ (b)). -/
theorem isDescentMorphism_iff_closure_subset_image {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) :
    DescentCategory.IsDescentMorphism p ↔
      ∀ X : Set B, ClosureSpace.closure X ⊆ toFun p '' ClosureSpace.closure (toFun p ⁻¹' X) :=
  (isDescentMorphism_tfae_cls p).out 1 2

/-- Characterization of descent morphisms in $\mathbf{CLS}$ by
$\overline{X} = p(\overline{p^{-1}(X)})$ (Proposition 2.10(a) $\iff$ (c)). -/
theorem isDescentMorphism_iff_closure_eq_image {E B : ClosureSpaceCat.{u}} (p : E ⟶ B) :
    DescentCategory.IsDescentMorphism p ↔
      ∀ X : Set B, ClosureSpace.closure X = toFun p '' ClosureSpace.closure (toFun p ⁻¹' X) :=
  (isDescentMorphism_tfae_cls p).out 1 3

/-- Counterexample showing that condition (d) of Proposition 2.10 without surjectivity of `p` does
not imply (a), (b), or (c): for `E = PUnit` (discrete) and `B = Bool` with closed sets
`{∅, {true}, Set.univ}`, the constant map `p _ = true` has `p '' closure (p ⁻¹' X)` closed for
every `X : Set B`, yet `p` is not surjective, not a descent morphism, and fails
`closure {false} ⊆ p '' closure (p ⁻¹' {false})`. -/
theorem prop_2_10_d_counterexample :
    ∃ (E B : ClosureSpaceCat.{0}) (p : E ⟶ B),
      Nonempty E ∧ Nonempty B ∧
      (∀ X : Set B, ClosureSpace.IsClosed (toFun p '' ClosureSpace.closure (toFun p ⁻¹' X))) ∧
      ¬ Function.Surjective (toFun p) ∧
      ¬ DescentCategory.IsDescentMorphism p ∧
      ∃ X : Set B,
        ¬ (ClosureSpace.closure X ⊆ toFun p '' ClosureSpace.closure (toFun p ⁻¹' X)) := by
  let strB : ClosureSpace Bool :=
    { IsClosed := fun s ↦ s = ∅ ∨ s = {true} ∨ s = Set.univ
      isClosed_sInter := fun 𝒮 h𝒮 ↦ by
        by_cases hemp : ∅ ∈ 𝒮
        · left
          ext b; simp only [Set.mem_sInter, Set.mem_empty_iff_false, iff_false, not_forall]
          exact ⟨∅, hemp, id⟩
        · by_cases hsing : ({true} : Set Bool) ∈ 𝒮
          · right; left
            ext b
            simp only [Set.mem_sInter, Set.mem_singleton_iff]
            constructor
            · intro h; simpa using h {true} hsing
            · rintro rfl s hs
              rcases h𝒮 s hs with rfl | rfl | rfl
              · exact False.elim (hemp hs)
              · rfl
              · trivial
          · right; right
            ext b
            simp only [Set.mem_sInter, Set.mem_univ, iff_true]
            intro s hs
            rcases h𝒮 s hs with rfl | rfl | rfl
            · exact False.elim (hemp hs)
            · exact False.elim (hsing hs)
            · trivial }
  let E : ClosureSpaceCat.{0} := @of PUnit ⊥
  let B : ClosureSpaceCat.{0} := @of Bool strB
  let p : E ⟶ B := ⟨fun _ ↦ true, fun _ _ ↦ trivial⟩
  refine ⟨E, B, p, ⟨⟨⟩⟩, ⟨true⟩, fun X ↦ ?_, fun hsurj ↦ ?_, fun hdesc ↦ ?_,
    {false}, fun hsub ↦ ?_⟩
  · change toFun p '' ClosureSpace.closure (toFun p ⁻¹' X) = ∅ ∨
        toFun p '' ClosureSpace.closure (toFun p ⁻¹' X) = {true} ∨
        toFun p '' ClosureSpace.closure (toFun p ⁻¹' X) = Set.univ
    by_cases ht : true ∈ X
    · right; left
      ext b
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨⟨⟩, ClosureSpace.subset_closure ht, rfl⟩
    · left
      ext b
      simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro u hu
      have hpre_empty : toFun p ⁻¹' X = ∅ := by
        ext ⟨⟩; exact ⟨fun h ↦ ht h, fun h ↦ False.elim h⟩
      have hcl_empty : ClosureSpace.closure (∅ : Set E) = ∅ :=
        (ClosureSpace.isClosed_bot (s := (∅ : Set E))).closure_eq
      rw [hpre_empty, hcl_empty] at hu
      exact False.elim hu
  · obtain ⟨⟨⟩, h⟩ := hsurj false
    cases h
  · have hb := (isDescentMorphism_iff_closure_subset_image p).mp hdesc
    have hf : false ∈ ClosureSpace.closure ({false} : Set B) := ClosureSpace.subset_closure rfl
    obtain ⟨⟨⟩, _, h⟩ := hb {false} hf
    cases h
  · have hf : false ∈ ClosureSpace.closure ({false} : Set B) := ClosureSpace.subset_closure rfl
    obtain ⟨⟨⟩, _, h⟩ := hsub hf
    cases h

end PullbackClosureAndDescent

end ClosureSpaceCat

end Papers.arxiv_2310_16636
