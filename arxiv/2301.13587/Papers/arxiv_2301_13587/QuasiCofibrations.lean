module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchita Goyal, Rekha Santhanam,
   "Cofibration category structures on the category of graphs", arXiv:2301.13587,
   https://arxiv.org/abs/2301.13587. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13587.PushoutObstructions

/-!
# Corollary 3.3, Mapping Cylinders, Quasi-Cofibrations, and Non-Existence of Cofibration Structures

Formalizes Corollary 3.3, the mapping cylinder construction `M_f`, Definition 3.5, and Theorem 3.6
of Goyal and Santhanam, *Cofibration category structures on the category of graphs*
(`arXiv:2301.13587v2`).

## Main Results

- `FinSymGraph.IsQuasiCofibration` and `FinSymGraph.quasiCofibrations` (Definition 3.5), with
  non-vacuity witnesses `FinSymGraph.isQuasiCofibration_id_of_isStiff` and
  `FinSymGraph.isQuasiCofibration_id_cycleGraph6`.
- `FinSymGraph.not_exists_factorization_through_quasiCofibration`,
  `FinSymGraph.not_exists_factorization_cycle6_complete2`, and
  `FinSymGraph.no_cofibrationCategoryStructure_of_cofibrations_le_quasiCofibrations`:
  no cofibration category structure on `(FinSymGraph, \mathcal{W}_\times)` has cofibrations
  contained in quasi-cofibrations.
- `FinSymGraph.coneGraph`, `FinSymGraph.coneIncl`, `FinSymGraph.toLoopPoint`,
  `FinSymGraph.isXHomotopyEquiv_toLoopPoint_coneGraph`, and
  `FinSymGraph.cofibration_isInducedEmbedding` (Corollary 3.3): in any cofibration category
  structure on `(FinSymGraph, \mathcal{W}_\times)`, every cofibration is an induced embedding.
- `FinSymGraph.mappingCylinder`, `FinSymGraph.mappingCylinderIncl`,
  `FinSymGraph.mappingCylinderProj`, `FinSymGraph.mappingCylinderIncl_comp_proj`,
  `FinSymGraph.isInducedEmbedding_mappingCylinderIncl`, and
  `FinSymGraph.isXHomotopyEquiv_mappingCylinderProj`: the mapping cylinder `M_f` factoring any
  graph morphism `f` as an induced embedding followed by a `\times`-homotopy equivalence.
- `FinSymGraph.loopTailGraph`, `FinSymGraph.foldsDownTo_loopTailGraph_loopPoint`,
  `FinSymGraph.isXHomotopyEquiv_toLoopPoint_loopTailGraph`, `FinSymGraph.attachC5All`,
  `FinSymGraph.attachC5AllIncl`, `FinSymGraph.isStiff_attachC5All`, and
  `FinSymGraph.no_cofibrationCategoryStructure_xHomotopyEquiv` (Theorem 3.6): there is no
  cofibration category structure on `FinSymGraph` whose weak equivalences are the
  `\times`-homotopy equivalences.
-/

public section

namespace Papers.arxiv_2301_13587

open CategoryTheory CategoryTheory.Limits

namespace FinSymGraph

/-- Restrict the codomain of `f : A ⟶ B` after a relative fold deleting `b ∉ range f`. -/
@[expose] def restrictCodomain {A B : FinSymGraph} (f : A ⟶ B) {b : B.V} (hb : ∀ a, f a ≠ b) :
    A ⟶ B.deleteVertex b where
  toFun a := ⟨f a, hb a⟩
  map_rel' h := (deleteVertex_adj _ _ _ _).mpr (map_adj f h)

/-- Restrict both domain and codomain of an injective `f : A ⟶ B` after a restricted fold
deleting `a` in `A` and `f a` in `B`. -/
@[expose] def restrictDomainCodomain {A B : FinSymGraph} (f : A ⟶ B) (hinj : Function.Injective f)
    (a : A.V) : A.deleteVertex a ⟶ B.deleteVertex (f a) where
  toFun x := ⟨f x.1, fun h ↦ x.2 (hinj h)⟩
  map_rel' h := (deleteVertex_adj _ _ _ _).mpr (map_adj f ((deleteVertex_adj _ _ _ _).mp h))

/-- A fold `(b, b')` in `B` is relative or restricted with respect to `f : A ⟶ B` when either
`b ∉ range f` (relative fold) or `b = f a`, `b' = f a'`, and `a` folds to `a'` in `A`
(restricted fold). -/
@[expose] def IsRelativeOrRestrictedFold {A B : FinSymGraph} (f : A ⟶ B) (b b' : B.V) : Prop :=
  (∀ a : A.V, f a ≠ b) ∨ (∃ a a' : A.V, f a = b ∧ f a' = b' ∧ FoldsTo A a a')

/-- Inductive fold sequence reducing the codomain of an induced embedding `f : A ⟶ B` to a
stiff subgraph exclusively via relative and restricted folds, with no other folds permitted at
any intermediate stage (**Definition 3.5** of `arXiv:2301.13587`). -/
inductive QuasiCofibrationSeq : ∀ {A B : FinSymGraph}, (A ⟶ B) → Prop
  | stiff {A B : FinSymGraph} (f : A ⟶ B) (hf : IsInducedEmbedding f) (hB : B.IsStiff) :
      QuasiCofibrationSeq f
  | relFold {A B : FinSymGraph} (f : A ⟶ B) (hf : IsInducedEmbedding f)
      (b b' : B.V) (hb : ∀ a, f a ≠ b) (hfold : FoldsTo B b b')
      (hno_other : ∀ x x' : B.V, FoldsTo B x x' → IsRelativeOrRestrictedFold f x x')
      (rest : QuasiCofibrationSeq (restrictCodomain f hb)) :
      QuasiCofibrationSeq f
  | resFold {A B : FinSymGraph} (f : A ⟶ B) (hf : IsInducedEmbedding f)
      (a a' : A.V) (hfoldA : FoldsTo A a a') (hfoldB : FoldsTo B (f a) (f a'))
      (hno_other : ∀ x x' : B.V, FoldsTo B x x' → IsRelativeOrRestrictedFold f x x')
      (rest : QuasiCofibrationSeq (restrictDomainCodomain f hf.1 a)) :
      QuasiCofibrationSeq f

/-- **Definition 3.5 (`arXiv:2301.13587`, Definition 3.5)**:
An induced embedding `f : A ⟶ B` is a *quasi-cofibration* if `B` folds down to its stiff
subgraph via a sequence of relative and restricted folds with respect to `A`, with no other
folds possible at any stage. -/
@[expose] def IsQuasiCofibration {A B : FinSymGraph} (f : A ⟶ B) : Prop :=
  IsInducedEmbedding f ∧ QuasiCofibrationSeq f

/-- The class `C` of quasi-cofibrations in `FinSymGraph`. -/
@[expose] def quasiCofibrations : MorphismProperty FinSymGraph :=
  fun _ _ f ↦ IsQuasiCofibration f

/-- When `A` is stiff, no restricted folds can occur in `QuasiCofibrationSeq f`, so `f` reduces
to an induced embedding `A ⟶ B_s` into a stiff subgraph of `B`; in particular
`Fintype.card A.V ≤ Fintype.card B_s.V`. -/
theorem exists_stiff_card_ge_of_quasiCofibration {A B : FinSymGraph} (f : A ⟶ B)
    (hA : A.IsStiff) (hq : IsQuasiCofibration f) :
    ∃ B_s : FinSymGraph, B_s.IsStiff ∧ FoldsDownTo B B_s ∧
      Fintype.card A.V ≤ Fintype.card B_s.V := by
  obtain ⟨hf, hseq⟩ := hq
  induction hseq with
  | stiff f hf hB =>
    exact ⟨_, hB, .refl _, Fintype.card_le_of_injective f hf.1⟩
  | relFold f hf b b' hb hfold _ rest ih =>
    have hf' : IsInducedEmbedding (restrictCodomain f hb) :=
      ⟨fun a₁ a₂ h ↦ hf.1 (congrArg Subtype.val h),
       fun {a₁ a₂} h ↦ hf.2 ((deleteVertex_adj _ _ _ _).mp h)⟩
    obtain ⟨B_s, hBs, hfolds, hcard⟩ := ih hA hf'
    exact ⟨B_s, hBs, .step hfold hfolds, hcard⟩
  | resFold f hf a a' hfoldA _ _ _ _ =>
    exact False.elim (hA hfoldA)

/-- **Theorem 3.6 (Factorization obstruction, `arXiv:2301.13587`, Theorem 3.6)**:
If `A` and `C` are stiff graphs with `Fintype.card C.V < Fintype.card A.V`, no morphism
`h : A ⟶ C` can be factored as `h = f ≫ g` with `f` a quasi-cofibration and `g` a
`×`-homotopy equivalence. -/
theorem not_exists_factorization_through_quasiCofibration {A C : FinSymGraph}
    (h : A ⟶ C) (hA : A.IsStiff) (hC : C.IsStiff)
    (hcard : Fintype.card C.V < Fintype.card A.V) :
    ¬ ∃ (B : FinSymGraph) (f : A ⟶ B) (g : B ⟶ C),
      IsQuasiCofibration f ∧ IsXHomotopyEquiv g ∧ f ≫ g = h := by
  rintro ⟨B, f, g, hqf, hwg, _⟩
  obtain ⟨B_s, hBs, hfolds, hle⟩ := exists_stiff_card_ge_of_quasiCofibration f hA hqf
  obtain ⟨_, ⟨r_s, _, hr_s⟩⟩ := exists_xHomotopyEquiv_of_foldsDownTo hfolds
  have hiso : IsIso (r_s ≫ g) :=
    isIso_of_isXHomotopyEquiv_of_isStiff hBs hC (IsXHomotopyEquiv.comp hr_s hwg)
  have heq : Fintype.card B_s.V = Fintype.card C.V :=
    Fintype.card_congr (isoToDigraphIso (asIso (r_s ≫ g))).toEquiv
  omega

/-- `cycleGraph 6` is stiff. -/
theorem isStiff_cycleGraph6 : (cycleGraph 6 (by omega)).IsStiff := by
  intro (i : Fin 6) (j : Fin 6) ⟨hne, hsub⟩
  have hmem1 : (cycleGraph 6 (by omega)).Adj j ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩ :=
    @hsub ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
      ((cycleGraph_adj 6 (by omega) i _).mpr (Or.inl rfl))
  have hmem2 : (cycleGraph 6 (by omega)).Adj j ⟨(i.1 + 5) % 6, Nat.mod_lt _ (by omega)⟩ :=
    @hsub ⟨(i.1 + 5) % 6, Nat.mod_lt _ (by omega)⟩
      ((cycleGraph_adj 6 (by omega) i _).mpr (Or.inr (by dsimp; omega)))
  have h1 := (cycleGraph_adj 6 (by omega) j _).mp hmem1
  have h2 := (cycleGraph_adj 6 (by omega) j _).mp hmem2
  fin_cases i <;> fin_cases j <;> first | exact hne rfl | simp_all

/-- `completeGraph 2` is stiff. -/
theorem isStiff_completeGraph2 : (completeGraph 2).IsStiff := by
  intro (i : Fin 2) (j : Fin 2) ⟨hne, hsub⟩
  have hmem : (completeGraph 2).Adj j j := @hsub j ((completeGraph_adj 2 i j).mpr hne)
  exact (completeGraph_adj 2 j j).mp hmem rfl

/-- Canonical 2-coloring homomorphism `C_6 ⟶ K_2` sending `i ↦ i mod 2`. -/
@[expose] def cycle6ToComplete2 : cycleGraph 6 (by omega) ⟶ completeGraph 2 where
  toFun i := ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩
  map_rel' {i j} h := by
    change (⟨i.1 % 2, _⟩ : Fin 2) ≠ ⟨j.1 % 2, _⟩
    intro heq
    have hmod : i.1 % 2 = j.1 % 2 := congrArg Fin.val heq
    change (i.1 + 1) % 6 = j.1 ∨ (j.1 + 1) % 6 = i.1 at h
    rcases h with h1 | h2 <;> omega

/-- Explicit example following Theorem 3.6 (`arXiv:2301.13587`, p. 6):
`cycle6ToComplete2 : C_6 ⟶ K_2` cannot be factored as a quasi-cofibration followed by a
`×`-homotopy equivalence. -/
theorem not_exists_factorization_cycle6_complete2 :
    ¬ ∃ (B : FinSymGraph) (f : cycleGraph 6 (by omega) ⟶ B) (g : B ⟶ completeGraph 2),
      IsQuasiCofibration f ∧ IsXHomotopyEquiv g ∧ f ≫ g = cycle6ToComplete2 := by
  rintro ⟨B, f, g, hq, hg, hcomp⟩
  exact not_exists_factorization_through_quasiCofibration cycle6ToComplete2
    isStiff_cycleGraph6 isStiff_completeGraph2
    (by change Fintype.card (Fin 2) < Fintype.card (Fin 6); simp)
    ⟨B, f, g, hq, hg, hcomp⟩

/-- **Theorem 3.6 (`arXiv:2301.13587`, Theorem 3.6)**:
There is no cofibration category structure on `FinSymGraph` whose weak equivalences are the
`×`-homotopy equivalences and whose cofibrations are contained in quasi-cofibrations. -/
theorem no_cofibrationCategoryStructure_of_cofibrations_le_quasiCofibrations
    (S : CofibrationCategoryStructure FinSymGraph)
    (hW : S.weakEquivalences = xHomotopyEquivProperty)
    (hC : S.cofibrations ≤ quasiCofibrations) : False := by
  obtain ⟨B, f, g, hcof, hweq, hfac⟩ := S.factorization cycle6ToComplete2
  have hweq' : IsXHomotopyEquiv g := by
    change xHomotopyEquivProperty g
    rwa [← hW]
  exact not_exists_factorization_cycle6_complete2
    ⟨B, f, g, hC f hcof, hweq', hfac⟩

/-! ### Non-vacuity witnesses for `IsQuasiCofibration` -/

/-- The identity morphism on any stiff graph is a quasi-cofibration. -/
theorem isQuasiCofibration_id_of_isStiff {G : FinSymGraph} (hG : G.IsStiff) :
    IsQuasiCofibration (𝟙 G) :=
  ⟨isInducedEmbedding_id G, .stiff (𝟙 G) (isInducedEmbedding_id G) hG⟩

/-- Concrete non-vacuity witness: `𝟙 C_6` is a quasi-cofibration. -/
theorem isQuasiCofibration_id_cycleGraph6 :
    IsQuasiCofibration (𝟙 (cycleGraph 6 (by omega))) :=
  isQuasiCofibration_id_of_isStiff isStiff_cycleGraph6

/-! ### Unconditional Corollary 3.3: Every Cofibration Is an Induced Embedding -/

/-- The looped cone over a graph `A` on `Option A.V`, with apex `none` adjacent to every vertex
(including itself). -/
@[expose] def coneGraph (A : FinSymGraph) : FinSymGraph where
  V := Option A.V
  graph := ⟨fun x y ↦ x = none ∨ y = none ∨ ∃ u v, x = some u ∧ y = some v ∧ A.Adj u v⟩
  symm _ _ h := by
    rcases h with rfl | rfl | ⟨u, v, rfl, rfl, hadj⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨v, u, rfl, rfl, A.symm hadj⟩)

/-- Canonical inclusion `A ⟶ coneGraph A` sending `a ↦ some a`. -/
@[expose] def coneIncl (A : FinSymGraph) : A ⟶ coneGraph A where
  toFun := some
  map_rel' h := Or.inr (Or.inr ⟨_, _, rfl, rfl, h⟩)

/-- `coneIncl A` is an induced embedding. -/
theorem isInducedEmbedding_coneIncl (A : FinSymGraph) : IsInducedEmbedding (coneIncl A) := by
  refine ⟨Option.some_injective A.V, fun {u v} h ↦ ?_⟩
  rcases h with h | h | ⟨u', v', hu, hv, hadj⟩
  · cases h
  · cases h
  · cases hu
    cases hv
    exact hadj

/-- Canonical terminal morphism `G ⟶ loopPoint`. -/
@[expose] def toLoopPoint (G : FinSymGraph) : G ⟶ loopPoint where
  toFun _ := ()
  map_rel' _ := trivial

private def loopPointToCone (A : FinSymGraph) : loopPoint ⟶ coneGraph A where
  toFun _ := none
  map_rel' _ := Or.inl rfl

/-- The cone `coneGraph A` is `\times`-contractible (`toLoopPoint (coneGraph A)` is a
`\times`-homotopy equivalence). -/
theorem isXHomotopyEquiv_toLoopPoint_coneGraph (A : FinSymGraph) :
    IsXHomotopyEquiv (toLoopPoint (coneGraph A)) := by
  refine ⟨loopPointToCone A, ?_, ?_⟩
  · let H : (coneGraph A).prod (intervalGraph 1) ⟶ coneGraph A :=
      { toFun := fun p ↦ if p.2.1 = 0 then p.1 else none
        map_rel' := fun {p q} hpq ↦ by
          change (coneGraph A).Adj (if p.2.1 = 0 then p.1 else none)
            (if q.2.1 = 0 then q.1 else none)
          by_cases hp : p.2.1 = 0 <;> by_cases hq : q.2.1 = 0
          · simp only [hp, hq, ↓reduceIte]; exact hpq.1
          · simp only [hp, hq, ↓reduceIte]; exact Or.inr (Or.inl rfl)
          · simp only [hp, hq, ↓reduceIte]; exact Or.inl rfl
          · simp only [hp, hq, ↓reduceIte]; exact Or.inl rfl }
    have hH : XHomotopic (𝟙 (coneGraph A)) (toLoopPoint (coneGraph A) ≫ loopPointToCone A) :=
      ⟨1, H, fun _ ↦ rfl, fun x ↦ by
        change (if (Fin.last 1).1 = 0 then x else none) = none
        rfl⟩
    exact hH.symm
  · have hcomp : loopPointToCone A ≫ toLoopPoint (coneGraph A) = 𝟙 loopPoint :=
      hom_ext fun _ ↦ rfl
    rw [hcomp]
    exact .refl _

/-- **Corollary 3.3 (`arXiv:2301.13587`, Corollary 3.3)**:
In any cofibration category structure on `(FinSymGraph, \mathcal{W}_\times)`, every cofibration
is an induced embedding. -/
theorem cofibration_isInducedEmbedding
    (S : CofibrationCategoryStructure FinSymGraph)
    (hW : S.weakEquivalences = xHomotopyEquivProperty)
    {A B : FinSymGraph} (f : A ⟶ B)
    (hcof : S.cofibrations f) : IsInducedEmbedding f := by
  let P := pushout f (coneIncl A)
  let i' : coneGraph A ⟶ P := pushoutInr f (coneIncl A)
  have hpo : IsPushout f (coneIncl A) (pushoutInl f (coneIncl A)) i' :=
    isPushout_pushout f (coneIncl A)
  have hcof_i' : S.cofibrations i' := S.pushout_cofibration hpo hcof
  obtain ⟨W, j, q, hcof_j, hweq_q, _⟩ := S.factorization (toLoopPoint P)
  have hcof_comp : S.cofibrations (i' ≫ j) :=
    S.cofibrations_comp.comp_mem i' j hcof_i' hcof_j
  have hcomp_eq : (i' ≫ j) ≫ q = toLoopPoint (coneGraph A) := hom_ext fun _ ↦ rfl
  have _ : S.weakEquivalences.HasTwoOutOfSix := S.twoOutOfSix
  have _ : S.weakEquivalences.HasTwoOutOfThreeProperty :=
    MorphismProperty.HasTwoOutOfSix.hasTwoOutOfThree S.weakEquivalences
  have hweq_cone : S.weakEquivalences ((i' ≫ j) ≫ q) := by
    rw [hcomp_eq, hW]
    exact isXHomotopyEquiv_toLoopPoint_coneGraph A
  have hweq_comp : IsXHomotopyEquiv (i' ≫ j) := by
    have h := S.weakEquivalences.of_postcomp (i' ≫ j) q hweq_q hweq_cone
    rwa [hW] at h
  have hemb_comp : IsInducedEmbedding (i' ≫ j) :=
    acyclicCofibration_isInducedEmbedding S hW (i' ≫ j) hcof_comp hweq_comp
  have hi' : IsInducedEmbedding i' := isInducedEmbedding_of_comp hemb_comp
  have hci' : IsInducedEmbedding (coneIncl A ≫ i') := (isInducedEmbedding_coneIncl A).comp hi'
  rw [← pushout_comm f (coneIncl A)] at hci'
  exact isInducedEmbedding_of_comp hci'

/-! ### Mapping Cylinder `M_f` -/

/-- Canonical bottom inclusion `A ⟶ A × I_1` sending `a ↦ (a, 0)`. -/
@[expose] def cylIn0 (A : FinSymGraph) : A ⟶ A.prod (intervalGraph 1) where
  toFun a := (a, (0 : Fin 2))
  map_rel' h := ⟨h, ⟨by omega, by omega⟩⟩

/-- The mapping cylinder `M_f` of a graph morphism `f : A ⟶ B`, constructed as the pushout of
`A ⟶ A × I_1` (`a ↦ (a, 0)`) and `f : A ⟶ B`. -/
@[expose] noncomputable def mappingCylinder {A B : FinSymGraph} (f : A ⟶ B) : FinSymGraph :=
  pushout (cylIn0 A) f

/-- Canonical inclusion `A ⟶ mappingCylinder f` sending `a ↦ [(a, 1)]`. -/
@[expose] noncomputable def mappingCylinderIncl {A B : FinSymGraph} (f : A ⟶ B) :
    A ⟶ mappingCylinder f where
  toFun a := pushoutInl (cylIn0 A) f (a, Fin.last 1)
  map_rel' h := map_adj (pushoutInl (cylIn0 A) f) ⟨h, ⟨by omega, by omega⟩⟩

/-- Canonical projection `mappingCylinder f ⟶ B` induced by `(a, t) ↦ f a` and `𝟙 B`. -/
@[expose] noncomputable def mappingCylinderProj {A B : FinSymGraph} (f : A ⟶ B) :
    mappingCylinder f ⟶ B :=
  quotientLift _ (sumDesc (prodFst A (intervalGraph 1) ≫ f) (𝟙 B)) fun _ _ ⟨a, hx, hy⟩ ↦ by
    subst hx hy
    rfl

/-- The mapping cylinder factors `f` as `mappingCylinderIncl f ≫ mappingCylinderProj f = f`. -/
theorem mappingCylinderIncl_comp_proj {A B : FinSymGraph} (f : A ⟶ B) :
    mappingCylinderIncl f ≫ mappingCylinderProj f = f :=
  hom_ext fun _ ↦ rfl

private def mappingCylinderTopTag {A B : FinSymGraph} :
    (A.prod (intervalGraph 1)).V ⊕ B.V → Option A.V
  | .inl (a, (t : Fin 2)) => if t = Fin.last 1 then some a else none
  | .inr _ => none

private def mappingCylinderTopTagQ {A B : FinSymGraph} (f : A ⟶ B) :
    (mappingCylinder f).V → Option A.V :=
  Quot.lift mappingCylinderTopTag fun _ _ ⟨a, hx, hy⟩ ↦ by
    subst hx hy
    rfl

/-- `mappingCylinderIncl f : A ⟶ M_f` is an induced embedding. -/
theorem isInducedEmbedding_mappingCylinderIncl {A B : FinSymGraph} (f : A ⟶ B) :
    IsInducedEmbedding (mappingCylinderIncl f) := by
  have htag : ∀ a : A.V, mappingCylinderTopTagQ f (mappingCylinderIncl f a) = some a := fun _ ↦ rfl
  refine ⟨fun a₁ a₂ h ↦ ?_, fun {a₁ a₂} h ↦ ?_⟩
  · have hs : some a₁ = some a₂ := by
      rw [← htag a₁, ← htag a₂, h]
    exact Option.some.inj hs
  · rcases h with ⟨x, y, hx, hy, hxy⟩
    have htx : mappingCylinderTopTag x = some a₁ := by
      have h1 := congrArg (mappingCylinderTopTagQ f) hx
      exact h1.trans (htag a₁)
    have hty : mappingCylinderTopTag y = some a₂ := by
      have h2 := congrArg (mappingCylinderTopTagQ f) hy
      exact h2.trans (htag a₂)
    cases x with
    | inr _ => cases htx
    | inl px =>
      cases y with
      | inr _ => cases hty
      | inl py =>
        rcases px with ⟨a₁', t₁⟩
        rcases py with ⟨a₂', t₂⟩
        dsimp only [mappingCylinderTopTag] at htx hty
        split_ifs at htx with ht₁
        split_ifs at hty with ht₂
        cases htx
        cases hty
        exact hxy.1

private theorem mappingCylinder_adj_right_retract {A B : FinSymGraph} (f : A ⟶ B)
    {u v : (mappingCylinder f).V} (h : (mappingCylinder f).Adj u v) :
    (mappingCylinder f).Adj u (pushoutInr (cylIn0 A) f (mappingCylinderProj f v)) := by
  rcases h with ⟨x, y, hx, hy, hxy⟩
  cases x with
  | inl px =>
    cases y with
    | inl py =>
      have hy' : Quot.mk _ (.inl (py.1, (0 : Fin 2))) =
          pushoutInr (cylIn0 A) f (mappingCylinderProj f v) := by
        rw [← hy]
        exact Quot.sound ⟨py.1, rfl, rfl⟩
      exact ⟨.inl px, .inl (py.1, (0 : Fin 2)), hx, hy',
        ⟨hxy.1, ⟨by omega, by omega⟩⟩⟩
    | inr _ => exact False.elim hxy
  | inr bx =>
    cases y with
    | inl _ => exact False.elim hxy
    | inr by_ =>
      have hv : pushoutInr (cylIn0 A) f (mappingCylinderProj f v) = v := by
        rw [← hy]
        rfl
      rw [hv]
      exact ⟨.inr bx, .inr by_, hx, hy, hxy⟩

/-- `mappingCylinderProj f : M_f ⟶ B` is a `\times`-homotopy equivalence. -/
theorem isXHomotopyEquiv_mappingCylinderProj {A B : FinSymGraph} (f : A ⟶ B) :
    IsXHomotopyEquiv (mappingCylinderProj f) := by
  let jB : B ⟶ mappingCylinder f := pushoutInr (cylIn0 A) f
  refine ⟨jB, ?_, ?_⟩
  · let H : (mappingCylinder f).prod (intervalGraph 1) ⟶ mappingCylinder f :=
      { toFun := fun p ↦ if p.2.1 = 0 then p.1 else jB (mappingCylinderProj f p.1)
        map_rel' := fun {p q} hpq ↦ by
          change (mappingCylinder f).Adj
            (if p.2.1 = 0 then p.1 else jB (mappingCylinderProj f p.1))
            (if q.2.1 = 0 then q.1 else jB (mappingCylinderProj f q.1))
          by_cases hp : p.2.1 = 0 <;> by_cases hq : q.2.1 = 0
          · simp only [hp, hq, ↓reduceIte]; exact hpq.1
          · simp only [hp, hq, ↓reduceIte]; exact mappingCylinder_adj_right_retract f hpq.1
          · simp only [hp, hq, ↓reduceIte]
            exact (mappingCylinder f).symm
              (mappingCylinder_adj_right_retract f ((mappingCylinder f).symm hpq.1))
          · simp only [hp, hq, ↓reduceIte]; exact map_adj (mappingCylinderProj f ≫ jB) hpq.1 }
    have hH : XHomotopic (𝟙 (mappingCylinder f)) (mappingCylinderProj f ≫ jB) :=
      ⟨1, H, fun _ ↦ rfl, fun x ↦ by
        change (if (Fin.last 1).1 = 0 then x else jB (mappingCylinderProj f x)) =
          jB (mappingCylinderProj f x)
        rfl⟩
    exact hH.symm
  · have hcomp : jB ≫ mappingCylinderProj f = 𝟙 B := hom_ext fun _ ↦ rfl
    rw [hcomp]
    exact .refl _

/-! ### Unconditional Theorem 3.6: No Cofibration Category Structure on `(FinSymGraph, W_×)` -/

/-- Path graph on `Fin (N + 1)` (`0 — 1 — ⋯ — N`) with a single self-loop at `Fin.last N`. -/
@[expose] def loopTailGraph (N : ℕ) : FinSymGraph where
  V := Fin (N + 1)
  graph := ⟨fun i j ↦ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ (i = Fin.last N ∧ j = Fin.last N)⟩
  symm _ _ h := by
    rcases h with h | h | ⟨h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h2, h1⟩)

/-- Every `loopTailGraph N` folds down to `loopPoint`. -/
theorem foldsDownTo_loopTailGraph_loopPoint (N : ℕ) :
    FoldsDownTo (loopTailGraph N) loopPoint := by
  induction N with
  | zero =>
    refine .iso (digraphIsoToIso ?_)
    exact
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ (0 : Fin 1)
        left_inv := fun i ↦ Fin.ext (by omega)
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ by
          have ha : a = Fin.last 0 := Fin.ext (by omega)
          have hb : b = Fin.last 0 := Fin.ext (by omega)
          exact ⟨fun _ ↦ Or.inr (Or.inr ⟨ha, hb⟩), fun _ ↦ trivial⟩ }
  | succ n ih =>
    have hfold : ∃ v' : Fin (n + 2),
        (loopTailGraph (n + 1)).FoldsTo (0 : Fin (n + 2)) v' := by
      cases n with
      | zero =>
        refine ⟨Fin.last 1, fun h ↦ by have := congrArg Fin.val h; simp at this, fun w hw ↦ ?_⟩
        rcases hw with h | h | ⟨h0, _⟩
        · have hw1 : w = Fin.last 1 := Fin.ext (by dsimp at h ⊢; omega)
          exact Or.inr (Or.inr ⟨rfl, hw1⟩)
        · have h0' : w.1 + 1 = 0 := h
          omega
        · exact absurd h0 (by decide)
      | succ m =>
        refine ⟨⟨2, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          fun w hw ↦ ?_⟩
        rcases hw with h | h | ⟨h0, _⟩
        · exact Or.inr (Or.inl (by dsimp at h ⊢; omega))
        · have h0' : w.1 + 1 = 0 := h
          omega
        · have h0' := congrArg Fin.val h0
          simp at h0'
    obtain ⟨v', hfold'⟩ := hfold
    refine .step hfold' (.trans (.iso (digraphIsoToIso ?_)) ih)
    classical
    refine
      { toFun := fun x ↦ ⟨x.1.1 - 1, by
          have hne : x.1.1 ≠ 0 := fun h ↦ x.2 (Fin.ext h)
          omega⟩
        invFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          apply Fin.ext
          have hne : x.1.1 ≠ 0 := fun h ↦ x.2 (Fin.ext h)
          dsimp
          omega
        right_inv := fun (i : Fin (n + 1)) ↦
          Fin.ext (by change i.succ.1 - 1 = i.1; rw [Fin.val_succ]; omega)
        map_rel_iff' := fun {x y} ↦ by
          refine Iff.trans ?_ (deleteVertex_adj _ _ x y).symm
          change (loopTailGraph n).Adj ⟨x.1.1 - 1, _⟩ ⟨y.1.1 - 1, _⟩ ↔
            (loopTailGraph (n + 1)).Adj x.1 y.1
          have hx : x.1.1 ≠ 0 := fun h ↦ x.2 (Fin.ext h)
          have hy : y.1.1 ≠ 0 := fun h ↦ y.2 (Fin.ext h)
          have hxl : x.1.1 < n + 2 := x.1.2
          have hyl : y.1.1 < n + 2 := y.1.2
          constructor
          · rintro (h | h | ⟨h1, h2⟩)
            · exact Or.inl (by dsimp at h; omega)
            · exact Or.inr (Or.inl (by dsimp at h; omega))
            · have hx' : x.1.1 - 1 = n := congrArg Fin.val h1
              have hy' : y.1.1 - 1 = n := congrArg Fin.val h2
              exact Or.inr (Or.inr ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩)
          · rintro (h | h | ⟨h1, h2⟩)
            · exact Or.inl (by dsimp; omega)
            · exact Or.inr (Or.inl (by dsimp; omega))
            · have hx' : x.1.1 = n + 1 := congrArg Fin.val h1
              have hy' : y.1.1 = n + 1 := congrArg Fin.val h2
              exact Or.inr (Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩) }

/-- `toLoopPoint (loopTailGraph N)` is a `\times`-homotopy equivalence. -/
theorem isXHomotopyEquiv_toLoopPoint_loopTailGraph (N : ℕ) :
    IsXHomotopyEquiv (toLoopPoint (loopTailGraph N)) := by
  obtain ⟨⟨r, hr⟩, _⟩ :=
    exists_xHomotopyEquiv_of_foldsDownTo (foldsDownTo_loopTailGraph_loopPoint N)
  have hreq : r = toLoopPoint (loopTailGraph N) := hom_ext fun _ ↦ rfl
  exact hreq ▸ hr

/-- Graph obtained from `G` by attaching a 5-cycle `C_5` to every vertex of `G`. -/
@[expose] def attachC5All (G : FinSymGraph) : FinSymGraph where
  V := G.V × Fin 5
  graph := ⟨fun u v ↦
    (u.2 = 0 ∧ v.2 = 0 ∧ G.Adj u.1 v.1) ∨
    (u.1 = v.1 ∧ ((u.2.1 + 1) % 5 = v.2.1 ∨ (v.2.1 + 1) % 5 = u.2.1))⟩
  symm _ _ h := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, G.symm h3⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩

/-- Canonical inclusion `G ⟶ attachC5All G` sending `v ↦ (v, 0)`. -/
@[expose] def attachC5AllIncl (G : FinSymGraph) : G ⟶ attachC5All G where
  toFun v := (v, 0)
  map_rel' h := Or.inl ⟨rfl, rfl, h⟩

/-- Every graph `attachC5All G` is stiff. -/
theorem isStiff_attachC5All (G : FinSymGraph) : (attachC5All G).IsStiff := by
  intro ⟨g, i⟩ ⟨g', j⟩ ⟨hne, hsub⟩
  have ha : (attachC5All G).Adj (g', j) (g, ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) :=
    @hsub (g, ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩) (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hb : (attachC5All G).Adj (g', j) (g, ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩) :=
    @hsub (g, ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩)
      (Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩)
  fin_cases i <;> fin_cases j <;>
    (rcases ha with ⟨hj1, ha0, _⟩ | ⟨rfl, ha1⟩ <;>
     rcases hb with ⟨hj2, hb0, _⟩ | ⟨hgg, hb1⟩ <;>
     first | exact hne rfl | simp_all)

private theorem attachC5All_loopTail_step {N : ℕ} {u v : (attachC5All (loopTailGraph N)).V}
    (h : (attachC5All (loopTailGraph N)).Adj u v) : v.1.1 ≤ u.1.1 + 1 := by
  rcases h with ⟨_, _, hD⟩ | ⟨h1, _⟩
  · rcases hD with h1 | h2 | ⟨h1, h2⟩
    · omega
    · omega
    · rw [h1, h2]; omega
  · rw [h1]; omega

private theorem attachC5All_loopTail_loop_eq_last {N : ℕ} {u : (attachC5All (loopTailGraph N)).V}
    (h : (attachC5All (loopTailGraph N)).Adj u u) : u.1 = Fin.last N := by
  rcases h with ⟨_, _, hD⟩ | ⟨_, h2⟩
  · rcases hD with h1 | h1 | ⟨h1, _⟩
    · omega
    · omega
    · exact h1
  · rcases h2 with h2 | h2 <;> omega

/-- **Theorem 3.6 (`arXiv:2301.13587`, Theorem 3.6)**:
There is no cofibration category structure on `FinSymGraph` whose weak equivalences are the
`\times`-homotopy equivalences. -/
theorem no_cofibrationCategoryStructure_xHomotopyEquiv
    (S : CofibrationCategoryStructure FinSymGraph)
    (hW : S.weakEquivalences = xHomotopyEquivProperty) : False := by
  obtain ⟨Z, i, p, hcof_i, hweq_p, _⟩ := S.factorization (toLoopPoint (completeGraph 2))
  have hweq_p' : IsXHomotopyEquiv p := by
    change xHomotopyEquivProperty p
    rwa [← hW]
  obtain ⟨q, hpq, _⟩ := hweq_p'
  obtain ⟨m, H, hH0, hHm⟩ := hpq.symm
  let x : Z.V := q ()
  have hx_loop : Z.IsLoopedAt x := map_adj q trivial
  let v0 : (completeGraph 2).V := (0 : Fin 2)
  let v1 : (completeGraph 2).V := (1 : Fin 2)
  let walk : Fin (m + 1) → Z.V := fun t ↦ if t.1 % 2 = 0 then H (i v0, t) else H (i v1, t)
  have hwalk0 : walk 0 = i v0 := by
    change (if (0 : Fin (m + 1)).1 % 2 = 0 then H (i v0, (0 : Fin (m + 1)))
      else H (i v1, (0 : Fin (m + 1)))) = i v0
    simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte]
    exact hH0 (i v0)
  have hwalk_last : walk (Fin.last m) = x := by
    dsimp only [walk]
    split_ifs
    · exact hHm (i v0)
    · exact hHm (i v1)
  have hwalk_adj : ∀ (k : ℕ) (hk : k < m),
      Z.Adj (walk ⟨k, by omega⟩) (walk ⟨k + 1, by omega⟩) := by
    intro k hk
    dsimp only [walk]
    by_cases he : k % 2 = 0
    · have ho : (k + 1) % 2 ≠ 0 := by omega
      simp only [he, ho, ↓reduceIte]
      have h01 : (completeGraph 2).Adj v0 v1 :=
        (completeGraph_adj 2 v0 v1).mpr fun h ↦ by
          have hv := congrArg Fin.val h
          simp [v0, v1] at hv
      exact map_adj H ⟨map_adj i h01, ⟨by dsimp; omega, by dsimp; omega⟩⟩
    · have he' : (k + 1) % 2 = 0 := by omega
      simp only [he, he', ↓reduceIte]
      have h10 : (completeGraph 2).Adj v1 v0 :=
        (completeGraph_adj 2 v1 v0).mpr fun h ↦ by
          have hv := congrArg Fin.val h
          simp [v0, v1] at hv
      exact map_adj H ⟨map_adj i h10, ⟨by dsimp; omega, by dsimp; omega⟩⟩
  let N := m + 2
  let D := loopTailGraph N
  let g : completeGraph 2 ⟶ D :=
    { toFun := fun k ↦ ⟨k.1, by omega⟩
      map_rel' := fun {a b} hab ↦ by
        have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
        by_cases ha : a.1 = 0
        · exact Or.inl (by dsimp; omega)
        · exact Or.inr (Or.inl (by dsimp; omega)) }
  let P := pushout i g
  let i' : D ⟶ P := pushoutInr i g
  have hcof_i' : S.cofibrations i' := S.pushout_cofibration (isPushout_pushout i g) hcof_i
  obtain ⟨W, j, q', hcof_j, hweq_q', _⟩ := S.factorization (toLoopPoint P)
  let f : D ⟶ W := i' ≫ j
  have hcof_f : S.cofibrations f := S.cofibrations_comp.comp_mem i' j hcof_i' hcof_j
  have hfq' : f ≫ q' = toLoopPoint D := hom_ext fun _ ↦ rfl
  have _ : S.weakEquivalences.HasTwoOutOfSix := S.twoOutOfSix
  have _ : S.weakEquivalences.HasTwoOutOfThreeProperty :=
    MorphismProperty.HasTwoOutOfSix.hasTwoOutOfThree S.weakEquivalences
  have hweq_fq' : S.weakEquivalences (f ≫ q') := by
    rw [hfq', hW]
    exact isXHomotopyEquiv_toLoopPoint_loopTailGraph N
  have hweq_f : S.weakEquivalences f := S.weakEquivalences.of_postcomp f q' hweq_q' hweq_fq'
  let P' := pushout f (attachC5AllIncl D)
  let j' : attachC5All D ⟶ P' := pushoutInr f (attachC5AllIncl D)
  have hweq_j' : IsXHomotopyEquiv j' := by
    have h := (S.pushout_acyclicCofibration (isPushout_pushout f (attachC5AllIncl D))
      hweq_f hcof_f).1
    rwa [hW] at h
  obtain ⟨r', hj'r', _⟩ := hweq_j'
  have hj'r'_id : j' ≫ r' = 𝟙 (attachC5All D) :=
    eq_id_of_xHomotopic_id_of_isStiff (isStiff_attachC5All D) hj'r'.symm
  let ψ : Z ⟶ attachC5All D :=
    pushoutInl i g ≫ j ≫ pushoutInl f (attachC5AllIncl D) ≫ r'
  have hψ0 : (ψ (i v0)).1.1 = 0 := by
    have hcomp : i ≫ ψ = g ≫ attachC5AllIncl D := by
      calc i ≫ ψ
          = (i ≫ pushoutInl i g) ≫ j ≫ pushoutInl f (attachC5AllIncl D) ≫ r' := by
              simp only [ψ, Category.assoc]
        _ = (g ≫ i') ≫ j ≫ pushoutInl f (attachC5AllIncl D) ≫ r' := by
              rw [pushout_comm i g]
        _ = g ≫ (f ≫ pushoutInl f (attachC5AllIncl D)) ≫ r' := by
              simp only [f, Category.assoc]
        _ = g ≫ (attachC5AllIncl D ≫ j') ≫ r' := by
              rw [pushout_comm f (attachC5AllIncl D)]
        _ = g ≫ attachC5AllIncl D ≫ (j' ≫ r') := by
              simp only [Category.assoc]
        _ = g ≫ attachC5AllIncl D := by
              rw [hj'r'_id, Category.comp_id]
    exact congrArg (fun k : completeGraph 2 ⟶ attachC5All D ↦ (k v0).1.1) hcomp
  have hψx : (ψ x).1 = Fin.last N :=
    attachC5All_loopTail_loop_eq_last (map_adj ψ hx_loop)
  have hbound : ∀ (k : ℕ) (hk : k ≤ m), (ψ (walk ⟨k, by omega⟩)).1.1 ≤ k := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0eq : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0eq, hwalk0, hψ0]
    | succ k ih =>
      intro hk
      have hstep := attachC5All_loopTail_step (map_adj ψ (hwalk_adj k (by omega)))
      have hprev := ih (by omega)
      omega
  have hm_le := hbound m le_rfl
  have hlast_eq : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hlast_eq, hwalk_last, hψx] at hm_le
  simp only [Fin.val_last, N] at hm_le
  omega

end FinSymGraph

end Papers.arxiv_2301_13587
