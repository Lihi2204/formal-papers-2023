module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, Miroslav Husek, Jiri Rosicky,
   Walter Tholen, "Smallness in Topology", arXiv:2302.00050 (arXiv:2302.00050v1),
   https://arxiv.org/abs/2302.00050v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.PartitionCalculus
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.WithTopology
public import Papers.arxiv_2302_00050.Defs
public import Papers.arxiv_2302_00050.ReflectiveSubcat
public import Papers.arxiv_2302_00050.SmoothnessTop

import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Bases
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Smallness in `Top₀`

This module formalizes Section 5 (together with the `Top0Cat` part of Corollary 3.6) of
Adámek–Hušek–Rosický–Tholen, *Smallness in Topology* (`arXiv:2302.00050v1`), under standard Lean
axioms:

1. **Directed colimit closure of `Top₀` under embeddings** (`main.tex:672`): directed colimits of
   embeddings of `T₀` spaces in `TopCat.{u}` remain `T₀`, and serve as colimits in `Top0Cat.{u}`
   whose legs are embeddings.
2. **Theorem 5.1 (, `main.tex:675-738`)**: in `Top0Cat.{u}`, an object is finitely
   generated (equivalently, finitely small) with respect to embeddings if and only if its
   underlying set is finite, proved via explicit open-chain (`WithLowerSet (WithTop ℕ)`) and
   closed-chain (`ClosedChainPt`) obstructions together with the Ramsey trichotomy on the
   specialization order (`Set.exists_strictMono_tuple_color`).
3. **Example 5.2 (, `main.tex:743-770`) and Corollary 5.3 (,
   `main.tex:774-779`)**: construction of the explicit `ω`-chain of `T₀` topologies `τ_n` on
   `ULift.{u} (Bool × Option ℕ)` connected by identities whose colimit in `TopCat.{u}` has an
   indiscrete two-point subspace `{x_∞, y_∞}`, showing that only the empty space is finitely
   generated (or finitely small with respect to monomorphisms) in `Top0Cat.{u}`.

## Main declarations

- `Papers.arxiv_2302_00050.isTop0_colimit_of_directed_embeddings`: `Top0Cat.{u}` is closed in
  `TopCat.{u}` under directed colimits of embeddings.
- `Papers.arxiv_2302_00050.isFinitelyGeneratedWRT_embeddings_top0Cat_iff`,
  `Papers.arxiv_2302_00050.isFinitelySmallWRT_embeddings_top0Cat_iff`: **Theorem 5.1**.
- `Papers.arxiv_2302_00050.top0ExampleCarrier`,
  `Papers.arxiv_2302_00050.top0ExampleBasis`,
  `Papers.arxiv_2302_00050.top0ExampleTop`,
  `Papers.arxiv_2302_00050.top0ExampleChain`,
  `Papers.arxiv_2302_00050.top0ExampleColimitTop`,
  `Papers.arxiv_2302_00050.inseparable_top0ExampleColimit_infty`: **Example 5.2**.
- `Papers.arxiv_2302_00050.isFinitelyGeneratedObj_top0Cat_iff`,
  `Papers.arxiv_2302_00050.isFinitelySmallWRT_monomorphisms_top0Cat_iff`,
  `Papers.arxiv_2302_00050.top0Cat_isFinitelyGeneratedObj_iff_isFinitelySmallWRT`:
  **Corollary 5.3** and the `Top0Cat.{u}` case of **Corollary 3.6**.

## Source correspondence

- `arXiv:2302.00050v1`, Section 5 opening (`main.tex:672`):
  `isTop0_colimit_of_directed_embeddings`.
- `arXiv:2302.00050v1`, Theorem 5.1 (, `main.tex:675-738`):
  `isFinitelyGeneratedWRT_embeddings_top0Cat_iff`, `isFinitelySmallWRT_embeddings_top0Cat_iff`.
- `arXiv:2302.00050v1`, Example 5.2 (, `main.tex:743-770`):
  `top0ExampleCarrier`, `top0ExampleBasis`, `top0ExampleTop`, `top0ExampleChain`,
  `top0ExampleColimitCocone`, `top0ExampleColimitTop`,
  `inseparable_top0ExampleColimit_infty`.
- `arXiv:2302.00050v1`, Corollary 5.3 (, `main.tex:774-779`) & Corollary 3.6:
  `isFinitelyGeneratedObj_top0Cat_iff`,
  `isFinitelySmallWRT_monomorphisms_top0Cat_iff`,
  `top0Cat_isFinitelyGeneratedObj_iff_isFinitelySmallWRT`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00050

open CategoryTheory Limits Topology TopologicalSpace

universe u

section Top0Proofs

private theorem isOpen_of_eq_top0 {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hV : IsOpen V) (hUV : U = V) : IsOpen U := hUV ▸ hV

private noncomputable def isInitialTop0_of_isEmpty {X : Top0Cat.{u}} (hX : IsEmpty X.obj) :
    IsInitial X where
  desc _ := ObjectProperty.homMk (TopCat.ofHom ⟨hX.elim, continuous_iff_continuousAt.mpr hX.elim⟩)
  fac _ j := j.as.elim
  uniq _ _ _ := isTop0.hom_ext <| TopCat.ext fun x ↦ hX.elim x

private noncomputable def topCatIsColimitOfFilteredTop0 {J : Type u} [SmallCategory J]
    [IsFiltered J] {F : J ⥤ TopCat.{u}} (c : Cocone F)
    (hsurj : ∀ x : c.pt, ∃ j y, x = c.ι.app j y)
    (hinj : ∀ j x y, c.ι.app j x = c.ι.app j y → ∃ (k : J) (f : j ⟶ k), F.map f x = F.map f y)
    (hopen : ∀ U : Set c.pt, (∀ j, IsOpen (c.ι.app j ⁻¹' U)) → IsOpen U) :
    IsColimit c := by
  let hc_type : IsColimit ((forget TopCat).mapCocone c) :=
    Types.FilteredColimit.isColimitOf' _ ((forget TopCat).mapCocone c) hsurj hinj
  refine
    { desc := fun s ↦ TopCat.ofHom ⟨hc_type.desc ((forget TopCat).mapCocone s), ?_⟩
      fac := fun s j ↦ TopCat.ext fun x ↦ congr($(hc_type.fac ((forget TopCat).mapCocone s) j) x)
      uniq := fun s m hm ↦ TopCat.ext fun x ↦ congr($(hc_type.uniq ((forget TopCat).mapCocone s)
        ((forget TopCat).map m) fun j ↦ by
          rw [Functor.mapCocone_ι_app, ← (forget TopCat).map_comp, hm j]; rfl) x) }
  refine continuous_def.mpr fun V hV ↦ hopen _ fun j ↦ ?_
  have hfac : ∀ x, hc_type.desc ((forget TopCat).mapCocone s) (c.ι.app j x) = s.ι.app j x :=
    fun x ↦ congr($(hc_type.fac ((forget TopCat).mapCocone s) j) x)
  exact isOpen_of_eq_top0 ((s.ι.app j).hom.continuous.isOpen_preimage V hV)
    (Set.ext fun x ↦ by simp [← hfac x])

private noncomputable def topCatOfIsColimitOfFilteredTop0 {J : Type u} [SmallCategory J]
    [IsFiltered J] {F : J ⥤ TopCat.{u}} {Y : Type u} [TopologicalSpace Y]
    (ι : ∀ j : J, F.obj j ⟶ TopCat.of Y)
    (hnat : ∀ {i j : J} (u : i ⟶ j), F.map u ≫ ι j = ι i)
    (hsurj : ∀ x : Y, ∃ j y, x = ι j y)
    (hinj : ∀ j x y, ι j x = ι j y → ∃ (k : J) (f : j ⟶ k), F.map f x = F.map f y)
    (hopen : ∀ U : Set Y, (∀ j, IsOpen (ι j ⁻¹' U)) → IsOpen U) :
    IsColimit
      ({ pt := TopCat.of Y
         ι :=
           { app := ι
             naturality := fun _ _ u ↦ (hnat u).trans (Category.comp_id _).symm } } :
        Cocone F) :=
  topCatIsColimitOfFilteredTop0 _ hsurj hinj fun U hU ↦ hopen U hU

private local instance instLinearOrderULiftNatTop0 : LinearOrder (ULift.{u} ℕ) :=
  LinearOrder.lift' ULift.down ULift.down_injective

private local instance instWellFoundedLTULiftNatTop0 : WellFoundedLT (ULift.{u} ℕ) :=
  StrictMono.wellFoundedLT (f := ULift.down) fun _ _ h ↦ h

private local instance instNoMaxOrderULiftNatTop0 : NoMaxOrder (ULift.{u} ℕ) :=
  ⟨fun a ↦ ⟨ULift.up (a.down + 1), by change a.down < a.down + 1; exact Nat.lt_succ_self _⟩⟩

private theorem uliftNat_not_isSuccLimit_top0 (m : ULift.{u} ℕ) : ¬ Order.IsSuccLimit m := by
  rw [Order.not_isSuccLimit_iff]
  rcases Nat.eq_zero_or_pos m.down with hm0 | hpos
  · exact Or.inl fun b _ ↦ show m.down ≤ b.down by omega
  · refine Or.inr (by
      rw [Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]; push Not
      refine ⟨⟨m.down - 1⟩, show m.down - 1 < m.down by omega, Set.ext fun x ↦ ?_⟩
      simp only [Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨h₁, h₂⟩ ↦ by change m.down - 1 < x.down at h₁; change x.down < m.down at h₂; omega)

private local instance instIsWellOrderContinuousULiftNatTop0 {C : Type*} [Category* C]
    (D : ULift.{u} ℕ ⥤ C) : D.IsWellOrderContinuous :=
  ⟨fun m hm ↦ (uliftNat_not_isSuccLimit_top0 m hm).elim⟩

private theorem exists_common_stage_pair_top0 {I : Type u} [PartialOrder I] [IsDirected I (· ≤ ·)]
    {D : I ⥤ Top0Cat.{u}} {c : Cocone (D ⋙ isTop0.{u}.ι)} (hc : IsColimit c) (z₁ z₂ : c.pt) :
    ∃ (k : I) (x₁ x₂ : (D.obj k).obj), c.ι.app k x₁ = z₁ ∧ c.ι.app k x₂ = z₂ := by
  have hc_type : IsColimit ((forget TopCat).mapCocone c) :=
    isColimitOfPreserves (forget TopCat) hc
  obtain ⟨i₁, a₁, rfl⟩ := Types.jointly_surjective_of_isColimit hc_type z₁
  obtain ⟨i₂, a₂, rfl⟩ := Types.jointly_surjective_of_isColimit hc_type z₂
  obtain ⟨k, hi₁, hi₂⟩ := exists_ge_ge i₁ i₂
  exact ⟨k, (D.map (homOfLE hi₁)).hom a₁, (D.map (homOfLE hi₂)).hom a₂,
    congr($(c.w (homOfLE hi₁)) a₁), congr($(c.w (homOfLE hi₂)) a₂)⟩

/-! ### Section 5a: Directed Colimit Closure of `Top₀` Under Embeddings -/

/-- `Top0Cat.{u}` (`isTop0`) is closed in `TopCat.{u}` under colimits of directed diagrams of
embeddings (`arXiv:2302.00050v1`, Section 5, `main.tex:672`). -/
theorem isTop0_colimit_of_directed_embeddings (I : Type u) [PartialOrder I]
    [IsDirected I (· ≤ ·)] (D : I ⥤ Top0Cat.{u})
    (hD : DiagramIn (subcatEmbeddings isTop0.{u}) D) (c : Cocone (D ⋙ isTop0.{u}.ι))
    (hc : IsColimit c) : isTop0.{u} c.pt := by
  have hD_top : DiagramIn TopCat.isEmbedding (D ⋙ isTop0.{u}.ι) :=
    diagramIn_iff.mpr fun _ _ u ↦ (TopCat.isEmbedding_iff _).mpr <|
      subcatEmbeddings_iff.mp (diagramIn_iff.mp hD u)
  have hEmb : ∀ k : I, Topology.IsEmbedding (c.ι.app k) :=
    fun k ↦ isEmbedding_colimit_ι_of_directed hD_top hc k
  rw [isTop0_iff, t0Space_iff_exists_isOpen_xor_mem]
  intro z₁ z₂ hz
  obtain ⟨k, x₁, x₂, rfl, rfl⟩ := exists_common_stage_pair_top0 hc z₁ z₂
  obtain ⟨V, hV_open, hxor⟩ :=
    (t0Space_iff_exists_isOpen_xor_mem (D.obj k).obj).mp inferInstance fun h ↦ hz (congrArg _ h)
  obtain ⟨U, hU_open, hU_pre⟩ := (hEmb k).isInducing.isOpen_iff.mp hV_open
  refine ⟨U, hU_open, ?_⟩
  have hmem : ∀ x : (D.obj k).obj, c.ι.app k x ∈ U ↔ x ∈ V := fun x ↦ by
    change x ∈ c.ι.app k ⁻¹' U ↔ x ∈ V; rw [hU_pre]
  rcases hxor with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨(hmem x₁).mpr h₁, fun hx₂ ↦ h₂ ((hmem x₂).mp hx₂)⟩
  · exact Or.inr ⟨(hmem x₂).mpr h₁, fun hx₁ ↦ h₂ ((hmem x₁).mp hx₁)⟩

private noncomputable def isColimitLiftTop0Cocone {I : Type*} [Category* I]
    (D : I ⥤ Top0Cat.{u}) {c : Cocone (D ⋙ isTop0.{u}.ι)} (hc : IsColimit c)
    (hcT0 : isTop0.{u} c.pt) :
    IsColimit
      ({ pt := ⟨c.pt, hcT0⟩
         ι :=
           { app := fun i ↦ ObjectProperty.homMk (c.ι.app i)
             naturality := fun _ _ u ↦ isTop0.hom_ext (c.w u) } } : Cocone D) where
  desc s := ObjectProperty.homMk (hc.desc (isTop0.ι.mapCocone s))
  fac s i := isTop0.hom_ext (hc.fac (isTop0.ι.mapCocone s) i)
  uniq s m hm := isTop0.hom_ext <| hc.uniq (isTop0.ι.mapCocone s) m.hom fun i ↦
    congrArg InducedCategory.Hom.hom (hm i)

private noncomputable def isColimitMapTop0CoconeOfDirectedEmbeddings {I : Type u} [PartialOrder I]
    [IsDirected I (· ≤ ·)] (D : I ⥤ Top0Cat.{u})
    (hD : DiagramIn (subcatEmbeddings isTop0.{u}) D) {c : Cocone D} (hc : IsColimit c) :
    IsColimit (isTop0.{u}.ι.mapCocone c) := by
  let c₀ := colimit.cocone (D ⋙ isTop0.{u}.ι)
  let hc₀ := colimit.isColimit (D ⋙ isTop0.{u}.ι)
  let hc₀' := isColimitLiftTop0Cocone D hc₀ (isTop0_colimit_of_directed_embeddings I D hD c₀ hc₀)
  let e := hc₀'.coconePointUniqueUpToIso hc
  refine IsColimit.ofIsoColimit hc₀ (Cocone.ext (isTop0.{u}.ι.mapIso e) fun i ↦ ?_)
  exact congrArg InducedCategory.Hom.hom (hc₀'.comp_coconePointUniqueUpToIso_hom hc i)

/-! ### Section 5b: Theorem 5.1 — Open and Closed Chain Obstructions & Ramsey Trichotomy -/

private def lowerWithTopNatType : Type u := ULift.{u} (Topology.WithLowerSet (WithTop ℕ))

private local instance instTopologicalSpaceLowerWithTopNat :
    TopologicalSpace lowerWithTopNatType.{u} :=
  inferInstanceAs (TopologicalSpace (ULift.{u} (Topology.WithLowerSet (WithTop ℕ))))

private theorem t0Space_lowerWithTopNat : T0Space lowerWithTopNatType.{u} := by
  have hT0base : T0Space (Topology.WithLowerSet (WithTop ℕ)) :=
    (t0Space_iff_inseparable _).mpr fun x y h ↦
      Topology.WithLowerSet.ofLowerSet_inj.mp <|
        le_antisymm
          ((Topology.WithLowerSet.ofLowerSet_le_iff (a := x) (b := y)).mpr
            (Topology.IsLowerSet.specializes_iff_le.mp h.specializes))
          ((Topology.WithLowerSet.ofLowerSet_le_iff (a := y) (b := x)).mpr
            (Topology.IsLowerSet.specializes_iff_le.mp h.specializes'))
  exact inferInstanceAs (T0Space (ULift.{u} (Topology.WithLowerSet (WithTop ℕ))))

private def lowerWithTopNatPt (a : WithTop ℕ) : lowerWithTopNatType.{u} :=
  ULift.up (Topology.WithLowerSet.toLowerSet a)

private def lowerWithTopNatStageSet (n : ℕ) : Set lowerWithTopNatType.{u} :=
  { z | Topology.WithLowerSet.ofLowerSet z.down ≤ (n : WithTop ℕ) ∨
    Topology.WithLowerSet.ofLowerSet z.down = ⊤ }

private theorem lowerWithTopNatStageSet_mono : Monotone (lowerWithTopNatStageSet.{u}) := by
  rintro _ _ hmn z (hle | htop)
  · exact Or.inl (hle.trans (WithTop.coe_le_coe.mpr hmn))
  · exact Or.inr htop

private theorem isOpen_lowerWithTopNat_iff {W : Set lowerWithTopNatType.{u}} :
    IsOpen W ↔ IsLowerSet { a : WithTop ℕ | lowerWithTopNatPt a ∈ W } := by
  have hpre : (ULift.down : lowerWithTopNatType.{u} → Topology.WithLowerSet (WithTop ℕ)) ⁻¹'
      (Topology.WithLowerSet.ofLowerSet ⁻¹' { a : WithTop ℕ | lowerWithTopNatPt a ∈ W }) = W := by
    ext ⟨z⟩; rfl
  refine ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩
  · have hinj_pre : IsOpen ((ULift.down : lowerWithTopNatType.{u} → _) ⁻¹'
        (Topology.WithLowerSet.ofLowerSet ⁻¹' { a : WithTop ℕ | lowerWithTopNatPt a ∈ W })) :=
      hpre ▸ hW
    have hopen := (Homeomorph.ulift.{u, 0}
      (X := Topology.WithLowerSet (WithTop ℕ))).isOpen_preimage.mp hinj_pre
    have hlow : IsLowerSet ((Topology.WithLowerSet.ofLowerSet ⁻¹'
        { a : WithTop ℕ | lowerWithTopNatPt a ∈ W }) :
        Set (Topology.WithLowerSet (WithTop ℕ))) :=
      Topology.IsLowerSet.isOpen_iff_isLowerSet.mp hopen
    intro a b hba haW
    exact hlow (Topology.WithLowerSet.toLowerSet_le_iff.mpr hba) haW
  · have hlow : IsLowerSet ((Topology.WithLowerSet.ofLowerSet ⁻¹'
        { a : WithTop ℕ | lowerWithTopNatPt a ∈ W }) :
        Set (Topology.WithLowerSet (WithTop ℕ))) := fun _ _ hba haW ↦
      hW (Topology.WithLowerSet.ofLowerSet_le_iff.mpr hba) haW
    have hopen : IsOpen (Topology.WithLowerSet.ofLowerSet ⁻¹'
        { a : WithTop ℕ | lowerWithTopNatPt a ∈ W }) :=
      Topology.IsLowerSet.isOpen_iff_isLowerSet.mpr hlow
    exact hpre ▸ hopen.preimage
      (Homeomorph.ulift.{u, 0} (X := Topology.WithLowerSet (WithTop ℕ))).continuous

private def lowerWithTopNatChain : ULift.{u} ℕ ⥤ Top0Cat.{u} where
  obj n := ⟨TopCat.of (lowerWithTopNatStageSet.{u} n.down),
    isTop0_iff.mpr (have := t0Space_lowerWithTopNat.{u}; inferInstance)⟩
  map {_ _} hmn := ObjectProperty.homMk <| TopCat.ofHom
    ⟨Set.inclusion (lowerWithTopNatStageSet_mono (ULift.down_le.mpr (leOfHom hmn))),
      continuous_inclusion _⟩
  map_id _ := isTop0.hom_ext <| TopCat.ext fun _ ↦ rfl
  map_comp _ _ := isTop0.hom_ext <| TopCat.ext fun _ ↦ rfl

private theorem diagramIn_lowerWithTopNatChain :
    DiagramIn (subcatEmbeddings isTop0.{u}) lowerWithTopNatChain.{u} :=
  diagramIn_iff.mpr fun _ _ hmn ↦ subcatEmbeddings_iff.mpr
    (Topology.IsEmbedding.inclusion (lowerWithTopNatStageSet_mono
      (ULift.down_le.mpr (leOfHom hmn))))

private def lowerWithTopNatCocone : Cocone (lowerWithTopNatChain.{u} ⋙ isTop0.{u}.ι) where
  pt := TopCat.of lowerWithTopNatType.{u}
  ι :=
    { app := fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl }

private noncomputable def isColimitLowerWithTopNatCocone :
    IsColimit lowerWithTopNatCocone.{u} := by
  refine IsColimit.ofIsoColimit
    (topCatOfIsColimitOfFilteredTop0 (F := lowerWithTopNatChain.{u} ⋙ isTop0.{u}.ι)
      (Y := lowerWithTopNatType.{u})
      (fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (fun _ ↦ TopCat.ext fun _ ↦ rfl) ?_
      (fun m _ _ hxy ↦ ⟨m, 𝟙 m, Subtype.ext hxy⟩) ?_)
    (Cocone.ext (Iso.refl _) fun _ ↦ rfl)
  · rintro ⟨a⟩
    cases h : Topology.WithLowerSet.ofLowerSet a with
    | top => exact ⟨⟨0⟩, ⟨⟨a⟩, Or.inr h⟩, rfl⟩
    | coe k => exact ⟨⟨k⟩, ⟨⟨a⟩, Or.inl (h ▸ le_rfl)⟩, rfl⟩
  · intro W hW
    rw [isOpen_lowerWithTopNat_iff]
    intro a b hba haW
    cases a with
    | top =>
      cases b with
      | top => exact haW
      | coe k =>
        have hk_open := hW ⟨k⟩
        change @IsOpen (lowerWithTopNatStageSet.{u} k) instTopologicalSpaceSubtype
          (Subtype.val ⁻¹' W) at hk_open
        rw [isOpen_induced_iff] at hk_open
        obtain ⟨Vk, hVk_open, hVk_pre⟩ := hk_open
        have htop_Vk : lowerWithTopNatPt (⊤ : WithTop ℕ) ∈ Vk := by
          have hmem : (⟨lowerWithTopNatPt (⊤ : WithTop ℕ), Or.inr rfl⟩ :
              lowerWithTopNatStageSet.{u} k) ∈ Subtype.val ⁻¹' W := haW
          exact (Set.ext_iff.mp hVk_pre ⟨lowerWithTopNatPt (⊤ : WithTop ℕ), Or.inr rfl⟩).mpr hmem
        have hk_Vk : lowerWithTopNatPt (k : WithTop ℕ) ∈ Vk :=
          (isOpen_lowerWithTopNat_iff.mp hVk_open) le_top htop_Vk
        exact (Set.ext_iff.mp hVk_pre ⟨lowerWithTopNatPt (k : WithTop ℕ), Or.inl le_rfl⟩).mp hk_Vk
    | coe m =>
      have hb_le : b ≤ (m : WithTop ℕ) := hba
      have hm_open := hW ⟨m⟩
      change @IsOpen (lowerWithTopNatStageSet.{u} m) instTopologicalSpaceSubtype
        (Subtype.val ⁻¹' W) at hm_open
      rw [isOpen_induced_iff] at hm_open
      obtain ⟨V, hV_open, hV_pre⟩ := hm_open
      have hm_V : lowerWithTopNatPt (m : WithTop ℕ) ∈ V := by
        have hmem : (⟨lowerWithTopNatPt (m : WithTop ℕ), Or.inl le_rfl⟩ :
            lowerWithTopNatStageSet.{u} m) ∈ Subtype.val ⁻¹' W := haW
        exact (Set.ext_iff.mp hV_pre ⟨lowerWithTopNatPt (m : WithTop ℕ), Or.inl le_rfl⟩).mpr hmem
      have hb_V : lowerWithTopNatPt b ∈ V :=
        (isOpen_lowerWithTopNat_iff.mp hV_open) hb_le hm_V
      exact (Set.ext_iff.mp hV_pre ⟨lowerWithTopNatPt b, Or.inl hb_le⟩).mp hb_V

private theorem not_isFinitelySmallWRT_embeddings_of_strictMono_open {X : Top0Cat.{u}}
    {U : ℕ → Set X.obj} (hUmono : StrictMono U) (hUopen : ∀ n, IsOpen (U n)) :
    ¬ IsFinitelySmallWRT.{u} (subcatEmbeddings isTop0.{u}) X := by
  classical
  intro hSmall
  let fFun : X.obj → lowerWithTopNatType.{u} := fun x ↦
    if hx : ∃ n, x ∈ U n then lowerWithTopNatPt (Nat.find hx : WithTop ℕ)
    else lowerWithTopNatPt ⊤
  have hf_cont : Continuous fFun := by
    rw [continuous_def]
    intro W hW
    have hW_low := isOpen_lowerWithTopNat_iff.mp hW
    by_cases htop : lowerWithTopNatPt (⊤ : WithTop ℕ) ∈ W
    · refine isOpen_of_eq_top0 isOpen_univ (Set.ext fun x ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, fFun]
      split_ifs
      · exact hW_low le_top htop
      · exact htop
    · by_cases hex : ∃ n : ℕ, lowerWithTopNatPt (n : WithTop ℕ) ∈ W
      · let S : Set ℕ := { n : ℕ | lowerWithTopNatPt (n : WithTop ℕ) ∈ W }
        have hS_down : ∀ m n : ℕ, m ≤ n → n ∈ S → m ∈ S := fun m n hmn hn ↦
          hW_low (WithTop.coe_le_coe.mpr hmn) hn
        by_cases hall : ∀ n : ℕ, n ∈ S
        · refine isOpen_of_eq_top0 (isOpen_iUnion hUopen) (Set.ext fun x ↦ ?_)
          simp only [Set.mem_preimage, Set.mem_iUnion, fFun]
          refine ⟨fun hx ↦ ?_, fun ⟨n, hxn⟩ ↦ by
            have hex' : ∃ k, x ∈ U k := ⟨n, hxn⟩
            simp only [hex', ↓reduceDIte]; exact hall (Nat.find hex')⟩
          by_cases hxU : ∃ n, x ∈ U n
          · exact hxU
          · simp only [hxU, ↓reduceDIte] at hx; exact (htop hx).elim
        · push Not at hall
          let N : ℕ := Nat.find hall
          have hN_not : N ∉ S := Nat.find_spec hall
          have hN_pos : 0 < N := by
            by_contra h0
            obtain ⟨n0, hn0⟩ := hex
            exact hN_not (Nat.eq_zero_of_not_pos h0 ▸ hS_down 0 n0 (Nat.zero_le n0) hn0)
          let k : ℕ := N - 1
          have hk_mem : k ∈ S := by
            by_contra hk_not
            exact Nat.find_min hall (show k < N by omega) hk_not
          have hmem_iff : ∀ n : ℕ, n ∈ S ↔ n ≤ k := fun n ↦
            ⟨fun hn ↦ by
              by_contra hlt
              exact hN_not (hS_down N n (by omega) hn),
            fun hn ↦ hS_down n k hn hk_mem⟩
          refine isOpen_of_eq_top0 (hUopen k) (Set.ext fun x ↦ ?_)
          simp only [Set.mem_preimage, fFun]
          constructor
          · intro hx
            by_cases hxU : ∃ n, x ∈ U n
            · simp only [hxU, ↓reduceDIte] at hx
              exact hUmono.monotone ((hmem_iff _).mp hx) (Nat.find_spec hxU)
            · simp only [hxU, ↓reduceDIte] at hx; exact (htop hx).elim
          · intro hxk
            have hxU : ∃ n, x ∈ U n := ⟨k, hxk⟩
            simp only [hxU, ↓reduceDIte]
            exact (hmem_iff _).mpr (Nat.find_min' hxU hxk)
      · push Not at hex
        refine isOpen_of_eq_top0 isOpen_empty (Set.ext fun x ↦ ?_)
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, fFun]
        split_ifs
        · exact hex _
        · exact htop
  let YObj : Top0Cat.{u} :=
    ⟨TopCat.of lowerWithTopNatType.{u}, isTop0_iff.mpr t0Space_lowerWithTopNat⟩
  let cTop0 : Cocone lowerWithTopNatChain.{u} :=
    { pt := YObj
      ι :=
        { app := fun i ↦ ObjectProperty.homMk (lowerWithTopNatCocone.{u}.ι.app i)
          naturality := fun _ _ _ ↦ isTop0.hom_ext <| TopCat.ext fun _ ↦ rfl } }
  have hcTop0 : IsColimit cTop0 :=
    isColimitLiftTop0Cocone lowerWithTopNatChain.{u} isColimitLowerWithTopNatCocone.{u}
      (isTop0_iff.mpr t0Space_lowerWithTopNat)
  let f : X ⟶ YObj := ObjectProperty.homMk (TopCat.ofHom ⟨fFun, hf_cont⟩)
  obtain ⟨n, g, hg⟩ :=
    (isFinitelySmallWRT_iff.mp hSmall (ULift.{u} ℕ) lowerWithTopNatChain.{u}
      diagramIn_lowerWithTopNatChain.{u} cTop0 hcTop0).exists_hom f
  obtain ⟨x, hx₂, hx₁⟩ := Set.exists_of_ssubset (hUmono (Nat.lt_succ_self (n.down + 1)))
  have hex : ∃ m, x ∈ U m := ⟨n.down + 2, hx₂⟩
  have hfind_ge : n.down + 2 ≤ Nat.find hex := by
    by_contra hlt
    exact hx₁ (hUmono.monotone (by omega : Nat.find hex ≤ n.down + 1) (Nat.find_spec hex))
  have hfind_eq : Nat.find hex = n.down + 2 := le_antisymm (Nat.find_min' hex hx₂) hfind_ge
  have hfg : fFun x = (g.hom x).1 := (congr(($hg).hom x)).symm
  have hmem : fFun x ∈ lowerWithTopNatStageSet.{u} n.down := hfg ▸ (g.hom x).2
  have hval : lowerWithTopNatPt (Nat.find hex : WithTop ℕ) = fFun x := by
    simp only [fFun, hex, ↓reduceDIte]
  rw [← hval, hfind_eq] at hmem
  rcases hmem with hle | htop_eq
  · have hnat : n.down + 2 ≤ n.down := WithTop.coe_le_coe.mp hle
    omega
  · exact WithTop.coe_ne_top htop_eq

private inductive ClosedChainPt : Type u
  | leaf : ℕ → ClosedChainPt
  | node : ℕ → ClosedChainPt
  | lim : ClosedChainPt
  deriving DecidableEq

private def isOpenClosedChain (W : Set ClosedChainPt.{u}) : Prop :=
  (∀ m : ℕ, ClosedChainPt.node m ∈ W →
      ClosedChainPt.node (m + 1) ∈ W ∧ ClosedChainPt.lim ∈ W) ∧
    (∀ k : ℕ, ClosedChainPt.leaf k ∈ W → ClosedChainPt.node k ∈ W) ∧
    (ClosedChainPt.lim ∈ W → {k : ℕ | ClosedChainPt.leaf k ∉ W}.Finite)

private local instance instTopologicalSpaceClosedChainPt :
    TopologicalSpace ClosedChainPt.{u} where
  IsOpen := isOpenClosedChain.{u}
  isOpen_univ := ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ trivial, fun _ ↦ by simp⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun m ⟨hmU, hmV⟩ ↦ ⟨⟨(hU.1 m hmU).1, (hV.1 m hmV).1⟩,
        ⟨(hU.1 m hmU).2, (hV.1 m hmV).2⟩⟩,
      fun k ⟨hkU, hkV⟩ ↦ ⟨hU.2.1 k hkU, hV.2.1 k hkV⟩, fun ⟨hlU, hlV⟩ ↦ ?_⟩
    exact ((hU.2.2 hlU).union (hV.2.2 hlV)).subset fun k hk ↦
      not_and_or.mp (show ¬ (ClosedChainPt.leaf k ∈ U ∧ ClosedChainPt.leaf k ∈ V) from hk)
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_, ?_⟩
    · rintro m ⟨U, hUS, hmU⟩
      exact ⟨⟨U, hUS, (hS U hUS).1 m hmU |>.1⟩, ⟨U, hUS, (hS U hUS).1 m hmU |>.2⟩⟩
    · rintro k ⟨U, hUS, hkU⟩
      exact ⟨U, hUS, (hS U hUS).2.1 k hkU⟩
    · rintro ⟨U, hUS, hlU⟩
      exact ((hS U hUS).2.2 hlU).subset fun k hk hkU ↦ hk ⟨U, hUS, hkU⟩

private theorem isOpen_closedChain_iff {W : Set ClosedChainPt.{u}} :
    IsOpen W ↔ isOpenClosedChain.{u} W :=
  Iff.rfl

private theorem closedChain_ge_mem {W : Set ClosedChainPt.{u}} (hW : IsOpen W) {m n : ℕ}
    (hmn : m ≤ n) (hm : ClosedChainPt.node m ∈ W) : ClosedChainPt.node n ∈ W := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact hm
  | succ k ih => exact ((isOpen_closedChain_iff.mp hW).1 (m + k) (ih (by omega))).1

private theorem t0Space_closedChainPt : T0Space ClosedChainPt.{u} := by
  rw [t0Space_iff_exists_isOpen_xor_mem]
  let U_above : ℕ → ℕ → Set ClosedChainPt.{u} := fun m k ↦
    {p | p = .lim ∨ (∃ j, max m k < j ∧ p = .leaf j) ∨ (∃ r, m ≤ r ∧ p = .node r)}
  have hU_open : ∀ m k : ℕ, IsOpen (U_above m k) := by
    intro m k
    refine isOpen_closedChain_iff.mpr ⟨?_, ?_, ?_⟩
    · rintro r (h | ⟨j, _, hj⟩ | ⟨s, hms, hs⟩)
      · cases h
      · cases hj
      · cases hs; exact ⟨Or.inr (Or.inr ⟨r + 1, by omega, rfl⟩), Or.inl rfl⟩
    · rintro j (h | ⟨j', hj', hj⟩ | ⟨s, _, hs⟩)
      · cases h
      · cases hj; exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)
      · cases hs
    · intro _
      refine (Set.finite_le_nat (max m k)).subset fun j hj ↦ ?_
      by_contra hlt
      exact hj (Or.inr (Or.inl ⟨j, Nat.lt_of_not_le hlt, rfl⟩))
  intro x y hxy
  rcases x with k | m | _
  · rcases y with k' | m' | _
    · rcases lt_or_gt_of_ne (fun h ↦ hxy (congrArg ClosedChainPt.leaf h)) with hlt | hgt
      · refine ⟨U_above k k, hU_open k k, Or.inr ⟨Or.inr (Or.inl ⟨k', by omega, rfl⟩), ?_⟩⟩
        rintro (h | ⟨j, hj, h⟩ | ⟨r, _, h⟩) <;> cases h; omega
      · refine ⟨U_above k' k', hU_open k' k', Or.inl ⟨Or.inr (Or.inl ⟨k, by omega, rfl⟩), ?_⟩⟩
        rintro (h | ⟨j, hj, h⟩ | ⟨r, _, h⟩) <;> cases h; omega
    · refine ⟨U_above m' k, hU_open m' k, Or.inr ⟨Or.inr (Or.inr ⟨m', le_rfl, rfl⟩), ?_⟩⟩
      rintro (h | ⟨j, hj, h⟩ | ⟨r, _, h⟩) <;> cases h; omega
    · refine ⟨U_above k k, hU_open k k, Or.inr ⟨Or.inl rfl, ?_⟩⟩
      rintro (h | ⟨j, hj, h⟩ | ⟨r, _, h⟩) <;> cases h; omega
  · rcases y with k' | m' | _
    · refine ⟨U_above m k', hU_open m k', Or.inl ⟨Or.inr (Or.inr ⟨m, le_rfl, rfl⟩), ?_⟩⟩
      rintro (h | ⟨j, hj, h⟩ | ⟨r, _, h⟩) <;> cases h; omega
    · rcases lt_or_gt_of_ne (fun h ↦ hxy (congrArg ClosedChainPt.node h)) with hlt | hgt
      · refine ⟨U_above m' m', hU_open m' m', Or.inr ⟨Or.inr (Or.inr ⟨m', le_rfl, rfl⟩), ?_⟩⟩
        rintro (h | ⟨j, _, h⟩ | ⟨r, hr, h⟩) <;> cases h; omega
      · refine ⟨U_above m m, hU_open m m, Or.inl ⟨Or.inr (Or.inr ⟨m, le_rfl, rfl⟩), ?_⟩⟩
        rintro (h | ⟨j, _, h⟩ | ⟨r, hr, h⟩) <;> cases h; omega
    · refine ⟨U_above (m + 1) (m + 1), hU_open (m + 1) (m + 1), Or.inr ⟨Or.inl rfl, ?_⟩⟩
      rintro (h | ⟨j, _, h⟩ | ⟨r, hr, h⟩) <;> cases h; omega
  · rcases y with k' | m' | _
    · refine ⟨U_above k' k', hU_open k' k', Or.inl ⟨Or.inl rfl, ?_⟩⟩
      rintro (h | ⟨j, hj, h⟩ | ⟨r, _, h⟩) <;> cases h; omega
    · refine ⟨U_above (m' + 1) (m' + 1), hU_open (m' + 1) (m' + 1), Or.inl ⟨Or.inl rfl, ?_⟩⟩
      rintro (h | ⟨j, _, h⟩ | ⟨r, hr, h⟩) <;> cases h; omega
    · exact (hxy rfl).elim

private def closedChainStageSet (n : ℕ) : Set ClosedChainPt.{u} :=
  {p | p = .lim ∨ (∃ k : ℕ, p = .leaf k) ∨ ∃ m : ℕ, m < n ∧ p = .node m}

private theorem closedChainStageSet_mono : Monotone (closedChainStageSet.{u}) := by
  rintro _ _ hn p (rfl | ⟨k, rfl⟩ | ⟨m, hmn, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨k, rfl⟩)
  · exact Or.inr (Or.inr ⟨m, hmn.trans_le hn, rfl⟩)

private def closedChainDiagram : ULift.{u} ℕ ⥤ Top0Cat.{u} where
  obj n := ⟨TopCat.of (closedChainStageSet.{u} n.down),
    isTop0_iff.mpr (have := t0Space_closedChainPt.{u}; inferInstance)⟩
  map {_ _} hmn := ObjectProperty.homMk <| TopCat.ofHom
    ⟨Set.inclusion (closedChainStageSet_mono (ULift.down_le.mpr (leOfHom hmn))),
      continuous_inclusion _⟩
  map_id _ := isTop0.hom_ext <| TopCat.ext fun _ ↦ rfl
  map_comp _ _ := isTop0.hom_ext <| TopCat.ext fun _ ↦ rfl

private theorem diagramIn_closedChainDiagram :
    DiagramIn (subcatEmbeddings isTop0.{u}) closedChainDiagram.{u} :=
  diagramIn_iff.mpr fun _ _ hmn ↦ subcatEmbeddings_iff.mpr
    (Topology.IsEmbedding.inclusion (closedChainStageSet_mono (ULift.down_le.mpr (leOfHom hmn))))

private def closedChainCocone : Cocone (closedChainDiagram.{u} ⋙ isTop0.{u}.ι) where
  pt := TopCat.of ClosedChainPt.{u}
  ι :=
    { app := fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl }

private noncomputable def isColimitClosedChainCocone : IsColimit closedChainCocone.{u} := by
  refine IsColimit.ofIsoColimit
    (topCatOfIsColimitOfFilteredTop0 (F := closedChainDiagram.{u} ⋙ isTop0.{u}.ι)
      (Y := ClosedChainPt.{u})
      (fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (fun _ ↦ TopCat.ext fun _ ↦ rfl) ?_
      (fun m _ _ hxy ↦ ⟨m, 𝟙 m, Subtype.ext hxy⟩) ?_)
    (Cocone.ext (Iso.refl _) fun _ ↦ rfl)
  · rintro (k | m | _)
    · exact ⟨⟨0⟩, ⟨.leaf k, Or.inr (Or.inl ⟨k, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨m + 1⟩, ⟨.node m, Or.inr (Or.inr ⟨m, Nat.lt_succ_self m, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨0⟩, ⟨.lim, Or.inl rfl⟩, rfl⟩
  · intro W hW
    rw [isOpen_closedChain_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro m hmW
      have hm_open := hW ⟨m + 2⟩
      change @IsOpen (closedChainStageSet.{u} (m + 2)) instTopologicalSpaceSubtype
        (Subtype.val ⁻¹' W) at hm_open
      rw [isOpen_induced_iff] at hm_open
      obtain ⟨V, hV_open, hV_pre⟩ := hm_open
      have hm_V : ClosedChainPt.node m ∈ V :=
        (Set.ext_iff.mp hV_pre ⟨.node m, Or.inr (Or.inr ⟨m, by omega, rfl⟩)⟩).mpr hmW
      have hsucc := ((isOpen_closedChain_iff.mp hV_open).1 m hm_V)
      exact ⟨(Set.ext_iff.mp hV_pre ⟨.node (m + 1), Or.inr (Or.inr ⟨m + 1, by omega, rfl⟩)⟩).mp
          hsucc.1,
        (Set.ext_iff.mp hV_pre ⟨.lim, Or.inl rfl⟩).mp hsucc.2⟩
    · intro k hkW
      have hk_open := hW ⟨k + 1⟩
      change @IsOpen (closedChainStageSet.{u} (k + 1)) instTopologicalSpaceSubtype
        (Subtype.val ⁻¹' W) at hk_open
      rw [isOpen_induced_iff] at hk_open
      obtain ⟨V, hV_open, hV_pre⟩ := hk_open
      have hk_V : ClosedChainPt.leaf k ∈ V :=
        (Set.ext_iff.mp hV_pre ⟨.leaf k, Or.inr (Or.inl ⟨k, rfl⟩)⟩).mpr hkW
      have hn_V : ClosedChainPt.node k ∈ V := (isOpen_closedChain_iff.mp hV_open).2.1 k hk_V
      exact (Set.ext_iff.mp hV_pre ⟨.node k, Or.inr (Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩)⟩).mp hn_V
    · intro hlW
      have h0_open := hW ⟨0⟩
      change @IsOpen (closedChainStageSet.{u} 0) instTopologicalSpaceSubtype
        (Subtype.val ⁻¹' W) at h0_open
      rw [isOpen_induced_iff] at h0_open
      obtain ⟨V, hV_open, hV_pre⟩ := h0_open
      have hl_V : ClosedChainPt.lim ∈ V :=
        (Set.ext_iff.mp hV_pre ⟨.lim, Or.inl rfl⟩).mpr hlW
      refine ((isOpen_closedChain_iff.mp hV_open).2.2 hl_V).subset fun k hkW hkV ↦ hkW ?_
      exact (Set.ext_iff.mp hV_pre ⟨.leaf k, Or.inr (Or.inl ⟨k, rfl⟩)⟩).mp hkV

private theorem not_isFinitelySmallWRT_embeddings_of_strictMono_closed {X : Top0Cat.{u}}
    {F : ℕ → Set X.obj} (hFmono : StrictMono F) (hFclosed : ∀ n, IsClosed (F n)) :
    ¬ IsFinitelySmallWRT.{u} (subcatEmbeddings isTop0.{u}) X := by
  classical
  intro hSmall
  let fFun : X.obj → ClosedChainPt.{u} := fun x ↦
    if hx : ∃ n, x ∈ F n then .node (Nat.find hx) else .lim
  have hf_cont : Continuous fFun := by
    rw [continuous_def]
    intro W hW
    by_cases hlim : ClosedChainPt.lim ∈ W
    · have hex_leaf : ∃ k : ℕ, ClosedChainPt.leaf k ∈ W := by
        obtain ⟨k, hk⟩ := ((isOpen_closedChain_iff.mp hW).2.2 hlim).infinite_compl.nonempty
        exact ⟨k, not_not.mp hk⟩
      obtain ⟨k₀, hk₀⟩ := hex_leaf
      have hex_node : ∃ m : ℕ, ClosedChainPt.node m ∈ W :=
        ⟨k₀, (isOpen_closedChain_iff.mp hW).2.1 k₀ hk₀⟩
      let m₀ : ℕ := Nat.find hex_node
      have hm₀_mem : ClosedChainPt.node m₀ ∈ W := Nat.find_spec hex_node
      have hnode_iff : ∀ m : ℕ, ClosedChainPt.node m ∈ W ↔ m₀ ≤ m := fun m ↦
        ⟨fun hm ↦ Nat.find_min' hex_node hm, fun hm ↦ closedChain_ge_mem hW hm hm₀_mem⟩
      rcases Nat.eq_zero_or_pos m₀ with hm₀0 | hm₀pos
      · refine isOpen_of_eq_top0 isOpen_univ (Set.ext fun x ↦ ?_)
        simp only [Set.mem_preimage, Set.mem_univ, iff_true, fFun]
        split_ifs
        · exact (hnode_iff _).mpr (hm₀0 ▸ Nat.zero_le _)
        · exact hlim
      · let n : ℕ := m₀ - 1
        refine isOpen_of_eq_top0 (hFclosed n).isOpen_compl (Set.ext fun x ↦ ?_)
        simp only [Set.mem_preimage, Set.mem_compl_iff, fFun]
        split_ifs with hx
        · rw [hnode_iff]
          refine ⟨fun hle hxn ↦ ?_, fun hnot ↦ ?_⟩
          · have hfind_le : Nat.find hx ≤ n := Nat.find_min' hx hxn
            omega
          · by_contra hlt
            exact hnot (hFmono.monotone (by omega : Nat.find hx ≤ n) (Nat.find_spec hx))
        · exact ⟨fun _ hxn ↦ hx ⟨n, hxn⟩, fun _ ↦ hlim⟩
    · refine isOpen_of_eq_top0 isOpen_empty (Set.ext fun x ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, fFun]
      split_ifs
      · exact fun hm ↦ hlim ((isOpen_closedChain_iff.mp hW).1 _ hm).2
      · exact hlim
  let YObj : Top0Cat.{u} := ⟨TopCat.of ClosedChainPt.{u}, isTop0_iff.mpr t0Space_closedChainPt⟩
  let cTop0 : Cocone closedChainDiagram.{u} :=
    { pt := YObj
      ι :=
        { app := fun i ↦ ObjectProperty.homMk (closedChainCocone.{u}.ι.app i)
          naturality := fun _ _ _ ↦ isTop0.hom_ext <| TopCat.ext fun _ ↦ rfl } }
  have hcTop0 : IsColimit cTop0 :=
    isColimitLiftTop0Cocone closedChainDiagram.{u} isColimitClosedChainCocone.{u}
      (isTop0_iff.mpr t0Space_closedChainPt)
  let f : X ⟶ YObj := ObjectProperty.homMk (TopCat.ofHom ⟨fFun, hf_cont⟩)
  obtain ⟨n, g, hg⟩ :=
    (isFinitelySmallWRT_iff.mp hSmall (ULift.{u} ℕ) closedChainDiagram.{u}
      diagramIn_closedChainDiagram.{u} cTop0 hcTop0).exists_hom f
  obtain ⟨x, hx₁, hx₀⟩ := Set.exists_of_ssubset (hFmono (Nat.lt_succ_self n.down))
  have hex : ∃ m, x ∈ F m := ⟨n.down + 1, hx₁⟩
  have hfind_ge : n.down + 1 ≤ Nat.find hex := by
    by_contra hlt'
    exact hx₀ (hFmono.monotone (by omega : Nat.find hex ≤ n.down) (Nat.find_spec hex))
  have hfind_eq : Nat.find hex = n.down + 1 := le_antisymm (Nat.find_min' hex hx₁) hfind_ge
  have hfg : fFun x = (g.hom x).1 := (congr(($hg).hom x)).symm
  have hmem : fFun x ∈ closedChainStageSet.{u} n.down := hfg ▸ (g.hom x).2
  have hval : ClosedChainPt.node (Nat.find hex) = fFun x := by
    simp only [fFun, hex, ↓reduceDIte]
  rw [← hval, hfind_eq] at hmem
  rcases hmem with h1 | ⟨k, h2⟩ | ⟨m, hmn, h3⟩
  · cases h1
  · cases h2
  · cases h3; omega

private theorem exists_strictMono_open_or_closed_of_infinite {X : Top0Cat.{u}} [Infinite X.obj] :
    (∃ U : ℕ → Set X.obj, StrictMono U ∧ ∀ n, IsOpen (U n)) ∨
      (∃ F : ℕ → Set X.obj, StrictMono F ∧ ∀ n, IsClosed (F n)) := by
  classical
  let ι : ℕ ↪ X.obj := Infinite.natEmbedding X.obj
  let col : (Fin 2 → ℕ) → Fin 3 := fun v ↦
    if ι (v 0) ⤳ ι (v 1) then 1 else if ι (v 1) ⤳ ι (v 0) then 2 else 0
  obtain ⟨a, g, hgmono, hmono⟩ := Set.exists_strictMono_tuple_color col
  let x : ℕ → X.obj := ι ∘ g
  have hx_inj : Function.Injective x := ι.injective.comp hgmono.injective
  have hx_pair : ∀ {i j : ℕ}, i < j →
      col (fun k : Fin 2 ↦ g (if k = 0 then i else j)) = a := fun {i j} hij ↦ by
    refine hmono (fun k : Fin 2 ↦ if k = 0 then i else j) ?_
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all
  fin_cases a
  · refine Or.inr ⟨fun n ↦ ⋃ k ∈ Finset.range (n + 1), closure ({x k} : Set X.obj), ?_, fun n ↦ ?_⟩
    · refine strictMono_nat_of_lt_succ fun n ↦ Set.ssubset_iff_subset_ne.mpr
        ⟨Set.biUnion_mono (Finset.range_mono (Nat.le_succ _)) fun _ _ ↦ Set.Subset.rfl, ?_⟩
      intro heq
      have hmem : x (n + 1) ∈ ⋃ k ∈ Finset.range (n + 1), closure ({x k} : Set X.obj) := by
        rw [heq]
        exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))
          (subset_closure (Set.mem_singleton _))
      obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hmem
      have hspec : x k ⤳ x (n + 1) := specializes_iff_mem_closure.mpr hxk
      have hcol := hx_pair (Finset.mem_range.mp hk)
      change (if x k ⤳ x (n + 1) then (1 : Fin 3) else
        if x (n + 1) ⤳ x k then 2 else 0) = 0 at hcol
      by_cases h1 : x k ⤳ x (n + 1)
      · exact absurd (by simp [h1] at hcol) id
      · exact h1 hspec
    · exact isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
  · have hspec : ∀ {i j : ℕ}, i < j → x i ⤳ x j ∧ ¬ x j ⤳ x i := by
      intro i j hij
      have hcol := hx_pair hij
      have h1 : x i ⤳ x j := by
        by_contra hnot
        change (if x i ⤳ x j then (1 : Fin 3) else
          if x j ⤳ x i then 2 else 0) = 1 at hcol
        have h2 : ¬ (x i ⤳ x j) := hnot
        by_cases h3 : x j ⤳ x i
        · simp [h2, h3] at hcol
        · simp [h2, h3] at hcol
      exact ⟨h1, fun h2 ↦ hx_inj.ne hij.ne (h1.antisymm h2).eq⟩
    refine Or.inl ⟨fun n ↦ ⋃ k ∈ Finset.range (n + 1), (closure ({x (k + 1)} : Set X.obj))ᶜ,
        ?_, fun n ↦ isOpen_biUnion fun _ _ ↦ isClosed_closure.isOpen_compl⟩
    refine strictMono_nat_of_lt_succ fun n ↦ Set.ssubset_iff_subset_ne.mpr
      ⟨Set.biUnion_mono (Finset.range_mono (Nat.le_succ _)) fun _ _ ↦ Set.Subset.rfl, fun heq ↦ ?_⟩
    have hn_mem : x (n + 1) ∈
        ⋃ k ∈ Finset.range (n + 2), (closure ({x (k + 1)} : Set X.obj))ᶜ := by
      refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1))) ?_
      intro hmem
      exact (hspec (Nat.lt_succ_self (n + 1))).2 (specializes_iff_mem_closure.mpr hmem)
    rw [← heq] at hn_mem
    obtain ⟨k, hk, hnot⟩ := Set.mem_iUnion₂.mp hn_mem
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    apply hnot
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · exact subset_closure (Set.mem_singleton _)
    · exact specializes_iff_mem_closure.mp (hspec (show k + 1 < n + 1 by omega)).1
  · have hspec : ∀ {i j : ℕ}, i < j → ¬ x i ⤳ x j ∧ x j ⤳ x i := by
      intro i j hij
      have hcol := hx_pair hij
      change (if x i ⤳ x j then (1 : Fin 3) else
        if x j ⤳ x i then 2 else 0) = 2 at hcol
      split_ifs at hcol with h1 h2
      · exact absurd hcol (by decide)
      · exact ⟨h1, h2⟩
      · exact absurd hcol (by decide)
    refine Or.inr ⟨fun n ↦ closure ({x n} : Set X.obj), ?_, fun _ ↦ isClosed_closure⟩
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    obtain ⟨hnot_fwd, hrev⟩ := hspec (Nat.lt_succ_self n)
    refine Set.ssubset_iff_subset_ne.mpr ⟨hrev.closure_subset, fun heq ↦ ?_⟩
    have hmem : x (n + 1) ∈ closure ({x n} : Set X.obj) := by
      rw [heq]; exact subset_closure (Set.mem_singleton _)
    exact hnot_fwd (specializes_iff_mem_closure.mpr hmem)

private theorem isFinitelyGeneratedWRT_embeddings_top0Cat_of_finite (X : Top0Cat.{u})
    [Finite X.obj] :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isTop0.{u}) X := by
  rw [isFinitelyGeneratedWRT_iff]
  intro I _ _ _ D hD c hc
  have hcTop : IsColimit (isTop0.{u}.ι.mapCocone c) :=
    isColimitMapTop0CoconeOfDirectedEmbeddings D hD hc
  have hDTop : DiagramIn TopCat.isEmbedding (D ⋙ isTop0.{u}.ι) :=
    diagramIn_iff.mpr fun _ _ u ↦ (TopCat.isEmbedding_iff _).mpr <|
      subcatEmbeddings_iff.mp (diagramIn_iff.mp hD u)
  have hFacTop := isFinitelyGeneratedWRT_iff.mp
    (isFinitelyGeneratedWRT_isEmbedding_topCat_iff.mpr (inferInstance : Finite X.obj))
    I (D ⋙ isTop0.{u}.ι) hDTop (isTop0.{u}.ι.mapCocone c) hcTop
  rw [preservesColimitFactorization_iff]
  refine ⟨fun f ↦ ?_, fun i g g' hgg' ↦ ?_⟩
  · obtain ⟨i, g₀, hg₀⟩ := hFacTop.exists_hom f.hom
    exact ⟨i, ObjectProperty.homMk g₀, isTop0.hom_ext hg₀⟩
  · obtain ⟨j, hij, heq⟩ :=
      hFacTop.exists_eq g.hom g'.hom (congrArg InducedCategory.Hom.hom hgg')
    exact ⟨j, hij, isTop0.hom_ext heq⟩

/-- **Theorem 5.1** (`arXiv:2302.00050v1`): A `T₀` space `X : Top0Cat.{u}` is
finitely generated with respect to embeddings in `Top0Cat.{u}` if and only if `X.obj` is finite. -/
theorem isFinitelyGeneratedWRT_embeddings_top0Cat_iff {X : Top0Cat.{u}} :
    IsFinitelyGeneratedWRT.{u} (subcatEmbeddings isTop0.{u}) X ↔ Finite X.obj := by
  constructor
  · intro hfg
    by_contra hinf
    have : Infinite X.obj := not_finite_iff_infinite.mp hinf
    rcases exists_strictMono_open_or_closed_of_infinite (X := X) with
      ⟨U, hUmono, hUopen⟩ | ⟨F, hFmono, hFclosed⟩
    · exact not_isFinitelySmallWRT_embeddings_of_strictMono_open hUmono hUopen
        hfg.isFinitelySmallWRT
    · exact not_isFinitelySmallWRT_embeddings_of_strictMono_closed hFmono hFclosed
        hfg.isFinitelySmallWRT
  · intro _
    exact isFinitelyGeneratedWRT_embeddings_top0Cat_of_finite X

/-- **Theorem 5.1, continuous-chain companion (`main.tex:738`)**: A `T₀` space `X : Top0Cat.{u}` is
finitely small with respect to embeddings in `Top0Cat.{u}` if and only if `X.obj` is finite. -/
theorem isFinitelySmallWRT_embeddings_top0Cat_iff {X : Top0Cat.{u}} :
    IsFinitelySmallWRT.{u} (subcatEmbeddings isTop0.{u}) X ↔ Finite X.obj := by
  constructor
  · intro hSmall
    by_contra hinf
    have : Infinite X.obj := not_finite_iff_infinite.mp hinf
    rcases exists_strictMono_open_or_closed_of_infinite (X := X) with
      ⟨U, hUmono, hUopen⟩ | ⟨F, hFmono, hFclosed⟩
    · exact not_isFinitelySmallWRT_embeddings_of_strictMono_open hUmono hUopen hSmall
    · exact not_isFinitelySmallWRT_embeddings_of_strictMono_closed hFmono hFclosed hSmall
  · intro _
    exact (isFinitelyGeneratedWRT_embeddings_top0Cat_of_finite X).isFinitelySmallWRT

/-! ### Section 5c: Example 5.2 and Corollary 5.3 — Finitely Generated Objects of `Top₀` -/

/-- Common underlying carrier `Z` of **Example 5.2** (, `arXiv:2302.00050v1`),
consisting of two disjoint copies `x_i = (false, i)` and `y_i = (true, i)` of `ℕ ∪ {∞}`. -/
abbrev top0ExampleCarrier : Type u := ULift.{u} (Bool × Option ℕ)

/-- Point `x_k` (`k : ℕ`) or `x_∞` (`none`) / `y_k` / `y_∞` in `top0ExampleCarrier`. -/
@[expose] def top0ExamplePt (b : Bool) (o : Option ℕ) : top0ExampleCarrier.{u} :=
  ULift.up (b, o)

/-- Tail subset `{ (b, some k) | m ≤ k } ∪ { (b, none) }` in `top0ExampleCarrier`. -/
@[expose] def top0ExampleTail (b : Bool) (m : ℕ) : Set top0ExampleCarrier.{u} :=
  {z | z = top0ExamplePt b none ∨ ∃ k : ℕ, m ≤ k ∧ z = top0ExamplePt b (some k)}

/-- Explicit basis `B_n` generating topology `τ_n` on `top0ExampleCarrier` in **Example 5.2**
(`arXiv:2302.00050v1`, `main.tex:752-758`). -/
@[expose] def top0ExampleBasis (n : ℕ) : Set (Set top0ExampleCarrier.{u}) :=
  { S |
    (∃ (b : Bool) (k : ℕ), n ≤ k ∧ S = {top0ExamplePt b (some k)}) ∨
    (∃ (b : Bool) (m : ℕ), n ≤ m ∧ S = top0ExampleTail b m) ∨
    (∃ (b : Bool) (k m : ℕ), k < n ∧ n < m ∧
      S = insert (top0ExamplePt b (some k)) (top0ExampleTail (!b) m)) }

/-- Topology `τ_n = generateFrom (B_n)` on `top0ExampleCarrier` in **Example 5.2**. -/
@[instance_reducible]
def top0ExampleTop (n : ℕ) : TopologicalSpace top0ExampleCarrier.{u} :=
  generateFrom (top0ExampleBasis.{u} n)

private theorem isTopologicalBasis_top0Example (n : ℕ) :
    @IsTopologicalBasis top0ExampleCarrier.{u} (top0ExampleTop.{u} n)
      (top0ExampleBasis.{u} n) := by
  let _ : TopologicalSpace top0ExampleCarrier.{u} := top0ExampleTop.{u} n
  refine ⟨?_, ?_, rfl⟩
  · intro A hA B hB ⟨⟨b, o⟩⟩ ⟨hzA, hzB⟩
    cases o with
    | none =>
      have extractTail : ∀ {S : Set top0ExampleCarrier.{u}},
          S ∈ top0ExampleBasis.{u} n → top0ExamplePt b none ∈ S →
          ∃ m, n ≤ m ∧ top0ExampleTail b m ⊆ S := by
        intro S hS hzS
        rcases hS with ⟨b', k, _, rfl⟩ | ⟨b', m, hnm, rfl⟩ | ⟨b', k, m, _, hnm, rfl⟩
        · cases hzS
        · rcases hzS with h | ⟨_, _, h⟩
          · obtain rfl : b = b' := by simpa [top0ExamplePt] using h
            exact ⟨m, hnm, Set.Subset.rfl⟩
          · cases h
        · rcases hzS with h | h | ⟨_, _, h⟩
          · cases h
          · obtain rfl : b = !b' := by simpa [top0ExamplePt] using h
            exact ⟨m, by omega, Set.subset_insert _ _⟩
          · cases h
      obtain ⟨m₁, hm₁, hsub₁⟩ := extractTail hA hzA
      obtain ⟨m₂, hm₂, hsub₂⟩ := extractTail hB hzB
      refine ⟨top0ExampleTail b (max m₁ m₂), Or.inr (Or.inl ⟨b, max m₁ m₂, le_max_of_le_left hm₁,
        rfl⟩), Or.inl rfl, fun w hw ↦ ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
      · rcases hw with rfl | ⟨k, hk, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨k, (le_max_left m₁ m₂).trans hk, rfl⟩
      · rcases hw with rfl | ⟨k, hk, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨k, (le_max_right m₁ m₂).trans hk, rfl⟩
    | some k =>
      by_cases hnk : n ≤ k
      · exact ⟨{top0ExamplePt b (some k)}, Or.inl ⟨b, k, hnk, rfl⟩, rfl,
          Set.singleton_subset_iff.mpr ⟨hzA, hzB⟩⟩
      · have extractIns : ∀ {S : Set top0ExampleCarrier.{u}},
            S ∈ top0ExampleBasis.{u} n → top0ExamplePt b (some k) ∈ S →
            ∃ m, n < m ∧ S = insert (top0ExamplePt b (some k)) (top0ExampleTail (!b) m) := by
          intro S hS hzS
          rcases hS with ⟨b', k', hk', rfl⟩ | ⟨b', m, hnm, rfl⟩ | ⟨b', k', m, _, hnm, rfl⟩
          · obtain ⟨rfl, rfl⟩ : b = b' ∧ k = k' := by simpa [top0ExamplePt] using hzS
            exact absurd hk' hnk
          · rcases hzS with h | ⟨k', hk', h⟩
            · cases h
            · obtain ⟨rfl, rfl⟩ : b = b' ∧ k = k' := by simpa [top0ExamplePt] using h
              exact absurd (hnm.trans hk') hnk
          · rcases hzS with h | h | ⟨k'', hk'', h⟩
            · obtain ⟨rfl, rfl⟩ : b = b' ∧ k = k' := by simpa [top0ExamplePt] using h
              exact ⟨m, hnm, rfl⟩
            · cases h
            · obtain ⟨hb, rfl⟩ : b = !b' ∧ k = k'' := by simpa [top0ExamplePt] using h
              exact absurd (by omega : n ≤ k) hnk
        obtain ⟨m₁, hm₁, rfl⟩ := extractIns hA hzA
        obtain ⟨m₂, hm₂, rfl⟩ := extractIns hB hzB
        refine ⟨insert (top0ExamplePt b (some k)) (top0ExampleTail (!b) (max m₁ m₂)),
          Or.inr (Or.inr ⟨b, k, max m₁ m₂, by omega, lt_max_of_lt_left hm₁, rfl⟩),
          Or.inl rfl, fun w hw ↦ ⟨?_, ?_⟩⟩
        · rcases hw with rfl | rfl | ⟨j, hj, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨j, (le_max_left m₁ m₂).trans hj, rfl⟩)
        · rcases hw with rfl | rfl | ⟨j, hj, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨j, (le_max_right m₁ m₂).trans hj, rfl⟩)
  · refine Set.sUnion_eq_univ_iff.mpr fun ⟨⟨b, o⟩⟩ ↦ ?_
    cases o with
    | none => exact ⟨top0ExampleTail b n, Or.inr (Or.inl ⟨b, n, le_rfl, rfl⟩), Or.inl rfl⟩
    | some k =>
      by_cases hnk : n ≤ k
      · exact ⟨{top0ExamplePt b (some k)}, Or.inl ⟨b, k, hnk, rfl⟩, rfl⟩
      · exact ⟨insert (top0ExamplePt b (some k)) (top0ExampleTail (!b) (n + 1)),
          Or.inr (Or.inr ⟨b, k, n + 1, by omega, Nat.lt_succ_self n, rfl⟩), Or.inl rfl⟩

private theorem t0Space_top0ExampleTop (n : ℕ) :
    @T0Space top0ExampleCarrier.{u} (top0ExampleTop.{u} n) := by
  let _ : TopologicalSpace top0ExampleCarrier.{u} := top0ExampleTop.{u} n
  have hbasis := isTopologicalBasis_top0Example.{u} n
  rw [t0Space_iff_exists_isOpen_xor_mem]
  have hopen : ∀ S ∈ top0ExampleBasis.{u} n, IsOpen S := fun _ hS ↦ hbasis.isOpen hS
  rintro ⟨⟨bz, oz⟩⟩ ⟨⟨bw, ow⟩⟩ hzw
  cases oz with
  | none =>
    cases ow with
    | none =>
      have hbw : bz ≠ bw := fun h ↦ hzw (by cases h; rfl)
      refine ⟨top0ExampleTail bz n, hopen _ (Or.inr (Or.inl ⟨bz, n, le_rfl, rfl⟩)),
        Or.inl ⟨Or.inl rfl, fun h ↦ ?_⟩⟩
      rcases h with h | ⟨_, _, h⟩
      · exact hbw (congrArg (fun p : top0ExampleCarrier.{u} ↦ p.down.1) h).symm
      · cases h
    | some l =>
      by_cases hnl : n ≤ l
      · refine ⟨{top0ExamplePt bw (some l)}, hopen _ (Or.inl ⟨bw, l, hnl, rfl⟩),
          Or.inr ⟨rfl, fun h ↦ by cases h⟩⟩
      · refine ⟨top0ExampleTail bz n, hopen _ (Or.inr (Or.inl ⟨bz, n, le_rfl, rfl⟩)),
          Or.inl ⟨Or.inl rfl, fun h ↦ ?_⟩⟩
        rcases h with h | ⟨j, hj, h⟩
        · cases h
        · obtain ⟨_, rfl⟩ : bw = bz ∧ l = j := by simpa [top0ExamplePt] using h
          omega
  | some k =>
    by_cases hnk : n ≤ k
    · exact ⟨{top0ExamplePt bz (some k)}, hopen _ (Or.inl ⟨bz, k, hnk, rfl⟩),
        Or.inl ⟨rfl, fun h ↦ hzw (by simpa [top0ExamplePt] using h.symm)⟩⟩
    · cases ow with
      | none =>
        refine ⟨top0ExampleTail bw n, hopen _ (Or.inr (Or.inl ⟨bw, n, le_rfl, rfl⟩)),
          Or.inr ⟨Or.inl rfl, fun h ↦ ?_⟩⟩
        rcases h with h | ⟨j, hj, h⟩
        · cases h
        · obtain ⟨_, rfl⟩ : bz = bw ∧ k = j := by simpa [top0ExamplePt] using h
          omega
      | some l =>
        by_cases hnl : n ≤ l
        · exact ⟨{top0ExamplePt bw (some l)}, hopen _ (Or.inl ⟨bw, l, hnl, rfl⟩),
            Or.inr ⟨rfl, fun h ↦ hzw (by simpa [top0ExamplePt] using h)⟩⟩
        · refine ⟨insert (top0ExamplePt bz (some k)) (top0ExampleTail (!bz) (n + 1)),
            hopen _ (Or.inr (Or.inr ⟨bz, k, n + 1, by omega, Nat.lt_succ_self n, rfl⟩)),
            Or.inl ⟨Or.inl rfl, fun h ↦ ?_⟩⟩
          rcases h with h | h | ⟨j, hj, h⟩
          · exact hzw h.symm
          · cases h
          · obtain ⟨_, rfl⟩ : bw = !bz ∧ l = j := by simpa [top0ExamplePt] using h
            omega

private theorem top0ExampleTop_le_succ (n : ℕ) :
    top0ExampleTop.{u} n ≤ top0ExampleTop.{u} (n + 1) := by
  refine le_generateFrom_iff_subset_isOpen.mpr fun S hS ↦ ?_
  let _ : TopologicalSpace top0ExampleCarrier.{u} := top0ExampleTop.{u} n
  have hbasis := isTopologicalBasis_top0Example.{u} n
  rcases hS with ⟨b, k, hnk, rfl⟩ | ⟨b, m, hnm, rfl⟩ | ⟨b, k, m, hk, hm, rfl⟩
  · exact hbasis.isOpen (Or.inl ⟨b, k, by omega, rfl⟩)
  · exact hbasis.isOpen (Or.inr (Or.inl ⟨b, m, by omega, rfl⟩))
  · have hT : IsOpen (top0ExampleTail (!b) m : Set top0ExampleCarrier.{u}) :=
      hbasis.isOpen (Or.inr (Or.inl ⟨!b, m, by omega, rfl⟩))
    by_cases hkn : k < n
    · exact hbasis.isOpen (Or.inr (Or.inr ⟨b, k, m, hkn, by omega, rfl⟩))
    · have hP : IsOpen ({top0ExamplePt b (some k)} : Set top0ExampleCarrier.{u}) :=
        hbasis.isOpen (Or.inl ⟨b, k, by omega, rfl⟩)
      exact isOpen_of_eq_top0 (hP.union hT) rfl

private theorem top0ExampleTop_mono : Monotone (top0ExampleTop.{u}) :=
  monotone_nat_of_le_succ top0ExampleTop_le_succ

/-- The `ω`-chain `(Z_n)_{n : ULift.{u} ℕ}` of `T₀` spaces on `top0ExampleCarrier` connected by
identity maps in `Top0Cat.{u}` (**Example 5.2**, , `arXiv:2302.00050v1`). -/
def top0ExampleChain : ULift.{u} ℕ ⥤ Top0Cat.{u} where
  obj n := ⟨TopCat.of (WithTopology top0ExampleCarrier.{u} (top0ExampleTop.{u} n.down)),
    isTop0_iff.mpr (by
      have hT0 : @T0Space top0ExampleCarrier.{u} (top0ExampleTop.{u} n.down) :=
        t0Space_top0ExampleTop n.down
      rw [t0Space_iff_exists_isOpen_xor_mem]
      intro a b hab
      have hab' : WithTopology.ofTopology a ≠ WithTopology.ofTopology b :=
        fun h ↦ hab (WithTopology.ofTopology_injective _ h)
      obtain ⟨U, hU, hxor⟩ := (@t0Space_iff_exists_isOpen_xor_mem top0ExampleCarrier.{u}
          (top0ExampleTop n.down)).mp hT0 hab'
      exact ⟨WithTopology.ofTopology ⁻¹' U,
        (WithTopology.isOpen_iff (s := WithTopology.ofTopology ⁻¹' U)).mpr hU, hxor⟩)⟩
  map {m n} hmn := ObjectProperty.homMk <| TopCat.ofHom
    ⟨fun z ↦ WithTopology.toTopology (top0ExampleTop n.down) (WithTopology.ofTopology z),
      continuous_def.mpr fun U hU ↦
        (WithTopology.isOpen_iff (s := _ ⁻¹' U)).mpr
          (top0ExampleTop_mono (ULift.down_le.mpr (leOfHom hmn)) _
            ((WithTopology.isOpen_iff (s := U)).mp hU))⟩
  map_id _ := isTop0.hom_ext <| TopCat.ext fun _ ↦ rfl
  map_comp _ _ := isTop0.hom_ext <| TopCat.ext fun _ ↦ rfl

/-- Every connecting morphism in `top0ExampleChain` is a monomorphism in `Top0Cat.{u}`. -/
theorem diagramIn_monomorphisms_top0ExampleChain :
    DiagramIn (MorphismProperty.monomorphisms Top0Cat.{u}) top0ExampleChain.{u} :=
  diagramIn_iff.mpr fun m n hmn ↦ (MorphismProperty.monomorphisms.iff _).mpr <|
    mono_of_injective _ fun x y h ↦ by
      have h' := congrArg (WithTopology.ofTopology (t := top0ExampleTop n.down)) h
      exact WithTopology.ofTopology_injective (top0ExampleTop m.down) h'

/-- The colimit topology `τ_∞ = ⨆ n, τ_n` on `top0ExampleCarrier` in **Example 5.2**. -/
@[instance_reducible]
def top0ExampleColimitTop : TopologicalSpace top0ExampleCarrier.{u} :=
  ⨆ n : ℕ, top0ExampleTop.{u} n

/-- Canonical cocone on `top0ExampleChain ⋙ isTop0.ι` with vertex
`WithTopology top0ExampleCarrier top0ExampleColimitTop` in `TopCat.{u}`. -/
def top0ExampleColimitCocone : Cocone (top0ExampleChain.{u} ⋙ isTop0.{u}.ι) where
  pt := TopCat.of (WithTopology top0ExampleCarrier.{u} top0ExampleColimitTop.{u})
  ι :=
    { app := fun n ↦ TopCat.ofHom
        ⟨fun z ↦ WithTopology.toTopology top0ExampleColimitTop.{u} (WithTopology.ofTopology z),
          continuous_def.mpr fun U hU ↦
            (WithTopology.isOpen_iff (s := _ ⁻¹' U)).mpr
              ((isOpen_iSup_iff.mp ((WithTopology.isOpen_iff (s := U)).mp hU)) n.down)⟩
      naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ rfl }

/-- `top0ExampleColimitCocone` is a colimit cocone in `TopCat.{u}` (**Example 5.2**,
`main.tex:766`). -/
noncomputable def isColimitTop0ExampleColimitCocone :
    IsColimit top0ExampleColimitCocone.{u} := by
  refine IsColimit.ofIsoColimit
    (topCatOfIsColimitOfFilteredTop0 (F := top0ExampleChain.{u} ⋙ isTop0.{u}.ι)
      (Y := WithTopology top0ExampleCarrier.{u} top0ExampleColimitTop.{u})
      (fun n ↦ top0ExampleColimitCocone.{u}.ι.app n)
      (fun {i j} u ↦ TopCat.ext fun _ ↦ rfl) ?_ ?_ ?_)
    (Cocone.ext (Iso.refl _) fun _ ↦ rfl)
  · intro z
    let z0 : WithTopology top0ExampleCarrier.{u} top0ExampleColimitTop.{u} := z
    exact ⟨⟨0⟩, WithTopology.toTopology (top0ExampleTop.{u} 0) (WithTopology.ofTopology z0), rfl⟩
  · intro m x y hxy
    refine ⟨m, 𝟙 m, ?_⟩
    have hxy' : WithTopology.ofTopology (t := top0ExampleTop.{u} m.down) x =
        WithTopology.ofTopology (t := top0ExampleTop.{u} m.down) y :=
      congrArg (WithTopology.ofTopology (t := top0ExampleColimitTop.{u})) hxy
    exact WithTopology.ofTopology_injective (top0ExampleTop.{u} m.down) hxy'
  · intro U hU
    rw [WithTopology.isOpen_iff, isOpen_iSup_iff]
    intro n
    exact (WithTopology.isOpen_iff (s := top0ExampleColimitCocone.{u}.ι.app ⟨n⟩ ⁻¹' U)).mp (hU ⟨n⟩)

/-- In `(top0ExampleCarrier, top0ExampleColimitTop)`, the points `x_∞` and `y_∞` are
topologically inseparable (`Inseparable`), so the subspace `{x_∞, y_∞}` is indiscrete and
`top0ExampleColimitTop` is not `T₀` (**Example 5.2**, `main.tex:766-768`). -/
theorem inseparable_top0ExampleColimit_infty :
    @Inseparable top0ExampleCarrier.{u} top0ExampleColimitTop.{u}
      (top0ExamplePt false none) (top0ExamplePt true none) := by
  let _ : TopologicalSpace top0ExampleCarrier.{u} := top0ExampleColimitTop.{u}
  have hone : ∀ (b : Bool) (A : Set top0ExampleCarrier.{u}), IsOpen A →
      top0ExamplePt b none ∈ A → top0ExamplePt (!b) none ∈ A := by
    intro b A hA hbA
    have hA0 : @IsOpen top0ExampleCarrier.{u} (top0ExampleTop.{u} 0) A :=
      (isOpen_iSup_iff.mp hA) 0
    obtain ⟨B₀, hB₀, hbB₀, hB₀A⟩ :=
      @IsTopologicalBasis.exists_subset_of_mem_open top0ExampleCarrier.{u} (top0ExampleTop.{u} 0)
        _ (isTopologicalBasis_top0Example.{u} 0) _ _ hbA hA0
    have hexM : ∃ m : ℕ, 0 < m ∧ top0ExamplePt b (some m) ∈ A := by
      rcases hB₀ with ⟨b', k, _, rfl⟩ | ⟨b', m, _, rfl⟩ | ⟨b', k, m, hk, _, rfl⟩
      · cases hbB₀
      · rcases hbB₀ with h | ⟨_, _, h⟩
        · obtain rfl : b = b' := by simpa [top0ExamplePt] using h
          exact ⟨m + 1, Nat.succ_pos m, hB₀A (Or.inr ⟨m + 1, Nat.le_succ m, rfl⟩)⟩
        · cases h
      · omega
    obtain ⟨m, _, hbmA⟩ := hexM
    have hAm1 : @IsOpen top0ExampleCarrier.{u} (top0ExampleTop.{u} (m + 1)) A :=
      (isOpen_iSup_iff.mp hA) (m + 1)
    obtain ⟨B₁, hB₁, hbmB₁, hB₁A⟩ :=
      @IsTopologicalBasis.exists_subset_of_mem_open top0ExampleCarrier.{u}
        (top0ExampleTop.{u} (m + 1)) _ (isTopologicalBasis_top0Example.{u} (m + 1))
        _ _ hbmA hAm1
    have hnot_mem : top0ExamplePt (!b) none ∈ B₁ := by
      rcases hB₁ with ⟨b', k, hk, rfl⟩ | ⟨b', r, hr, rfl⟩ | ⟨b', k, r, _, _, rfl⟩
      · obtain ⟨_, rfl⟩ : b = b' ∧ m = k := by simpa [top0ExamplePt] using hbmB₁
        omega
      · rcases hbmB₁ with h | ⟨k, hk, h⟩
        · cases h
        · obtain ⟨_, rfl⟩ : b = b' ∧ m = k := by simpa [top0ExamplePt] using h
          omega
      · rcases hbmB₁ with h | h | ⟨k', _, h⟩
        · obtain ⟨rfl, _⟩ : b = b' ∧ m = k := by simpa [top0ExamplePt] using h
          exact Or.inr (Or.inl rfl)
        · cases h
        · obtain ⟨_, rfl⟩ : b = !b' ∧ m = k' := by simpa [top0ExamplePt] using h
          omega
    exact hB₁A hnot_mem
  rw [inseparable_iff_forall_isOpen]
  exact fun A hA ↦ ⟨hone false A hA, fun hyA ↦ hone true A hA hyA⟩

private theorem not_isEmpty_top0Example_unit_merge
    (hbij : Function.Bijective
      ((reflectorAdjunction isTop0.{u}.ι).unit.app top0ExampleColimitCocone.{u}.pt)) :
    False := by
  let Z : TopCat.{u} := top0ExampleColimitCocone.{u}.pt
  let η : Z ⟶ isTop0.{u}.ι.obj ((reflector isTop0.{u}.ι).obj Z) :=
    (reflectorAdjunction isTop0.{u}.ι).unit.app Z
  have hT0 : T0Space (isTop0.{u}.ι.obj ((reflector isTop0.{u}.ι).obj Z)) :=
    inferInstanceAs (T0Space ((reflector isTop0.{u}.ι).obj Z).obj)
  let xInfty : Z := WithTopology.toTopology top0ExampleColimitTop.{u} (top0ExamplePt false none)
  let yInfty : Z := WithTopology.toTopology top0ExampleColimitTop.{u} (top0ExamplePt true none)
  have hinsep : Inseparable xInfty yInfty := by
    rw [inseparable_iff_forall_isOpen]
    intro U hU
    have hU' : @IsOpen top0ExampleCarrier.{u} top0ExampleColimitTop.{u}
        (WithTopology.toTopology top0ExampleColimitTop.{u} ⁻¹'
          (U : Set (WithTopology top0ExampleCarrier.{u} top0ExampleColimitTop.{u}))) :=
      (WithTopology.isOpen_iff (s := (U : Set (WithTopology top0ExampleCarrier.{u}
        top0ExampleColimitTop.{u})))).mp hU
    exact (@inseparable_iff_forall_isOpen top0ExampleCarrier.{u} top0ExampleColimitTop.{u}
      (top0ExamplePt false none) (top0ExamplePt true none)).mp
      inseparable_top0ExampleColimit_infty _ hU'
  have hmerge : η xInfty = η yInfty := (hinsep.map η.hom.continuous).eq
  have hxy : xInfty = yInfty := hbij.1 hmerge
  have hne_xy : top0ExamplePt.{u} false none ≠ top0ExamplePt.{u} true none := by
    intro h
    exact Bool.noConfusion (congrArg (fun p : top0ExampleCarrier.{u} ↦ p.down.1) h)
  exact hne_xy (congrArg (WithTopology.ofTopology (t := top0ExampleColimitTop.{u})) hxy)

/-- **Corollary 5.3** (`arXiv:2302.00050v1`): An object `X : Top0Cat.{u}` is
finitely generated (i.e. with respect to monomorphisms) if and only if `X.obj` is empty. -/
theorem isFinitelyGeneratedObj_top0Cat_iff {X : Top0Cat.{u}} :
    IsFinitelyGeneratedObj.{u} X ↔ IsEmpty X.obj := by
  refine ⟨fun hfg ↦ ?_, fun hEmp ↦
    isFinitelyGeneratedObj_iff.mpr
      (isFinitelyGeneratedWRT_of_isInitial _ (isInitialTop0_of_isEmpty hEmp))⟩
  by_contra hne
  exact not_isEmpty_top0Example_unit_merge
    (bijective_unit_of_isFinitelyGeneratedObj (not_isEmpty_iff.mp hne) hfg
      diagramIn_monomorphisms_top0ExampleChain.{u} isColimitTop0ExampleColimitCocone.{u})

/-- **Corollary 5.3 + Corollary 3.6 (`Top0Cat`, chain companion)**: An object `X : Top0Cat.{u}`
is finitely small with respect to monomorphisms if and only if `X.obj` is empty. -/
theorem isFinitelySmallWRT_monomorphisms_top0Cat_iff {X : Top0Cat.{u}} :
    IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms Top0Cat.{u}) X ↔ IsEmpty X.obj := by
  refine ⟨fun hSmall ↦ ?_, fun hEmp ↦
    isFinitelySmallWRT_of_isInitial _ (isInitialTop0_of_isEmpty hEmp)⟩
  by_contra hne
  exact not_isEmpty_top0Example_unit_merge
    (bijective_unit_of_isFinitelySmallWRT (not_isEmpty_iff.mp hne) hSmall
      diagramIn_monomorphisms_top0ExampleChain.{u} isColimitTop0ExampleColimitCocone.{u})

/-- **Corollary 3.6 (, `Top0Cat.{u}` case)**: In `Top0Cat.{u}`, finite generation
coincides with finite smallness with respect to monomorphisms. -/
theorem top0Cat_isFinitelyGeneratedObj_iff_isFinitelySmallWRT {X : Top0Cat.{u}} :
    IsFinitelyGeneratedObj.{u} X ↔
      IsFinitelySmallWRT.{u} (MorphismProperty.monomorphisms Top0Cat.{u}) X :=
  isFinitelyGeneratedObj_top0Cat_iff.trans isFinitelySmallWRT_monomorphisms_top0Cat_iff.symm

end Top0Proofs

end Papers.arxiv_2302_00050
