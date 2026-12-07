module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain Theory in Constructive
   and Predicative Univalent Foundations", arXiv:2301.12405 (v8),
   https://arxiv.org/abs/2301.12405v8. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12405.SmallBases
public import Papers.arxiv_2301_12405.Bilimits
public import Papers.arxiv_2301_12405.PredicativityPosets

/-!
# Structurally Continuous and Algebraic Bilimits, Single Step Functions, and Compact Bases

Chapter 4, Sections 4.12 and 4.13.1–4.13.2 (`mainmatter/continuous-and-algebraic.tex`, lines
2303–2683) of Tom de Jong, *Domain Theory in Constructive and Predicative Univalent Foundations*
(`arXiv:2301.12405v8`), formalized under standard Lean axioms.

## Main declarations

- `inftyFamily`, `inftyStageInd`, `inftyVInd`, `bilimitStructurallyContinuous`,
  `bilimitStructurallyAlgebraic`, `bilimitSmallBasis`, `bilimitSmallCompactBasis`: preservation of
  structural continuity, structural algebraicity, small bases, and small compact bases under
  directed bilimits `DcpoBilimit`.
- `singleStepFun`, `isVdcpoContinuous_singleStepFun`, `singleStepScottHom`,
  `singleStepScottHom_le_iff`, `isVCompact_singleStepScottHom`: constructive single step functions
  defined via subsingleton suprema, their Scott continuity for compact thresholds, order
  characterization, and compactness in the exponential `VScottHom D E`.
- `vSupBot`, `vSupJoin`, `instIsVSupLatticeVScottHom`, `instIsVSupLatticeLiftingPUnit`,
  `directification`, `isDirectedFamily_directification`, `isSupFamily_directification_iff`,
  `isVCompact_directification`, `isVSupLattice_of_finJoins`, `expStepMap`, `expBasisMap`,
  `expSmallCompactBasis`: finite joins and pointwise `v`-suprema on exponentials, list
  directification of arbitrary families, and small compact bases on `E^D`.

## Source correspondence

- §4.12 (`infty-family-directed-sup`, `infty-family-compact`) → `inftyFamily`,
  `inftyStageInd`, `inftyStageInd_mono`, `isDirectedFamily_inftyFamily`, `isSupFamily_inftyFamily`,
  `vWayBelow_inftyFamily`, `inftyVInd`, `approximatesFamily_inftyVInd`,
  `inftyFamily_directed_and_approximates`, `isVCompact_inftyFamily`
- §4.12 (`structurally-continuous-bilimit`, `bilimit-has-small-basis`) →
  `bilimitStructurallyContinuous`, `isContinuousVdcpo_bilimit`, `bilimitStructurallyAlgebraic`,
  `isAlgebraicVdcpo_bilimit`, `bilimitSmallBasis`, `bilimitSmallCompactBasis`
- §4.13.1 (`single-step-function-continuous-if-compact`, `above-single-step-function`,
  `single-step-function-is-compact`) → `singleStepFun`, `singleStepFun_le_iff`,
  `singleStepFun_of_le`, `singleStepFun_of_not_le`, `isVdcpoContinuous_singleStepFun`,
  `singleStepScottHom`, `singleStepScottHom_le_iff`, `isVCompact_singleStepScottHom`
- §4.13.2 (`sup-of-single-step-functions`, `directification`, `directification-is-compact`,
  `exponential-has-small-compact-basis`) →
  `vSupBot`, `vSupJoin`, `instIsVSupLatticeVScottHom`, `isSupFamily_basisSingleStep_below`,
  `isSupFamily_expStepMap_below`, `directification`, `isDirectedFamily_directification`,
  `isSupFamily_directification_iff`, `isVCompact_directification`, `expStepMap`, `expBasisMap`,
  `expSmallCompactBasis`, `expStructurallyAlgebraic`, `HasUnspecifiedSmallCompactBasis.vScottHom`

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2301_12405

/-! ## Structurally continuous and algebraic bilimits -/

section BilimitContinuity
universe v u
variable {I : Type v} [Preorder I] {D : I → Type u}
  [∀ i, PartialOrder (D i)] [∀ i, IsVdcpo.{v} (D i)]

/-- Flattened family `α_∞ : (Σ i : I, J i) → DcpoBilimit diag` sending `⟨i, j⟩` to
`ε_{i,∞}(α i j)`. -/
noncomputable def inftyFamily (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i) : (Σ i : I, J i) → DcpoBilimit diag :=
  fun w ↦ epsInfty diag hI w.1 (α w.1 w.2)

@[simp] theorem inftyFamily_apply (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i) (w : Σ i : I, J i) :
    inftyFamily diag hI α w = epsInfty diag hI w.1 (α w.1 w.2) := rfl

/-- Stage directed family `ε_{i,∞} ∘ α_i` in `VInd.{v} (DcpoBilimit diag)` for a given `i : I`. -/
noncomputable def inftyStageInd (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i) (hdir : ∀ i : I, IsDirectedFamily (α i))
    (i : I) : VInd.{v} (DcpoBilimit diag) :=
  ⟨J i, epsInfty diag hI i ∘ α i, (hdir i).comp_monotone (epsInfty diag hI i).monotone⟩

theorem inftyStageInd_idx (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i) (hdir : ∀ i : I, IsDirectedFamily (α i)) (i : I) :
    (inftyStageInd diag hI α hdir i).Idx = J i := rfl
theorem inftyStageInd_fam (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i) (hdir : ∀ i : I, IsDirectedFamily (α i))
    (i : I) (j : J i) :
    (inftyStageInd diag hI α hdir i).fam j = epsInfty diag hI i (α i j) := rfl

/-- When each `α i` approximates `σ i`, `i ↦ ε_{i,∞} ∘ α_i` is monotone with respect to cofinality
in `VInd.{v} (DcpoBilimit diag)`. -/
theorem inftyStageInd_mono (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i) (hdir : ∀ i : I, IsDirectedFamily (α i))
    (σ : DcpoBilimit diag) (happrox : ∀ i : I, ApproximatesFamily ⟨J i, α i, hdir i⟩ (σ i)) :
    Monotone (inftyStageInd diag hI α hdir) := by
  intro i i' hii' j
  have hwb : VWayBelow.{v} ((diag.ep hii').emb (α i j)) ((diag.ep hii').emb (σ i)) :=
    (diag.ep hii').vWayBelow_emb_iff.mpr ((happrox i).vWayBelow j)
  have hle : (diag.ep hii').emb (σ i) ≤ dirSup (α i') (hdir i') := by
    rw [← σ.proj_apply hii', IsSupFamily.dirSup_eq (hdir i') (happrox i').isSupFamily]
    exact (diag.ep hii').emb_proj_le (σ i')
  obtain ⟨j', hj'⟩ := hwb (α i') (hdir i') hle
  refine ⟨j', ?_⟩
  change epsInfty diag hI i (α i j) ≤ epsInfty diag hI i' (α i' j')
  rw [← epsInfty_emb_apply diag hI hii' (α i j)]
  exact (epsInfty diag hI i').monotone hj'

/-- When each `α i` approximates `σ i`, `i ↦ inftyStageInd diag hI α hdir i` is directed in
`VInd.{v} (DcpoBilimit diag)`. -/
theorem isDirectedFamily_inftyStageInd (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i) (hdir : ∀ i : I, IsDirectedFamily (α i))
    (σ : DcpoBilimit diag) (happrox : ∀ i : I, ApproximatesFamily ⟨J i, α i, hdir i⟩ (σ i)) :
    IsDirectedFamily (inftyStageInd diag hI α hdir) :=
  hI.comp_monotone (inftyStageInd_mono diag hI α hdir σ happrox)

/-- If every `α i` is directed and approximates `σ i`, then `inftyFamily diag hI α` is directed in
`DcpoBilimit diag`. -/
theorem isDirectedFamily_inftyFamily (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i) (hdir : ∀ i : I, IsDirectedFamily (α i))
    (σ : DcpoBilimit diag) (happrox : ∀ i : I, ApproximatesFamily ⟨J i, α i, hdir i⟩ (σ i)) :
    IsDirectedFamily (inftyFamily diag hI α) :=
  (VInd.sigmaSup (inftyStageInd diag hI α hdir)
    (isDirectedFamily_inftyStageInd diag hI α hdir σ happrox)).directed

/-- If every `α i` is directed with supremum `σ i`, then `inftyFamily diag hI α` has supremum `σ`
in `DcpoBilimit diag`. -/
theorem isSupFamily_inftyFamily (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i) (hdir : ∀ i : I, IsDirectedFamily (α i))
    (σ : DcpoBilimit diag) (hsup : ∀ i : I, IsSupFamily (α i) (σ i)) :
    IsSupFamily (inftyFamily diag hI α) σ := by
  refine ⟨fun w ↦ ((epsInfty diag hI w.1).monotone ((hsup w.1).1 w.2)).trans
      (epsInfty_piInfty_le diag hI w.1 σ),
    fun τ hτ ↦ (isSupFamily_epsInfty_eval diag hI σ).2 τ fun i ↦ ?_⟩
  dsimp only; rw [← IsSupFamily.dirSup_eq (hdir i) (hsup i)]
  exact ((epsInfty diag hI i).continuous (α i) (hdir i)).2 τ fun j ↦ hτ ⟨i, j⟩

/-- If every `α i j` is way below `σ i`, then every `inftyFamily diag hI α w` is way below `σ` in
`DcpoBilimit diag`. -/
theorem vWayBelow_inftyFamily (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i) (σ : DcpoBilimit diag)
    (hwb : ∀ (i : I) (j : J i), VWayBelow.{v} (α i j) (σ i)) (w : Σ i : I, J i) :
    VWayBelow.{v} (inftyFamily diag hI α w) σ :=
  ((epPairInfty diag hI w.1).vWayBelow_emb_iff.mpr (hwb w.1 w.2)).trans_le
    (epsInfty_piInfty_le diag hI w.1 σ)

/-- Bundled element of `VInd.{v} (DcpoBilimit diag)` associated to stage families approximating
`σ i`. -/
noncomputable def inftyVInd (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i) (hdir : ∀ i : I, IsDirectedFamily (α i))
    (σ : DcpoBilimit diag) (happrox : ∀ i : I, ApproximatesFamily ⟨J i, α i, hdir i⟩ (σ i)) :
    VInd.{v} (DcpoBilimit diag) :=
  ⟨Σ i : I, J i, inftyFamily diag hI α, isDirectedFamily_inftyFamily diag hI α hdir σ happrox⟩

/-- If every `α i` is directed and approximates `σ i`, then `inftyVInd` approximates `σ`. -/
theorem approximatesFamily_inftyVInd (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i) (hdir : ∀ i : I, IsDirectedFamily (α i))
    (σ : DcpoBilimit diag) (happrox : ∀ i : I, ApproximatesFamily ⟨J i, α i, hdir i⟩ (σ i)) :
    ApproximatesFamily (inftyVInd diag hI α hdir σ happrox) σ :=
  ⟨vWayBelow_inftyFamily diag hI α σ (fun i j ↦ (happrox i).vWayBelow j),
   isSupFamily_inftyFamily diag hI α hdir σ (fun i ↦ (happrox i).isSupFamily)⟩

/-- Combined directedness and approximation statement for `inftyFamily` on `DcpoBilimit diag`. -/
theorem inftyFamily_directed_and_approximates (diag : EpDiagram.{v, u} I D)
    (hI : IsDirectedPreorder I) {J : I → Type v} (α : ∀ i : I, J i → D i)
    (hdir : ∀ i : I, IsDirectedFamily (α i)) (σ : DcpoBilimit diag)
    (happrox : ∀ i : I, ApproximatesFamily ⟨J i, α i, hdir i⟩ (σ i)) :
    ∃ hd : IsDirectedFamily (inftyFamily diag hI α),
      ApproximatesFamily ⟨Σ i : I, J i, inftyFamily diag hI α, hd⟩ σ :=
  ⟨isDirectedFamily_inftyFamily diag hI α hdir σ happrox,
   approximatesFamily_inftyVInd diag hI α hdir σ happrox⟩

/-- If every `α i j` is `v`-compact in `D i`, then every value of `inftyFamily diag hI α` is
`v`-compact in `DcpoBilimit diag`. -/
theorem isVCompact_inftyFamily (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i)
    (hc : ∀ (i : I) (j : J i), IsVCompact.{v} (α i j)) (w : Σ i : I, J i) :
    IsVCompact.{v} (inftyFamily diag hI α w) :=
  (epPairInfty diag hI w.1).isVCompact_emb_iff.mpr (hc w.1 w.2)
theorem isVCompact_inftyFamily_mk (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    {J : I → Type v} (α : ∀ i : I, J i → D i)
    (hc : ∀ (i : I) (j : J i), IsVCompact.{v} (α i j)) (i : I) (j : J i) :
    IsVCompact.{v} (inftyFamily diag hI α ⟨i, j⟩) :=
  isVCompact_inftyFamily diag hI α hc ⟨i, j⟩

/-- Structural continuity of `DcpoBilimit diag` induced by specified structural continuity on each
stage `D i`. -/
noncomputable def bilimitStructurallyContinuous (diag : EpDiagram.{v, u} I D)
    (hI : IsDirectedPreorder I) (sc : ∀ i : I, StructurallyContinuous.{v} (D i)) :
    StructurallyContinuous.{v} (DcpoBilimit diag) where
  approx σ := inftyVInd diag hI (fun i ↦ ((sc i).approx (σ i)).fam)
    (fun i ↦ ((sc i).approx (σ i)).directed) σ (fun i ↦ (sc i).isApprox (σ i))
  isApprox σ := approximatesFamily_inftyVInd diag hI (fun i ↦ ((sc i).approx (σ i)).fam)
    (fun i ↦ ((sc i).approx (σ i)).directed) σ (fun i ↦ (sc i).isApprox (σ i))
theorem isContinuousVdcpo_bilimit (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    (sc : ∀ i : I, StructurallyContinuous.{v} (D i)) :
    IsContinuousVdcpo.{v} (DcpoBilimit diag) :=
  (bilimitStructurallyContinuous diag hI sc).isContinuousVdcpo

/-- Structural algebraicity of `DcpoBilimit diag` induced by specified structural algebraicity on
each stage `D i`. -/
noncomputable def bilimitStructurallyAlgebraic (diag : EpDiagram.{v, u} I D)
    (hI : IsDirectedPreorder I) (sa : ∀ i : I, StructurallyAlgebraic.{v} (D i)) :
    StructurallyAlgebraic.{v} (DcpoBilimit diag) where
  approx σ := inftyVInd diag hI (fun i ↦ ((sa i).approx (σ i)).fam)
    (fun i ↦ ((sa i).approx (σ i)).directed) σ
    (fun i ↦ (sa i).toStructurallyContinuous.isApprox (σ i))
  isCompact σ := isVCompact_inftyFamily diag hI (fun i ↦ ((sa i).approx (σ i)).fam)
    (fun i j ↦ (sa i).isCompact (σ i) j)
  isSup σ := isSupFamily_inftyFamily diag hI (fun i ↦ ((sa i).approx (σ i)).fam)
    (fun i ↦ ((sa i).approx (σ i)).directed) σ (fun i ↦ (sa i).isSup (σ i))
theorem isAlgebraicVdcpo_bilimit (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    (sa : ∀ i : I, StructurallyAlgebraic.{v} (D i)) :
    IsAlgebraicVdcpo.{v} (DcpoBilimit diag) :=
  (bilimitStructurallyAlgebraic diag hI sa).isAlgebraicVdcpo

/-- Small basis on `DcpoBilimit diag` assembled from specified small bases `sb i` on each stage
`D i`, with carrier `Σ i : I, (sb i).Carrier` and map
`⟨i, b⟩ ↦ epsInfty diag hI i ((sb i).map b)`. -/
noncomputable def bilimitSmallBasis (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    (sb : ∀ i : I, SmallBasis.{v} (D i)) : SmallBasis.{v} (DcpoBilimit diag) :=
  let β : (Σ i : I, (sb i).Carrier) → DcpoBilimit diag := inftyFamily diag hI (fun i ↦ (sb i).map)
  have hlsInf := isLocallySmallOrder_bilimit diag (fun i ↦ (sb i).isLocallySmallOrder)
  let scInf := bilimitStructurallyContinuous diag hI (fun i ↦ (sb i).toStructurallyContinuous)
  have hsmall : ∀ (w : Σ i : I, (sb i).Carrier) (σ : DcpoBilimit diag),
      Small.{v} (PLift (VWayBelow.{v} (β w) σ)) :=
    fun w σ ↦ scInf.isLocallySmallOrder_iff_vWayBelow_small.mp hlsInf (β w) σ
  let hw : ∀ (w : Σ i : I, (sb i).Carrier) (σ : DcpoBilimit diag),
      SmallTypeData.{v, 0} (PLift (VWayBelow.{v} (β w) σ)) :=
    fun w σ ↦ Classical.choice (nonempty_smallTypeData_iff_small.mpr (hsmall w σ))
  SmallBasis.ofSubbasis β (fun w σ ↦ (hw w σ).1) (fun w σ ↦ (hw w σ).2)
    (fun σ ↦ Σ i : I, (sb i).ddsetIdx (σ i))
    (fun σ u ↦ ⟨⟨u.1, u.2.1⟩, (hw ⟨u.1, u.2.1⟩ σ).2.symm
      ⟨((epPairInfty diag hI u.1).vWayBelow_emb_iff.mpr
        ((sb u.1).vWayBelow_of_carrier u.2.2)).trans_le (epsInfty_piInfty_le diag hI u.1 σ)⟩⟩)
    (fun σ ↦ isDirectedFamily_inftyFamily diag hI (fun i ↦ (sb i).ddsetFam (σ i))
      (fun i ↦ (sb i).directed_approx (σ i)) σ
      (fun i ↦ (sb i).toStructurallyContinuous.isApprox (σ i)))
    (fun σ ↦ isSupFamily_inftyFamily diag hI (fun i ↦ (sb i).ddsetFam (σ i))
      (fun i ↦ (sb i).directed_approx (σ i)) σ (fun i ↦ (sb i).sup_approx (σ i)))
@[simp] theorem bilimitSmallBasis_carrier (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    (sb : ∀ i : I, SmallBasis.{v} (D i)) :
    (bilimitSmallBasis diag hI sb).Carrier = (Σ i : I, (sb i).Carrier) := rfl
@[simp] theorem bilimitSmallBasis_map (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    (sb : ∀ i : I, SmallBasis.{v} (D i)) :
    (bilimitSmallBasis diag hI sb).map = inftyFamily diag hI (fun i ↦ (sb i).map) := rfl
theorem isSmallBasisMap_inftyFamily (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    (sb : ∀ i : I, SmallBasis.{v} (D i)) :
    IsSmallBasisMap.{v} (inftyFamily diag hI (fun i ↦ (sb i).map)) :=
  (bilimitSmallBasis diag hI sb).isSmallBasisMap

/-- Small compact basis on `DcpoBilimit diag` assembled from specified small compact bases `scb i`
on each stage `D i`. -/
noncomputable def bilimitSmallCompactBasis (diag : EpDiagram.{v, u} I D) (hI : IsDirectedPreorder I)
    (scb : ∀ i : I, SmallCompactBasis.{v} (D i)) : SmallCompactBasis.{v} (DcpoBilimit diag) :=
  (bilimitSmallBasis diag hI (fun i ↦ (scb i).toSmallBasis)).toSmallCompactBasis
    (isVCompact_inftyFamily diag hI (fun i ↦ (scb i).map) (fun i b ↦ (scb i).compact_map b))
@[simp] theorem bilimitSmallCompactBasis_carrier (diag : EpDiagram.{v, u} I D)
    (hI : IsDirectedPreorder I) (scb : ∀ i : I, SmallCompactBasis.{v} (D i)) :
    (bilimitSmallCompactBasis diag hI scb).Carrier = (Σ i : I, (scb i).Carrier) := rfl
@[simp] theorem bilimitSmallCompactBasis_map (diag : EpDiagram.{v, u} I D)
    (hI : IsDirectedPreorder I) (scb : ∀ i : I, SmallCompactBasis.{v} (D i)) :
    (bilimitSmallCompactBasis diag hI scb).map = inftyFamily diag hI (fun i ↦ (scb i).map) := rfl
theorem isSmallCompactBasisMap_inftyFamily (diag : EpDiagram.{v, u} I D)
    (hI : IsDirectedPreorder I) (scb : ∀ i : I, SmallCompactBasis.{v} (D i)) :
    IsSmallCompactBasisMap.{v} (inftyFamily diag hI (fun i ↦ (scb i).map)) :=
  (bilimitSmallCompactBasis diag hI scb).isSmallCompactBasisMap
end BilimitContinuity

/-! ## Single step functions -/

section SingleStepFunctions
universe v u₁ u₂
variable {D : Type u₁} {E : Type u₂} [PartialOrder D] [PartialOrder E] [IsVdcpo.{v} E] [OrderBot E]

/-- Constructive single step function `(d ⇒ e) : D → E` from a locally `v`-small poset `D` to a
pointed `v`-dcpo `E`, sending `x` to the supremum of the constant-`e` family indexed by the `Type v`
subsingleton representing `d ≤ x`. -/
noncomputable def singleStepFun (hD : IsLocallySmallOrder.{v} D) (d : D) (e : E) (x : D) : E :=
  let _ : Small.{v} (PLift (d ≤ x)) := hD d x
  have _ : Subsingleton (Shrink.{v} (PLift (d ≤ x))) :=
    (equivShrink (PLift (d ≤ x))).symm.injective.subsingleton
  subsingletonSup (fun _ : Shrink.{v} (PLift (d ≤ x)) ↦ e)

@[simp] theorem singleStepFun_le_iff (hD : IsLocallySmallOrder.{v} D) {d x : D} {e y : E} :
    singleStepFun hD d e x ≤ y ↔ (d ≤ x → e ≤ y) := by
  let _ : Small.{v} (PLift (d ≤ x)) := hD d x
  have _ : Subsingleton (Shrink.{v} (PLift (d ≤ x))) :=
    (equivShrink (PLift (d ≤ x))).symm.injective.subsingleton
  change subsingletonSup (fun _ : Shrink.{v} (PLift (d ≤ x)) ↦ e) ≤ y ↔ _
  rw [subsingletonSup_le_iff]
  exact ⟨fun h hdx ↦ h (equivShrink (PLift (d ≤ x)) ⟨hdx⟩),
    fun h p ↦ h ((equivShrink (PLift (d ≤ x))).symm p).down⟩

/-- Independence of the `Type v` subsingleton witness: `singleStepFun hD d e x` equals
`subsingletonSup (fun _ : P ↦ e)` for any `P : Type v` logically equivalent to `d ≤ x`. -/
theorem singleStepFun_eq_subsingletonSup (hD : IsLocallySmallOrder.{v} D) (d : D) (e : E) (x : D)
    {P : Type v} [Subsingleton P] (hP : Nonempty P ↔ d ≤ x) :
    singleStepFun hD d e x = subsingletonSup (fun _ : P ↦ e) :=
  le_antisymm
    ((singleStepFun_le_iff hD).mpr fun hdx ↦
      let ⟨p⟩ := hP.mpr hdx; le_subsingletonSup (fun _ : P ↦ e) p)
    ((subsingletonSup_le_iff (fun _ : P ↦ e)).mpr fun p ↦
      (singleStepFun_le_iff hD).mp le_rfl (hP.mp ⟨p⟩))

theorem singleStepFun_of_le (hD : IsLocallySmallOrder.{v} D) {d x : D} (e : E) (h : d ≤ x) :
    singleStepFun hD d e x = e :=
  le_antisymm ((singleStepFun_le_iff hD).mpr fun _ ↦ le_rfl)
    ((singleStepFun_le_iff hD).mp le_rfl h)
@[simp] theorem singleStepFun_self (hD : IsLocallySmallOrder.{v} D) (d : D) (e : E) :
    singleStepFun hD d e d = e := singleStepFun_of_le hD e le_rfl
theorem singleStepFun_of_not_le (hD : IsLocallySmallOrder.{v} D) {d x : D} (e : E) (h : ¬ d ≤ x) :
    singleStepFun hD d e x = ⊥ :=
  le_antisymm ((singleStepFun_le_iff hD).mpr fun hdx ↦ (h hdx).elim) bot_le
@[simp] theorem singleStepFun_bot (hD : IsLocallySmallOrder.{v} D) (d x : D) :
    singleStepFun hD d (⊥ : E) x = ⊥ :=
  le_antisymm ((singleStepFun_le_iff hD).mpr fun _ ↦ le_rfl) bot_le
theorem monotone_singleStepFun (hD : IsLocallySmallOrder.{v} D) (d : D) (e : E) :
    Monotone (singleStepFun hD d e) :=
  fun _ _ hxy ↦ (singleStepFun_le_iff hD).mpr fun hdx ↦
    (singleStepFun_le_iff hD).mp le_rfl (hdx.trans hxy)

variable [IsVdcpo.{v} D]

/-- If `d : D` is `v`-compact, then `singleStepFun hD d e : D → E` is `v`-Scott continuous. -/
theorem isVdcpoContinuous_singleStepFun (hD : IsLocallySmallOrder.{v} D) {d : D}
    (hd : IsVCompact.{v} d) (e : E) : IsVdcpoContinuous.{v} (singleStepFun hD d e) := by
  intro I α hα
  refine ⟨fun i ↦ (singleStepFun_le_iff hD).mpr fun hdi ↦
      (singleStepFun_of_le hD e (hdi.trans (le_dirSup α hα i))).ge,
    fun y hy ↦ (singleStepFun_le_iff hD).mpr fun hdSup ↦ ?_⟩
  obtain ⟨i, hdi⟩ := hd α hα hdSup
  exact (singleStepFun_of_le hD e hdi).symm.trans_le (hy i)

/-- Bundled `v`-Scott continuous single step function `(d ⇒ e) : VScottHom.{v} D E` for a
`v`-compact threshold `d : D`. -/
noncomputable def singleStepScottHom (hD : IsLocallySmallOrder.{v} D) {d : D}
    (hd : IsVCompact.{v} d) (e : E) : VScottHom.{v} D E :=
  ⟨singleStepFun hD d e, isVdcpoContinuous_singleStepFun hD hd e⟩
@[simp] theorem singleStepScottHom_apply (hD : IsLocallySmallOrder.{v} D) {d : D}
    (hd : IsVCompact.{v} d) (e : E) (x : D) :
    singleStepScottHom hD hd e x = singleStepFun hD d e x := rfl

/-- Galois-style order characterization: `singleStepScottHom hD hd e ≤ f ↔ e ≤ f d` for every
`f : VScottHom.{v} D E`. -/
theorem singleStepScottHom_le_iff (hD : IsLocallySmallOrder.{v} D) {d : D}
    (hd : IsVCompact.{v} d) {e : E} {f : VScottHom.{v} D E} :
    singleStepScottHom hD hd e ≤ f ↔ e ≤ f d :=
  ⟨fun h ↦ (singleStepFun_self hD d e).symm.trans_le (h d),
   fun h _ ↦ (singleStepFun_le_iff hD).mpr fun hdx ↦ h.trans (f.monotone hdx)⟩

/-- If `d : D` and `e : E` are both `v`-compact, then `singleStepScottHom hD hd e` is `v`-compact
in the exponential `VScottHom.{v} D E`. -/
theorem isVCompact_singleStepScottHom (hD : IsLocallySmallOrder.{v} D) {d : D}
    (hd : IsVCompact.{v} d) {e : E} (he : IsVCompact.{v} e) :
    IsVCompact.{v} (singleStepScottHom hD hd e) := by
  intro I α hα hle
  have heSup : e ≤ dirSup (fun i : I ↦ α i d) (isDirectedFamily_apply α hα d) := by
    rw [← VScottHom.dirSup_apply α hα d]
    exact (singleStepScottHom_le_iff hD hd).mp hle
  obtain ⟨i, hi⟩ := he (fun i : I ↦ α i d) (isDirectedFamily_apply α hα d) heSup
  exact ⟨i, (singleStepScottHom_le_iff hD hd).mpr hi⟩
end SingleStepFunctions

/-! ## Finite joins in `v`-sup-lattices and `v`-sup-completeness of exponentials -/

section VSupLatticeAPI
universe v u u₁ u₂

section FiniteJoins
variable {P : Type u} [PartialOrder P] [IsVSupLattice.{v} P]

/-- Canonical least element `⋁ ∅` of a `v`-sup-lattice `P`, defined as the supremum over
`PEmpty.{v + 1}`. -/
noncomputable def vSupBot : P := vSup (PEmpty.elim : PEmpty.{v + 1} → P)
theorem vSupBot_le (x : P) : (vSupBot.{v} : P) ≤ x := vSup_le _ isEmptyElim
@[simp] theorem le_vSupBot_iff {x : P} : x ≤ (vSupBot.{v} : P) ↔ x = vSupBot.{v} :=
  ⟨fun h ↦ le_antisymm h (vSupBot_le x), fun h ↦ h.le⟩
@[simp] theorem vSupBot_eq_bot [OrderBot P] : (vSupBot.{v} : P) = ⊥ :=
  le_antisymm (vSupBot_le ⊥) bot_le

variable (P) in
/-- Canonical `OrderBot` structure induced on a `v`-sup-lattice `P` when not already equipped with
`OrderBot`. -/
@[instance_reducible] noncomputable def IsVSupLattice.toOrderBot : OrderBot P where
  bot := vSupBot.{v}; bot_le := vSupBot_le

/-- Canonical binary join `x ∨ y` in a `v`-sup-lattice `P`, defined as the `vSup` over
`TwoType.{v}`. -/
noncomputable def vSupJoin (x y : P) : P :=
  vSup (Sum.elim (fun _ : PUnit.{v + 1} ↦ x) (fun _ : PUnit.{v + 1} ↦ y) : TwoType.{v} → P)
theorem le_vSupJoin_left (x y : P) : x ≤ vSupJoin.{v} x y :=
  le_vSup (Sum.elim (fun _ : PUnit.{v + 1} ↦ x) (fun _ : PUnit.{v + 1} ↦ y)) twoZero
theorem le_vSupJoin_right (x y : P) : y ≤ vSupJoin.{v} x y :=
  le_vSup (Sum.elim (fun _ : PUnit.{v + 1} ↦ x) (fun _ : PUnit.{v + 1} ↦ y)) twoOne
theorem vSupJoin_le {x y z : P} (hx : x ≤ z) (hy : y ≤ z) : vSupJoin.{v} x y ≤ z :=
  vSup_le _ fun | Sum.inl _ => hx | Sum.inr _ => hy
@[simp] theorem vSupJoin_le_iff {x y z : P} : vSupJoin.{v} x y ≤ z ↔ x ≤ z ∧ y ≤ z :=
  ⟨fun h ↦ ⟨(le_vSupJoin_left x y).trans h, (le_vSupJoin_right x y).trans h⟩,
   fun ⟨hx, hy⟩ ↦ vSupJoin_le hx hy⟩
theorem isLUB_vSupJoin (x y : P) : IsLUB {x, y} (vSupJoin.{v} x y) :=
  ⟨by rintro w (rfl | rfl); exacts [le_vSupJoin_left w y, le_vSupJoin_right x w],
   fun _ hz ↦ vSupJoin_le (hz (Set.mem_insert x {y}))
     (hz (Set.mem_insert_of_mem x (Set.mem_singleton y)))⟩
@[simp] theorem vSupJoin_bot_left (x : P) : vSupJoin.{v} (vSupBot.{v} : P) x = x :=
  le_antisymm (vSupJoin_le (vSupBot_le x) le_rfl) (le_vSupJoin_right _ x)
@[simp] theorem vSupJoin_bot_right (x : P) : vSupJoin.{v} x (vSupBot.{v} : P) = x :=
  le_antisymm (vSupJoin_le le_rfl (vSupBot_le x)) (le_vSupJoin_left x _)
theorem vSupJoin_comm (x y : P) : vSupJoin.{v} x y = vSupJoin.{v} y x :=
  le_antisymm (vSupJoin_le (le_vSupJoin_right y x) (le_vSupJoin_left y x))
    (vSupJoin_le (le_vSupJoin_right x y) (le_vSupJoin_left x y))
theorem vSupJoin_assoc (x y z : P) :
    vSupJoin.{v} (vSupJoin.{v} x y) z = vSupJoin.{v} x (vSupJoin.{v} y z) :=
  le_antisymm
    (vSupJoin_le (vSupJoin_le (le_vSupJoin_left _ _)
      ((le_vSupJoin_left y z).trans (le_vSupJoin_right _ _)))
      ((le_vSupJoin_right y z).trans (le_vSupJoin_right _ _)))
    (vSupJoin_le ((le_vSupJoin_left x y).trans (le_vSupJoin_left _ _))
      (vSupJoin_le ((le_vSupJoin_right x y).trans (le_vSupJoin_left _ _))
        (le_vSupJoin_right _ _)))
@[simp] theorem vSupJoin_idem (x : P) : vSupJoin.{v} x x = x :=
  le_antisymm (vSupJoin_le le_rfl le_rfl) (le_vSupJoin_left x x)
theorem vSupJoin_mono {x₁ x₂ y₁ y₂ : P} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    vSupJoin.{v} x₁ y₁ ≤ vSupJoin.{v} x₂ y₂ :=
  vSupJoin_le (hx.trans (le_vSupJoin_left x₂ y₂)) (hy.trans (le_vSupJoin_right x₂ y₂))
@[simp] theorem vSupJoin_eq_sup {Q : Type u} [SemilatticeSup Q] [IsVSupLattice.{v} Q] (x y : Q) :
    vSupJoin.{v} x y = x ⊔ y := (isLUB_vSupJoin x y).unique isLUB_pair

variable (P) in
/-- Canonical `SemilatticeSup` structure induced on a `v`-sup-lattice `P`. -/
@[instance_reducible] noncomputable def IsVSupLattice.toSemilatticeSup : SemilatticeSup P :=
  { ‹PartialOrder P› with
    sup := vSupJoin.{v}, le_sup_left := le_vSupJoin_left,
    le_sup_right := le_vSupJoin_right, sup_le := fun _ _ _ ↦ vSupJoin_le }

theorem dirSup_eq_vSup [IsVdcpo.{v} P] {I : Type v} (α : I → P) (hα : IsDirectedFamily α) :
    dirSup α hα = vSup α := (isSupFamily_dirSup α hα).unique (isSupFamily_vSup α)
theorem isVCompact_vSupBot [IsVdcpo.{v} P] : IsVCompact.{v} (vSupBot.{v} : P) :=
  fun _ _ hα _ ↦ let ⟨i⟩ := hα.nonempty; ⟨i, vSupBot_le _⟩
theorem vWayBelow_vSupJoin_left [IsVdcpo.{v} P] {x₁ x₂ z : P} (h₁ : VWayBelow.{v} x₁ z)
    (h₂ : VWayBelow.{v} x₂ z) : VWayBelow.{v} (vSupJoin.{v} x₁ x₂) z :=
  vWayBelow_of_isLUB_pair (isLUB_vSupJoin x₁ x₂) h₁ h₂
theorem isVCompact_vSupJoin [IsVdcpo.{v} P] {x y : P} (hx : IsVCompact.{v} x)
    (hy : IsVCompact.{v} y) : IsVCompact.{v} (vSupJoin.{v} x y) :=
  isVCompact_of_isLUB_pair (isLUB_vSupJoin x y) hx hy
end FiniteJoins

/-- Transfer `IsVSupLattice.{v}` across an order isomorphism `P ≃o Q`. -/
theorem IsVSupLattice.ofOrderIso {P : Type u₁} {Q : Type u₂} [PartialOrder P] [PartialOrder Q]
    [IsVSupLattice.{v} P] (e : P ≃o Q) : IsVSupLattice.{v} Q :=
  ⟨fun α ↦ ⟨e (vSup (e.symm ∘ α)), ⟨fun i ↦ e.symm_apply_le.mp (le_vSup (e.symm ∘ α) i),
    fun _ hy ↦ e.le_symm_apply.mp (vSup_le (e.symm ∘ α) fun i ↦ e.symm.monotone (hy i))⟩⟩⟩

/-- Transfer `IsVSupLattice.{v}` across a `VdcpoIso.{v} D E`. -/
theorem VdcpoIso.isVSupLattice {D : Type u₁} {E : Type u₂} [PartialOrder D] [PartialOrder E]
    [IsVdcpo.{v} D] [IsVdcpo.{v} E] [IsVSupLattice.{v} D] (e : VdcpoIso.{v} D E) :
    IsVSupLattice.{v} E := IsVSupLattice.ofOrderIso e.toOrderIso

/-- `Lifting.{v, u} PUnit` is a `v`-sup-lattice via its order isomorphism with `Omega.{v}`. -/
instance instIsVSupLatticeLiftingPUnit : IsVSupLattice.{v} (Lifting.{v, u} PUnit.{u + 1}) :=
  IsVSupLattice.ofOrderIso liftingPUnitOrderIsoOmega.{v, u}.symm

section ExponentialSupLattice
variable {D : Type u₁} {E : Type u₂} [PartialOrder D] [PartialOrder E]
  [IsVdcpo.{v} D] [IsVdcpo.{v} E] [IsVSupLattice.{v} E]

/-- Pointwise `v`-supremum of an arbitrary `Type v`-indexed family in `VScottHom.{v} D E`, which is
`v`-Scott continuous because `v`-suprema commute with directed `v`-suprema in `E`. -/
noncomputable def vScottHomVSup {I : Type v} (α : I → VScottHom.{v} D E) : VScottHom.{v} D E where
  toFun x := vSup (fun i : I ↦ α i x)
  continuous' := by
    have hm : Monotone (fun x : D ↦ vSup (fun i : I ↦ α i x)) :=
      fun _ y hxy ↦ vSup_le _ fun i ↦ ((α i).monotone hxy).trans (le_vSup (fun i' ↦ α i' y) i)
    rw [isVdcpoContinuous_of_monotone_iff.{v} hm]; intro J β hβ
    refine vSup_le _ fun i ↦ ?_; rw [(α i).map_dirSup β hβ]
    exact dirSup_le _ _ fun j ↦ (le_vSup (fun i' : I ↦ α i' (β j)) i).trans
      (le_dirSup (fun j' : J ↦ vSup (fun i' : I ↦ α i' (β j'))) (hβ.comp_monotone hm) j)

private theorem isSupFamily_vScottHomVSup {I : Type v} (α : I → VScottHom.{v} D E) :
    IsSupFamily α (vScottHomVSup α) :=
  ⟨fun i x ↦ le_vSup (fun i' : I ↦ α i' x) i,
   fun _ hg x ↦ vSup_le (fun i' : I ↦ α i' x) fun i ↦ hg i x⟩

/-- The exponential `VScottHom.{v} D E` is a `v`-sup-lattice whenever `E` is, with `vSup` computed
pointwise. -/
instance instIsVSupLatticeVScottHom : IsVSupLattice.{v, max u₁ u₂} (VScottHom.{v} D E) :=
  ⟨fun α ↦ ⟨vScottHomVSup α, isSupFamily_vScottHomVSup α⟩⟩

@[simp] theorem VScottHom.vSup_apply {I : Type v} (α : I → VScottHom.{v} D E) (x : D) :
    (vSup α) x = vSup (fun i : I ↦ α i x) :=
  congrArg (· x) (IsSupFamily.vSup_eq (isSupFamily_vScottHomVSup α))
@[simp] theorem VScottHom.vSupBot_apply (x : D) :
    (vSupBot.{v} : VScottHom.{v} D E) x = vSupBot.{v} := by
  change (vSup (PEmpty.elim : PEmpty.{v + 1} → VScottHom.{v} D E)) x = _
  rw [VScottHom.vSup_apply]; exact congrArg vSup (funext fun i ↦ i.elim)
@[simp] theorem VScottHom.vSupJoin_apply (f g : VScottHom.{v} D E) (x : D) :
    (vSupJoin.{v} f g) x = vSupJoin.{v} (f x) (g x) := by
  change (vSup (Sum.elim (fun _ : PUnit.{v + 1} ↦ f) (fun _ : PUnit.{v + 1} ↦ g))) x = _
  rw [VScottHom.vSup_apply]; exact congrArg vSup (funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl)
end ExponentialSupLattice
end VSupLatticeAPI

/-! ## Directification of arbitrary families via finite joins -/

section Directification
universe v u u'
variable {P : Type u} [PartialOrder P] [IsVSupLattice.{v} P] {I : Type u'}

/-- Directification `ᾱ : List I → P` of a family `α : I → P` in a `v`-sup-lattice `P`, sending
`[]` to `vSupBot` and `i :: l` to `vSupJoin (α i) (directification α l)`. -/
noncomputable def directification (α : I → P) : List I → P
  | [] => vSupBot.{v}
  | i :: l => vSupJoin.{v} (α i) (directification α l)

@[simp] theorem directification_nil (α : I → P) :
    directification.{v} α [] = (vSupBot.{v} : P) := rfl
@[simp] theorem directification_cons (α : I → P) (i : I) (l : List I) :
    directification.{v} α (i :: l) = vSupJoin.{v} (α i) (directification.{v} α l) := rfl
theorem directification_singleton (α : I → P) (i : I) :
    directification.{v} α [i] = α i := by simp
theorem directification_append (α : I → P) : ∀ l₁ l₂ : List I,
    directification.{v} α (l₁ ++ l₂) =
      vSupJoin.{v} (directification.{v} α l₁) (directification.{v} α l₂)
  | [], _ => by simp
  | _ :: l₁, l₂ => by simp [directification_append α l₁ l₂, vSupJoin_assoc]

@[simp] theorem directification_le_iff {α : I → P} {l : List I} {x : P} :
    directification.{v} α l ≤ x ↔ ∀ i ∈ l, α i ≤ x := by
  induction l with
  | nil => simp [vSupBot_le]
  | cons i l ih => simp [ih]
theorem le_directification_of_mem {α : I → P} {i : I} {l : List I} (hi : i ∈ l) :
    α i ≤ directification.{v} α l := directification_le_iff.mp le_rfl i hi
theorem directification_mono_sublist {α : I → P} {l₁ l₂ : List I} (h : l₁ ⊆ l₂) :
    directification.{v} α l₁ ≤ directification.{v} α l₂ :=
  directification_le_iff.mpr fun _ hi ↦ le_directification_of_mem (h hi)

/-- For any family `α : I → P` in a `v`-sup-lattice `P`, `directification α : List I → P` is
directed via list concatenation `++`. -/
theorem isDirectedFamily_directification (α : I → P) : IsDirectedFamily (directification.{v} α) :=
  ⟨⟨[]⟩, fun l₁ l₂ ↦ ⟨l₁ ++ l₂,
    (le_vSupJoin_left _ _).trans_eq (directification_append α l₁ l₂).symm,
    (le_vSupJoin_right _ _).trans_eq (directification_append α l₁ l₂).symm⟩⟩

theorem isUpperBoundFamily_directification_iff {α : I → P} {x : P} :
    IsUpperBoundFamily (directification.{v} α) x ↔ IsUpperBoundFamily α x :=
  ⟨fun h i ↦ by simpa using h [i], fun h _ ↦ directification_le_iff.mpr fun i _ ↦ h i⟩

/-- `directification α` has the exact same least upper bounds as `α`. -/
theorem isSupFamily_directification_iff {α : I → P} {x : P} :
    IsSupFamily (directification.{v} α) x ↔ IsSupFamily α x :=
  and_congr isUpperBoundFamily_directification_iff
    (forall_congr' fun _ ↦ imp_congr_left isUpperBoundFamily_directification_iff)
theorem isSupFamily_directification {J : Type v} (α : J → P) :
    IsSupFamily (directification.{v} α) (vSup α) :=
  isSupFamily_directification_iff.mpr (isSupFamily_vSup α)
theorem dirSup_directification [IsVdcpo.{v} P] {J : Type v} (α : J → P) :
    dirSup (directification.{v} α) (isDirectedFamily_directification α) = vSup α :=
  IsSupFamily.dirSup_eq (isDirectedFamily_directification α) (isSupFamily_directification α)

/-- The elements of `directification α` lying below `x` form a directed family via `++`. -/
theorem isDirectedFamily_directification_below (α : I → P) (x : P) :
    IsDirectedFamily (fun w : { l : List I // directification.{v} α l ≤ x } ↦
      directification.{v} α w.1) :=
  ⟨⟨⟨[], vSupBot_le x⟩⟩, fun ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦
    ⟨⟨l₁ ++ l₂, (directification_append α l₁ l₂).le.trans (vSupJoin_le hl₁ hl₂)⟩,
      (le_vSupJoin_left _ _).trans_eq (directification_append α l₁ l₂).symm,
      (le_vSupJoin_right _ _).trans_eq (directification_append α l₁ l₂).symm⟩⟩

/-- If `x` is the supremum of the elements of `α` below `x`, then `x` is also the supremum of the
elements of `directification α` below `x`. -/
theorem isSupFamily_directification_below {α : I → P} {x : P}
    (h : IsSupFamily (fun w : { i : I // α i ≤ x } ↦ α w.1) x) :
    IsSupFamily (fun w : { l : List I // directification.{v} α l ≤ x } ↦
      directification.{v} α w.1) x :=
  ⟨fun w ↦ w.2, fun y hy ↦ h.2 y fun w ↦ by
    have hw : directification.{v} α [w.1] ≤ x := by simpa using w.2
    simpa using hy ⟨[w.1], hw⟩⟩

/-- If every value `α i` in a `v`-sup-complete `v`-dcpo `P` is `v`-compact, then every element of
`directification α` is `v`-compact. -/
theorem isVCompact_directification [IsVdcpo.{v} P] {α : I → P}
    (hc : ∀ i : I, IsVCompact.{v} (α i)) :
    ∀ l : List I, IsVCompact.{v} (directification.{v} α l)
  | [] => isVCompact_vSupBot
  | i :: l => isVCompact_vSupJoin (hc i) (isVCompact_directification hc l)
end Directification

/-- A `v`-dcpo `P` equipped with a least element `bot` and binary joins `join` is a
`v`-sup-lattice, proved by taking directed suprema of finite list joins. -/
theorem isVSupLattice_of_finJoins.{v, u} {P : Type u} [PartialOrder P] [IsVdcpo.{v} P]
    (bot : P) (hbot : ∀ x : P, bot ≤ x) (join : P → P → P)
    (hjoin : ∀ x y : P, IsLUB {x, y} (join x y)) : IsVSupLattice.{v} P := by
  refine ⟨fun {I} α ↦ ?_⟩
  let foldJ : List I → P := fun l ↦ List.foldr (fun i acc ↦ join (α i) acc) bot l
  have hle_iff : ∀ (l : List I) (x : P), foldJ l ≤ x ↔ ∀ i ∈ l, α i ≤ x := fun l ↦ by
    induction l with
    | nil => exact fun x ↦ ⟨fun _ _ hi ↦ (List.not_mem_nil hi).elim, fun _ ↦ hbot x⟩
    | cons i l ih =>
      intro x; refine ⟨fun h j hj ↦ ?_, fun h ↦ (hjoin (α i) (foldJ l)).2 fun w hw ↦ ?_⟩
      · rcases List.mem_cons.mp hj with hji | hjl
        · exact hji ▸ ((hjoin (α i) (foldJ l)).1 (Set.mem_insert _ _)).trans h
        · exact (ih x).mp (((hjoin (α i) (foldJ l)).1
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))).trans h) j hjl
      · rcases hw with rfl | rfl
        · exact h i List.mem_cons_self
        · exact (ih x).mpr fun j hj ↦ h j (List.mem_cons_of_mem i hj)
  have hdir : IsDirectedFamily foldJ := ⟨⟨[]⟩, fun l₁ l₂ ↦ ⟨l₁ ++ l₂,
    (hle_iff l₁ _).mpr fun i hi ↦ (hle_iff (l₁ ++ l₂) _).mp le_rfl i (List.mem_append_left l₂ hi),
    (hle_iff l₂ _).mpr fun i hi ↦ (hle_iff (l₁ ++ l₂) _).mp le_rfl i (List.mem_append_right l₁ hi)⟩⟩
  refine ⟨dirSup foldJ hdir, ⟨fun i ↦ ?_, fun y hy ↦ dirSup_le foldJ hdir fun l ↦
    (hle_iff l y).mpr fun i _ ↦ hy i⟩⟩
  exact ((hle_iff [i] (foldJ [i])).mp le_rfl i List.mem_cons_self).trans (le_dirSup foldJ hdir [i])

/-- Every `v`-dcpo with `OrderBot` and `SemilatticeSup` is a `v`-sup-lattice. -/
theorem isVSupLattice_of_orderBot_semilatticeSup.{v, u} (P : Type u) [SemilatticeSup P]
    [OrderBot P] [IsVdcpo.{v} P] : IsVSupLattice.{v} P :=
  isVSupLattice_of_finJoins ⊥ (fun _ ↦ bot_le) (· ⊔ ·) (fun _ _ ↦ isLUB_pair)

/-! ## Exponentials with small compact bases -/

section ExponentialCompactBasis
universe v u₁ u₂
variable {D : Type u₁} {E : Type u₂} [PartialOrder D] [PartialOrder E]
  [IsVdcpo.{v} D] [IsVdcpo.{v} E]

section PointedStepSupremum
variable [OrderBot E]

/-- Map `(b, c) ↦ (β_D(b) ⇒ β_E(c))` from `scbD.Carrier × scbE.Carrier` into `VScottHom.{v} D E`
for a pointed `v`-dcpo `E`. -/
noncomputable def basisSingleStep (scbD : SmallCompactBasis.{v} D) (scbE : SmallCompactBasis.{v} E)
    (p : scbD.Carrier × scbE.Carrier) : VScottHom.{v} D E :=
  singleStepScottHom scbD.isLocallySmallOrder (scbD.compact_map p.1) (scbE.map p.2)

theorem basisSingleStep_le_iff (scbD : SmallCompactBasis.{v} D)
    (scbE : SmallCompactBasis.{v} E) {p : scbD.Carrier × scbE.Carrier} {f : VScottHom.{v} D E} :
    basisSingleStep scbD scbE p ≤ f ↔ scbE.map p.2 ≤ f (scbD.map p.1) :=
  singleStepScottHom_le_iff scbD.isLocallySmallOrder (scbD.compact_map p.1)

theorem isVCompact_basisSingleStep (scbD : SmallCompactBasis.{v} D)
    (scbE : SmallCompactBasis.{v} E) (p : scbD.Carrier × scbE.Carrier) :
    IsVCompact.{v} (basisSingleStep scbD scbE p) :=
  isVCompact_singleStepScottHom scbD.isLocallySmallOrder (scbD.compact_map p.1)
    (scbE.compact_map p.2)

/-- Every `v`-Scott continuous map `f : VScottHom.{v} D E` is the supremum of the basis single step
functions `(β_D(b) ⇒ β_E(c))` lying below `f`. -/
theorem isSupFamily_basisSingleStep_below (scbD : SmallCompactBasis.{v} D)
    (scbE : SmallCompactBasis.{v} E) (f : VScottHom.{v} D E) :
    IsSupFamily (fun w : { p : scbD.Carrier × scbE.Carrier // basisSingleStep scbD scbE p ≤ f } ↦
      basisSingleStep scbD scbE w.1) f := by
  refine ⟨fun w ↦ w.2, fun g hg ↦ scbD.toSmallBasis.vScottHom_le_iff.mpr fun b ↦ ?_⟩
  refine (scbE.sup_below (f (scbD.map b))).2 (g (scbD.map b)) fun w ↦ ?_
  have hle : basisSingleStep scbD scbE (b, w.1) ≤ f :=
    (basisSingleStep_le_iff scbD scbE).mpr (scbE.le_of_carrier w.2)
  exact (basisSingleStep_le_iff scbD scbE).mp (hg ⟨(b, w.1), hle⟩)
end PointedStepSupremum

section SupCompleteExponential
variable [IsVSupLattice.{v} E]

/-- Single-step subbasis map `σ : scbD.Carrier × scbE.Carrier → VScottHom.{v} D E` for a
`v`-sup-complete `v`-dcpo `E` (using the canonical `OrderBot` induced by `IsVSupLattice.{v} E`). -/
noncomputable def expStepMap (scbD : SmallCompactBasis.{v} D) (scbE : SmallCompactBasis.{v} E)
    (p : scbD.Carrier × scbE.Carrier) : VScottHom.{v} D E :=
  let _ : OrderBot E := IsVSupLattice.toOrderBot E
  basisSingleStep scbD scbE p

theorem expStepMap_le_iff (scbD : SmallCompactBasis.{v} D) (scbE : SmallCompactBasis.{v} E)
    {p : scbD.Carrier × scbE.Carrier} {f : VScottHom.{v} D E} :
    expStepMap scbD scbE p ≤ f ↔ scbE.map p.2 ≤ f (scbD.map p.1) := by
  let _ : OrderBot E := IsVSupLattice.toOrderBot E; exact basisSingleStep_le_iff scbD scbE
theorem isVCompact_expStepMap (scbD : SmallCompactBasis.{v} D) (scbE : SmallCompactBasis.{v} E)
    (p : scbD.Carrier × scbE.Carrier) : IsVCompact.{v} (expStepMap scbD scbE p) := by
  let _ : OrderBot E := IsVSupLattice.toOrderBot E; exact isVCompact_basisSingleStep scbD scbE p

/-- Every `f : VScottHom.{v} D E` into a `v`-sup-complete `v`-dcpo `E` is the supremum of the
basis single step functions `expStepMap scbD scbE p` below `f`. -/
theorem isSupFamily_expStepMap_below (scbD : SmallCompactBasis.{v} D)
    (scbE : SmallCompactBasis.{v} E) (f : VScottHom.{v} D E) :
    IsSupFamily (fun w : { p : scbD.Carrier × scbE.Carrier // expStepMap scbD scbE p ≤ f } ↦
      expStepMap scbD scbE w.1) f := by
  let _ : OrderBot E := IsVSupLattice.toOrderBot E
  exact isSupFamily_basisSingleStep_below scbD scbE f
theorem vSup_expStepMap_below (scbD : SmallCompactBasis.{v} D) (scbE : SmallCompactBasis.{v} E)
    (f : VScottHom.{v} D E) :
    vSup (fun w : { p : scbD.Carrier × scbE.Carrier // expStepMap scbD scbE p ≤ f } ↦
      expStepMap scbD scbE w.1) = f :=
  IsSupFamily.vSup_eq (isSupFamily_expStepMap_below scbD scbE f)

/-- Directification `β : List (scbD.Carrier × scbE.Carrier) → VScottHom.{v} D E` of `expStepMap`,
yielding finite joins of compact single step functions in `E^D`. -/
noncomputable def expBasisMap (scbD : SmallCompactBasis.{v} D) (scbE : SmallCompactBasis.{v} E) :
    List (scbD.Carrier × scbE.Carrier) → VScottHom.{v} D E :=
  directification.{v} (expStepMap scbD scbE)

/-- Specified small compact basis on the exponential `VScottHom.{v} D E` with carrier
`List (scbD.Carrier × scbE.Carrier)`, constructed from `scbD : SmallCompactBasis.{v} D`,
`scbE : SmallCompactBasis.{v} E`, and `[IsVSupLattice.{v} E]`. -/
noncomputable def expSmallCompactBasis (scbD : SmallCompactBasis.{v} D)
    (scbE : SmallCompactBasis.{v} E) : SmallCompactBasis.{v} (VScottHom.{v} D E) :=
  SmallCompactBasis.ofLocallySmallOrderData (expBasisMap scbD scbE)
    (isVCompact_directification (isVCompact_expStepMap scbD scbE))
    (scbD.toSmallBasis.locallySmallOrderData_vScottHom scbE.locallySmallOrderData)
    (isDirectedFamily_directification_below (expStepMap scbD scbE))
    (fun f ↦ isSupFamily_directification_below (isSupFamily_expStepMap_below scbD scbE f))
@[simp] theorem expSmallCompactBasis_carrier (scbD : SmallCompactBasis.{v} D)
    (scbE : SmallCompactBasis.{v} E) :
    (expSmallCompactBasis scbD scbE).Carrier = List (scbD.Carrier × scbE.Carrier) := rfl
@[simp] theorem expSmallCompactBasis_map (scbD : SmallCompactBasis.{v} D)
    (scbE : SmallCompactBasis.{v} E) :
    (expSmallCompactBasis scbD scbE).map = expBasisMap scbD scbE := rfl
theorem isSmallCompactBasisMap_expBasisMap (scbD : SmallCompactBasis.{v} D)
    (scbE : SmallCompactBasis.{v} E) :
    IsSmallCompactBasisMap.{v} (expBasisMap scbD scbE) :=
  (expSmallCompactBasis scbD scbE).isSmallCompactBasisMap

/-- Structural algebraicity of the exponential `VScottHom.{v} D E` induced by
`expSmallCompactBasis`. -/
noncomputable def expStructurallyAlgebraic (scbD : SmallCompactBasis.{v} D)
    (scbE : SmallCompactBasis.{v} E) : StructurallyAlgebraic.{v} (VScottHom.{v} D E) :=
  (expSmallCompactBasis scbD scbE).toStructurallyAlgebraic

/-- Closure of `HasUnspecifiedSmallCompactBasis` under exponentials `VScottHom.{v} D E` when `E` is
`v`-sup-complete, proved constructively via `Trunc.bind` and `Trunc.map`. -/
theorem HasUnspecifiedSmallCompactBasis.vScottHom
    (hD : HasUnspecifiedSmallCompactBasis.{v} D) (hE : HasUnspecifiedSmallCompactBasis.{v} E) :
    HasUnspecifiedSmallCompactBasis.{v} (VScottHom.{v} D E) :=
  let ⟨tD⟩ := hD; let ⟨tE⟩ := hE
  ⟨tD.bind fun scbD ↦ tE.map fun scbE ↦ expSmallCompactBasis scbD scbE⟩
theorem isAlgebraicVdcpo_vScottHom_of_smallCompactBasis
    (hD : HasUnspecifiedSmallCompactBasis.{v} D) (hE : HasUnspecifiedSmallCompactBasis.{v} E) :
    IsAlgebraicVdcpo.{v} (VScottHom.{v} D E) :=
  (hD.vScottHom hE).isAlgebraicVdcpo
end SupCompleteExponential
end ExponentialCompactBasis

/-! ## Non-degenerate concrete instantiations -/

/-- Concrete small compact basis on the space `VScottHom.{u} (Lifting.{u, u} X) Omega.{u}` of
Scott continuous predicates on partial elements of `X : Type u`. -/
noncomputable def liftingToOmegaSmallCompactBasis.{u} (X : Type u) :
    SmallCompactBasis.{u} (VScottHom.{u} (Lifting.{u, u} X) Omega.{u}) :=
  expSmallCompactBasis (liftingSmallCompactBasis X) omegaSmallCompactBasis

/-- Concrete small compact basis on the endomorphism exponential `VScottHom Omega Omega`, which is
nontrivial since `⊥ ≠ VScottHom.id`. -/
noncomputable def omegaEndoSmallCompactBasis.{u} :
    SmallCompactBasis.{u} (VScottHom.{u} Omega.{u} Omega.{u}) :=
  expSmallCompactBasis omegaSmallCompactBasis omegaSmallCompactBasis
theorem omegaEndo_bot_ne_id.{u} : (⊥ : VScottHom.{u} Omega.{u} Omega.{u}) ≠ VScottHom.id :=
  fun h ↦ Omega.bot_ne_top (DFunLike.congr_fun h (⊤ : Omega.{u}))
/-- `VScottHom Omega Omega` is nontrivial (`⊥ ≠ VScottHom.id`). -/
instance instNontrivialOmegaEndo.{u} : Nontrivial (VScottHom.{u} Omega.{u} Omega.{u}) :=
  ⟨⟨⊥, VScottHom.id, omegaEndo_bot_ne_id⟩⟩

/-- Small compact basis on the constant sequential bilimit `DcpoBilimit (EpDiagram.const ℕ Omega)`
illustrating `bilimitSmallCompactBasis` on a non-trivial `ℕ`-indexed diagram. -/
noncomputable def constNatOmegaBilimitSmallCompactBasis :
    SmallCompactBasis.{0} (DcpoBilimit (EpDiagram.const ℕ Omega.{0})) :=
  bilimitSmallCompactBasis (EpDiagram.const ℕ Omega.{0}) isDirectedPreorder_nat
    (fun _ ↦ omegaSmallCompactBasis.{0})

end Papers.arxiv_2301_12405
