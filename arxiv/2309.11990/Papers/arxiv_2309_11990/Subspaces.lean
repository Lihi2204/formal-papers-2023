module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko,
   "On σ-compact Hattori spaces", arXiv:2309.11990 (v1),
   https://arxiv.org/abs/2309.11990v1. Original paper copyright (c) 2023 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2309_11990.Defs

/-!
# Extreme Cases, Subspace Topologies, and Nowhere-Dense Invariance for Hattori Spaces

This module establishes the extreme homeomorphisms $H(\emptyset) \simeq_t \mathbb{R}_\ell$ and
$H(\mathbb{R}) \simeq_t \mathbb{R}$, the induced Euclidean and Sorgenfrey subspace topologies on
subsets of $A$ and $\mathbb{R} \setminus A$ (Chatyrko–Hattori, Lemma 2.1), and the invariance of
nowhere-denseness between any Hattori space $H(A)$ and the Euclidean real line $\mathbb{R}$
(Chatyrko–Nyagahakwa, Remark 2.7):

1. **Extreme cases $H(\emptyset)$ and $H(\mathbb{R})$**: `homeomorphSorgenfreyLine`,
   `not_sigmaCompactSpace_empty`, `homeomorphReal`, and `instSigmaCompactSpaceUniv`.
2. **Subspace topologies**: for $B \subseteq A$ the subspace topology from
   $H(A)$ agrees with the Euclidean subspace topology on $B$, and for $C \subseteq \mathbb{R}
   \setminus A$ the subspace topology from $H(A)$ agrees with the Sorgenfrey subspace topology on
   $C$.
3. **Invariance of nowhere-denseness**: a subset $Y \subseteq \mathbb{R}$ is
   nowhere dense in $H(A)$ if and only if $Y$ is nowhere dense in Euclidean $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2309_11990.HattoriSpace.homeomorphSorgenfreyLine`,
  `Papers.arxiv_2309_11990.HattoriSpace.not_sigmaCompactSpace_empty`,
  `Papers.arxiv_2309_11990.HattoriSpace.homeomorphReal`,
  `Papers.arxiv_2309_11990.HattoriSpace.instSigmaCompactSpaceUniv`.
- `Papers.arxiv_2309_11990.HattoriSpace.induced_ofReal_eq_of_subset`,
  `Papers.arxiv_2309_11990.HattoriSpace.induced_ofSorgenfrey_eq_of_subset_compl`,
  `Papers.arxiv_2309_11990.HattoriSpace.subspaceHomeomorphRealOfSubset`,
  `Papers.arxiv_2309_11990.HattoriSpace.subspaceHomeomorphToRealOfSubset`,
  `Papers.arxiv_2309_11990.HattoriSpace.subspaceHomeomorphSorgenfreyOfSubset`,
  `Papers.arxiv_2309_11990.HattoriSpace.subspaceHomeomorphSorgenfreyOfToRealSubset`.
- `Papers.arxiv_2309_11990.HattoriSpace.isNowhereDense_ofReal_image_iff`,
  `Papers.arxiv_2309_11990.HattoriSpace.isNowhereDense_iff_toReal_image`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2309.11990v1`).
- Section 1, extreme cases $H(\emptyset)$ and $H(\mathbb{R})$ (lines 107, 114–116):
  `HattoriSpace.homeomorphSorgenfreyLine`, `HattoriSpace.not_sigmaCompactSpace_empty`,
  `HattoriSpace.homeomorphReal`, `HattoriSpace.instSigmaCompactSpaceUniv`.
- Lemma 2.1 (`\label{lem_CH}`, lines 143–149):
  `HattoriSpace.induced_ofReal_eq_of_subset`,
  `HattoriSpace.induced_ofSorgenfrey_eq_of_subset_compl`,
  `HattoriSpace.subspaceHomeomorphRealOfSubset`,
  `HattoriSpace.subspaceHomeomorphToRealOfSubset`,
  `HattoriSpace.subspaceHomeomorphSorgenfreyOfSubset`,
  `HattoriSpace.subspaceHomeomorphSorgenfreyOfToRealSubset`.
- Remark 2.7 (`\label{rem_2}`, lines 210–212):
  `HattoriSpace.isNowhereDense_ofReal_image_iff`,
  `HattoriSpace.isNowhereDense_iff_toReal_image`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_11990

open Filter Set Topology

namespace HattoriSpace

/-! ### Extreme cases $H(\emptyset)$ and $H(\mathbb{R})$ -/

/-- The Hattori space $H(\emptyset)$ is canonically homeomorphic to `SorgenfreyLine`. -/
def homeomorphSorgenfreyLine : HattoriSpace (∅ : Set ℝ) ≃ₜ TopologicalSpace.SorgenfreyLine where
  toFun x := TopologicalSpace.SorgenfreyLine.ofReal x.toReal
  invFun x := ofReal x.toReal
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [TopologicalSpace.SorgenfreyLine.isTopologicalBasis_sorgenfreyBasis.continuous_iff]
    rintro _ ⟨a, b, _, rfl⟩
    exact isOpen_Ico_of_notMem (Set.notMem_empty a.toReal)
  continuous_invFun := continuous_ofSorgenfrey

@[simp]
lemma homeomorphSorgenfreyLine_apply (x : HattoriSpace (∅ : Set ℝ)) :
    homeomorphSorgenfreyLine x = TopologicalSpace.SorgenfreyLine.ofReal x.toReal :=
  rfl

@[simp]
lemma homeomorphSorgenfreyLine_symm_apply (x : TopologicalSpace.SorgenfreyLine) :
    homeomorphSorgenfreyLine.symm x = ofReal x.toReal :=
  rfl

/-- The Hattori space $H(\mathbb{R})$ is canonically homeomorphic to the Euclidean real line
$\mathbb{R}$. -/
def homeomorphReal : HattoriSpace (Set.univ : Set ℝ) ≃ₜ ℝ where
  toFun := toReal
  invFun := ofReal
  left_inv := ofReal_toReal
  right_inv := toReal_ofReal
  continuous_toFun := continuous_toReal
  continuous_invFun := by
    rw [(isTopologicalBasis_hattoriBasis Set.univ).continuous_iff]
    rintro U (⟨a, b, _, rfl⟩ | ⟨x, hx, _, _, _⟩)
    · exact _root_.isOpen_Ioo
    · exact absurd (Set.mem_univ x) hx

@[simp]
lemma homeomorphReal_apply (x : HattoriSpace (Set.univ : Set ℝ)) :
    homeomorphReal x = x.toReal :=
  rfl

@[simp]
lemma homeomorphReal_symm_apply (x : ℝ) :
    homeomorphReal.symm x = ofReal x :=
  rfl

/-- The Hattori space $H(\emptyset)$ is not $\sigma$-compact. -/
theorem not_sigmaCompactSpace_empty : ¬ SigmaCompactSpace (HattoriSpace (∅ : Set ℝ)) := by
  intro h
  have hu : IsSigmaCompact (Set.univ : Set TopologicalSpace.SorgenfreyLine) := by
    rw [← Set.image_univ_of_surjective homeomorphSorgenfreyLine.surjective]
    exact isSigmaCompact_univ.image homeomorphSorgenfreyLine.continuous
  exact SorgenfreyLine.not_sigmaCompactSpace (isSigmaCompact_univ_iff.mp hu)

/-- The Hattori space $H(\mathbb{R})$ is $\sigma$-compact. -/
instance instSigmaCompactSpaceUniv : SigmaCompactSpace (HattoriSpace (Set.univ : Set ℝ)) := by
  refine isSigmaCompact_univ_iff.mp ?_
  rw [← Set.image_univ_of_surjective homeomorphReal.symm.surjective]
  exact isSigmaCompact_univ.image homeomorphReal.symm.continuous

/-! ### Euclidean and Sorgenfrey subspace topologies on $B \subseteq A$ and
$C \subseteq \mathbb{R} \setminus A$ -/

section SubspaceTopologies

variable {A : Set ℝ}

/-- For any subset $B \subseteq A$, the topology on $B$ induced from `HattoriSpace A` via
`ofReal` coincides with the Euclidean subspace topology on $B \subseteq \mathbb{R}$. -/
theorem induced_ofReal_eq_of_subset {B : Set ℝ} (hB : B ⊆ A) :
    TopologicalSpace.induced (fun x : ↥B ↦ ofReal (A := A) x.1) inferInstance =
      (inferInstance : TopologicalSpace ↥B) := by
  refine TopologicalSpace.ext_nhds fun x ↦ ?_
  rw [nhds_induced, nhds_induced]
  have hxA : (ofReal (A := A) x.1).toReal ∈ A := hB x.2
  have hb₁ : (Filter.comap (fun y : ↥B ↦ ofReal (A := A) y.1) (𝓝 (ofReal (A := A) x.1))).HasBasis
      (0 < ·) (fun ε ↦ {y : ↥B | y.1 ∈ Set.Ioo (x.1 - ε) (x.1 + ε)}) := by
    refine ((hasBasis_nhds_of_mem hxA).comap
      (fun y : ↥B ↦ ofReal (A := A) y.1)).congr (fun _ ↦ Iff.rfl) fun ε _ ↦ ?_
    ext y
    simp
  have hb₂ : (Filter.comap (Subtype.val : ↥B → ℝ) (𝓝 x.1)).HasBasis
      (0 < ·) (fun ε ↦ {y : ↥B | y.1 ∈ Set.Ioo (x.1 - ε) (x.1 + ε)}) := by
    refine ((Metric.nhds_basis_ball (x := x.1)).comap
      (Subtype.val : ↥B → ℝ)).congr (fun _ ↦ Iff.rfl) fun ε _ ↦ ?_
    ext y
    simp [Real.ball_eq_Ioo]
  exact hb₁.eq_of_same_basis hb₂

/-- For any subset $C \subseteq \mathbb{R} \setminus A$, the topology on the Sorgenfrey image of
$C$ induced from `HattoriSpace A` coincides with the Sorgenfrey subspace topology. -/
theorem induced_ofSorgenfrey_eq_of_subset_compl {C : Set ℝ} (hC : C ⊆ Set.univ \ A) :
    TopologicalSpace.induced
        (fun x : ↥(TopologicalSpace.SorgenfreyLine.ofReal '' C) ↦ ofReal (A := A) x.1.toReal)
        inferInstance =
      (inferInstance : TopologicalSpace ↥(TopologicalSpace.SorgenfreyLine.ofReal '' C)) := by
  refine TopologicalSpace.ext_nhds fun x ↦ ?_
  rw [nhds_induced, nhds_induced]
  have hxC : x.1.toReal ∈ C := by
    rcases x.2 with ⟨r, hrC, hreq⟩
    simpa [← hreq] using hrC
  have hxA : (ofReal (A := A) x.1.toReal).toReal ∉ A := (hC hxC).2
  have hb₁ : (Filter.comap
      (fun y : ↥(TopologicalSpace.SorgenfreyLine.ofReal '' C) ↦ ofReal (A := A) y.1.toReal)
      (𝓝 (ofReal (A := A) x.1.toReal))).HasBasis (0 < ·)
      (fun ε ↦ {y : ↥(TopologicalSpace.SorgenfreyLine.ofReal '' C) |
        y.1.toReal ∈ Set.Ico x.1.toReal (x.1.toReal + ε)}) := by
    refine ((hasBasis_nhds_of_notMem hxA).comap
      (fun y : ↥(TopologicalSpace.SorgenfreyLine.ofReal '' C) ↦
        ofReal (A := A) y.1.toReal)).congr
      (fun _ ↦ Iff.rfl) fun ε _ ↦ ?_
    ext y
    simp
  have hbS : (𝓝 x.1).HasBasis (0 < ·)
      (fun ε ↦ Set.Ico x.1 (x.1 + TopologicalSpace.SorgenfreyLine.ofReal ε)) := by
    rw [Filter.hasBasis_iff]
    intro s
    rw [TopologicalSpace.SorgenfreyLine.mem_nhds_iff_exists_Ico]
    constructor
    · rintro ⟨b, hxb, hsub⟩
      refine ⟨b.toReal - x.1.toReal,
        sub_pos.mpr (TopologicalSpace.SorgenfreyLine.toReal_lt_toReal.mpr hxb), ?_⟩
      have heq : x.1 + TopologicalSpace.SorgenfreyLine.ofReal (b.toReal - x.1.toReal) = b := by
        ext
        simp
      rwa [heq]
    · rintro ⟨ε, hε, hsub⟩
      refine ⟨x.1 + TopologicalSpace.SorgenfreyLine.ofReal ε, ?_, hsub⟩
      rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_add,
        TopologicalSpace.SorgenfreyLine.toReal_ofReal]
      linarith
  have hb₂ : (Filter.comap
      (Subtype.val : ↥(TopologicalSpace.SorgenfreyLine.ofReal '' C) →
        TopologicalSpace.SorgenfreyLine)
      (𝓝 x.1)).HasBasis (0 < ·)
      (fun ε ↦ {y : ↥(TopologicalSpace.SorgenfreyLine.ofReal '' C) |
        y.1.toReal ∈ Set.Ico x.1.toReal (x.1.toReal + ε)}) := by
    refine (hbS.comap Subtype.val).congr (fun _ ↦ Iff.rfl) fun ε _ ↦ ?_
    ext y
    change y.1 ∈ Set.Ico x.1 (x.1 + TopologicalSpace.SorgenfreyLine.ofReal ε) ↔
      x.1.toReal ≤ y.1.toReal ∧ y.1.toReal < x.1.toReal + ε
    rw [Set.mem_Ico, ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
      ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
      TopologicalSpace.SorgenfreyLine.toReal_add,
      TopologicalSpace.SorgenfreyLine.toReal_ofReal]
  exact hb₁.eq_of_same_basis hb₂

/-- For $B \subseteq A$, the subspace `ofReal '' B` of `HattoriSpace A` is canonically homeomorphic
to the Euclidean subspace $B \subseteq \mathbb{R}$. -/
def subspaceHomeomorphRealOfSubset {B : Set ℝ} (hB : B ⊆ A) :
    ↥(ofReal (A := A) '' B) ≃ₜ ↥B :=
  { toFun := fun x ↦
      ⟨x.1.toReal, x.2.elim fun _ hr ↦ hr.2 ▸ hr.1⟩
    invFun := fun x ↦ ⟨ofReal (A := A) x.1, x.1, x.2, rfl⟩
    left_inv := fun x ↦ Subtype.ext (ofReal_toReal x.1)
    right_inv := fun x ↦ Subtype.ext (toReal_ofReal (A := A) x.1)
    continuous_toFun := (continuous_toReal.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := Continuous.subtype_mk
      (continuous_iff_le_induced.mpr (induced_ofReal_eq_of_subset hB).symm.le) _ }

@[simp] lemma subspaceHomeomorphRealOfSubset_coe_apply {B : Set ℝ} (hB : B ⊆ A)
    (x : ↥(ofReal (A := A) '' B)) :
    (subspaceHomeomorphRealOfSubset hB x : ℝ) = x.1.toReal := rfl

lemma subspaceHomeomorphRealOfSubset_apply {B : Set ℝ} (hB : B ⊆ A)
    (x : ↥(ofReal (A := A) '' B)) :
    subspaceHomeomorphRealOfSubset hB x =
      ⟨x.1.toReal, x.2.elim fun _ hr ↦ hr.2 ▸ hr.1⟩ := rfl

@[simp] lemma subspaceHomeomorphRealOfSubset_symm_coe_apply {B : Set ℝ} (hB : B ⊆ A) (x : ↥B) :
    ((subspaceHomeomorphRealOfSubset hB).symm x : HattoriSpace A) = ofReal x.1 := rfl

lemma subspaceHomeomorphRealOfSubset_symm_apply {B : Set ℝ} (hB : B ⊆ A) (x : ↥B) :
    (subspaceHomeomorphRealOfSubset hB).symm x = ⟨ofReal (A := A) x.1, x.1, x.2, rfl⟩ := rfl

/-- For $S \subseteq H(A)$ with `toReal '' S ⊆ A`, the subspace $S$ of `HattoriSpace A` is
canonically homeomorphic to its Euclidean image `toReal '' S`. -/
def subspaceHomeomorphToRealOfSubset {S : Set (HattoriSpace A)} (hS : toReal '' S ⊆ A) :
    ↥S ≃ₜ ↥(toReal '' S) :=
  { toFun := fun x ↦ ⟨x.1.toReal, x.1, x.2, rfl⟩
    invFun := fun x ↦
      ⟨ofReal (A := A) x.1, x.2.elim fun y hy ↦ hy.2 ▸ ofReal_toReal y ▸ hy.1⟩
    left_inv := fun x ↦ Subtype.ext (ofReal_toReal x.1)
    right_inv := fun x ↦ Subtype.ext (toReal_ofReal (A := A) x.1)
    continuous_toFun := (continuous_toReal.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := Continuous.subtype_mk
      (continuous_iff_le_induced.mpr (induced_ofReal_eq_of_subset hS).symm.le) _ }

@[simp] lemma subspaceHomeomorphToRealOfSubset_coe_apply {S : Set (HattoriSpace A)}
    (hS : toReal '' S ⊆ A) (x : ↥S) :
    (subspaceHomeomorphToRealOfSubset hS x : ℝ) = x.1.toReal := rfl

lemma subspaceHomeomorphToRealOfSubset_apply {S : Set (HattoriSpace A)} (hS : toReal '' S ⊆ A)
    (x : ↥S) :
    subspaceHomeomorphToRealOfSubset hS x = ⟨x.1.toReal, x.1, x.2, rfl⟩ := rfl

@[simp] lemma subspaceHomeomorphToRealOfSubset_symm_coe_apply {S : Set (HattoriSpace A)}
    (hS : toReal '' S ⊆ A) (x : ↥(toReal '' S)) :
    ((subspaceHomeomorphToRealOfSubset hS).symm x : HattoriSpace A) = ofReal x.1 := rfl

lemma subspaceHomeomorphToRealOfSubset_symm_apply {S : Set (HattoriSpace A)}
    (hS : toReal '' S ⊆ A) (x : ↥(toReal '' S)) :
    (subspaceHomeomorphToRealOfSubset hS).symm x =
      ⟨ofReal (A := A) x.1, x.2.elim fun y hy ↦ hy.2 ▸ ofReal_toReal y ▸ hy.1⟩ := rfl

/-- For $C \subseteq \mathbb{R} \setminus A$, the subspace `ofReal '' C` of `HattoriSpace A` is
canonically homeomorphic to the Sorgenfrey subspace `SorgenfreyLine.ofReal '' C`. -/
def subspaceHomeomorphSorgenfreyOfSubset {C : Set ℝ} (hC : C ⊆ Set.univ \ A) :
    ↥(ofReal (A := A) '' C) ≃ₜ ↥(TopologicalSpace.SorgenfreyLine.ofReal '' C) :=
  { toFun := fun x ↦ ⟨TopologicalSpace.SorgenfreyLine.ofReal x.1.toReal, x.1.toReal,
      x.2.elim (fun _ hr ↦ hr.2 ▸ hr.1), rfl⟩
    invFun := fun x ↦ ⟨ofReal (A := A) x.1.toReal, x.1.toReal,
      x.2.elim (fun _ hr ↦ hr.2 ▸ hr.1), rfl⟩
    left_inv := fun x ↦ Subtype.ext (ofReal_toReal x.1)
    right_inv := fun x ↦ Subtype.ext (TopologicalSpace.SorgenfreyLine.ofReal_toReal x.1)
    continuous_toFun :=
      let g : ↥(TopologicalSpace.SorgenfreyLine.ofReal '' C) → ↥(ofReal (A := A) '' C) :=
        fun y ↦ ⟨ofReal (A := A) y.1.toReal, y.1.toReal, y.2.elim (fun _ hr ↦ hr.2 ▸ hr.1), rfl⟩
      have hg_ind : Topology.IsInducing g :=
        Topology.IsInducing.of_comp
          ((continuous_ofSorgenfrey.comp continuous_subtype_val).subtype_mk _)
          continuous_subtype_val ⟨(induced_ofSorgenfrey_eq_of_subset_compl hC).symm⟩
      hg_ind.continuous_iff.mpr
        (continuous_id.congr fun x ↦ Subtype.ext (ofReal_toReal x.1).symm)
    continuous_invFun := (continuous_ofSorgenfrey.comp continuous_subtype_val).subtype_mk _ }

@[simp] lemma subspaceHomeomorphSorgenfreyOfSubset_coe_apply {C : Set ℝ} (hC : C ⊆ Set.univ \ A)
    (x : ↥(ofReal (A := A) '' C)) :
    (subspaceHomeomorphSorgenfreyOfSubset hC x : TopologicalSpace.SorgenfreyLine) =
      TopologicalSpace.SorgenfreyLine.ofReal x.1.toReal := rfl

lemma subspaceHomeomorphSorgenfreyOfSubset_apply {C : Set ℝ} (hC : C ⊆ Set.univ \ A)
    (x : ↥(ofReal (A := A) '' C)) :
    subspaceHomeomorphSorgenfreyOfSubset hC x =
      ⟨TopologicalSpace.SorgenfreyLine.ofReal x.1.toReal, x.1.toReal,
        x.2.elim (fun _ hr ↦ hr.2 ▸ hr.1), rfl⟩ := rfl

@[simp] lemma subspaceHomeomorphSorgenfreyOfSubset_symm_coe_apply {C : Set ℝ}
    (hC : C ⊆ Set.univ \ A) (x : ↥(TopologicalSpace.SorgenfreyLine.ofReal '' C)) :
    ((subspaceHomeomorphSorgenfreyOfSubset hC).symm x : HattoriSpace A) =
      ofReal x.1.toReal := rfl

lemma subspaceHomeomorphSorgenfreyOfSubset_symm_apply {C : Set ℝ}
    (hC : C ⊆ Set.univ \ A) (x : ↥(TopologicalSpace.SorgenfreyLine.ofReal '' C)) :
    (subspaceHomeomorphSorgenfreyOfSubset hC).symm x =
      ⟨ofReal (A := A) x.1.toReal, x.1.toReal,
        x.2.elim (fun _ hr ↦ hr.2 ▸ hr.1), rfl⟩ := rfl

/-- For $S \subseteq H(A)$ with `toReal '' S ⊆ Set.univ \ A`, the subspace $S$ of `HattoriSpace A`
is canonically homeomorphic to the Sorgenfrey subspace
`SorgenfreyLine.ofReal '' (toReal '' S)`. -/
def subspaceHomeomorphSorgenfreyOfToRealSubset {S : Set (HattoriSpace A)}
    (hS : toReal '' S ⊆ Set.univ \ A) :
    ↥S ≃ₜ ↥(TopologicalSpace.SorgenfreyLine.ofReal '' (toReal '' S)) :=
  { toFun := fun x ↦ ⟨TopologicalSpace.SorgenfreyLine.ofReal x.1.toReal, x.1.toReal,
      ⟨x.1, x.2, rfl⟩, rfl⟩
    invFun := fun x ↦ ⟨ofReal (A := A) x.1.toReal,
      x.2.elim fun _ hr ↦ hr.1.elim fun z hz ↦ hr.2 ▸ hz.2 ▸ ofReal_toReal z ▸ hz.1⟩
    left_inv := fun x ↦ Subtype.ext (ofReal_toReal x.1)
    right_inv := fun x ↦ Subtype.ext (TopologicalSpace.SorgenfreyLine.ofReal_toReal x.1)
    continuous_toFun :=
      let g : ↥(TopologicalSpace.SorgenfreyLine.ofReal '' (toReal '' S)) → ↥S := fun y ↦
        ⟨ofReal (A := A) y.1.toReal,
          y.2.elim fun _ hr ↦ hr.1.elim fun z hz ↦ hr.2 ▸ hz.2 ▸ ofReal_toReal z ▸ hz.1⟩
      have hg_ind : Topology.IsInducing g :=
        Topology.IsInducing.of_comp
          ((continuous_ofSorgenfrey.comp continuous_subtype_val).subtype_mk _)
          continuous_subtype_val ⟨(induced_ofSorgenfrey_eq_of_subset_compl hS).symm⟩
      hg_ind.continuous_iff.mpr
        (continuous_id.congr fun x ↦ Subtype.ext (ofReal_toReal x.1).symm)
    continuous_invFun := (continuous_ofSorgenfrey.comp continuous_subtype_val).subtype_mk _ }

@[simp] lemma subspaceHomeomorphSorgenfreyOfToRealSubset_coe_apply {S : Set (HattoriSpace A)}
    (hS : toReal '' S ⊆ Set.univ \ A) (x : ↥S) :
    (subspaceHomeomorphSorgenfreyOfToRealSubset hS x : TopologicalSpace.SorgenfreyLine) =
      TopologicalSpace.SorgenfreyLine.ofReal x.1.toReal := rfl

lemma subspaceHomeomorphSorgenfreyOfToRealSubset_apply {S : Set (HattoriSpace A)}
    (hS : toReal '' S ⊆ Set.univ \ A) (x : ↥S) :
    subspaceHomeomorphSorgenfreyOfToRealSubset hS x =
      ⟨TopologicalSpace.SorgenfreyLine.ofReal x.1.toReal, x.1.toReal, ⟨x.1, x.2, rfl⟩, rfl⟩ := rfl

@[simp] lemma subspaceHomeomorphSorgenfreyOfToRealSubset_symm_coe_apply {S : Set (HattoriSpace A)}
    (hS : toReal '' S ⊆ Set.univ \ A)
    (x : ↥(TopologicalSpace.SorgenfreyLine.ofReal '' (toReal '' S))) :
    ((subspaceHomeomorphSorgenfreyOfToRealSubset hS).symm x : HattoriSpace A) =
      ofReal x.1.toReal := rfl

lemma subspaceHomeomorphSorgenfreyOfToRealSubset_symm_apply {S : Set (HattoriSpace A)}
    (hS : toReal '' S ⊆ Set.univ \ A)
    (x : ↥(TopologicalSpace.SorgenfreyLine.ofReal '' (toReal '' S))) :
    (subspaceHomeomorphSorgenfreyOfToRealSubset hS).symm x =
      ⟨ofReal (A := A) x.1.toReal,
        x.2.elim fun _ hr ↦ hr.1.elim fun z hz ↦ hr.2 ▸ hz.2 ▸ ofReal_toReal z ▸ hz.1⟩ := rfl

end SubspaceTopologies

/-! ### Invariance of nowhere-denseness across Hattori topologies -/

private lemma exists_Ico_of_mem_hattoriBasis {A : Set ℝ} {U : Set (HattoriSpace A)}
    {z : HattoriSpace A} (hU : U ∈ hattoriBasis A) (hzU : z ∈ U) :
    ∃ b : ℝ, z.toReal < b ∧ Set.Ico z (ofReal b) ⊆ U := by
  rcases hU with ⟨a, b, _, rfl⟩ | ⟨x, _, b, _, rfl⟩
  · refine ⟨b, hzU.2, fun y hy ↦ ⟨?_, hy.2⟩⟩
    exact lt_of_lt_of_le hzU.1 hy.1
  · exact ⟨b, hzU.2, Set.Ico_subset_Ico_left hzU.1⟩

/-- A subset $Y \subseteq \mathbb{R}$ has nowhere-dense image in `HattoriSpace A` if and only if
$Y$ is nowhere dense in the Euclidean real line $\mathbb{R}$. -/
theorem isNowhereDense_ofReal_image_iff {A Y : Set ℝ} :
    IsNowhereDense (ofReal (A := A) '' Y) ↔ IsNowhereDense Y := by
  simp only [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hH x hxR
    rcases Metric.isOpen_iff.mp isOpen_interior x hxR with ⟨ε, hε, hball⟩
    have hIoo_sub : Set.Ioo (x - ε) (x + ε) ⊆ closure Y := by
      rw [← Real.ball_eq_Ioo]
      exact hball.trans interior_subset
    have hopen_sub : Set.Ioo (ofReal (A := A) (x - ε)) (ofReal (x + ε)) ⊆
        closure (ofReal (A := A) '' Y) := by
      intro z hz
      rw [mem_closure_iff]
      intro W hW hzW
      rcases (isTopologicalBasis_hattoriBasis A).mem_nhds_iff.mp (hW.mem_nhds hzW) with
        ⟨U, hU, hzU, hUW⟩
      obtain ⟨b, hzb, hbU⟩ := exists_Ico_of_mem_hattoriBasis hU hzU
      let c : ℝ := z.toReal
      let d : ℝ := min b (x + ε)
      have hcd : c < d := lt_min hzb hz.2
      let m : ℝ := (c + d) / 2
      have hm_cd : m ∈ Set.Ioo c d := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hm_cl : m ∈ closure Y := by
        apply hIoo_sub
        have hzc : x - ε < c := hz.1
        have hdx : d ≤ x + ε := min_le_right _ _
        exact ⟨by linarith [hm_cd.1], by linarith [hm_cd.2]⟩
      rcases mem_closure_iff.mp hm_cl _ _root_.isOpen_Ioo hm_cd with ⟨y, hy_cd, hyY⟩
      refine ⟨ofReal y, hUW (hbU ?_), y, hyY, rfl⟩
      exact ⟨hy_cd.1.le, lt_of_lt_of_le hy_cd.2 (min_le_left b (x + ε))⟩
    have hx_int : ofReal (A := A) x ∈ interior (closure (ofReal (A := A) '' Y)) := by
      refine interior_maximal hopen_sub (isOpen_Ioo _ _) ?_
      exact ⟨by change x - ε < x; linarith, by change x < x + ε; linarith⟩
    exact hH (ofReal x) hx_int
  · intro hR z hzH
    rcases (isTopologicalBasis_hattoriBasis A).mem_nhds_iff.mp
        (isOpen_interior.mem_nhds hzH) with ⟨U, hU, hzU, hU_int⟩
    obtain ⟨b, hzb, hbU⟩ := exists_Ico_of_mem_hattoriBasis hU hzU
    have hIoo_sub : Set.Ioo z (ofReal b) ⊆ closure (ofReal (A := A) '' Y) :=
      Set.Ioo_subset_Ico_self.trans (hbU.trans (hU_int.trans interior_subset))
    have himg : Set.Ioo z.toReal b ⊆ closure Y := by
      calc
        Set.Ioo z.toReal b = toReal '' Set.Ioo z (ofReal b) := by
          rw [image_toReal_Ioo, toReal_ofReal]
        _ ⊆ toReal '' closure (ofReal (A := A) '' Y) := Set.image_mono hIoo_sub
        _ ⊆ closure (toReal '' (ofReal (A := A) '' Y)) :=
          image_closure_subset_closure_image continuous_toReal
        _ = closure Y := by rw [image_toReal_image_ofReal]
    let m : ℝ := (z.toReal + b) / 2
    have hm : m ∈ interior (closure Y) :=
      interior_maximal himg _root_.isOpen_Ioo ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    exact hR m hm

/-- A subset $S$ of `HattoriSpace A` is nowhere dense if and only if its real projection
`toReal '' S` is nowhere dense in $\mathbb{R}$. -/
theorem isNowhereDense_iff_toReal_image {A : Set ℝ} {S : Set (HattoriSpace A)} :
    IsNowhereDense S ↔ IsNowhereDense (toReal '' S) := by
  conv_lhs => rw [← image_ofReal_image_toReal S]
  exact isNowhereDense_ofReal_image_iff

end HattoriSpace

end Papers.arxiv_2309_11990
