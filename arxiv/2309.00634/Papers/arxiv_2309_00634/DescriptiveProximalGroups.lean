module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melih İs, "Topological Group Construction
   In Proximity And Descriptive Proximity Spaces", arXiv:2309.00634,
   https://arxiv.org/abs/2309.00634. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2309.00634/README.md.
-/

public import PaperLib.Topology.Proximity.Descriptive
public import PaperLib.Topology.Proximity.Group
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Descriptive Proximal Groups

This module formalizes Section 4 (`\label{sec:3}`, *Descriptive Proximal Groups*) of Melih İs,
*Topological Group Construction In Proximity And Descriptive Proximity Spaces*, `arXiv:2309.00634`,
under standard Lean axioms.

## Main declarations

- `IsDescriptiveProximalGroup`, `IsAddDescriptiveProximalGroup`, `IsRectDescriptiveProximalGroup`,
  `IsRectAddDescriptiveProximalGroup`,
  `isRectDescriptiveProximalGroup_of_isDescriptiveProximalGroup`: descriptive proximal groups
  $(G, \delta_\Phi, \cdot)$ induced by a feature map $\Phi : G \to F$, together with their
  Cartesian-rectangle multiplication and inversion characterization.
- `Box`, `concatBoxPath`, `boxOrderProbe`, `example4_2_blue_green_descriptively_near`,
  `example4_2_concat_respects_probe`, `example4_2_concat_not_group`: the three-box path model
  $X = \{A, B, C\}$, descriptive nearness of two distinct paths traversing $A \to B \to C$,
  congruence of path concatenation with the box-order probe, and failure of total group axioms
  (discontinuity when $\gamma_1(1) \neq \gamma_2(0)$ and non-associativity).
- `descriptiveLeftMulEquiv`, `descriptiveLeftAddEquiv`, `descriptiveRightMulEquiv`,
  `descriptiveRightAddEquiv`: left and right translations as bundled descriptive proximal
  isomorphisms.
- `remark4_4_subgroup`, `remark4_4_addSubgroup`: descriptive proximal subgroup inheritance along
  `Subtype.val`.
- `example4_5_phi1`, `example4_5_phi2`, `example4_5_probe`, `example4_5_phi1_neg_three_point_four`,
  `example4_5_phi1_five_point_six`, `example4_5_not_descriptive_proximal_group`: the probe map
  $\Phi = (\mathrm{trunc}, \phi_2)$ on $(\mathbb{R}, +)$ and a proof that $(\mathbb{R},
  \delta_\Phi, +)$ fails both pointwise sum nearness and pointwise negation nearness on
  $B_1 = \{0\}$ and $C_1 = \{3/10\}$.
- `prod_isDescriptiveProximalGroup`, `prod_isAddDescriptiveProximalGroup`,
  `IsDescriptiveProximalGroupHom`, `IsAddDescriptiveProximalGroupHom`,
  `DescriptiveProximalGroupEquiv`, `AddDescriptiveProximalGroupEquiv`,
  `example4_7_not_rel_prod_of_not_rel_snd`, `example4_7_fst_hom_and_not_iso`: binary products,
  descriptive proximal group homomorphisms and isomorphisms, and the first coordinate projection
  $Y_1 \times Y_2 \to Y_1$ as a homomorphism that is not an isomorphism.

## Source correspondence

- Source file: `11.tex` (Section 4, `\label{sec:3}`).
- Definition 4.1: `IsDescriptiveProximalGroup`, `IsAddDescriptiveProximalGroup`,
  `IsRectDescriptiveProximalGroup`, `IsRectAddDescriptiveProximalGroup`,
  `isRectDescriptiveProximalGroup_of_isDescriptiveProximalGroup`.
- Example 4.2 & Figure 1: `Box`, `concatBoxPath`, `boxOrderProbe`,
  `example4_2_blue_green_descriptively_near`, `example4_2_concat_respects_probe`,
  `example4_2_concat_not_group`.
- Theorem 4.3: `descriptiveLeftMulEquiv`, `descriptiveLeftAddEquiv`,
  `descriptiveRightMulEquiv`, `descriptiveRightAddEquiv`.
- Remark 4.4: `remark4_4_subgroup`, `remark4_4_addSubgroup`.
- Example 4.5 (`\label{exm2}`): `example4_5_phi1`, `example4_5_phi2`, `example4_5_probe`,
  `example4_5_phi1_neg_three_point_four`, `example4_5_phi1_five_point_six`,
  `example4_5_not_descriptive_proximal_group`.
- Product remark, Definition 4.6, and Example 4.7: `prod_isDescriptiveProximalGroup`,
  `prod_isAddDescriptiveProximalGroup`, `IsDescriptiveProximalGroupHom`,
  `IsAddDescriptiveProximalGroupHom`, `DescriptiveProximalGroupEquiv`,
  `AddDescriptiveProximalGroupEquiv`, `example4_7_not_rel_prod_of_not_rel_snd`,
  `example4_7_fst_hom_and_not_iso`.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace Papers.arxiv_2309_00634

/-! ### Descriptive proximal groups -/

section Defs

/-- A group $G$ equipped with a feature map $\Phi : G \to F$ forms a **descriptive proximal
group** if multiplication $G \times G \to G$ (with respect to the Leader binary product
$\delta_\Phi \times \delta_\Phi$) and inversion $G \to G$ are descriptively proximally
continuous. -/
@[to_additive IsAddDescriptiveProximalGroup
/-- An additive group $G$ equipped with a feature map $\Phi : G \to F$ forms an **additive
descriptive proximal group** if addition $G \times G \to G$ (with respect to the Leader binary
product $\delta_\Phi \times \delta_\Phi$) and negation $G \to G$ are descriptively proximally
continuous. -/]
def IsDescriptiveProximalGroup {G F : Type*} [Group G] (Φ : G → F) : Prop :=
  (CechProximity.ofFeature Φ).IsProximalGroup

/-- Definitional unfolding of `IsDescriptiveProximalGroup`. -/
@[to_additive
/-- Definitional unfolding of `IsAddDescriptiveProximalGroup`. -/]
lemma isDescriptiveProximalGroup_def {G F : Type*} [Group G] (Φ : G → F) :
    IsDescriptiveProximalGroup Φ = (CechProximity.ofFeature Φ).IsProximalGroup := rfl

/-- Characterization of `IsDescriptiveProximalGroup`. -/
@[to_additive (attr := grind =)
/-- Characterization of `IsAddDescriptiveProximalGroup`. -/]
lemma isDescriptiveProximalGroup_iff {G F : Type*} [Group G] {Φ : G → F} :
    IsDescriptiveProximalGroup Φ ↔
      ((CechProximity.ofFeature Φ).prod (CechProximity.ofFeature Φ)).IsProximalContinuous
        (CechProximity.ofFeature Φ) (fun p : G × G ↦ p.1 * p.2) ∧
      (CechProximity.ofFeature Φ).IsProximalContinuous
        (CechProximity.ofFeature Φ) Inv.inv := Iff.rfl

/-- Rectangle-based characterization of descriptive proximal groups: pointwise set
multiplication preserves descriptive proximity on Cartesian rectangles $B_1 \times B_2$ and
$C_1 \times C_2$, and inversion is descriptively proximally continuous. -/
@[to_additive IsRectAddDescriptiveProximalGroup
/-- Rectangle-based characterization of additive descriptive proximal groups: pointwise set
addition preserves descriptive proximity on Cartesian rectangles $B_1 \times B_2$ and
$C_1 \times C_2$, and negation is descriptively proximally continuous. -/]
def IsRectDescriptiveProximalGroup {G F : Type*} [Group G] (Φ : G → F) : Prop :=
  (∀ ⦃B₁ B₂ C₁ C₂ : Set G⦄,
    (CechProximity.ofFeature Φ).Rel B₁ C₁ →
    (CechProximity.ofFeature Φ).Rel B₂ C₂ →
    (CechProximity.ofFeature Φ).Rel (B₁ * B₂) (C₁ * C₂)) ∧
  (CechProximity.ofFeature Φ).IsProximalContinuous (CechProximity.ofFeature Φ) Inv.inv

/-- Definitional unfolding of `IsRectDescriptiveProximalGroup`. -/
@[to_additive
/-- Definitional unfolding of `IsRectAddDescriptiveProximalGroup`. -/]
lemma isRectDescriptiveProximalGroup_def {G F : Type*} [Group G] (Φ : G → F) :
    IsRectDescriptiveProximalGroup Φ =
      ((∀ ⦃B₁ B₂ C₁ C₂ : Set G⦄,
        (CechProximity.ofFeature Φ).Rel B₁ C₁ →
        (CechProximity.ofFeature Φ).Rel B₂ C₂ →
        (CechProximity.ofFeature Φ).Rel (B₁ * B₂) (C₁ * C₂)) ∧
      (CechProximity.ofFeature Φ).IsProximalContinuous (CechProximity.ofFeature Φ) Inv.inv) :=
  rfl

/-- Characterization of `IsRectDescriptiveProximalGroup`. -/
@[to_additive (attr := grind =)
/-- Characterization of `IsRectAddDescriptiveProximalGroup`. -/]
lemma isRectDescriptiveProximalGroup_iff {G F : Type*} [Group G] {Φ : G → F} :
    IsRectDescriptiveProximalGroup Φ ↔
      (∀ ⦃B₁ B₂ C₁ C₂ : Set G⦄,
        (CechProximity.ofFeature Φ).Rel B₁ C₁ →
        (CechProximity.ofFeature Φ).Rel B₂ C₂ →
        (CechProximity.ofFeature Φ).Rel (B₁ * B₂) (C₁ * C₂)) ∧
      (CechProximity.ofFeature Φ).IsProximalContinuous
        (CechProximity.ofFeature Φ) Inv.inv := Iff.rfl

/-- Every descriptive proximal group satisfies the Cartesian-rectangle multiplication and
inversion nearness conditions. -/
@[to_additive isRectAddDescriptiveProximalGroup_of_isAddDescriptiveProximalGroup
/-- Every additive descriptive proximal group satisfies the Cartesian-rectangle addition and
negation nearness conditions. -/]
theorem isRectDescriptiveProximalGroup_of_isDescriptiveProximalGroup {G F : Type*} [Group G]
    {Φ : G → F} (hG : IsDescriptiveProximalGroup Φ) :
    IsRectDescriptiveProximalGroup Φ :=
  ⟨fun _ _ _ _ h₁ h₂ ↦ hG.rel_mul h₁ h₂, hG.isProximalContinuous_inv⟩

end Defs

/-! ### Three-box picture paths and concatenation -/

section BoxPaths

/-- The three regions $A$, $B$, and $C$ forming the partitioned picture $X = \{A, B, C\}$. -/
inductive Box : Type
  | A : Box
  | B : Box
  | C : Box
  deriving DecidableEq

instance : Fintype Box :=
  ⟨{Box.A, Box.B, Box.C}, fun x ↦ by cases x <;> simp⟩

/-- Concatenation $\gamma_1 * \gamma_2$ of two paths $\gamma_1, \gamma_2 : \mathbb{R} \to X$,
traversing $\gamma_1(2s)$ for $s \le 1/2$ and $\gamma_2(2s - 1)$ for $s > 1/2$. -/
noncomputable def concatBoxPath (γ₁ γ₂ : ℝ → Box) (s : ℝ) : Box :=
  if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)

/-- Definitional unfolding of `concatBoxPath`. -/
lemma concatBoxPath_def (γ₁ γ₂ : ℝ → Box) :
    concatBoxPath γ₁ γ₂ = fun s ↦ if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1) := rfl

/-- Pointwise evaluation of `concatBoxPath`. -/
@[simp, grind =]
lemma concatBoxPath_apply (γ₁ γ₂ : ℝ → Box) (s : ℝ) :
    concatBoxPath γ₁ γ₂ s = if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1) := rfl

/-- Probe function extracting the ordered sequence of boxes visited by a path $\gamma$ at the
initial, midpoint, and terminal parameter values $s \in \{0, 1/2, 1\}$. -/
noncomputable def boxOrderProbe (γ : ℝ → Box) : List Box :=
  [γ 0, γ (1 / 2), γ 1]

/-- Definitional unfolding of `boxOrderProbe`. -/
lemma boxOrderProbe_def (γ : ℝ → Box) :
    boxOrderProbe γ = [γ 0, γ (1 / 2), γ 1] := rfl

/-- Pointwise evaluation of `boxOrderProbe`. -/
@[simp, grind =]
lemma boxOrderProbe_apply (γ : ℝ → Box) :
    boxOrderProbe γ = [γ 0, γ (1 / 2), γ 1] := rfl

/-- First sample path in the three-box picture traversing $A \to B \to C$. -/
noncomputable def blueBoxPath (s : ℝ) : Box :=
  if s < 1 / 3 then Box.A else if s < 2 / 3 then Box.B else Box.C

/-- Second sample path in the three-box picture traversing $A \to B \to C$ with a wider
middle dwell interval in box $B$. -/
noncomputable def greenBoxPath (s : ℝ) : Box :=
  if s < 1 / 5 then Box.A else if s < 4 / 5 then Box.B else Box.C

/-- The two distinct paths `blueBoxPath` and `greenBoxPath` have identical box-order probe
values `[Box.A, Box.B, Box.C]` and are therefore descriptively near under `boxOrderProbe`. -/
theorem example4_2_blue_green_descriptively_near :
    blueBoxPath ≠ greenBoxPath ∧
      (CechProximity.ofFeature boxOrderProbe).Rel {blueBoxPath} {greenBoxPath} := by
  refine ⟨?_, ?_⟩
  · intro heq
    have hval : blueBoxPath (1 / 4) = greenBoxPath (1 / 4) := congrFun heq (1 / 4)
    simp only [blueBoxPath, greenBoxPath] at hval
    norm_num at hval
  · rw [CechProximity.rel_ofFeature_singleton_iff]
    simp only [boxOrderProbe_apply, blueBoxPath, greenBoxPath]
    norm_num

/-- Path concatenation preserves equality of box-order probe values. -/
theorem example4_2_concat_respects_probe {γ₁ γ₂ γ₃ γ₄ : ℝ → Box}
    (h₁₃ : boxOrderProbe γ₁ = boxOrderProbe γ₃)
    (h₂₄ : boxOrderProbe γ₂ = boxOrderProbe γ₄) :
    boxOrderProbe (concatBoxPath γ₁ γ₂) = boxOrderProbe (concatBoxPath γ₃ γ₄) := by
  simp only [boxOrderProbe_apply, List.cons.injEq, and_true] at h₁₃ h₂₄
  simp only [boxOrderProbe_apply, concatBoxPath_apply]
  norm_num
  exact ⟨h₁₃.1, h₁₃.2.2, h₂₄.2.2⟩

/-- Path concatenation `concatBoxPath` does not form a group operation on `ℝ → Box`:
(a) when $\gamma_1(1) \neq \gamma_2(0)$, concatenation is discontinuous at $s = 1/2$ with respect
to the discrete topology on `Box`; and
(b) `concatBoxPath` is non-associative on `ℝ → Box`, witnessed by constant paths at $A$, $B$,
and $C$ evaluated at $s = 3/8$. -/
theorem example4_2_concat_not_group :
    (∃ γ₁ γ₂ : ℝ → Box, γ₁ 1 ≠ γ₂ 0 ∧
      ¬ @ContinuousAt ℝ Box _ ⊥ (concatBoxPath γ₁ γ₂) (1 / 2)) ∧
    (∃ γ₁ γ₂ γ₃ : ℝ → Box,
      concatBoxPath (concatBoxPath γ₁ γ₂) γ₃ ≠ concatBoxPath γ₁ (concatBoxPath γ₂ γ₃)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ ↦ Box.B, fun _ ↦ Box.C, by decide, fun hcont ↦ ?_⟩
    have hopen : @IsOpen Box ⊥ ({Box.B} : Set Box) :=
      @isOpen_discrete Box ⊥ (@DiscreteTopology.mk Box ⊥ rfl) {Box.B}
    have hval : concatBoxPath (fun _ ↦ Box.B) (fun _ ↦ Box.C) (1 / 2) = Box.B := by simp
    have hmem : (concatBoxPath (fun _ ↦ Box.B) (fun _ ↦ Box.C)) ⁻¹' {Box.B} ∈
        nhds (1 / 2 : ℝ) := by
      refine @ContinuousAt.preimage_mem_nhds ℝ Box _ ⊥ _ (1 / 2) ({Box.B} : Set Box) hcont ?_
      rw [hval]
      exact @IsOpen.mem_nhds Box ⊥ Box.B ({Box.B} : Set Box) hopen (by simp)
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨δ, hδ, hsub⟩ := hmem
    have hball : 1 / 2 + δ / 2 ∈ Metric.ball (1 / 2 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : 1 / 2 + δ / 2 - 1 / 2 = δ / 2 := by ring
      rw [this, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have heq := hsub hball
    simp only [mem_preimage, concatBoxPath_apply, mem_singleton_iff] at heq
    have hnotle : ¬ (1 / 2 + δ / 2 ≤ 1 / 2) := by linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotle h))] at heq
    cases heq
  · refine ⟨fun _ ↦ Box.A, fun _ ↦ Box.B, fun _ ↦ Box.C, fun hassoc ↦ ?_⟩
    have hval := congrFun hassoc (3 / 8)
    simp only [concatBoxPath_apply] at hval
    norm_num at hval

end BoxPaths

/-! ### Translations and subgroups of descriptive proximal groups -/

section TranslationsAndSubgroups

/-- Left translation $g_1 \mapsto x_1 g_1$ on a descriptive proximal group $(G_1, \delta_\Phi,
\cdot)$ as a bundled descriptive proximal isomorphism. -/
@[to_additive
/-- Left translation $g_1 \mapsto x_1 + g_1$ on an additive descriptive proximal group
$(G_1, \delta_\Phi, +)$ as a bundled descriptive proximal isomorphism. -/]
def descriptiveLeftMulEquiv {G₁ F : Type*} [Group G₁] {Φ : G₁ → F}
    (hG : IsDescriptiveProximalGroup Φ) (x₁ : G₁) :
    ProximalEquiv (CechProximity.ofFeature Φ) (CechProximity.ofFeature Φ) :=
  (show (CechProximity.ofFeature Φ).IsProximalGroup from hG).proximalEquivMulLeft x₁

/-- Definitional unfolding of `descriptiveLeftMulEquiv`. -/
@[to_additive
/-- Definitional unfolding of `descriptiveLeftAddEquiv`. -/]
lemma descriptiveLeftMulEquiv_def {G₁ F : Type*} [Group G₁] {Φ : G₁ → F}
    (hG : IsDescriptiveProximalGroup Φ) (x₁ : G₁) :
    descriptiveLeftMulEquiv hG x₁ =
      (show (CechProximity.ofFeature Φ).IsProximalGroup from hG).proximalEquivMulLeft x₁ := rfl

/-- Pointwise evaluation of `descriptiveLeftMulEquiv`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `descriptiveLeftAddEquiv`. -/]
lemma descriptiveLeftMulEquiv_apply {G₁ F : Type*} [Group G₁] {Φ : G₁ → F}
    (hG : IsDescriptiveProximalGroup Φ) (x₁ g₁ : G₁) :
    descriptiveLeftMulEquiv hG x₁ g₁ = x₁ * g₁ := rfl

/-- Pointwise evaluation of `(descriptiveLeftMulEquiv hG x₁).symm`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `(descriptiveLeftAddEquiv hG x₁).symm`. -/]
lemma descriptiveLeftMulEquiv_symm_apply {G₁ F : Type*} [Group G₁] {Φ : G₁ → F}
    (hG : IsDescriptiveProximalGroup Φ) (x₁ g₁ : G₁) :
    (descriptiveLeftMulEquiv hG x₁).symm g₁ = x₁⁻¹ * g₁ := rfl

/-- Right translation $g_1 \mapsto g_1 x_1$ on a descriptive proximal group $(G_1, \delta_\Phi,
\cdot)$ as a bundled descriptive proximal isomorphism. -/
@[to_additive
/-- Right translation $g_1 \mapsto g_1 + x_1$ on an additive descriptive proximal group
$(G_1, \delta_\Phi, +)$ as a bundled descriptive proximal isomorphism. -/]
def descriptiveRightMulEquiv {G₁ F : Type*} [Group G₁] {Φ : G₁ → F}
    (hG : IsDescriptiveProximalGroup Φ) (x₁ : G₁) :
    ProximalEquiv (CechProximity.ofFeature Φ) (CechProximity.ofFeature Φ) :=
  (show (CechProximity.ofFeature Φ).IsProximalGroup from hG).proximalEquivMulRight x₁

/-- Definitional unfolding of `descriptiveRightMulEquiv`. -/
@[to_additive
/-- Definitional unfolding of `descriptiveRightAddEquiv`. -/]
lemma descriptiveRightMulEquiv_def {G₁ F : Type*} [Group G₁] {Φ : G₁ → F}
    (hG : IsDescriptiveProximalGroup Φ) (x₁ : G₁) :
    descriptiveRightMulEquiv hG x₁ =
      (show (CechProximity.ofFeature Φ).IsProximalGroup from hG).proximalEquivMulRight x₁ := rfl

/-- Pointwise evaluation of `descriptiveRightMulEquiv`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `descriptiveRightAddEquiv`. -/]
lemma descriptiveRightMulEquiv_apply {G₁ F : Type*} [Group G₁] {Φ : G₁ → F}
    (hG : IsDescriptiveProximalGroup Φ) (x₁ g₁ : G₁) :
    descriptiveRightMulEquiv hG x₁ g₁ = g₁ * x₁ := rfl

/-- Pointwise evaluation of `(descriptiveRightMulEquiv hG x₁).symm`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `(descriptiveRightAddEquiv hG x₁).symm`. -/]
lemma descriptiveRightMulEquiv_symm_apply {G₁ F : Type*} [Group G₁] {Φ : G₁ → F}
    (hG : IsDescriptiveProximalGroup Φ) (x₁ g₁ : G₁) :
    (descriptiveRightMulEquiv hG x₁).symm g₁ = g₁ * x₁⁻¹ := rfl

/-- Every subgroup $H_1 \le G_1$ of a descriptive proximal group $(G_1, \delta_\Phi, \cdot)$ is a
descriptive proximal group with respect to the restricted feature map $\Phi|_{H_1}$. -/
@[to_additive
/-- Every additive subgroup $H_1 \le G_1$ of an additive descriptive proximal group
$(G_1, \delta_\Phi, +)$ is an additive descriptive proximal group with respect to the restricted
feature map $\Phi|_{H_1}$. -/]
theorem remark4_4_subgroup {G₁ F : Type*} [Group G₁] {Φ : G₁ → F}
    (hG : IsDescriptiveProximalGroup Φ) (H₁ : Subgroup G₁) :
    IsDescriptiveProximalGroup (Φ ∘ (Subtype.val : H₁ → G₁)) ∧
      IsRectDescriptiveProximalGroup (Φ ∘ (Subtype.val : H₁ → G₁)) := by
  have hsub : IsDescriptiveProximalGroup (Φ ∘ (Subtype.val : H₁ → G₁)) := by
    simpa only [IsDescriptiveProximalGroup, CechProximity.comap_ofFeature] using hG.subgroup H₁
  exact ⟨hsub, isRectDescriptiveProximalGroup_of_isDescriptiveProximalGroup hsub⟩

end TranslationsAndSubgroups

/-! ### Real-line truncation probe and counterexample -/

section RealProbeCounterexample

/-- First probe component $\phi_1(y) = \mathrm{trunc}(y)$ on $\mathbb{R}$, truncating toward
zero to an integer. -/
noncomputable def example4_5_phi1 (y : ℝ) : ℝ :=
  if 0 ≤ y then (Int.floor y : ℝ) else (Int.ceil y : ℝ)

/-- Definitional unfolding of `example4_5_phi1`. -/
lemma example4_5_phi1_def (y : ℝ) :
    example4_5_phi1 y = if 0 ≤ y then (Int.floor y : ℝ) else (Int.ceil y : ℝ) := rfl

/-- Pointwise evaluation of `example4_5_phi1`. -/
@[simp, grind =]
lemma example4_5_phi1_apply (y : ℝ) :
    example4_5_phi1 y = if 0 ≤ y then (Int.floor y : ℝ) else (Int.ceil y : ℝ) := rfl

/-- Second probe component $\phi_2(y)$ on $\mathbb{R}$, equal to $y + 3/10$ on $\mathbb{Z}$
and $y$ on $\mathbb{R} \setminus \mathbb{Z}$. -/
noncomputable def example4_5_phi2 (y : ℝ) : ℝ :=
  @ite _ (∃ n : ℤ, (n : ℝ) = y) (Classical.propDecidable _) (y + 3 / 10) y

/-- Definitional unfolding of `example4_5_phi2`. -/
lemma example4_5_phi2_def (y : ℝ) :
    example4_5_phi2 y =
      @ite _ (∃ n : ℤ, (n : ℝ) = y) (Classical.propDecidable _) (y + 3 / 10) y := rfl

/-- Pointwise evaluation of `example4_5_phi2`. -/
@[simp, grind =]
lemma example4_5_phi2_apply (y : ℝ) :
    example4_5_phi2 y =
      @ite _ (∃ n : ℤ, (n : ℝ) = y) (Classical.propDecidable _) (y + 3 / 10) y := rfl

/-- Joint feature map $\Phi(y) = (\phi_1(y), \phi_2(y))$ on $\mathbb{R}$. -/
noncomputable def example4_5_probe (y : ℝ) : ℝ × ℝ :=
  (example4_5_phi1 y, example4_5_phi2 y)

/-- Definitional unfolding of `example4_5_probe`. -/
lemma example4_5_probe_def (y : ℝ) :
    example4_5_probe y = (example4_5_phi1 y, example4_5_phi2 y) := rfl

/-- Pointwise evaluation of `example4_5_probe`. -/
@[simp, grind =]
lemma example4_5_probe_apply (y : ℝ) :
    example4_5_probe y = (example4_5_phi1 y, example4_5_phi2 y) := rfl

/-- Truncation value $\phi_1(-3.4) = -3$. -/
theorem example4_5_phi1_neg_three_point_four :
    example4_5_phi1 (-34 / 10) = -3 := by
  have hceil : Int.ceil (-34 / 10 : ℝ) = -3 := by
    rw [Int.ceil_eq_iff]
    norm_num
  simp only [example4_5_phi1_apply]
  rw [ite_eq_right_iff.mpr (by norm_num), hceil]
  norm_num

/-- Truncation value $\phi_1(5.6) = 5$. -/
theorem example4_5_phi1_five_point_six :
    example4_5_phi1 (56 / 10) = 5 := by
  have hfloor : Int.floor (56 / 10 : ℝ) = 5 := by
    rw [Int.floor_eq_iff]
    norm_num
  simp only [example4_5_phi1_apply]
  rw [ite_eq_left_iff.mpr (by norm_num), hfloor]
  norm_num

private lemma not_exists_int_cast_eq_three_tenths : ¬ ∃ n : ℤ, (n : ℝ) = 3 / 10 := by
  rintro ⟨n, hn⟩
  have hmul : ((10 * n : ℤ) : ℝ) = ((3 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hint : 10 * n = 3 := Int.cast_injective hmul
  omega

private lemma not_exists_int_cast_eq_six_tenths : ¬ ∃ n : ℤ, (n : ℝ) = 6 / 10 := by
  rintro ⟨n, hn⟩
  have hmul : ((10 * n : ℤ) : ℝ) = ((6 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hint : 10 * n = 6 := Int.cast_injective hmul
  omega

private lemma not_exists_int_cast_eq_neg_three_tenths : ¬ ∃ n : ℤ, (n : ℝ) = -3 / 10 := by
  rintro ⟨n, hn⟩
  have hmul : ((10 * n : ℤ) : ℝ) = ((-3 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hint : 10 * n = -3 := Int.cast_injective hmul
  omega

private lemma example4_5_probe_zero :
    example4_5_probe 0 = (0, 3 / 10) := by
  classical
  simp only [example4_5_probe_apply, example4_5_phi1_apply, example4_5_phi2_apply]
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), Int.floor_zero, Int.cast_zero,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨0, Int.cast_zero⟩)), zero_add]

private lemma example4_5_probe_three_tenths :
    example4_5_probe (3 / 10) = (0, 3 / 10) := by
  classical
  have hfloor : Int.floor (3 / 10 : ℝ) = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
  simp only [example4_5_probe_apply, example4_5_phi1_apply, example4_5_phi2_apply]
  rw [ite_eq_left_iff.mpr (by norm_num), hfloor, Int.cast_zero,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (not_exists_int_cast_eq_three_tenths h))]

/-- On $(\mathbb{R}, +)$ with $\Phi = (\phi_1, \phi_2)$, the singletons $B_1 = \{0\}$ and
$C_1 = \{3/10\}$ satisfy $B_1\,\delta_\Phi\,C_1$, yet neither $(B_1 + B_1)\,\delta_\Phi\,
(C_1 + C_1)$ nor $(-B_1)\,\delta_\Phi\,(-C_1)$ holds; consequently $(\mathbb{R}, \delta_\Phi, +)$
is neither a rectangle-additive nor an additive descriptive proximal group. -/
theorem example4_5_not_descriptive_proximal_group :
    (CechProximity.ofFeature example4_5_probe).Rel ({0} : Set ℝ) {3 / 10} ∧
    ¬ (CechProximity.ofFeature example4_5_probe).Rel
        (({0} : Set ℝ) + {0}) ({3 / 10} + {3 / 10}) ∧
    ¬ (CechProximity.ofFeature example4_5_probe).Rel
        (-({0} : Set ℝ)) (-({3 / 10} : Set ℝ)) ∧
    ¬ IsRectAddDescriptiveProximalGroup example4_5_probe ∧
    ¬ IsAddDescriptiveProximalGroup example4_5_probe := by
  classical
  have hrel : (CechProximity.ofFeature example4_5_probe).Rel ({0} : Set ℝ) {3 / 10} := by
    rw [CechProximity.rel_ofFeature_singleton_iff, example4_5_probe_zero,
      example4_5_probe_three_tenths]
  have hnot_add : ¬ (CechProximity.ofFeature example4_5_probe).Rel
      (({0} : Set ℝ) + {0}) ({3 / 10} + {3 / 10}) := by
    rw [Set.singleton_add_singleton, Set.singleton_add_singleton, zero_add]
    have hsum : (3 / 10 : ℝ) + 3 / 10 = 6 / 10 := by norm_num
    rw [hsum, CechProximity.rel_ofFeature_singleton_iff, example4_5_probe_zero]
    intro heq
    have h2 := congrArg Prod.snd heq
    simp only [example4_5_probe_apply, example4_5_phi2_apply] at h2
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_exists_int_cast_eq_six_tenths h))] at h2
    norm_num at h2
  have hnot_neg : ¬ (CechProximity.ofFeature example4_5_probe).Rel
      (-({0} : Set ℝ)) (-({3 / 10} : Set ℝ)) := by
    rw [Set.neg_singleton, Set.neg_singleton, neg_zero]
    have hneg : -(3 / 10 : ℝ) = -3 / 10 := by norm_num
    rw [hneg, CechProximity.rel_ofFeature_singleton_iff, example4_5_probe_zero]
    intro heq
    have h2 := congrArg Prod.snd heq
    simp only [example4_5_probe_apply, example4_5_phi2_apply] at h2
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_exists_int_cast_eq_neg_three_tenths h))] at h2
    norm_num at h2
  have hnot_rect : ¬ IsRectAddDescriptiveProximalGroup example4_5_probe :=
    fun hrect ↦ hnot_add (hrect.1 hrel hrel)
  have hnot_grp : ¬ IsAddDescriptiveProximalGroup example4_5_probe :=
    fun hgrp ↦ hnot_rect (isRectAddDescriptiveProximalGroup_of_isAddDescriptiveProximalGroup hgrp)
  exact ⟨hrel, hnot_add, hnot_neg, hnot_rect, hnot_grp⟩

end RealProbeCounterexample

/-! ### Cartesian products, homomorphisms, isomorphisms, and projections -/

section ProductsAndMorphisms

/-- The Leader binary product $\delta_{\Phi_1} \times \delta_{\Phi_2}$ of two descriptive
proximal groups $(G_1, \delta_{\Phi_1})$ and $(G_2, \delta_{\Phi_2})$ is a proximal group on
$G_1 \times G_2$. -/
@[to_additive prod_isAddDescriptiveProximalGroup
/-- The Leader binary product $\delta_{\Phi_1} \times \delta_{\Phi_2}$ of two additive
descriptive proximal groups $(G_1, \delta_{\Phi_1})$ and $(G_2, \delta_{\Phi_2})$ is an
additive proximal group on $G_1 \times G_2$. -/]
theorem prod_isDescriptiveProximalGroup {G₁ F₁ G₂ F₂ : Type*} [Group G₁] [Group G₂]
    {Φ₁ : G₁ → F₁} {Φ₂ : G₂ → F₂}
    (h₁ : IsDescriptiveProximalGroup Φ₁) (h₂ : IsDescriptiveProximalGroup Φ₂) :
    ((CechProximity.ofFeature Φ₁).prod (CechProximity.ofFeature Φ₂)).IsProximalGroup :=
  h₁.prod h₂

/-- A group homomorphism $\eta : G_1 \to^* G_2$ between descriptive proximal groups is a
**descriptive proximal group homomorphism** if it is descriptively proximally continuous. -/
@[to_additive IsAddDescriptiveProximalGroupHom
/-- An additive group homomorphism $\eta : G_1 \to+ G_2$ between additive descriptive proximal
groups is an **additive descriptive proximal group homomorphism** if it is descriptively
proximally continuous. -/]
def IsDescriptiveProximalGroupHom {G₁ F₁ G₂ F₂ : Type*} [Group G₁] [Group G₂]
    (Φ₁ : G₁ → F₁) (Φ₂ : G₂ → F₂) (η : G₁ →* G₂) : Prop :=
  (CechProximity.ofFeature Φ₁).IsProximalContinuous (CechProximity.ofFeature Φ₂) η

/-- Definitional unfolding of `IsDescriptiveProximalGroupHom`. -/
@[to_additive
/-- Definitional unfolding of `IsAddDescriptiveProximalGroupHom`. -/]
lemma isDescriptiveProximalGroupHom_def {G₁ F₁ G₂ F₂ : Type*} [Group G₁] [Group G₂]
    (Φ₁ : G₁ → F₁) (Φ₂ : G₂ → F₂) (η : G₁ →* G₂) :
    IsDescriptiveProximalGroupHom Φ₁ Φ₂ η =
      (CechProximity.ofFeature Φ₁).IsProximalContinuous (CechProximity.ofFeature Φ₂) η := rfl

/-- Characterization of `IsDescriptiveProximalGroupHom` via preservation of feature equality. -/
@[to_additive
/-- Characterization of `IsAddDescriptiveProximalGroupHom` via preservation of feature
equality. -/]
theorem isDescriptiveProximalGroupHom_iff_forall_eq {G₁ F₁ G₂ F₂ : Type*} [Group G₁] [Group G₂]
    (Φ₁ : G₁ → F₁) (Φ₂ : G₂ → F₂) (η : G₁ →* G₂) :
    IsDescriptiveProximalGroupHom Φ₁ Φ₂ η ↔
      ∀ x₁ x₂ : G₁, Φ₁ x₁ = Φ₁ x₂ → Φ₂ (η x₁) = Φ₂ (η x₂) :=
  CechProximity.isProximalContinuous_ofFeature_iff_forall_eq Φ₁ Φ₂ η

/-- A bundled **descriptive proximal group isomorphism** between $(G_1, \delta_{\Phi_1})$ and
$(G_2, \delta_{\Phi_2})$ is a group isomorphism $G_1 \simeq^* G_2$ that is descriptively
proximally continuous in both directions. -/
structure DescriptiveProximalGroupEquiv {G₁ F₁ G₂ F₂ : Type*} [Group G₁] [Group G₂]
    (Φ₁ : G₁ → F₁) (Φ₂ : G₂ → F₂) extends G₁ ≃* G₂ where
  /-- Descriptive proximal continuity of the forward map. -/
  proximalContinuous_toFun :
    (CechProximity.ofFeature Φ₁).IsProximalContinuous (CechProximity.ofFeature Φ₂) toFun
  /-- Descriptive proximal continuity of the inverse map. -/
  proximalContinuous_invFun :
    (CechProximity.ofFeature Φ₂).IsProximalContinuous (CechProximity.ofFeature Φ₁) invFun

/-- A bundled **additive descriptive proximal group isomorphism** between
$(G_1, \delta_{\Phi_1})$ and $(G_2, \delta_{\Phi_2})$ is an additive group isomorphism
$G_1 \simeq+ G_2$ that is descriptively proximally continuous in both directions. -/
structure AddDescriptiveProximalGroupEquiv {G₁ F₁ G₂ F₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    (Φ₁ : G₁ → F₁) (Φ₂ : G₂ → F₂) extends G₁ ≃+ G₂ where
  /-- Descriptive proximal continuity of the forward map. -/
  proximalContinuous_toFun :
    (CechProximity.ofFeature Φ₁).IsProximalContinuous (CechProximity.ofFeature Φ₂) toFun
  /-- Descriptive proximal continuity of the inverse map. -/
  proximalContinuous_invFun :
    (CechProximity.ofFeature Φ₂).IsProximalContinuous (CechProximity.ofFeature Φ₁) invFun

/-- Forget group structure on `DescriptiveProximalGroupEquiv` to obtain a `ProximalEquiv`. -/
def DescriptiveProximalGroupEquiv.toProximalEquiv {G₁ F₁ G₂ F₂ : Type*} [Group G₁] [Group G₂]
    {Φ₁ : G₁ → F₁} {Φ₂ : G₂ → F₂} (e : DescriptiveProximalGroupEquiv Φ₁ Φ₂) :
    ProximalEquiv (CechProximity.ofFeature Φ₁) (CechProximity.ofFeature Φ₂) where
  toEquiv := e.toMulEquiv.toEquiv
  proximalContinuous_toFun := e.proximalContinuous_toFun
  proximalContinuous_invFun := e.proximalContinuous_invFun

/-- Forget additive group structure on `AddDescriptiveProximalGroupEquiv` to obtain a
`ProximalEquiv`. -/
def AddDescriptiveProximalGroupEquiv.toProximalEquiv {G₁ F₁ G₂ F₂ : Type*}
    [AddGroup G₁] [AddGroup G₂] {Φ₁ : G₁ → F₁} {Φ₂ : G₂ → F₂}
    (e : AddDescriptiveProximalGroupEquiv Φ₁ Φ₂) :
    ProximalEquiv (CechProximity.ofFeature Φ₁) (CechProximity.ofFeature Φ₂) where
  toEquiv := e.toAddEquiv.toEquiv
  proximalContinuous_toFun := e.proximalContinuous_toFun
  proximalContinuous_invFun := e.proximalContinuous_invFun

/-- If $B_2$ and $C_2$ are descriptively far in $(Y_2, \delta_{\Phi_2})$, then the Cartesian
rectangles $B_1 \times B_2$ and $C_1 \times C_2$ are far in the product proximity
$\delta_{\Phi_1} \times \delta_{\Phi_2}$. -/
theorem example4_7_not_rel_prod_of_not_rel_snd {Y₁ F₁ Y₂ F₂ : Type*}
    (Φ₁ : Y₁ → F₁) (Φ₂ : Y₂ → F₂) {B₁ C₁ : Set Y₁} {B₂ C₂ : Set Y₂}
    (hfar : ¬ (CechProximity.ofFeature Φ₂).Rel B₂ C₂) :
    ¬ ((CechProximity.ofFeature Φ₁).prod (CechProximity.ofFeature Φ₂)).Rel
        (B₁ ×ˢ B₂) (C₁ ×ˢ C₂) := by
  rw [CechProximity.rel_prod_prod]
  exact fun h ↦ hfar h.2

/-- For additive descriptive proximal groups $(Y_1, \delta_{\Phi_1}, +)$ and
$(Y_2, \delta_{\Phi_2}, +)$, the first coordinate projection $\nu(y_1, y_2) = y_1$ is a
proximally continuous additive group homomorphism, yet is not a proximal equivalence (and
hence does not define an isomorphism of additive descriptive proximal groups) whenever $Y_2$
contains two nonempty sets $B_2, C_2$ that are descriptively far under $\Phi_2$. -/
theorem example4_7_fst_hom_and_not_iso {Y₁ F₁ Y₂ F₂ : Type*} [AddGroup Y₁] [AddGroup Y₂]
    {Φ₁ : Y₁ → F₁} {Φ₂ : Y₂ → F₂}
    (h₁ : IsAddDescriptiveProximalGroup Φ₁) (h₂ : IsAddDescriptiveProximalGroup Φ₂) :
    ((CechProximity.ofFeature Φ₁).prod (CechProximity.ofFeature Φ₂)).IsAddProximalGroup ∧
    ((CechProximity.ofFeature Φ₁).prod (CechProximity.ofFeature Φ₂)).IsProximalContinuous
      (CechProximity.ofFeature Φ₁) (AddMonoidHom.fst Y₁ Y₂) ∧
    ((∃ B₂ C₂ : Set Y₂, B₂.Nonempty ∧ C₂.Nonempty ∧
        ¬ (CechProximity.ofFeature Φ₂).Rel B₂ C₂) →
      ¬ ∃ e : ProximalEquiv
          ((CechProximity.ofFeature Φ₁).prod (CechProximity.ofFeature Φ₂))
          (CechProximity.ofFeature Φ₁),
        ⇑e = (Prod.fst : Y₁ × Y₂ → Y₁)) := by
  refine ⟨prod_isAddDescriptiveProximalGroup h₁ h₂, ?_, ?_⟩
  · exact CechProximity.isProximalContinuous_fst
      (CechProximity.ofFeature Φ₁) (CechProximity.ofFeature Φ₂)
  · rintro ⟨B₂, C₂, hB₂, hC₂, hfar⟩ ⟨e, he⟩
    have hnot_prod :
        ¬ ((CechProximity.ofFeature Φ₁).prod (CechProximity.ofFeature Φ₂)).Rel
            (({0} : Set Y₁) ×ˢ B₂) (({0} : Set Y₁) ×ˢ C₂) :=
      example4_7_not_rel_prod_of_not_rel_snd Φ₁ Φ₂ hfar
    have hrel_img :
        (CechProximity.ofFeature Φ₁).Rel
          (e '' (({0} : Set Y₁) ×ˢ B₂)) (e '' (({0} : Set Y₁) ×ˢ C₂)) := by
      have himgB : e '' (({0} : Set Y₁) ×ˢ B₂) = {0} := by
        rw [he]
        exact Set.fst_image_prod {0} hB₂
      have himgC : e '' (({0} : Set Y₁) ×ˢ C₂) = {0} := by
        rw [he]
        exact Set.fst_image_prod {0} hC₂
      rw [himgB, himgC]
      exact (CechProximity.ofFeature Φ₁).rel_singleton_self 0
    exact hnot_prod (e.rel_image_iff.mp hrel_img)

end ProductsAndMorphisms

end Papers.arxiv_2309_00634
