module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Zemlyanoy, "Fine shape of
   metrizable spaces as a left fraction localization", arXiv:2311.11624,
   https://arxiv.org/abs/2311.11624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Metrizable.CylinderDeformation
public import PaperLib.Topology.Metrizable.PartialCylinder
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Papers.arxiv_2311_11624.Approaching
public import Papers.arxiv_2311_11624.FdrComposition
public import Papers.arxiv_2311_11624.FdrCylinderBoundary
public import Papers.arxiv_2311_11624.FdrEmbedding
public import Papers.arxiv_2311_11624.FineShape

import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
# Left Fraction Localization of $\mathrm{hM}$ at $[FDR]$ and the Functor $S$

This module formalizes §2.6 (*Left fraction localization*), §4 (*The left fraction localization*),
and §5 (*The $S$ functor*) of Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left
fraction localization* (`arXiv:2311.11624`, `fSh_frac.tex`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Left fraction localization bridge** (§2.6, Definitions 2.29–2.30, Proposition 2.31): the
   left invertibility (Ore) conditions `LeftInvertibilityConditions`, equivalence with Mathlib's
   `MorphismProperty.HasLeftCalculusOfFractions`, and the universal property of Mathlib's
   canonical left-fraction localization `MorphismProperty.LeftFraction.Localization`.
2. **Ore conditions for FDR-embeddings** (§4, Propositions 4.1 and 4.3): pushout completion
   (`fdr_Ore_2`) via the partial metrizable mapping cylinder $MC_X(f)$ and coequalizer completion
   (`fdr_Ore_3`) via the cylinder boundary FDR-embedding $A \times [0,1] \cup X \times \{0,1\}
   \hookrightarrow X \times [0,1]$.
3. **The class $[FDR]$, Definition 2.29(1), and $[FDR]\backslash\mathrm{hM}$** (§4,
   Definition 4.4, Theorem 4.5, Corollary 4.6): the morphism property `fdrClass` on
   `MetrizableHomotopyCat`, multiplicativity (`instIsMultiplicativeFdrClass`), containment of
   homeomorphisms (`fdrClass_contains_homeomorphs`), the counterexample
   `not_isomorphisms_le_fdrClass` showing $[FDR]$ does not contain all isomorphisms of
   $\mathrm{hM}$, the sharp verification `instHasLeftCalculusOfFractionsFdrClass`, and the
   localized category `FdrLocalizationCat`.
4. **The functor $S$** (§5, Theorem 5.1): construction of
   `functorS : FdrLocalizationCat ⥤ FineShapeCat` inverting $[FDR]$, explicit action
   $S([i]\backslash[u]) = [i]_{fSh}^{-1} \circ [u]_{fSh}$, and uniqueness (`functorS_unique`,
   `define_S`).

## Source correspondence

- `fSh_frac.tex:808-833` (Def. 2.29 `def_Ore`): `LeftInvertibilityConditions`,
  `hasLeftCalculusOfFractions_iff_leftInvertibilityConditions`,
  `isMultiplicative_of_isomorphisms_le`
- `fSh_frac.tex:847-929` (Def. 2.30 `def_left_cat`, Prop. 2.31 `left_universal`):
  `MorphismProperty.LeftFraction.Localization`, `leftFractionLocalization_universal_property`
- `fSh_frac.tex:1376-1401` (Prop. 4.1 `fdr_Ore_2`): `fdr_Ore_2`,
  `isFdrEmbedding_partialCylinder_mkBase`
- `fSh_frac.tex:1414-1432` (Prop. 4.3 `fdr_Ore_3`): `fdr_Ore_3`
- `fSh_frac.tex:1436-1459` (Def. 4.4, Thm. 4.5, Cor. 4.6 `left_exists`): `fdrClass`,
  `fdrClass_isInvertedBy_homotopyToFineShape`, `instIsMultiplicativeFdrClass`,
  `fdrClass_contains_homeomorphs`, `not_isomorphisms_le_fdrClass`,
  `fdrClass_leftInvertibilityConditions`, `instHasLeftCalculusOfFractionsFdrClass`,
  `FdrLocalizationCat`, `toFdrLocalization`, `locFrac`, `locFracOfClass`,
  `locFracOfClass_of_isFdrEmbedding`, `locFracOfClass_eq_of_homotopic`
- `fSh_frac.tex:1470-1518` (Thm. 5.1 `define_S`): `functorS`, `functorS_obj`,
  `toFdrLocalization_comp_functorS`, `functorS_map_homMk`, `functorS_map_locFrac`,
  `functorS_unique`, `define_S`

## Formalization notes

In `fSh_frac.tex:813` (Def. 2.29(1)) and `fSh_frac.tex:1446-1454` (Thm. 4.5), condition (1) is
stated as "$\Sigma$ contains all isomorphisms and is closed under composition", and asserted for
$[FDR]$ in $\mathrm{hM}$ by citing Proposition 3.10 (which establishes only identities,
homeomorphisms, and composition). Every FDR-embedding is a closed embedding and hence injective,
so the homotopy equivalence $[0, 1] \to \ast$ is an isomorphism in $\mathrm{hM}$ that does not
belong to $[FDR]$ (`not_isomorphisms_le_fdrClass`). However, the left calculus of fractions only
requires $\Sigma$ to contain identities and be closed under composition
(`MorphismProperty.IsMultiplicative`), which $[FDR]$ satisfies (`instIsMultiplicativeFdrClass`),
so `fdrClass.HasLeftCalculusOfFractions` and the localization $[FDR]\backslash\mathrm{hM}$ remain
fully valid.
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u

/-! ### 1. §2.6 Left Fraction Localization Bridge (`fSh_frac.tex:808-929`) -/

/-- The left invertibility (left Ore) conditions for a class of morphisms `W` in a category `C`
(Definition 2.29 with multiplicativity — identities and composition — together with Ore conditions
(2) and (3)). -/
def LeftInvertibilityConditions {C : Type*} [Category* C] (W : MorphismProperty C) : Prop :=
  W.IsMultiplicative ∧
  (∀ ⦃A X Y : C⦄ (i : A ⟶ X) (u : A ⟶ Y), W i →
    ∃ (Z : C) (j : Y ⟶ Z) (v : X ⟶ Z), u ≫ j = i ≫ v ∧ W j) ∧
  (∀ ⦃A X Y : C⦄ (i : A ⟶ X) (u v : X ⟶ Y), W i → i ≫ u = i ≫ v →
    ∃ (Z : C) (j : Y ⟶ Z), u ≫ j = v ≫ j ∧ W j)

/-- Unapplied definitional equation for `LeftInvertibilityConditions`. -/
theorem leftInvertibilityConditions_def {C : Type*} [Category* C] (W : MorphismProperty C) :
    LeftInvertibilityConditions W =
      (W.IsMultiplicative ∧
      (∀ ⦃A X Y : C⦄ (i : A ⟶ X) (u : A ⟶ Y), W i →
        ∃ (Z : C) (j : Y ⟶ Z) (v : X ⟶ Z), u ≫ j = i ≫ v ∧ W j) ∧
      (∀ ⦃A X Y : C⦄ (i : A ⟶ X) (u v : X ⟶ Y), W i → i ≫ u = i ≫ v →
        ∃ (Z : C) (j : Y ⟶ Z), u ≫ j = v ≫ j ∧ W j)) := by rfl

/-- Characterization of `LeftInvertibilityConditions`. -/
@[simp, grind =]
theorem leftInvertibilityConditions_iff {C : Type*} [Category* C] (W : MorphismProperty C) :
    LeftInvertibilityConditions W ↔
      W.IsMultiplicative ∧
      (∀ ⦃A X Y : C⦄ (i : A ⟶ X) (u : A ⟶ Y), W i →
        ∃ (Z : C) (j : Y ⟶ Z) (v : X ⟶ Z), u ≫ j = i ≫ v ∧ W j) ∧
      (∀ ⦃A X Y : C⦄ (i : A ⟶ X) (u v : X ⟶ Y), W i → i ≫ u = i ≫ v →
        ∃ (Z : C) (j : Y ⟶ Z), u ≫ j = v ≫ j ∧ W j) := Iff.rfl

/-- Any morphism property containing all isomorphisms and closed under composition is
multiplicative (relates the literal wording of Definition 2.29(1) to `IsMultiplicative`). -/
theorem isMultiplicative_of_isomorphisms_le {C : Type*} [Category* C] {W : MorphismProperty C}
    (hiso : MorphismProperty.isomorphisms C ≤ W) [W.IsStableUnderComposition] :
    W.IsMultiplicative where
  id_mem X := hiso (𝟙 X) inferInstance
  comp_mem := W.comp_mem

/-- Equivalence between Mathlib's `MorphismProperty.HasLeftCalculusOfFractions` and
`LeftInvertibilityConditions`. -/
theorem hasLeftCalculusOfFractions_iff_leftInvertibilityConditions {C : Type*} [Category* C]
    (W : MorphismProperty C) :
    W.HasLeftCalculusOfFractions ↔ LeftInvertibilityConditions W := by
  rw [leftInvertibilityConditions_iff]
  constructor
  · intro h
    refine ⟨inferInstance, fun A X Y i u hi ↦ ?_, fun A X Y i u v hi huv ↦ ?_⟩
    · obtain ⟨ψ, hfac⟩ := h.exists_leftFraction (MorphismProperty.RightFraction.mk i hi u)
      exact ⟨ψ.Y', ψ.s, ψ.f, hfac, ψ.hs⟩
    · obtain ⟨Z, j, hj, heq⟩ := h.ext u v i hi huv
      exact ⟨Z, j, heq, hj⟩
  · rintro ⟨hmult, hore2, hore3⟩
    exact
      { id_mem := hmult.id_mem
        comp_mem := hmult.comp_mem
        exists_leftFraction := fun X Y φ ↦ by
          obtain ⟨Z, j, v, hfac, hj⟩ := hore2 φ.s φ.f φ.hs
          exact ⟨MorphismProperty.LeftFraction.mk v j hj, hfac⟩
        ext := fun A X Y u v i hi huv ↦ by
          obtain ⟨Z, j, heq, hj⟩ := hore3 i u v hi huv
          exact ⟨Z, j, hj, heq⟩ }

/-- Proposition 2.31(1): the localization functor `Q W` sends a morphism `f` to `id \ f`. -/
theorem leftFractionLocalization_Q_map {C : Type*} [Category* C] (W : MorphismProperty C)
    [W.HasLeftCalculusOfFractions] {X Y : C} (f : X ⟶ Y) :
    (MorphismProperty.LeftFraction.Localization.Q W).map f =
      MorphismProperty.LeftFraction.Localization.homMk
        (MorphismProperty.LeftFraction.ofHom W f) := rfl

/-- Proposition 2.31(2): for every `s` in `W`, `(Q W).map s` is an isomorphism with explicit
two-sided inverse `Qinv s hs = homMk (ofInv s hs)`. -/
theorem leftFractionLocalization_Q_inverts {C : Type*} [Category* C] (W : MorphismProperty C)
    [W.HasLeftCalculusOfFractions] {X Y : C} (s : X ⟶ Y) (hs : W s) :
    IsIso ((MorphismProperty.LeftFraction.Localization.Q W).map s) ∧
      (MorphismProperty.LeftFraction.Localization.Q W).map s ≫
        MorphismProperty.LeftFraction.Localization.Qinv s hs = 𝟙 _ ∧
      MorphismProperty.LeftFraction.Localization.Qinv s hs ≫
        (MorphismProperty.LeftFraction.Localization.Q W).map s = 𝟙 _ :=
  ⟨MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.inverts W s hs,
    MorphismProperty.LeftFraction.Localization.Qiso_hom_inv_id s hs,
    MorphismProperty.LeftFraction.Localization.Qiso_inv_hom_id s hs⟩

/-- Explicit action of the lifted functor `StrictUniversalPropertyFixedTarget.lift F hF` on a
left fraction `φ = (f, s)`: it sends `homMk φ` to `F.map f ≫ inv (F.map s)`. -/
@[simp]
theorem leftFractionLocalization_lift_map_homMk {C D : Type*} [Category* C] [Category* D]
    (W : MorphismProperty C) [W.HasLeftCalculusOfFractions] (F : C ⥤ D) (hF : W.IsInvertedBy F)
    {X Y : C} (φ : W.LeftFraction X Y) :
    (MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.lift F hF).map
        (MorphismProperty.LeftFraction.Localization.homMk φ) =
      φ.map F hF := rfl

/-- Proposition 2.31(3) (`left_universal`): strict universal property of Mathlib's left fraction
localization `MorphismProperty.LeftFraction.Localization W`. For any functor `F : C ⥤ D`
inverting `W`, there is a unique functor `G : Localization W ⥤ D` satisfying `Q W ⋙ G = F`,
and its action on every left fraction `φ = (f, s)` is `F.map f ≫ inv (F.map s)` up to the
object equality `Q W ⋙ G = F`. -/
theorem leftFractionLocalization_universal_property {C D : Type*} [Category* C] [Category* D]
    (W : MorphismProperty C) [W.HasLeftCalculusOfFractions]
    (F : C ⥤ D) (hF : W.IsInvertedBy F) :
    ∃! G : MorphismProperty.LeftFraction.Localization W ⥤ D,
      MorphismProperty.LeftFraction.Localization.Q W ⋙ G = F := by
  let L := MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.lift F hF
  refine ⟨L,
    MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.fac F hF,
    fun G hfac ↦ ?_⟩
  exact MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.uniq G L
    (hfac.trans
      (MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.fac
        F hF).symm)

/-! ### 2. Private Helpers for Gluing and Composing Approaching SDRs -/

private lemma continuous_of_closed_cover_loc {Z N : Type*} [TopologicalSpace Z]
    [TopologicalSpace N] {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : A ∪ B = Set.univ) {g : Z → N} (hgA : ContinuousOn g A) (hgB : ContinuousOn g B) :
    Continuous g := by
  rw [continuous_iff_isClosed]; intro K hK
  have heq : g ⁻¹' K = (A ∩ g ⁻¹' K) ∪ (B ∩ g ⁻¹' K) := by
    rw [← union_inter_distrib_right, hcov, univ_inter]
  exact heq ▸ (hgA.preimage_isClosed_of_isClosed hA hK).union
    (hgB.preimage_isClosed_of_isClosed hB hK)

private lemma compose_approaching_sdr_loc {M : Type*} [TopologicalSpace M]
    {X K L : Set M} (hLK : L ⊆ K)
    (Φ₁ : C(↥(Xᶜ) × unitInterval, ↥(Xᶜ)))
    (hΦ₁_zero : ∀ m : ↥(Xᶜ), Φ₁ (m, 0) = m)
    (hΦ₁_one : ∀ m : ↥(Xᶜ), (Φ₁ (m, 1)).1 ∈ K)
    (hΦ₁_fixed : ∀ (m : ↥(Xᶜ)) (t : unitInterval), m.1 ∈ K → Φ₁ (m, t) = m)
    (hΦ₁_appr : ∀ (m : ℕ → ↥(Xᶜ)) (t : ℕ → unitInterval) (x : M), x ∈ X →
      Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x) →
      ∃ y ∈ X, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (Φ₁ (m (ns k), t (ns k)) : M)) atTop (𝓝 y))
    (Φ₂ : C(↥({m : ↥(Xᶜ) | m.1 ∈ K}) × unitInterval, ↥({m : ↥(Xᶜ) | m.1 ∈ K})))
    (hΦ₂_zero : ∀ k : ↥({m : ↥(Xᶜ) | m.1 ∈ K}), Φ₂ (k, 0) = k)
    (hΦ₂_one : ∀ k : ↥({m : ↥(Xᶜ) | m.1 ∈ K}), (Φ₂ (k, 1)).1.1 ∈ L)
    (hΦ₂_fixed : ∀ (k : ↥({m : ↥(Xᶜ) | m.1 ∈ K})) (t : unitInterval), k.1.1 ∈ L → Φ₂ (k, t) = k)
    (hΦ₂_appr : ∀ (u : ℕ → ↥({m : ↥(Xᶜ) | m.1 ∈ K})) (t : ℕ → unitInterval) (x : M), x ∈ X →
      Tendsto (fun k ↦ (u k : M)) atTop (𝓝 x) →
      ∃ y ∈ X, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (Φ₂ (u (ns k), t (ns k)) : M)) atTop (𝓝 y)) :
    ∃ Φ : C(↥(Xᶜ) × unitInterval, ↥(Xᶜ)),
      IsApproachingMap (X ×ˢ (Set.univ : Set unitInterval)) X
        (Φ.comp ((complProdUnivHomeomorph X).symm :
          C(↥((X ×ˢ (Set.univ : Set unitInterval))ᶜ), ↥(Xᶜ) × unitInterval))) ∧
      (∀ m : ↥(Xᶜ), Φ (m, 0) = m) ∧
      (∀ m : ↥(Xᶜ), (Φ (m, 1)).1 ∈ L) ∧
      (∀ (m : ↥(Xᶜ)) (t : unitInterval), m.1 ∈ L → Φ (m, t) = m) := by
  classical
  let K' : Set ↥(Xᶜ) := {m : ↥(Xᶜ) | m.1 ∈ K}
  let dblI : unitInterval → unitInterval := fun t ↦
    ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩
  have hdbl_cont : Continuous dblI :=
    ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _
  have hdbl_half : dblI ⟨1 / 2, by norm_num, by norm_num⟩ = 1 := Subtype.ext (by simp [dblI])
  let shfI : unitInterval → unitInterval := fun t ↦
    ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩
  have hshf_cont : Continuous shfI :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const |>.max
      continuous_const).subtype_mk _
  have hshf_half : shfI ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := Subtype.ext (by simp [shfI])
  let term₁ : ↥(Xᶜ) → ↥K' := fun m ↦ ⟨Φ₁ (m, 1), hΦ₁_one m⟩
  have hterm₁_cont : Continuous term₁ :=
    (Φ₁.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  let br₁ : C(↥(Xᶜ) × unitInterval, ↥(Xᶜ)) :=
    ⟨fun p ↦ Φ₁ (p.1, dblI p.2),
      Φ₁.continuous.comp (continuous_fst.prodMk (hdbl_cont.comp continuous_snd))⟩
  let br₂ : C(↥(Xᶜ) × unitInterval, ↥(Xᶜ)) :=
    ⟨fun p ↦ (Φ₂ (term₁ p.1, shfI p.2)).1,
      continuous_subtype_val.comp (Φ₂.continuous.comp
        ((hterm₁_cont.comp continuous_fst).prodMk (hshf_cont.comp continuous_snd)))⟩
  let A_cov : Set (↥(Xᶜ) × unitInterval) := {p | (p.2 : ℝ) ≤ 1 / 2}
  let B_cov : Set (↥(Xᶜ) × unitInterval) := {p | 1 / 2 ≤ (p.2 : ℝ)}
  have hA_cl : IsClosed A_cov :=
    isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have hB_cl : IsClosed B_cov :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  have hcov : A_cov ∪ B_cov = Set.univ := Set.ext fun p ↦
    ⟨fun _ ↦ trivial, fun _ ↦ (le_total (p.2 : ℝ) (1 / 2)).imp id id⟩
  let Φfun : ↥(Xᶜ) × unitInterval → ↥(Xᶜ) := fun p ↦
    if (p.2 : ℝ) ≤ 1 / 2 then br₁ p else br₂ p
  have hagree : ∀ p : ↥(Xᶜ) × unitInterval, (p.2 : ℝ) = 1 / 2 → br₁ p = br₂ p := fun p hp ↦ by
    have hp_eq : p.2 = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext hp
    change Φ₁ (p.1, dblI p.2) = (Φ₂ (term₁ p.1, shfI p.2)).1
    rw [hp_eq, hdbl_half, hshf_half, hΦ₂_zero]
  have hΦ_cont : Continuous Φfun := by
    refine continuous_of_closed_cover_loc hA_cl hB_cl hcov ?_ ?_
    · exact br₁.continuous.continuousOn.congr fun p hp ↦ ite_eq_left_iff.mpr fun h ↦ absurd hp h
    · refine br₂.continuous.continuousOn.congr fun p hp ↦ ?_
      dsimp [Φfun]; split_ifs with hle
      · exact hagree p (le_antisymm hle hp)
      · rfl
  let Φ : C(↥(Xᶜ) × unitInterval, ↥(Xᶜ)) := ⟨Φfun, hΦ_cont⟩
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · rw [isApproachingMap_comp_complProdUnivHomeomorph_symm_iff]
    intro m t x hx hm
    by_cases hfreq : ∃ᶠ k in atTop, (t k : ℝ) ≤ 1 / 2
    · obtain ⟨ns₁, hns₁, hle⟩ := extraction_of_frequently_atTop hfreq
      obtain ⟨y, hyX, ns₂, hns₂, hlim⟩ := hΦ₁_appr (fun k ↦ m (ns₁ k))
        (fun k ↦ dblI (t (ns₁ k))) x hx (hm.comp hns₁.tendsto_atTop)
      refine ⟨y, hyX, ns₁ ∘ ns₂, hns₁.comp hns₂, hlim.congr fun j ↦ ?_⟩
      change (Φ₁ (m (ns₁ (ns₂ j)), dblI (t (ns₁ (ns₂ j)))) : M) =
        (Φfun (m (ns₁ (ns₂ j)), t (ns₁ (ns₂ j))) : M)
      dsimp [Φfun]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hle (ns₂ j)) h]; rfl
    · have hev : ∀ᶠ k in atTop, ¬ (t k : ℝ) ≤ 1 / 2 := not_frequently.mp hfreq
      obtain ⟨ns₁, hns₁, hgt⟩ := extraction_of_frequently_atTop hev.frequently
      obtain ⟨y₁, hy₁X, ns₂, hns₂, hlim₁⟩ := hΦ₁_appr (fun k ↦ m (ns₁ k))
        (fun _ ↦ 1) x hx (hm.comp hns₁.tendsto_atTop)
      let u : ℕ → ↥K' := fun j ↦ term₁ (m (ns₁ (ns₂ j)))
      obtain ⟨y₂, hy₂X, ns₃, hns₃, hlim₂⟩ :=
        hΦ₂_appr u (fun j ↦ shfI (t (ns₁ (ns₂ j)))) y₁ hy₁X hlim₁
      refine ⟨y₂, hy₂X, ns₁ ∘ ns₂ ∘ ns₃, hns₁.comp (hns₂.comp hns₃), hlim₂.congr fun r ↦ ?_⟩
      change ((Φ₂ (term₁ (m (ns₁ (ns₂ (ns₃ r)))), shfI (t (ns₁ (ns₂ (ns₃ r)))))).1 : M) =
        (Φfun (m (ns₁ (ns₂ (ns₃ r))), t (ns₁ (ns₂ (ns₃ r)))) : M)
      dsimp [Φfun]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hgt (ns₂ (ns₃ r)))]; rfl
  · intro m
    change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then br₁ (m, 0) else br₂ (m, 0)) = m
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 2) h]
    have hd0 : dblI 0 = 0 := Subtype.ext (by simp [dblI])
    change Φ₁ (m, dblI 0) = m; rw [hd0, hΦ₁_zero]
  · intro m
    change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then br₁ (m, 1) else br₂ (m, 1)).1 ∈ L
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]
    have hs1 : shfI 1 = 1 := Subtype.ext (by dsimp [shfI]; norm_num)
    change (Φ₂ (term₁ m, shfI 1)).1.1 ∈ L; rw [hs1]; exact hΦ₂_one (term₁ m)
  · intro m t hmL; change Φfun (m, t) = m
    have hmK : m.1 ∈ K := hLK hmL
    dsimp [Φfun]; split_ifs with hle
    · exact hΦ₁_fixed m (dblI t) hmK
    · have hterm : term₁ m = ⟨m, hmK⟩ := Subtype.ext (hΦ₁_fixed m 1 hmK)
      rw [show br₂ (m, t) = (Φ₂ (term₁ m, shfI t)).1 from rfl, hterm, hΦ₂_fixed ⟨m, hmK⟩ _ hmL]

/-! ### 3. §4 Left Ore Conditions for FDR-Embeddings (`fSh_frac.tex:1376-1432`) -/

/-- The base inclusion `mkBase : Y ↪ MC_X(f)` into the partial metrizable mapping cylinder of
`f : C(↥(Set.range i), Y)` is an FDR-embedding whenever `i : C(A, X)` is an FDR-embedding
(core step of Proposition 4.1 `fdr_Ore_2`). -/
theorem isFdrEmbedding_partialCylinder_mkBase {A X Y : Type u} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] [MetrizableSpace X]
    [MetrizableSpace Y] {i : C(A, X)} (hi : IsFdrEmbedding i) (f : C(A, Y)) :
    IsFdrEmbedding
      (⟨PartialMetrizableCylinder.mkBase (L := Set.range i)
        (f := f.comp (hi.isClosedEmbedding.isEmbedding.toHomeomorph.symm :
          C(↥(Set.range i), A))),
        PartialMetrizableCylinder.continuous_mkBase⟩ :
        C(Y, PartialMetrizableCylinder (Set.range i)
          (f.comp (hi.isClosedEmbedding.isEmbedding.toHomeomorph.symm :
            C(↥(Set.range i), A))))) := by
  classical
  obtain ⟨hi_cl, ⟨w⟩⟩ := (isFdrEmbedding_iff i).mp hi
  let eA : A ≃ₜ ↥(Set.range i) := hi_cl.isEmbedding.toHomeomorph
  let fRange : C(↥(Set.range i), Y) := f.comp (eA.symm : C(↥(Set.range i), A))
  let Z := PartialMetrizableCylinder (Set.range i) fRange
  let j : C(Y, Z) :=
    ⟨PartialMetrizableCylinder.mkBase, PartialMetrizableCylinder.continuous_mkBase⟩
  have hj_cl : Topology.IsClosedEmbedding j := PartialMetrizableCylinder.isClosedEmbedding_mkBase
  obtain ⟨E_Y⟩ := AmbientArEmbedding.exists Y
  obtain ⟨fBar, hfBar_eq, hfBar_pre⟩ :=
    extend_map_to_approaching_emb (w.isClosedEmbedding_inclA hi_cl) E_Y.isClosedEmbedding_incl
      E_Y.isAr E_Y.negligible f
  have hfBar_pre' : fBar ⁻¹' Set.range E_Y.incl =
      (Subtype.val ⁻¹' Set.range w.inclX : Set ↥w.subAr) :=
    hfBar_pre.trans w.subtypeVal_preimage_range_inclX.symm
  have hfXY : ∀ l : ↥w.subAr, l.1 ∈ Set.range w.inclX → fBar l ∈ Set.range E_Y.incl :=
    fun l hl ↦ by rw [← mem_preimage, hfBar_pre']; exact hl
  let M' := PartialMetrizableCylinder w.subAr fBar
  have hM'_ar : IsAbsoluteRetractForMetrizable M' :=
    ar_prop_partialCylinder w.isClosed_subAr w.isAr E_Y.isAr w.isAr_subAr fBar
  let mapL : C(↥(Set.range i), ↥w.subAr) :=
    ⟨fun l ↦ w.inclA (eA.symm l), w.inclA.continuous.comp eA.symm.continuous⟩
  have hsq : E_Y.incl.comp fRange = fBar.comp mapL := by
    ext l
    change E_Y.incl (f (eA.symm l)) = fBar (w.inclA (eA.symm l))
    exact (hfBar_eq (eA.symm l)).symm
  let fTopZ : C(X, M') :=
    ⟨PartialMetrizableCylinder.mkTop ∘ w.inclX,
      PartialMetrizableCylinder.continuous_mkTop.comp w.inclX.continuous⟩
  let fCylZ : C(MetrizableCylinder fRange, M') :=
    (PartialMetrizableCylinder.inclCylinder w.subAr fBar).comp
      (MetrizableCylinder.map mapL E_Y.incl hsq)
  have hagreeZ : ∀ l : ↥(Set.range i),
      fTopZ l.1 = fCylZ (MetrizableCylinder.mkTop l) := fun l ↦ by
    change PartialMetrizableCylinder.mkTop (w.inclX l.1) =
      PartialMetrizableCylinder.inclCylinder w.subAr fBar
        (MetrizableCylinder.map mapL E_Y.incl hsq (MetrizableCylinder.mkTop l))
    rw [MetrizableCylinder.map_mkTop, PartialMetrizableCylinder.inclCylinder_mkTop]
    have hia : i (eA.symm l) = l.1 := congrArg Subtype.val (eA.apply_symm_apply l)
    change PartialMetrizableCylinder.mkTop (w.inclX l.1) =
      PartialMetrizableCylinder.mkTop (w.inclA (eA.symm l) : w.ambient)
    rw [w.inclA_apply_coe, hia]
  let liftZ : C(ClosedGluing (Subtype.val : ↥(Set.range i) → X)
      (MetrizableCylinder.mkTop (f := fRange)), M') :=
    ClosedGluing.lift fTopZ fCylZ hagreeZ
  let inclZ : C(Z, M') :=
    liftZ.comp
      ((PartialMetrizableCylinder.closedGluingHomeomorph hi_cl.isClosed_range fRange).symm :
        C(Z, ClosedGluing (Subtype.val : ↥(Set.range i) → X)
          (MetrizableCylinder.mkTop (f := fRange))))
  have hinclZ_mkTop : ∀ x : X, inclZ (PartialMetrizableCylinder.mkTop x) =
      PartialMetrizableCylinder.mkTop (w.inclX x) := fun x ↦ by
    change liftZ
      ((PartialMetrizableCylinder.closedGluingHomeomorph hi_cl.isClosed_range fRange).symm
        (PartialMetrizableCylinder.mkTop x)) = fTopZ x
    rw [PartialMetrizableCylinder.closedGluingHomeomorph_symm_mkTop]
    exact ClosedGluing.lift_inl fTopZ fCylZ hagreeZ x
  have hinclZ_mkBase : ∀ y : Y, inclZ (PartialMetrizableCylinder.mkBase y) =
      PartialMetrizableCylinder.mkBase (E_Y.incl y) := fun y ↦ by
    change liftZ
      ((PartialMetrizableCylinder.closedGluingHomeomorph hi_cl.isClosed_range fRange).symm
        (PartialMetrizableCylinder.mkBase y)) = _
    rw [PartialMetrizableCylinder.closedGluingHomeomorph_symm_mkBase]
    refine (ClosedGluing.lift_inr fTopZ fCylZ hagreeZ (MetrizableCylinder.mkBase y)).trans ?_
    change PartialMetrizableCylinder.inclCylinder w.subAr fBar
      (MetrizableCylinder.map mapL E_Y.incl hsq (MetrizableCylinder.mkBase y)) = _
    rw [MetrizableCylinder.map_mkBase, PartialMetrizableCylinder.inclCylinder_mkBase]
  have hinclZ_mkCyl : ∀ (a : A) (s : Set.Ioc (0 : ℝ) 1),
      inclZ (PartialMetrizableCylinder.mkCyl (eA a) s) =
        PartialMetrizableCylinder.mkCyl (w.inclA a) s := fun a s ↦ by
    change liftZ
      ((PartialMetrizableCylinder.closedGluingHomeomorph hi_cl.isClosed_range fRange).symm
        (PartialMetrizableCylinder.mkCyl (eA a) s)) = _
    rw [PartialMetrizableCylinder.closedGluingHomeomorph_symm_mkCyl]
    refine (ClosedGluing.lift_inr fTopZ fCylZ hagreeZ
      (MetrizableCylinder.mkCyl (eA a) s)).trans ?_
    change PartialMetrizableCylinder.inclCylinder w.subAr fBar
      (MetrizableCylinder.map mapL E_Y.incl hsq (MetrizableCylinder.mkCyl (eA a) s)) = _
    rw [MetrizableCylinder.map_mkCyl, PartialMetrizableCylinder.inclCylinder_mkCyl]
    congr 1; change w.inclA (eA.symm (eA a)) = w.inclA a; rw [eA.symm_apply_apply]
  have htoJoin_inclZ : ∀ z : Z, (inclZ z).toJoin =
      MetrizableJoin.map w.inclX E_Y.incl z.toJoin := fun z ↦ by
    induction z using PartialMetrizableCylinder.ind with
    | top x =>
      rw [hinclZ_mkTop x, PartialMetrizableCylinder.toJoin_mkTop,
        PartialMetrizableCylinder.toJoin_mkTop, MetrizableJoin.map_left]
    | base y =>
      rw [hinclZ_mkBase y, PartialMetrizableCylinder.toJoin_mkBase,
        PartialMetrizableCylinder.toJoin_mkBase, MetrizableJoin.map_right]
    | cyl l s hs =>
      obtain ⟨a, rfl⟩ := eA.surjective l
      rw [hinclZ_mkCyl a s, PartialMetrizableCylinder.toJoin_mkCyl_of_lt hs,
        PartialMetrizableCylinder.toJoin_mkCyl_of_lt hs, MetrizableJoin.map_mid,
        w.inclA_apply_coe, hfBar_eq a]
      have hfR : fRange (eA a) = f a := by dsimp [fRange]; rw [eA.symm_apply_apply]
      rw [hfR]; rfl
  have hrange_inclZ : Set.range inclZ = Set.range (PartialMetrizableCylinder.subspaceMap
      (Set.range w.inclX) (Set.range E_Y.incl) w.subAr fBar hfXY) := by
    ext p; rw [PartialMetrizableCylinder.mem_range_subspaceMap_iff]; constructor
    · rintro ⟨z, rfl⟩
      induction z using PartialMetrizableCylinder.ind with
      | top x => exact Or.inl ⟨w.inclX x, ⟨x, rfl⟩, hinclZ_mkTop x⟩
      | base y => exact Or.inr (Or.inl ⟨E_Y.incl y, ⟨y, rfl⟩, hinclZ_mkBase y⟩)
      | cyl l s _ =>
        obtain ⟨a, rfl⟩ := eA.surjective l
        exact Or.inr (Or.inr ⟨w.inclA a, s, ⟨i a, (w.inclA_apply_coe a).symm⟩, hinclZ_mkCyl a s⟩)
    · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨y, rfl⟩, rfl⟩ | ⟨l, s, hlX, rfl⟩)
      · exact ⟨PartialMetrizableCylinder.mkTop x, hinclZ_mkTop x⟩
      · exact ⟨PartialMetrizableCylinder.mkBase y, hinclZ_mkBase y⟩
      · have hlA : l.1 ∈ w.subAr ∩ Set.range w.inclX := ⟨l.2, hlX⟩
        rw [w.subAr_inter_range] at hlA
        obtain ⟨a, ha⟩ := hlA
        have hl_eq : l = w.inclA a := Subtype.ext (ha.symm.trans (w.inclA_apply_coe a).symm)
        rw [hl_eq]; exact ⟨PartialMetrizableCylinder.mkCyl (eA a) s, hinclZ_mkCyl a s⟩
  have hinclZ_cl : Topology.IsClosedEmbedding inclZ := by
    refine ⟨PartialMetrizableCylinder.isEmbedding_toJoin.of_comp_iff.mp ?_, ?_⟩
    · have hcomp : PartialMetrizableCylinder.toJoin ∘ inclZ =
          MetrizableJoin.map w.inclX E_Y.incl ∘ PartialMetrizableCylinder.toJoin :=
        funext htoJoin_inclZ
      rw [hcomp]
      exact (MetrizableJoin.isEmbedding_map w.isClosedEmbedding_inclX.isEmbedding
        E_Y.isClosedEmbedding_incl.isEmbedding).comp PartialMetrizableCylinder.isEmbedding_toJoin
    · rw [hrange_inclZ]
      exact (PartialMetrizableCylinder.isClosedEmbedding_subspaceMap
        w.isClosedEmbedding_inclX.isClosed_range E_Y.isClosedEmbedding_incl.isClosed_range
        w.subAr fBar hfXY).isClosed_range
  have hnegZ : IsDeformationNegligible (Set.range inclZ) := by
    obtain ⟨H, hH0, hHpos, hHL⟩ := w.exists_joint_homotopy
    rw [hrange_inclZ]
    exact isDeformationNegligible_partialCylinder_subspaceMap E_Y.negligible
      w.isClosedEmbedding_inclX.isClosed_range w.isClosed_subAr H hH0 hHpos hHL fBar hfBar_pre'
  let Z' : Set M' := Set.range inclZ
  let L' : Set M' := Set.range (PartialMetrizableCylinder.mkBase (L := w.subAr) (f := fBar))
  have hL'_cl : IsClosed L' := PartialMetrizableCylinder.isClosedEmbedding_mkBase.isClosed_range
  let eN : E_Y.ambient ≃ₜ ↥L' :=
    PartialMetrizableCylinder.isClosedEmbedding_mkBase.isEmbedding.toHomeomorph
  have hL'_ar : IsAbsoluteRetractForMetrizable ↥L' := E_Y.isAr.of_homeomorph eN
  have hmkTop_mem : ∀ m : w.ambient,
      PartialMetrizableCylinder.mkTop (L := w.subAr) (f := fBar) m ∈ Z' ↔
        m ∈ Set.range w.inclX := fun m ↦ by
    rw [show Z' = _ from hrange_inclZ, PartialMetrizableCylinder.mem_range_subspaceMap_iff]
    constructor
    · rintro (⟨m', hm', heq⟩ | ⟨n, _, heq⟩ | ⟨l, s, hlX, heq⟩)
      · exact PartialMetrizableCylinder.mkTop_inj.mp heq ▸ hm'
      · exact False.elim (PartialMetrizableCylinder.mkTop_ne_mkBase m n heq)
      · exact (PartialMetrizableCylinder.mkCyl_eq_mkTop_iff.mp heq.symm).1 ▸ hlX
    · intro hm; exact Or.inl ⟨m, hm, rfl⟩
  have hmkBase_mem : ∀ n : E_Y.ambient,
      PartialMetrizableCylinder.mkBase (L := w.subAr) (f := fBar) n ∈ Z' ↔
        n ∈ Set.range E_Y.incl := fun n ↦ by
    rw [show Z' = _ from hrange_inclZ, PartialMetrizableCylinder.mem_range_subspaceMap_iff]
    constructor
    · rintro (⟨m, _, heq⟩ | ⟨n', hn', heq⟩ | ⟨l, s, _, heq⟩)
      · exact False.elim (PartialMetrizableCylinder.mkTop_ne_mkBase m n heq.symm)
      · exact PartialMetrizableCylinder.mkBase_inj.mp heq ▸ hn'
      · exact False.elim (PartialMetrizableCylinder.mkCyl_ne_mkBase l s n heq.symm)
    · intro hn; exact Or.inr (Or.inl ⟨n, hn, rfl⟩)
  have hmkCyl_mem : ∀ (l : ↥w.subAr) (s : Set.Ioc (0 : ℝ) 1),
      PartialMetrizableCylinder.mkCyl (L := w.subAr) (f := fBar) l s ∈ Z' ↔
        l.1 ∈ Set.range w.inclX := fun l s ↦ by
    by_cases hs : s.1 = 1
    · rw [PartialMetrizableCylinder.mkCyl_of_eq_one l hs, hmkTop_mem]
    · rw [show Z' = _ from hrange_inclZ, PartialMetrizableCylinder.mem_range_subspaceMap_iff]
      constructor
      · rintro (⟨m, _, heq⟩ | ⟨n, _, heq⟩ | ⟨l', s', hlX, heq⟩)
        · exact False.elim (hs (PartialMetrizableCylinder.mkCyl_eq_mkTop_iff.mp heq).2)
        · exact False.elim (PartialMetrizableCylinder.mkCyl_ne_mkBase l s n heq)
        · exact congrArg Subtype.val (PartialMetrizableCylinder.mkCyl_inj.mp heq).1 ▸ hlX
      · intro hlX; exact Or.inr (Or.inr ⟨l, s, hlX, rfl⟩)
  have hinter : L' ∩ Z' = Set.range (inclZ.comp j) := by
    ext p; constructor
    · rintro ⟨⟨n, rfl⟩, hpZ⟩
      obtain ⟨y, rfl⟩ := (hmkBase_mem n).mp hpZ
      exact ⟨y, hinclZ_mkBase y⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨E_Y.incl y, (hinclZ_mkBase y).symm⟩, ⟨j y, rfl⟩⟩
  have hnegY : IsDeformationNegligible (Subtype.val ⁻¹' Set.range (inclZ.comp j) : Set ↥L') := by
    have himg : eN '' Set.range E_Y.incl =
        (Subtype.val ⁻¹' Set.range (inclZ.comp j) : Set ↥L') := by
      ext ⟨p, hpL⟩; constructor
      · rintro ⟨n, ⟨y, rfl⟩, hne⟩
        exact ⟨y, (hinclZ_mkBase y).trans (congrArg Subtype.val hne)⟩
      · rintro ⟨y, hy⟩
        exact ⟨E_Y.incl y, ⟨y, rfl⟩, Subtype.ext ((hinclZ_mkBase y).symm.trans hy)⟩
    rw [← himg]; exact E_Y.negligible.of_homeomorph eN
  -- Step A: approaching SDR Ψ₁ of M' \ Z' onto K \ Z' where K = MC(fBar)
  let inclC := PartialMetrizableCylinder.inclCylinder w.subAr fBar
  let K : Set M' := Set.range inclC
  have hinclC_cl : Topology.IsClosedEmbedding inclC :=
    PartialMetrizableCylinder.isClosedEmbedding_inclCylinder w.isClosed_subAr fBar
  have hK_cl : IsClosed K := hinclC_cl.isClosed_range
  have hL'K : L' ⊆ K := by
    rintro _ ⟨n, rfl⟩
    exact ⟨MetrizableCylinder.mkBase n, PartialMetrizableCylinder.inclCylinder_mkBase n⟩
  let topR : Set M' := Set.range (PartialMetrizableCylinder.mkTop (L := w.subAr) (f := fBar))
  let eTop : w.ambient ≃ₜ ↥topR :=
    PartialMetrizableCylinder.isClosedEmbedding_mkTop.isEmbedding.toHomeomorph
  have hTop_cl : IsClosed topR := PartialMetrizableCylinder.isClosedEmbedding_mkTop.isClosed_range
  have hnotX_of_top : ∀ (p : ↥(Z'ᶜ)) (hp : p.1 ∈ topR),
      eTop.symm ⟨p.1, hp⟩ ∈ (Set.range w.inclX)ᶜ := fun p hp hX ↦ by
    have hpeq : PartialMetrizableCylinder.mkTop (L := w.subAr) (f := fBar)
        (eTop.symm ⟨p.1, hp⟩) = p.1 := congrArg Subtype.val (eTop.apply_symm_apply ⟨p.1, hp⟩)
    exact p.2 (hpeq ▸ (hmkTop_mem _).mpr hX)
  have hcov_M' : ∀ z : M', z ∈ topR ∨ z ∈ K :=
    eq_univ_iff_forall.mp (PartialMetrizableCylinder.range_mkTop_union_range_inclCylinder
      w.subAr fBar)
  let Ψ₁fun : ↥(Z'ᶜ) × unitInterval → ↥(Z'ᶜ) := fun q ↦
    if hK : q.1.1 ∈ K then q.1
    else
      let hTop : q.1.1 ∈ topR := (hcov_M' q.1.1).resolve_right hK
      ⟨PartialMetrizableCylinder.mkTop
          (w.Phi (⟨eTop.symm ⟨q.1.1, hTop⟩, hnotX_of_top q.1 hTop⟩, q.2)).1,
        fun hZ ↦ (w.Phi _).2 ((hmkTop_mem _).mp hZ)⟩
  have hΨ₁_K : ∀ (p : ↥(Z'ᶜ)) (t : unitInterval), p.1 ∈ K → Ψ₁fun (p, t) = p := fun p t hp ↦
    dite_eq_left_iff.mpr fun h ↦ absurd hp h
  have hΨ₁_top : ∀ (p : ↥(Z'ᶜ)) (hp : p.1 ∈ topR) (t : unitInterval),
      (Ψ₁fun (p, t)).1 = PartialMetrizableCylinder.mkTop
        (w.Phi (⟨eTop.symm ⟨p.1, hp⟩, hnotX_of_top p hp⟩, t)).1 := fun p hp t ↦ by
    dsimp [Ψ₁fun]; split_ifs with hK
    · have hmem : p.1 ∈ PartialMetrizableCylinder.mkTop (L := w.subAr) (f := fBar) ''
          w.subAr := by
        rw [← PartialMetrizableCylinder.range_mkTop_inter_range_inclCylinder w.subAr fBar]
        exact ⟨hp, hK⟩
      obtain ⟨m, hmL, hmp⟩ := hmem
      have heq : eTop.symm ⟨p.1, hp⟩ = m := PartialMetrizableCylinder.mkTop_inj.mp <|
        (congrArg Subtype.val (eTop.apply_symm_apply ⟨p.1, hp⟩)).trans hmp.symm
      rw [w.Phi_fixed _ t (heq.symm ▸ hmL)]
      exact (congrArg Subtype.val (eTop.apply_symm_apply ⟨p.1, hp⟩)).symm
    · rfl
  let A₁ : Set (↥(Z'ᶜ) × unitInterval) := {q | q.1.1 ∈ topR}
  let A₂ : Set (↥(Z'ᶜ) × unitInterval) := {q | q.1.1 ∈ K}
  have hΨ₁_cont : Continuous Ψ₁fun := by
    refine continuous_of_closed_cover_loc
      (hTop_cl.preimage (continuous_subtype_val.comp continuous_fst))
      (hK_cl.preimage (continuous_subtype_val.comp continuous_fst))
      (Set.ext fun q ↦ ⟨fun _ ↦ trivial, fun _ ↦ hcov_M' q.1.1⟩) ?_ ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have hcont_sub : Continuous (fun q : ↥A₁ ↦
          (⟨PartialMetrizableCylinder.mkTop
              (w.Phi (⟨eTop.symm ⟨q.1.1.1, q.2⟩, hnotX_of_top q.1.1 q.2⟩, q.1.2)).1,
            fun hZ ↦ (w.Phi _).2 ((hmkTop_mem _).mp hZ)⟩ : ↥(Z'ᶜ))) := by
        refine (PartialMetrizableCylinder.continuous_mkTop.comp (continuous_subtype_val.comp
          (w.Phi.continuous.comp ?_))).subtype_mk _
        refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
        exact (eTop.symm.continuous.comp
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
            fun q : ↥A₁ ↦ q.2)).subtype_mk _
      exact hcont_sub.congr fun q ↦ Subtype.ext (hΨ₁_top q.1.1 q.2 q.1.2).symm
    · exact continuous_fst.continuousOn.congr fun q hq ↦ hΨ₁_K q.1 q.2 hq
  let Ψ₁ : C(↥(Z'ᶜ) × unitInterval, ↥(Z'ᶜ)) := ⟨Ψ₁fun, hΨ₁_cont⟩
  have hΨ₁_zero : ∀ p : ↥(Z'ᶜ), Ψ₁ (p, 0) = p := fun p ↦ by
    by_cases hK : p.1 ∈ K
    · exact hΨ₁_K p 0 hK
    · have hTop : p.1 ∈ topR := (hcov_M' p.1).resolve_right hK
      apply Subtype.ext; rw [show (Ψ₁ (p, 0)).1 = (Ψ₁fun (p, 0)).1 from rfl, hΨ₁_top p hTop 0,
        w.Phi_zero]
      exact congrArg Subtype.val (eTop.apply_symm_apply ⟨p.1, hTop⟩)
  have hΨ₁_one : ∀ p : ↥(Z'ᶜ), (Ψ₁ (p, 1)).1 ∈ K := fun p ↦ by
    by_cases hK : p.1 ∈ K
    · rw [show Ψ₁ (p, 1) = p from hΨ₁_K p 1 hK]; exact hK
    · have hTop : p.1 ∈ topR := (hcov_M' p.1).resolve_right hK
      rw [show (Ψ₁ (p, 1)).1 = (Ψ₁fun (p, 1)).1 from rfl, hΨ₁_top p hTop 1]
      exact ⟨MetrizableCylinder.mkTop ⟨_, w.Phi_one_mem_subAr _⟩,
        PartialMetrizableCylinder.inclCylinder_mkTop _⟩
  have hΨ₁_appr : ∀ (p : ℕ → ↥(Z'ᶜ)) (t : ℕ → unitInterval) (z : M'), z ∈ Z' →
      Tendsto (fun k ↦ (p k : M')) atTop (𝓝 z) →
      ∃ z' ∈ Z', ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (Ψ₁ (p (ns k), t (ns k)) : M')) atTop (𝓝 z') := by
    intro p t z hz hp
    by_cases hfreq : ∃ᶠ k in atTop, (p k).1 ∈ K
    · obtain ⟨ns, hns, hnsK⟩ := extraction_of_frequently_atTop hfreq
      refine ⟨z, hz, ns, hns, (hp.comp hns.tendsto_atTop).congr fun k ↦ ?_⟩
      exact (congrArg Subtype.val (hΨ₁_K (p (ns k)) (t (ns k)) (hnsK k))).symm
    · have hev : ∀ᶠ k in atTop, (p k).1 ∉ K := not_frequently.mp hfreq
      obtain ⟨ns₁, hns₁, hnotK⟩ := extraction_of_frequently_atTop hev.frequently
      have htop_ns : ∀ k, (p (ns₁ k)).1 ∈ topR := fun k ↦ (hcov_M' _).resolve_right (hnotK k)
      have hp₁ : Tendsto (fun k ↦ (p (ns₁ k) : M')) atTop (𝓝 z) := hp.comp hns₁.tendsto_atTop
      obtain ⟨x₀, rfl⟩ := hTop_cl.mem_of_tendsto hp₁ (Eventually.of_forall htop_ns)
      have hx₀ : x₀ ∈ Set.range w.inclX := (hmkTop_mem x₀).mp hz
      let mSeq : ℕ → ↥((Set.range w.inclX)ᶜ) :=
        fun k ↦ ⟨eTop.symm ⟨(p (ns₁ k)).1, htop_ns k⟩, hnotX_of_top (p (ns₁ k)) (htop_ns k)⟩
      have hmSeq_lim : Tendsto (fun k ↦ (mSeq k : w.ambient)) atTop (𝓝 x₀) := by
        rw [(PartialMetrizableCylinder.isClosedEmbedding_mkTop (L := w.subAr)
          (f := fBar)).isEmbedding.tendsto_nhds_iff]
        exact hp₁.congr fun k ↦
          (congrArg Subtype.val (eTop.apply_symm_apply ⟨(p (ns₁ k)).1, htop_ns k⟩)).symm
      obtain ⟨y₀, hy₀, ns₂, hns₂, hy_lim⟩ :=
        (isApproachingMap_comp_complProdUnivHomeomorph_symm_iff w.Phi).mp w.approaching_Phi
          mSeq (fun k ↦ t (ns₁ k)) x₀ hx₀ hmSeq_lim
      refine ⟨PartialMetrizableCylinder.mkTop y₀, (hmkTop_mem y₀).mpr hy₀,
        ns₁ ∘ ns₂, hns₁.comp hns₂, ?_⟩
      refine (PartialMetrizableCylinder.continuous_mkTop.continuousAt.tendsto.comp hy_lim).congr
        fun j ↦ ?_
      exact (hΨ₁_top (p (ns₁ (ns₂ j))) (htop_ns (ns₂ j)) (t (ns₁ (ns₂ j)))).symm
  -- Step B: approaching SDR Ψ₂ of K \ Z' onto L' \ Z' via MetrizableCylinder.deformation fBar
  let eCyl : MetrizableCylinder fBar ≃ₜ ↥K := hinclC_cl.isEmbedding.toHomeomorph
  have hdef_mem_iff : ∀ (c : MetrizableCylinder fBar) (t : unitInterval),
      inclC (MetrizableCylinder.deformation fBar (c, t)) ∈ Z' ↔ inclC c ∈ Z' := by
    intro c t
    induction c using MetrizableCylinder.ind with
    | base n => rw [MetrizableCylinder.deformation_mkBase]
    | cyl l s =>
      let r : unitInterval := σ t * ⟨s.1, (mem_Ioc.mp s.2).1.le, (mem_Ioc.mp s.2).2⟩
      change PartialMetrizableCylinder.inclCylinder w.subAr fBar
          (MetrizableCylinder.deformation fBar (MetrizableCylinder.mkCyl l s, t)) ∈ Z' ↔
        PartialMetrizableCylinder.inclCylinder w.subAr fBar (MetrizableCylinder.mkCyl l s) ∈ Z'
      rw [PartialMetrizableCylinder.inclCylinder_mkCyl, hmkCyl_mem,
        MetrizableCylinder.deformation_mkCyl, PartialMetrizableCylinder.inclCylinder_mkPair]
      by_cases h0 : (r : ℝ) = 0
      · have hr0 : r = 0 := Subtype.ext h0
        change PartialMetrizableCylinder.mkPair l r ∈ Z' ↔ l.1 ∈ Set.range w.inclX
        rw [hr0, PartialMetrizableCylinder.mkPair_zero, hmkBase_mem]
        exact ⟨fun h ↦ by have : l ∈ fBar ⁻¹' Set.range E_Y.incl := h; rwa [hfBar_pre'] at this,
          hfXY l⟩
      · have hpos : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm h0)
        change PartialMetrizableCylinder.mkPair l r ∈ Z' ↔ l.1 ∈ Set.range w.inclX
        rw [PartialMetrizableCylinder.mkPair_of_pos l hpos, hmkCyl_mem]
  let K' : Set ↥(Z'ᶜ) := {p : ↥(Z'ᶜ) | p.1 ∈ K}
  let Ψ₂ : C(↥K' × unitInterval, ↥K') :=
    ⟨fun q ↦
      let c := MetrizableCylinder.deformation fBar (eCyl.symm ⟨q.1.1.1, q.1.2⟩, q.2)
      ⟨⟨inclC c, fun hmem ↦ q.1.1.2 <| by
          have h1 := (hdef_mem_iff (eCyl.symm ⟨q.1.1.1, q.1.2⟩) q.2).mp hmem
          have heq : inclC (eCyl.symm ⟨q.1.1.1, q.1.2⟩) = q.1.1.1 :=
            congrArg Subtype.val (eCyl.apply_symm_apply ⟨q.1.1.1, q.1.2⟩)
          rwa [heq] at h1⟩, ⟨c, rfl⟩⟩,
      ((inclC.continuous.comp ((MetrizableCylinder.deformation fBar).continuous.comp
          ((eCyl.symm.continuous.comp
            ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
              fun q : ↥K' × unitInterval ↦ q.1.2)).prodMk continuous_snd))).subtype_mk
        _).subtype_mk _⟩
  obtain ⟨Ψ, hΨ_appr, hΨ_zero, hΨ_one, hΨ_fixed⟩ := compose_approaching_sdr_loc hL'K Ψ₁ hΨ₁_zero
    hΨ₁_one (fun p t hpK ↦ hΨ₁_K p t hpK) hΨ₁_appr Ψ₂
    (fun u ↦ Subtype.ext (Subtype.ext <| by
      change inclC (MetrizableCylinder.deformation fBar (eCyl.symm ⟨u.1.1, u.2⟩, 0)) = u.1.1
      rw [MetrizableCylinder.deformation_zero]
      exact congrArg Subtype.val (eCyl.apply_symm_apply ⟨u.1.1, u.2⟩)))
    (fun u ↦ by
      change inclC (MetrizableCylinder.deformation fBar (eCyl.symm ⟨u.1.1, u.2⟩, 1)) ∈ L'
      rw [MetrizableCylinder.deformation_one]
      exact ⟨_, (PartialMetrizableCylinder.inclCylinder_mkBase _).symm⟩)
    (fun u t huL' ↦ Subtype.ext (Subtype.ext <| by
      obtain ⟨n, hn⟩ := huL'
      have hc : eCyl.symm ⟨u.1.1, u.2⟩ = MetrizableCylinder.mkBase n :=
        hinclC_cl.injective <| (congrArg Subtype.val (eCyl.apply_symm_apply ⟨u.1.1, u.2⟩)).trans
          (hn.symm.trans (PartialMetrizableCylinder.inclCylinder_mkBase n).symm)
      change inclC (MetrizableCylinder.deformation fBar (eCyl.symm ⟨u.1.1, u.2⟩, t)) = u.1.1
      rw [hc, MetrizableCylinder.deformation_mkBase]
      exact (PartialMetrizableCylinder.inclCylinder_mkBase n).trans hn))
    (fun u t z hz hu ↦ by
      have hzK : z ∈ K := hK_cl.mem_of_tendsto hu (Eventually.of_forall fun k ↦ (u k).2)
      obtain ⟨t₀, ns, hns, ht₀⟩ := CompactSpace.tendsto_subseq t
      have hu_cyl : Tendsto (fun k ↦ eCyl.symm ⟨(u (ns k)).1.1, (u (ns k)).2⟩) atTop
          (𝓝 (eCyl.symm ⟨z, hzK⟩)) :=
        eCyl.symm.continuous.continuousAt.tendsto.comp
          (tendsto_subtype_rng.mpr (hu.comp hns.tendsto_atTop))
      have hlim := (inclC.continuous.comp
        (MetrizableCylinder.deformation fBar).continuous).continuousAt.tendsto.comp
        (hu_cyl.prodMk_nhds ht₀)
      refine ⟨inclC (MetrizableCylinder.deformation fBar (eCyl.symm ⟨z, hzK⟩, t₀)),
        (hdef_mem_iff _ t₀).mpr (by
          have heq : inclC (eCyl.symm ⟨z, hzK⟩) = z :=
            congrArg Subtype.val (eCyl.apply_symm_apply ⟨z, hzK⟩)
          rwa [heq]),
        ns, hns, hlim⟩)
  exact (isFdrEmbedding_iff j).mpr ⟨hj_cl,
    ⟨⟨M', hM'_ar, inclZ, hinclZ_cl, hnegZ, L', hL'_cl, hL'_ar, hinter, hnegY,
      Ψ, hΨ_appr, hΨ_zero, hΨ_one, hΨ_fixed⟩⟩⟩

/-- Proposition 4.1 (`fdr_Ore_2`, `fSh_frac.tex:1376-1401`): for any FDR-embedding `i : C(A, X)`
and continuous map `f : C(A, Y)` between metrizable spaces, there exist a metrizable space `Z`
(namely the partial mapping cylinder $MC_X(f)$), an FDR-embedding `j : C(Y, Z)`, and a map
`g : C(X, Z)` such that `g.comp i` is homotopic to `j.comp f`. -/
theorem fdr_Ore_2 {A X Y : Type u} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] {i : C(A, X)}
    (hi : IsFdrEmbedding i) (f : C(A, Y)) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MetrizableSpace Z) (j : C(Y, Z)) (g : C(X, Z)),
      ContinuousMap.Homotopic (g.comp i) (j.comp f) ∧ IsFdrEmbedding j := by
  let eA : A ≃ₜ ↥(Set.range i) := hi.isClosedEmbedding.isEmbedding.toHomeomorph
  let fRange : C(↥(Set.range i), Y) := f.comp (eA.symm : C(↥(Set.range i), A))
  let Z := PartialMetrizableCylinder (Set.range i) fRange
  let j : C(Y, Z) :=
    ⟨PartialMetrizableCylinder.mkBase, PartialMetrizableCylinder.continuous_mkBase⟩
  let g : C(X, Z) := ⟨PartialMetrizableCylinder.mkTop, PartialMetrizableCylinder.continuous_mkTop⟩
  refine ⟨Z, inferInstance, inferInstance, j, g, ?_, isFdrEmbedding_partialCylinder_mkBase hi f⟩
  let hbase := PartialMetrizableCylinder.mkTopRestrict_homotopic_mkBase_comp (Set.range i) fRange
  have hcomp : ((ContinuousMap.mk (fun l : ↥(Set.range i) ↦
      PartialMetrizableCylinder.mkTop (L := Set.range i) (f := fRange) l.1)
      (PartialMetrizableCylinder.continuous_mkTop.comp continuous_subtype_val)).comp
      (eA : C(A, ↥(Set.range i)))).Homotopic
      (((ContinuousMap.mk (PartialMetrizableCylinder.mkBase (L := Set.range i) (f := fRange))
      PartialMetrizableCylinder.continuous_mkBase).comp fRange).comp
      (eA : C(A, ↥(Set.range i)))) :=
    hbase.comp (ContinuousMap.Homotopic.refl (eA : C(A, ↥(Set.range i))))
  have h1 : (ContinuousMap.mk (fun l : ↥(Set.range i) ↦
      PartialMetrizableCylinder.mkTop (L := Set.range i) (f := fRange) l.1)
      (PartialMetrizableCylinder.continuous_mkTop.comp continuous_subtype_val)).comp
      (eA : C(A, ↥(Set.range i))) = g.comp i := by ext a; rfl
  have h2 : ((ContinuousMap.mk (PartialMetrizableCylinder.mkBase (L := Set.range i) (f := fRange))
      PartialMetrizableCylinder.continuous_mkBase).comp fRange).comp (eA : C(A, ↥(Set.range i))) =
      j.comp f :=
    ContinuousMap.ext fun a ↦
      congrArg j (by change f (eA.symm (eA a)) = f a; rw [eA.symm_apply_apply])
  rw [h1, h2] at hcomp; exact hcomp

/-- Proposition 4.3 (`fdr_Ore_3`, `fSh_frac.tex:1414-1432`): if `i : C(A, X)` is an FDR-embedding
and `u, v : C(X, Y)` satisfy `u.comp i ≃ v.comp i`, then there exist a metrizable space `Z` and
an FDR-embedding `j : C(Y, Z)` such that `j.comp u ≃ j.comp v`. -/
theorem fdr_Ore_3 {A X Y : Type u} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] {i : C(A, X)}
    (hi : IsFdrEmbedding i) {u v : C(X, Y)}
    (huv : ContinuousMap.Homotopic (u.comp i) (v.comp i)) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MetrizableSpace Z) (j : C(Y, Z)),
      IsFdrEmbedding j ∧ ContinuousMap.Homotopic (j.comp u) (j.comp v) := by
  classical
  obtain ⟨G⟩ := huv
  let B : Set (X × unitInterval) := cylBoundarySet (Set.range i)
  let eA : A ≃ₜ ↥(Set.range i) := hi.isClosedEmbedding.isEmbedding.toHomeomorph
  have hmemA : ∀ p : ↥B, p.1.2 ≠ 0 → p.1.2 ≠ 1 → p.1.1 ∈ Set.range i := fun p hp0 hp1 ↦ by
    rcases (mem_cylBoundarySet_iff (Set.range i) p.1).mp p.2 with hA | h0 | h1
    · exact hA
    · exact False.elim (hp0 h0)
    · exact False.elim (hp1 h1)
  let fFun : ↥B → Y := fun p ↦
    if h0 : p.1.2 = 0 then u p.1.1
    else if h1 : p.1.2 = 1 then v p.1.1
    else G (p.1.2, eA.symm ⟨p.1.1, hmemA p h0 h1⟩)
  have hf_zero : ∀ p : ↥B, p.1.2 = 0 → fFun p = u p.1.1 := fun p h0 ↦
    dite_eq_left_iff.mpr fun h ↦ absurd h0 h
  have hf_one : ∀ p : ↥B, p.1.2 = 1 → fFun p = v p.1.1 := fun p h1 ↦ by
    dsimp [fFun]; split_ifs with h0
    · exact False.elim (one_ne_zero (h1.symm.trans h0))
    · rfl
  have hf_A : ∀ (p : ↥B) (hA : p.1.1 ∈ Set.range i),
      fFun p = G (p.1.2, eA.symm ⟨p.1.1, hA⟩) := fun p hA ↦ by
    dsimp [fFun]; split_ifs with h0 h1
    · have hia : i (eA.symm ⟨p.1.1, hA⟩) = p.1.1 :=
        congrArg Subtype.val (eA.apply_symm_apply ⟨p.1.1, hA⟩)
      rw [h0, G.apply_zero]; exact congrArg u hia.symm
    · have hia : i (eA.symm ⟨p.1.1, hA⟩) = p.1.1 :=
        congrArg Subtype.val (eA.apply_symm_apply ⟨p.1.1, hA⟩)
      rw [h1, G.apply_one]; exact congrArg v hia.symm
    · rfl
  let B₀ : Set ↥B := {p | p.1.2 = 0}
  let B₁ : Set ↥B := {p | p.1.2 = 1}
  let BA : Set ↥B := {p | p.1.1 ∈ Set.range i}
  have hBsnd : Continuous fun p : ↥B ↦ p.1.2 := continuous_snd.comp continuous_subtype_val
  have hB₀ : IsClosed B₀ := isClosed_eq hBsnd continuous_const
  have hB₁ : IsClosed B₁ := isClosed_eq hBsnd continuous_const
  have hBA : IsClosed BA :=
    hi.isClosedEmbedding.isClosed_range.preimage (continuous_fst.comp continuous_subtype_val)
  have hcov : (B₀ ∪ B₁) ∪ BA = Set.univ := Set.ext fun p ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
    rcases (mem_cylBoundarySet_iff (Set.range i) p.1).mp p.2 with hA | h0 | h1
    · exact Or.inr hA
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)⟩
  have hfB₀ : ContinuousOn fFun B₀ :=
    (u.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr hf_zero
  have hfB₁ : ContinuousOn fFun B₁ :=
    (v.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr hf_one
  have hfBA : ContinuousOn fFun BA := continuousOn_iff_continuous_domRestrict.mpr <|
    (G.continuous.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        (eA.symm.continuous.comp
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
            fun q : ↥BA ↦ q.2)))).congr fun q ↦ (hf_A q.1 q.2).symm
  have hfB₀₁ : ContinuousOn fFun (B₀ ∪ B₁) := continuousOn_iff_continuous_domRestrict.mpr <|
    continuous_of_closed_cover_loc (hB₀.preimage continuous_subtype_val)
      (hB₁.preimage continuous_subtype_val) (Set.ext fun q ↦ ⟨fun _ ↦ trivial, fun _ ↦ q.2⟩)
      (hfB₀.comp continuous_subtype_val.continuousOn fun _ hq ↦ hq)
      (hfB₁.comp continuous_subtype_val.continuousOn fun _ hq ↦ hq)
  let f : C(↥B, Y) := ⟨fFun, continuous_of_closed_cover_loc (hB₀.union hB₁) hBA hcov hfB₀₁ hfBA⟩
  obtain ⟨Z, _, _, j, F, hF, hj⟩ := fdr_Ore_2 (isFdrEmbedding_cylinder_boundary hi) f
  let incl₀ : C(X, ↥B) :=
    ⟨fun x ↦ ⟨(x, 0), (mem_cylBoundarySet_iff (Set.range i) (x, 0)).mpr (Or.inr (Or.inl rfl))⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let incl₁ : C(X, ↥B) :=
    ⟨fun x ↦ ⟨(x, 1), (mem_cylBoundarySet_iff (Set.range i) (x, 1)).mpr (Or.inr (Or.inr rfl))⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let F₀ : C(X, Z) :=
    ⟨fun x ↦ F (x, 0), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let F₁ : C(X, Z) :=
    ⟨fun x ↦ F (x, 1), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hF₀_eq : (F.comp (inclCylBoundary (Set.range i))).comp incl₀ = F₀ := by
    ext x; simp [inclCylBoundary_apply, incl₀, F₀]
  have hF₁_eq : (F.comp (inclCylBoundary (Set.range i))).comp incl₁ = F₁ := by
    ext x; simp [inclCylBoundary_apply, incl₁, F₁]
  have hju_eq : (j.comp f).comp incl₀ = j.comp u := by
    ext x; exact congrArg j (hf_zero (incl₀ x) rfl)
  have hjv_eq : (j.comp f).comp incl₁ = j.comp v := by
    ext x; exact congrArg j (hf_one (incl₁ x) rfl)
  have hF₀_ju : ContinuousMap.Homotopic F₀ (j.comp u) := by
    rw [← hF₀_eq, ← hju_eq]; exact hF.comp (ContinuousMap.Homotopic.refl incl₀)
  have hF₁_jv : ContinuousMap.Homotopic F₁ (j.comp v) := by
    rw [← hF₁_eq, ← hjv_eq]; exact hF.comp (ContinuousMap.Homotopic.refl incl₁)
  have hF₀_F₁ : ContinuousMap.Homotopic F₀ F₁ :=
    ⟨⟨⟨fun p ↦ F (p.2, p.1), F.continuous.comp (continuous_snd.prodMk continuous_fst)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  exact ⟨Z, inferInstance, inferInstance, j, hj, (hF₀_ju.symm.trans hF₀_F₁).trans hF₁_jv⟩

/-! ### 4. §4 The Class $[FDR]$, Definition 2.29(1), and $[FDR]\backslash\mathrm{hM}$ -/

/-- Definition 4.4 (`fSh_frac.tex:1436-1440`): the class $[FDR]$ of morphisms in
`MetrizableHomotopyCat` ($\mathrm{hM}$) that admit an FDR-embedding representative. -/
def fdrClass : MorphismProperty MetrizableHomotopyCat.{u} :=
  fun X Y f ↦ ∃ i : C(X.as.obj, Y.as.obj),
    IsFdrEmbedding i ∧
      (CategoryTheory.Quotient.functor metrizableHomotopyRel.{u}).map
        (MetrizableCat.ofHom i) = f

/-- Unapplied definitional equation for `fdrClass`. -/
theorem fdrClass_def :
    fdrClass.{u} = fun (X Y : MetrizableHomotopyCat.{u}) (f : X ⟶ Y) ↦
      ∃ i : C(X.as.obj, Y.as.obj),
        IsFdrEmbedding i ∧
          (CategoryTheory.Quotient.functor metrizableHomotopyRel.{u}).map
            (MetrizableCat.ofHom i) = f := by rfl

/-- Characterization of `fdrClass`. -/
@[simp, grind =]
theorem fdrClass_iff {X Y : MetrizableHomotopyCat.{u}} (f : X ⟶ Y) :
    fdrClass f ↔ ∃ i : C(X.as.obj, Y.as.obj),
      IsFdrEmbedding i ∧
        (CategoryTheory.Quotient.functor metrizableHomotopyRel.{u}).map
          (MetrizableCat.ofHom i) = f := Iff.rfl

/-- Every FDR-embedding represents a morphism in `fdrClass`. -/
theorem fdrClass_of_isFdrEmbedding {X Y : MetrizableCat.{u}} {i : C(X.obj, Y.obj)}
    (hi : IsFdrEmbedding i) :
    fdrClass (toHomotopyCat.map (MetrizableCat.ofHom i)) := by
  rw [toHomotopyCat_def, fdrClass_iff]
  exact ⟨i, hi, rfl⟩

/-- Homotopy-class characterization of `fdrClass` on `toHomotopyCat.map g`. -/
theorem fdrClass_toHomotopyCat_map_iff {X Y : MetrizableCat.{u}} (g : X ⟶ Y) :
    fdrClass (toHomotopyCat.map g) ↔
      ∃ i : C(X.obj, Y.obj), IsFdrEmbedding i ∧ ContinuousMap.Homotopic i g.hom.hom := by
  rw [toHomotopyCat_def, fdrClass_iff]; constructor
  · rintro ⟨i, hi, heq⟩
    have h := (CategoryTheory.Quotient.functor_map_eq_iff metrizableHomotopyRel.{u}
      (MetrizableCat.ofHom i) g).mp heq
    exact ⟨i, hi, by simpa [metrizableHomotopyRel_iff] using h⟩
  · rintro ⟨i, hi, hhom⟩
    refine ⟨i, hi, (CategoryTheory.Quotient.functor_map_eq_iff metrizableHomotopyRel.{u}
      (MetrizableCat.ofHom i) g).mpr ?_⟩
    simpa [metrizableHomotopyRel_iff] using hhom

/-- Every morphism in `[FDR]` is sent to an isomorphism in `FineShapeCat` by
`homotopyToFineShape` (`fSh_frac.tex:1442-1444`). -/
theorem fdrClass_sub_isIso_fineShape {X Y : MetrizableHomotopyCat.{u}} (f : X ⟶ Y)
    (hf : fdrClass f) : IsIso (homotopyToFineShape.map f) := by
  obtain ⟨i, hi, rfl⟩ := (fdrClass_iff f).mp hf
  have h := isIso_homotopyToFineShape_map_toHomotopyCat_iff (MetrizableCat.ofHom i)
  rw [toHomotopyCat_def, MetrizableCat.ofHom_hom_hom] at h
  exact h.mpr hi.isFineShapeEquiv

/-- `homotopyToFineShape` inverts `fdrClass`. -/
theorem fdrClass_isInvertedBy_homotopyToFineShape :
    fdrClass.{u}.IsInvertedBy homotopyToFineShape.{u} :=
  fun _ _ f hf ↦ fdrClass_sub_isIso_fineShape f hf

/-- `[FDR]` is multiplicative in `MetrizableHomotopyCat` (contains identities and is closed under
composition, by Proposition 3.10 `fdr_closed`). -/
instance instIsMultiplicativeFdrClass : fdrClass.{u}.IsMultiplicative where
  id_mem X := by
    refine ⟨ContinuousMap.id X.as.obj, isFdrEmbedding_id X.as.obj, ?_⟩
    rw [MetrizableCat.ofHom_id,
      (CategoryTheory.Quotient.functor metrizableHomotopyRel.{u}).map_id]
    rfl
  comp_mem f g hf hg := by
    obtain ⟨i, hi, rfl⟩ := (fdrClass_iff f).mp hf
    obtain ⟨j, hj, rfl⟩ := (fdrClass_iff g).mp hg
    refine ⟨j.comp i, hi.comp hj, ?_⟩
    rw [MetrizableCat.ofHom_comp,
      (CategoryTheory.Quotient.functor metrizableHomotopyRel.{u}).map_comp]

/-- Every homeomorphism induces a morphism in `fdrClass` (Proposition 3.10 `fdr_closed`). -/
theorem fdrClass_contains_homeomorphs {X Y : MetrizableCat.{u}} (e : X.obj ≃ₜ Y.obj) :
    fdrClass (toHomotopyCat.map (MetrizableCat.isoOfHomeomorph e).hom) := by
  rw [fdrClass_toHomotopyCat_map_iff]
  refine ⟨(e : C(X.obj, Y.obj)), IsFdrEmbedding.of_homeomorph e, ?_⟩
  rw [MetrizableCat.isoOfHomeomorph_hom_hom_hom]

/-- Counterexample witness (part 1): the constant map `unitInterval → PUnit` is an isomorphism in
`MetrizableHomotopyCat.{0}` (a homotopy equivalence between contractible metrizable spaces). -/
theorem isIso_toHomotopyCat_unitInterval_punit :
    IsIso (toHomotopyCat.map
      (MetrizableCat.mkHom (ContinuousMap.const unitInterval PUnit.unit))) := by
  rw [isIso_toHomotopyCat_map_iff, MetrizableCat.ofHom_hom_hom]
  let g : C(PUnit, unitInterval) := ContinuousMap.const PUnit (0 : unitInterval)
  refine ⟨g, ⟨⟨⟨fun p ↦ ⟨(p.1 : ℝ) * (p.2 : ℝ),
      mul_nonneg p.1.2.1 p.2.2.1,
      (mul_le_of_le_one_left p.2.2.1 p.1.2.2).trans p.2.2.2⟩,
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)) _⟩,
    fun x ↦ Subtype.ext (by simp [g]),
    fun x ↦ Subtype.ext (by simp)⟩⟩,
    ContinuousMap.Homotopic.refl _⟩

/-- Counterexample witness (part 2): the constant map `unitInterval → PUnit` does not belong to
`fdrClass`, because every FDR-embedding is a closed embedding and hence injective, whereas
`unitInterval` has distinct points `0 ≠ 1` and `PUnit` is a subsingleton. -/
theorem not_fdrClass_unitInterval_punit :
    ¬ fdrClass (toHomotopyCat.map
      (MetrizableCat.mkHom (ContinuousMap.const unitInterval PUnit.unit))) := by
  rw [fdrClass_toHomotopyCat_map_iff]
  rintro ⟨i, hi, _⟩
  have hinj : Function.Injective i := hi.isClosedEmbedding.injective
  have heq : i (0 : unitInterval) = i (1 : unitInterval) := Subsingleton.elim _ _
  exact zero_ne_one (hinj heq)

/-- Counterexample (`fSh_frac.tex:813, 1446-1454`): in `MetrizableHomotopyCat.{0}`, `fdrClass`
does NOT contain all isomorphisms of $\mathrm{hM}$, even though Theorem 4.5 states Definition
2.29(1) ("contains all isomorphisms"). The homotopy equivalence `[0, 1] → PUnit` is an isomorphism
in `MetrizableHomotopyCat.{0}` not belonging to `fdrClass`. -/
theorem not_isomorphisms_le_fdrClass :
    ¬ (MorphismProperty.isomorphisms MetrizableHomotopyCat.{0} ≤ fdrClass.{0}) := by
  intro hle
  exact not_fdrClass_unitInterval_punit
    (hle _ isIso_toHomotopyCat_unitInterval_punit)

/-- Theorem 4.5 (`fSh_frac.tex:1446-1454`, sharp formulation): in `MetrizableHomotopyCat`, the
class `fdrClass` satisfies `LeftInvertibilityConditions` (multiplicativity plus left Ore
conditions (2) and (3)). -/
theorem fdrClass_leftInvertibilityConditions :
    LeftInvertibilityConditions fdrClass.{u} := by
  let Q := CategoryTheory.Quotient.functor metrizableHomotopyRel.{u}
  rw [leftInvertibilityConditions_iff]
  refine ⟨inferInstance, ?_, ?_⟩
  · intro A X Y i u hi
    obtain ⟨i', hi', rfl⟩ := (fdrClass_iff i).mp hi
    obtain ⟨uMor, rfl⟩ := Q.map_surjective u
    obtain ⟨Z, _, _, j', g', hhom, hj'⟩ := fdr_Ore_2 hi' uMor.hom.hom
    let ZObj : MetrizableCat.{u} := MetrizableCat.mkObj Z
    refine ⟨Q.obj ZObj, Q.map (MetrizableCat.ofHom j'), Q.map (MetrizableCat.ofHom g'), ?_, ?_⟩
    · rw [← Q.map_comp, ← Q.map_comp, CategoryTheory.Quotient.functor_map_eq_iff,
        metrizableHomotopyRel_iff]
      simpa [MetrizableCat.comp_hom_hom] using hhom.symm
    · exact ⟨j', hj', rfl⟩
  · intro A X Y i u v hi huv
    obtain ⟨i', hi', rfl⟩ := (fdrClass_iff i).mp hi
    obtain ⟨uMor, rfl⟩ := Q.map_surjective u
    obtain ⟨vMor, rfl⟩ := Q.map_surjective v
    have hhom : ContinuousMap.Homotopic (uMor.hom.hom.comp i') (vMor.hom.hom.comp i') := by
      rw [← Q.map_comp, ← Q.map_comp, CategoryTheory.Quotient.functor_map_eq_iff,
        metrizableHomotopyRel_iff] at huv
      simpa [MetrizableCat.comp_hom_hom] using huv
    obtain ⟨Z, _, _, j', hj', hjhom⟩ := fdr_Ore_3 hi' hhom
    let ZObj : MetrizableCat.{u} := MetrizableCat.mkObj Z
    refine ⟨Q.obj ZObj, Q.map (MetrizableCat.ofHom j'), ?_, ⟨j', hj', rfl⟩⟩
    rw [← Q.map_comp, ← Q.map_comp, CategoryTheory.Quotient.functor_map_eq_iff,
      metrizableHomotopyRel_iff]
    simpa [MetrizableCat.comp_hom_hom] using hjhom

/-- Theorem 4.5 (`HasLeftCalculusOfFractions`): `fdrClass` admits a left calculus of fractions in
`MetrizableHomotopyCat`. -/
instance instHasLeftCalculusOfFractionsFdrClass :
    fdrClass.{u}.HasLeftCalculusOfFractions :=
  (hasLeftCalculusOfFractions_iff_leftInvertibilityConditions fdrClass.{u}).mpr
    fdrClass_leftInvertibilityConditions

/-- Corollary 4.6 (`left_exists`, `fSh_frac.tex:1456-1459`): the left fraction localization
category $[FDR]\backslash\mathrm{hM}$, realized directly by Mathlib's canonical
`MorphismProperty.LeftFraction.Localization`. -/
abbrev FdrLocalizationCat : Type (u + 1) :=
  MorphismProperty.LeftFraction.Localization fdrClass.{u}

/-- Canonical localization functor $\mathrm{hM} \to [FDR]\backslash\mathrm{hM}$. -/
noncomputable abbrev toFdrLocalization :
    MetrizableHomotopyCat.{u} ⥤ FdrLocalizationCat.{u} :=
  MorphismProperty.LeftFraction.Localization.Q fdrClass.{u}

/-- Definitional equation for `toFdrLocalization`. -/
theorem toFdrLocalization_def :
    toFdrLocalization.{u} = MorphismProperty.LeftFraction.Localization.Q fdrClass.{u} := by rfl

/-- Object action of `toFdrLocalization` (identity on objects). -/
theorem toFdrLocalization_obj (X : MetrizableHomotopyCat.{u}) :
    toFdrLocalization.obj X = X := by rfl

/-- Morphism action of `toFdrLocalization`. -/
theorem toFdrLocalization_map {X Y : MetrizableHomotopyCat.{u}} (f : X ⟶ Y) :
    toFdrLocalization.map f =
      MorphismProperty.LeftFraction.Localization.homMk
        (MorphismProperty.LeftFraction.ofHom fdrClass.{u} f) := by rfl

/-- `toFdrLocalization` is a localization functor for `fdrClass`. -/
instance instIsLocalizationToFdrLocalization :
    toFdrLocalization.{u}.IsLocalization fdrClass.{u} :=
  inferInstance

/-- Left fraction $[i]\backslash [u]$ in `FdrLocalizationCat` represented by continuous maps
`u : C(X.obj, Z.obj)` and `i : C(Y.obj, Z.obj)` with `hi : IsFdrEmbedding i`. -/
noncomputable def locFrac {X Y Z : MetrizableCat.{u}} (u : C(X.obj, Z.obj))
    (i : C(Y.obj, Z.obj)) (hi : IsFdrEmbedding i) :
    toFdrLocalization.obj (toHomotopyCat.obj X) ⟶
      toFdrLocalization.obj (toHomotopyCat.obj Y) :=
  MorphismProperty.LeftFraction.Localization.homMk
    (MorphismProperty.LeftFraction.mk
      (toHomotopyCat.map (MetrizableCat.ofHom u))
      (toHomotopyCat.map (MetrizableCat.ofHom i))
      (fdrClass_of_isFdrEmbedding hi))

/-- Definitional equation for `locFrac`. -/
theorem locFrac_def {X Y Z : MetrizableCat.{u}} (u : C(X.obj, Z.obj))
    (i : C(Y.obj, Z.obj)) (hi : IsFdrEmbedding i) :
    locFrac u i hi =
      MorphismProperty.LeftFraction.Localization.homMk
        (MorphismProperty.LeftFraction.mk
          (toHomotopyCat.map (MetrizableCat.ofHom u))
          (toHomotopyCat.map (MetrizableCat.ofHom i))
          (fdrClass_of_isFdrEmbedding hi)) := by rfl

/-- Left fraction $[j]\backslash [u]$ in `FdrLocalizationCat` represented by continuous maps
`u : C(X.obj, Z.obj)` and `j : C(Y.obj, Z.obj)` with `[j] ∈ [FDR]`. -/
noncomputable def locFracOfClass {X Y Z : MetrizableCat.{u}} (u : C(X.obj, Z.obj))
    (j : C(Y.obj, Z.obj)) (hj : fdrClass (toHomotopyCat.map (MetrizableCat.ofHom j))) :
    toFdrLocalization.obj (toHomotopyCat.obj X) ⟶
      toFdrLocalization.obj (toHomotopyCat.obj Y) :=
  MorphismProperty.LeftFraction.Localization.homMk
    (MorphismProperty.LeftFraction.mk
      (toHomotopyCat.map (MetrizableCat.ofHom u))
      (toHomotopyCat.map (MetrizableCat.ofHom j))
      hj)

/-- Definitional equation for `locFracOfClass`. -/
theorem locFracOfClass_def {X Y Z : MetrizableCat.{u}} (u : C(X.obj, Z.obj))
    (j : C(Y.obj, Z.obj)) (hj : fdrClass (toHomotopyCat.map (MetrizableCat.ofHom j))) :
    locFracOfClass u j hj =
      MorphismProperty.LeftFraction.Localization.homMk
        (MorphismProperty.LeftFraction.mk
          (toHomotopyCat.map (MetrizableCat.ofHom u))
          (toHomotopyCat.map (MetrizableCat.ofHom j))
          hj) := by rfl

/-- On an actual FDR-embedding `i`, `locFracOfClass` agrees with `locFrac`. -/
theorem locFracOfClass_of_isFdrEmbedding {X Y Z : MetrizableCat.{u}} (u : C(X.obj, Z.obj))
    (i : C(Y.obj, Z.obj)) (hi : IsFdrEmbedding i) :
    locFracOfClass u i (fdrClass_of_isFdrEmbedding hi) = locFrac u i hi := by
  rw [locFracOfClass_def, locFrac_def]

/-- Equality criterion for `locFracOfClass` from a cospan `f : Z → P ← W : g` satisfying
`f ∘ u ≃ g ∘ v`, `f ∘ i ≃ g ∘ j`, and `[f ∘ i] ∈ [FDR]` (Definition 2.30(3)). -/
theorem locFracOfClass_eq_of_homotopic {X Y Z W P : MetrizableCat.{u}}
    {u : C(X.obj, Z.obj)} {i : C(Y.obj, Z.obj)}
    (hi : fdrClass (toHomotopyCat.map (MetrizableCat.ofHom i)))
    {v : C(X.obj, W.obj)} {j : C(Y.obj, W.obj)}
    (hj : fdrClass (toHomotopyCat.map (MetrizableCat.ofHom j)))
    (f : C(Z.obj, P.obj)) (g : C(W.obj, P.obj))
    (hfu : ContinuousMap.Homotopic (f.comp u) (g.comp v))
    (hfi : ContinuousMap.Homotopic (f.comp i) (g.comp j))
    (hfi_fdr : fdrClass (toHomotopyCat.map (MetrizableCat.ofHom (f.comp i)))) :
    locFracOfClass u i hi = locFracOfClass v j hj := by
  rw [locFracOfClass_def, locFracOfClass_def]
  apply MorphismProperty.LeftFraction.Localization.homMk_eq_of_leftFractionRel
  refine ⟨toHomotopyCat.obj P, toHomotopyCat.map (MetrizableCat.ofHom f),
    toHomotopyCat.map (MetrizableCat.ofHom g), ?_, ?_, ?_⟩
  · rw [← toHomotopyCat.map_comp, ← toHomotopyCat.map_comp, toHomotopyCat_map_eq_iff]
    simpa [MetrizableCat.comp_hom_hom] using hfi
  · rw [← toHomotopyCat.map_comp, ← toHomotopyCat.map_comp, toHomotopyCat_map_eq_iff]
    simpa [MetrizableCat.comp_hom_hom] using hfu
  · rw [← toHomotopyCat.map_comp, ← MetrizableCat.ofHom_comp]
    exact hfi_fdr

/-- Equality criterion for `locFrac` from a cospan `f : Z → P ← W : g` satisfying `f ∘ u ≃ g ∘ v`,
`f ∘ i ≃ g ∘ j`, and `[f ∘ i] ∈ [FDR]` (Definition 2.30(3)). -/
theorem locFrac_eq_of_homotopic {X Y Z W P : MetrizableCat.{u}}
    {u : C(X.obj, Z.obj)} {i : C(Y.obj, Z.obj)} (hi : IsFdrEmbedding i)
    {v : C(X.obj, W.obj)} {j : C(Y.obj, W.obj)} (hj : IsFdrEmbedding j)
    (f : C(Z.obj, P.obj)) (g : C(W.obj, P.obj))
    (hfu : ContinuousMap.Homotopic (f.comp u) (g.comp v))
    (hfi : ContinuousMap.Homotopic (f.comp i) (g.comp j))
    (hfi_fdr : fdrClass (toHomotopyCat.map (MetrizableCat.ofHom (f.comp i)))) :
    locFrac u i hi = locFrac v j hj := by
  rw [← locFracOfClass_of_isFdrEmbedding, ← locFracOfClass_of_isFdrEmbedding]
  exact locFracOfClass_eq_of_homotopic (fdrClass_of_isFdrEmbedding hi)
    (fdrClass_of_isFdrEmbedding hj) f g hfu hfi hfi_fdr

/-! ### 5. §5 The Functor $S : [FDR]\backslash\mathrm{hM} \to \mathrm{fSh(M)}$ -/

/-- Theorem 5.1 (`define_S`, `fSh_frac.tex:1470-1518`): the canonical functor
$S : [FDR]\backslash\mathrm{hM} \to \mathrm{fSh(M)}$ obtained by localizing
`homotopyToFineShape` at `fdrClass`. -/
@[expose] noncomputable def functorS : FdrLocalizationCat.{u} ⥤ FineShapeCat.{u} :=
  MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.lift
    homotopyToFineShape.{u} fdrClass_isInvertedBy_homotopyToFineShape

/-- Definitional equation for `functorS`. -/
theorem functorS_def :
    functorS.{u} =
      MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.lift
        homotopyToFineShape.{u} fdrClass_isInvertedBy_homotopyToFineShape := by rfl

/-- `functorS` acts as `homotopyToFineShape` on objects (constant on underlying metrizable
spaces, Theorem 5.1(1)). -/
@[simp]
theorem functorS_obj (X : FdrLocalizationCat.{u}) :
    functorS.obj X = homotopyToFineShape.obj X := by rfl

/-- `functorS` preserves underlying `MetrizableCat` objects. -/
theorem functorS_obj_as (X : FdrLocalizationCat.{u}) :
    (functorS.obj X).as = X.as := by
  rw [functorS_obj, homotopyToFineShape_def]; rfl

/-- Factorization `toFdrLocalization ⋙ functorS = homotopyToFineShape`. -/
@[simp]
theorem toFdrLocalization_comp_functorS :
    toFdrLocalization.{u} ⋙ functorS.{u} = homotopyToFineShape.{u} := by
  rw [toFdrLocalization_def, functorS_def]
  exact MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.fac
    homotopyToFineShape.{u} fdrClass_isInvertedBy_homotopyToFineShape

/-- Action of `functorS` on any left fraction `φ = (u, i)` (Theorem 5.1(2)):
`functorS.map (homMk φ) = homotopyToFineShape.map u ≫ inv (homotopyToFineShape.map i)`. -/
@[simp]
theorem functorS_map_homMk {X Y : MetrizableHomotopyCat.{u}}
    (φ : fdrClass.{u}.LeftFraction X Y) :
    functorS.map (MorphismProperty.LeftFraction.Localization.homMk φ) =
      φ.map homotopyToFineShape.{u} fdrClass_isInvertedBy_homotopyToFineShape := by rfl

/-- Explicit continuous-map action of `functorS` on a left fraction `locFrac u i hi`
(Theorem 5.1(2)): $S([i]\backslash [u]) = [i]_{fSh}^{-1} \circ [u]_{fSh}$. -/
theorem functorS_map_locFrac {X Y Z : MetrizableCat.{u}} (u : C(X.obj, Z.obj))
    (i : C(Y.obj, Z.obj)) (hi : IsFdrEmbedding i) :
    let : IsIso (homotopyToFineShape.map (toHomotopyCat.map (MetrizableCat.ofHom i))) :=
      fdrClass_isInvertedBy_homotopyToFineShape _ (fdrClass_of_isFdrEmbedding hi)
    functorS.map (locFrac u i hi) =
      homotopyToFineShape.map (toHomotopyCat.map (MetrizableCat.ofHom u)) ≫
        inv (homotopyToFineShape.map (toHomotopyCat.map (MetrizableCat.ofHom i))) := by
  rw [locFrac_def, functorS_map_homMk]
  rfl

/-- Uniqueness of `functorS` from the factorization
`toFdrLocalization ⋙ S' = homotopyToFineShape`. -/
theorem functorS_unique_of_comp (S' : FdrLocalizationCat.{u} ⥤ FineShapeCat.{u})
    (h : toFdrLocalization.{u} ⋙ S' = homotopyToFineShape.{u}) :
    S' = functorS.{u} := by
  rw [toFdrLocalization_def] at h
  rw [functorS_def]
  exact MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.uniq S' _
    (h.trans (MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.fac
      homotopyToFineShape.{u} fdrClass_isInvertedBy_homotopyToFineShape).symm)

/-- Theorem 5.1 uniqueness (`define_S`): any functor `S' : FdrLocalizationCat ⥤ FineShapeCat`
acting as `homotopyToFineShape` on objects and sending every left fraction `homMk φ` to
`φ.map homotopyToFineShape` equals `functorS`. -/
theorem functorS_unique (S' : FdrLocalizationCat.{u} ⥤ FineShapeCat.{u})
    (hobj : ∀ X : MetrizableHomotopyCat.{u},
      S'.obj (toFdrLocalization.obj X) = homotopyToFineShape.obj X)
    (hmap : ∀ ⦃X Y : MetrizableHomotopyCat.{u}⦄ (φ : fdrClass.{u}.LeftFraction X Y),
      S'.map (MorphismProperty.LeftFraction.Localization.homMk φ) =
        eqToHom (hobj X) ≫
          φ.map homotopyToFineShape.{u} fdrClass_isInvertedBy_homotopyToFineShape ≫
          eqToHom (hobj Y).symm) :
    S' = functorS.{u} := by
  apply functorS_unique_of_comp
  refine CategoryTheory.Functor.ext (fun X ↦ hobj X) (fun X Y f ↦ ?_)
  change S'.map (toFdrLocalization.map f) =
    eqToHom (hobj X) ≫ homotopyToFineShape.map f ≫ eqToHom (hobj Y).symm
  rw [toFdrLocalization_map, hmap (MorphismProperty.LeftFraction.ofHom fdrClass.{u} f),
    MorphismProperty.LeftFraction.map_ofHom]

/-- Theorem 5.1 (`define_S`, `fSh_frac.tex:1470-1518`): there is a unique functor
$S : [FDR]\backslash\mathrm{hM} \to \mathrm{fSh(M)}$ that is constant on objects
(`S.obj (toFdrLocalization.obj X) = homotopyToFineShape.obj X`) and sends every left fraction
$[i]\backslash [u]$ to $[i]_{fSh}^{-1} \circ [u]_{fSh}$. -/
theorem define_S :
    ∃! S : FdrLocalizationCat.{u} ⥤ FineShapeCat.{u},
      ∃ hobj : ∀ X : MetrizableHomotopyCat.{u},
          S.obj (toFdrLocalization.obj X) = homotopyToFineShape.obj X,
        ∀ ⦃X Y : MetrizableHomotopyCat.{u}⦄ (φ : fdrClass.{u}.LeftFraction X Y),
          S.map (MorphismProperty.LeftFraction.Localization.homMk φ) =
            eqToHom (hobj X) ≫
              φ.map homotopyToFineShape.{u} fdrClass_isInvertedBy_homotopyToFineShape ≫
              eqToHom (hobj Y).symm :=
  ⟨functorS.{u},
    ⟨fun X ↦ (rfl : functorS.obj (toFdrLocalization.obj X) = homotopyToFineShape.obj X),
      fun _ _ φ ↦ by
        change φ.map homotopyToFineShape.{u} fdrClass_isInvertedBy_homotopyToFineShape =
          𝟙 _ ≫ φ.map homotopyToFineShape.{u} fdrClass_isInvertedBy_homotopyToFineShape ≫ 𝟙 _
        simp⟩,
    fun S' ⟨hobj, hmap⟩ ↦ functorS_unique S' hobj hmap⟩

end Papers.arxiv_2311_11624
