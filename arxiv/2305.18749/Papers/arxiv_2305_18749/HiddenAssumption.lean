module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Dinh, Miguel A. Goberna, M. Volle, "Around a Farkas type Lemma", arXiv:2305.18749 (v1,
2023-05-30), https://arxiv.org/abs/2305.18749v1. Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_18749.ConeCalculus
public import Papers.arxiv_2305_18749.EpigraphCalculus

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Characterization of the Hidden Assumption (arXiv:2305.18749v1)

Formalization of the first part of Section 4 (lines 1834–1998) of N. Dinh, M. A. Goberna, and
M. Volle, *Around a Farkas type Lemma* (`arXiv:2305.18749v1`), characterizing when the hidden
qualification `A \cap \mathrm{dom}\, f \neq \emptyset` fails.

## Main declarations

* `Papers.arxiv_2305_18749.charCone_subset_epigraph_erealIndicator_solutionSet` and
  `Papers.arxiv_2305_18749.closure_epigraph_add_charCone_subset_epigraph_add`: direct inclusion
  `\overline{\mathrm{epi}\, f^\ast + K} \subseteq \mathrm{epi}(f + \delta_A)^\ast`.
* `Papers.arxiv_2305_18749.thm2`: characterization of the hidden assumption failure
  `A \cap \mathrm{dom}\, f = \emptyset`.
* `Papers.arxiv_2305_18749.rem1_cone_add_barrierCone`,
  `Papers.arxiv_2305_18749.rem1_closure_cone_add_barrierCone`,
  `Papers.arxiv_2305_18749.rem1_union`, `Papers.arxiv_2305_18749.rem1_add`, and
  `Papers.arxiv_2305_18749.rem1`: equivalent cone reformulations from Remark 1.

## Source correspondence

`main.tex` (Section 4, lines 1834–1998):
* Theorem `\label{thm2}` (lines 1886–1975): `Papers.arxiv_2305_18749.thm2`.
* Remark `\label{rem1}` (lines 1976–1990):
  `Papers.arxiv_2305_18749.rem1_cone_add_barrierCone`,
  `Papers.arxiv_2305_18749.rem1_closure_cone_add_barrierCone`,
  `Papers.arxiv_2305_18749.rem1_union`, `Papers.arxiv_2305_18749.rem1_add`,
  `Papers.arxiv_2305_18749.rem1`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_18749

open Filter Set Topology TauCeti
open scoped BigOperators Pointwise

/-! ### Private helper lemmas -/

section PrivateHelpers

private lemma exists_mem_dom_fenchelConjugate_of_lsc {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {g : X → EReal} (hg : IsLscConvexProper g) :
    ∃ φ : WeakDual ℝ X, fenchelConjugate (weakDualPairing ℝ X).flip g φ ≠ ⊤ := by
  by_contra h
  push Not at h
  have hrec := recessionFun_eq_sSup_weakDual hg.isProper hg.convex_epigraph
    hg.lowerSemicontinuous (0 : X)
  have hemp : {φ : WeakDual ℝ X |
      fenchelConjugate (weakDualPairing ℝ X).flip g φ ≠ ⊤} = ∅ := by
    ext φ
    simp [h φ]
  rw [hemp, image_empty, sSup_empty, recessionFun_zero hg.isProper] at hrec
  exact EReal.zero_ne_bot hrec

private lemma negPolar_epiUnion_zero_iff {I X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (f_ : I → X → EReal) (a : X) :
    (a, (0 : ℝ)) ∈ negPolar (prodPairing (weakDualPairing ℝ X).flip).flip (epiUnion f_) ↔
      a ∈ negPolar (weakDualPairing ℝ X) (domUnion f_) := by
  rw [mem_negPolar_iff, mem_negPolar_iff, domUnion_eq_fst_image_epiUnion]
  constructor
  · rintro h _ ⟨p, hp, rfl⟩
    simpa [LinearMap.flip_apply, prodPairing_apply, weakDualPairing_flip_apply] using h p hp
  · intro h p hp
    have hp' := h p.1 ⟨p, hp, rfl⟩
    simpa [LinearMap.flip_apply, prodPairing_apply, weakDualPairing_flip_apply] using hp'

private lemma coe_pos_mul_nonpos_ereal {c : ℝ} (hc : 0 < c) {z : EReal}
    (hz : ((c : ℝ) : EReal) * z ≤ 0) : z ≤ 0 := by
  induction z with
  | bot => exact bot_le
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hz
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact nonpos_of_mul_nonpos_right hz hc
  | top =>
    rw [EReal.coe_mul_top_of_pos hc, top_le_iff] at hz
    exact False.elim (EReal.zero_ne_top hz)

end PrivateHelpers

/-! ### Direct epigraph inclusion without qualification -/

section DirectInclusion

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The characteristic cone `charCone C f_` is always contained in the real epigraph of
`\delta_A^\ast`, where `A = solutionSet C f_`. -/
theorem charCone_subset_epigraph_erealIndicator_solutionSet (C : Set X) (f_ : I → X → EReal) :
    charCone C f_ ⊆
      {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip
          (erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} := by
  let EA : Set (WeakDual ℝ X × ℝ) :=
    {p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip
        (erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)}
  let KA : PointedCone ℝ (WeakDual ℝ X × ℝ) :=
    { carrier := EA
      zero_mem' := zero_mem_epigraph_fenchelConjugate_erealIndicator _ (solutionSet C f_)
      add_mem' := fun hp hq ↦ add_mem_epigraph_fenchelConjugate_erealIndicator hp hq
      smul_mem' := fun ⟨r, hr⟩ _ hp ↦ smul_mem_epigraph_fenchelConjugate_erealIndicator hr hp }
  have hsubC : {p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)} ⊆ EA := by
    intro p hp
    rw [mem_ofPred_eq] at hp ⊢
    have hle : erealIndicator C ≤ erealIndicator (solutionSet C f_) :=
      erealIndicator_anti fun x hx ↦ (mem_solutionSet_iff.1 hx).1
    exact (fenchelConjugate_antitone _ hle p.1).trans hp
  have hsubEpi : epiUnion f_ ⊆ EA := by
    intro p hp
    rw [mem_epiUnion_iff] at hp
    obtain ⟨i, hi⟩ := hp
    rw [mem_ofPred_eq]
    have hle : f_ i ≤ erealIndicator (solutionSet C f_) := fun x ↦ by
      by_cases hx : x ∈ solutionSet C f_
      · rw [erealIndicator_of_mem hx]
        exact (mem_solutionSet_iff.1 hx).2 i
      · rw [erealIndicator_of_notMem hx]
        exact le_top
    exact (fenchelConjugate_antitone _ hle p.1).trans hi
  have hhull : (PointedCone.hull ℝ
      ({p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)} ∪
        epiUnion f_) : Set (WeakDual ℝ X × ℝ)) ⊆ (KA : Set (WeakDual ℝ X × ℝ)) :=
    Submodule.span_le.mpr (union_subset hsubC hsubEpi)
  rwa [← charCone_def] at hhull

/-- Direct weak-$*$ × `ℝ` closure inclusion
`\overline{\mathrm{epi}\, f^\ast + K} \subseteq \mathrm{epi}(f + \delta_A)^\ast`, valid without
the hidden assumption `A \cap \mathrm{dom}\, f \neq \emptyset`. -/
theorem closure_epigraph_add_charCone_subset_epigraph_add (C : Set X) (f_ : I → X → EReal)
    {f : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) :
    closure ({p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_) ⊆
      {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip
          (f + erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} := by
  refine closure_minimal ?_ (isClosed_epigraph_fenchelConjugate_weakDual _)
  rintro _ ⟨⟨φ₁, r₁⟩, h₁, ⟨φ₂, r₂⟩, h₂, rfl⟩
  have h₂' := charCone_subset_epigraph_erealIndicator_solutionSet C f_ h₂
  simp only [mem_ofPred_eq] at h₁ h₂' ⊢
  refine fenchelConjugate_le _ fun x ↦ ?_
  by_cases hx : x ∈ solutionSet C f_
  · rw [Pi.add_apply, erealIndicator_of_mem hx, add_zero]
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · rw [hfx, EReal.sub_top]
      exact bot_le
    · have hx1 := (sub_le_fenchelConjugate (weakDualPairing ℝ X).flip f x φ₁).trans h₁
      have hx2 := (sub_le_fenchelConjugate (weakDualPairing ℝ X).flip
        (erealIndicator (solutionSet C f_)) x φ₂).trans h₂'
      rw [erealIndicator_of_mem hx, sub_zero, weakDualPairing_flip_apply] at hx2
      rw [weakDualPairing_flip_apply, ← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hx1
      rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_sub, weakDualPairing_flip_apply,
        Prod.fst_add, Prod.snd_add, EReal.coe_le_coe_iff]
      have hadd_apply : (φ₁ + φ₂) x = φ₁ x + φ₂ x := rfl
      rw [hadd_apply]
      rw [EReal.coe_le_coe_iff] at hx2
      linarith
  · rw [Pi.add_apply, erealIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hf_bot x),
      EReal.sub_top]
    exact bot_le

end DirectInclusion

/-! ### Theorem 2: Characterization of the hidden assumption -/

section Theorem2

/-- **Characterization of the hidden assumption**: under standing convexity,
closedness, nonemptiness, and properness assumptions, `A \cap \mathrm{dom}\, f = \emptyset` if
and only if `\overline{\mathrm{epi}\, f^\ast + K} = \overline{\mathrm{dom}\, f^\ast +
\mathrm{cone}\,\Omega + \mathrm{barr}\, C} \times \mathbb{R}`. -/
theorem thm2 {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCc : Convex ℝ C)
    (hf_ : ∀ i, IsLscConvexProper (f_ i)) (hf : IsLscConvexProper f) :
    solutionSet C f_ ∩ {x : X | f x ≠ ⊤} = ∅ ↔
      closure ({p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} +
        charCone C f_) =
        closure ({φ : WeakDual ℝ X |
            fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
          (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
            barrierCone (weakDualPairing ℝ X).flip C) ×ˢ (univ : Set ℝ) := by
  let D : Set (WeakDual ℝ X × ℝ) :=
    {p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_
  let S : Set (WeakDual ℝ X) :=
    {φ : WeakDual ℝ X | fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
      (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
        barrierCone (weakDualPairing ℝ X).flip C
  change solutionSet C f_ ∩ {x : X | f x ≠ ⊤} = ∅ ↔ closure D = closure S ×ˢ (univ : Set ℝ)
  rw [← not_iff_not, ← Ne.eq_def, ← nonempty_iff_ne_empty]
  constructor
  · rintro ⟨x₀, hx₀A, hx₀_dom⟩ heq
    rw [mem_ofPred_eq] at hx₀_dom
    obtain ⟨aStar, haStar⟩ := exists_mem_dom_fenchelConjugate_of_lsc hf
    have haStar_mem : aStar ∈ closure S := by
      refine subset_closure ?_
      refine ⟨aStar + 0, ⟨aStar, haStar, 0, (PointedCone.hull ℝ _).zero_mem, rfl⟩,
        0, zero_mem_barrierCone _ C, ?_⟩
      simp
    set r : ℝ := aStar x₀ - (f x₀).toReal - 1
    have hprod : (aStar, r) ∈ closure S ×ˢ (univ : Set ℝ) := ⟨haStar_mem, trivial⟩
    rw [← heq] at hprod
    have hepi := closure_epigraph_add_charCone_subset_epigraph_add C f_ hf.isProper.ne_bot hprod
    rw [mem_ofPred_eq] at hepi
    have hsub := (sub_le_fenchelConjugate (weakDualPairing ℝ X).flip
      (f + erealIndicator (solutionSet C f_)) x₀ aStar).trans hepi
    rw [Pi.add_apply, erealIndicator_of_mem hx₀A, add_zero, weakDualPairing_flip_apply,
      ← EReal.coe_toReal hx₀_dom (hf.isProper.ne_bot x₀), ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hsub
    linarith
  · intro hne
    have hsub : closure D ⊆ closure S ×ˢ (univ : Set ℝ) :=
      closure_epigraph_add_charCone_subset_prod_univ C f_ f
    have hnot_sub : ¬ (closure S ×ˢ (univ : Set ℝ) ⊆ closure D) := fun hsup ↦
      hne (Subset.antisymm hsub hsup)
    rw [not_subset] at hnot_sub
    obtain ⟨⟨aStar, q⟩, ⟨haStar_cl, -⟩, haStar_not⟩ := hnot_sub
    have hD_conv : Convex ℝ D :=
      (convex_epigraph_fenchelConjugate (weakDualPairing ℝ X).flip f).add (convex_charCone C f_)
    have hD_hull : closure D = closure (convexHull ℝ D) := by rw [hD_conv.convexHull_eq]
    rw [hD_hull, closure_convexHull_weakDual_prod_eq_setOf_le, mem_ofPred_eq] at haStar_not
    push Not at haStar_not
    obtain ⟨⟨a, p⟩, hap⟩ := haStar_not
    have hsum_conj :
        fenchelConjugate (prodPairing (weakDualPairing ℝ X).flip).flip (erealIndicator D) (a, p) =
          fenchelConjugate (prodPairing (weakDualPairing ℝ X).flip).flip
            (erealIndicator {p : WeakDual ℝ X × ℝ |
              fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)}) (a, p) +
          (fenchelConjugate (prodPairing (weakDualPairing ℝ X).flip).flip
            (erealIndicator {p : WeakDual ℝ X × ℝ |
              fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)})
            (a, p) +
          fenchelConjugate (prodPairing (weakDualPairing ℝ X).flip).flip
            (erealIndicator (PointedCone.hull ℝ (epiUnion f_) :
              Set (WeakDual ℝ X × ℝ))) (a, p)) := by
      dsimp only [D]
      rw [fenchelConjugate_erealIndicator_add, charCone_eq_add,
        fenchelConjugate_erealIndicator_add]
    rw [hsum_conj] at hap
    have hCind : IsLscConvexProper (erealIndicator C) :=
      isLscConvexProper_erealIndicator_iff.2 ⟨hCne, hCc, hCcl⟩
    have hf_ne_bot : fenchelConjugate (prodPairing (weakDualPairing ℝ X).flip).flip
        (erealIndicator {p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)}) (a, p) ≠ ⊥ := by
      obtain ⟨φ₀, hφ₀⟩ := exists_mem_dom_fenchelConjugate_of_lsc hf
      have hmem : (φ₀, (fenchelConjugate (weakDualPairing ℝ X).flip f φ₀).toReal) ∈
          {p : WeakDual ℝ X × ℝ |
            fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} :=
        EReal.le_coe_toReal hφ₀
      exact fenchelConjugate_ne_bot _
        (by rw [erealIndicator_of_mem hmem]; exact EReal.zero_ne_top) _
    have hC_ne_bot : fenchelConjugate (prodPairing (weakDualPairing ℝ X).flip).flip
        (erealIndicator {p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)})
        (a, p) ≠ ⊥ := by
      have hmem : ((0 : WeakDual ℝ X), (0 : ℝ)) ∈ {p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)} :=
        zero_mem_epigraph_fenchelConjugate_erealIndicator _ C
      exact fenchelConjugate_ne_bot _
        (by rw [erealIndicator_of_mem hmem]; exact EReal.zero_ne_top) _
    have hΔ_ne_bot : fenchelConjugate (prodPairing (weakDualPairing ℝ X).flip).flip
        (erealIndicator (PointedCone.hull ℝ (epiUnion f_) : Set (WeakDual ℝ X × ℝ)))
        (a, p) ≠ ⊥ := by
      have hmem : (0 : WeakDual ℝ X × ℝ) ∈
          (PointedCone.hull ℝ (epiUnion f_) : Set (WeakDual ℝ X × ℝ)) :=
        (PointedCone.hull ℝ (epiUnion f_)).zero_mem
      exact fenchelConjugate_ne_bot _
        (by rw [erealIndicator_of_mem hmem]; exact EReal.zero_ne_top) _
    rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
    · have hf_eq := fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_neg
        hf.isProper hf.convex_epigraph hf.lowerSemicontinuous a hp_neg
      have hC_eq := fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_neg
        hCind.isProper hCind.convex_epigraph hCind.lowerSemicontinuous a hp_neg
      have hΔ_eq := fenchelConjugate_erealIndicator_pointedCone_hull
        (prodPairing (weakDualPairing ℝ X).flip).flip (epiUnion f_) (a, p)
      rw [hf_eq, hC_eq, hΔ_eq] at hap
      have hf_ntop : f ((-p)⁻¹ • a) ≠ ⊤ := by
        intro htop
        rw [htop, EReal.coe_mul_top_of_pos (neg_pos.2 hp_neg),
          EReal.top_add_of_ne_bot (EReal.add_ne_bot_iff.2 ⟨by
            rw [← hC_eq]; exact hC_ne_bot, by rw [← hΔ_eq]; exact hΔ_ne_bot⟩)] at hap
        exact not_top_lt hap
      have hC_ntop : erealIndicator C ((-p)⁻¹ • a) ≠ ⊤ := by
        intro htop
        rw [htop, EReal.coe_mul_top_of_pos (neg_pos.2 hp_neg),
          EReal.top_add_of_ne_bot (by rw [← hΔ_eq]; exact hΔ_ne_bot),
          EReal.add_top_of_ne_bot (by rw [← hf_eq]; exact hf_ne_bot)] at hap
        exact not_top_lt hap
      have hΔ_ntop : erealIndicator
          (negPolar (prodPairing (weakDualPairing ℝ X).flip).flip (epiUnion f_)) (a, p) ≠ ⊤ := by
        intro htop
        rw [htop, EReal.add_top_of_ne_bot (by rw [← hC_eq]; exact hC_ne_bot),
          EReal.add_top_of_ne_bot (by rw [← hf_eq]; exact hf_ne_bot)] at hap
        exact not_top_lt hap
      have hx_C : (-p)⁻¹ • a ∈ C := by
        by_contra hnot
        exact hC_ntop (erealIndicator_of_notMem hnot)
      have hx_Δ :
          (a, p) ∈ negPolar (prodPairing (weakDualPairing ℝ X).flip).flip (epiUnion f_) := by
        by_contra hnot
        exact hΔ_ntop (erealIndicator_of_notMem hnot)
      rw [negPolar_epiUnion_eq_iInter, mem_iInter] at hx_Δ
      have hx_fi : ∀ i : I, f_ i ((-p)⁻¹ • a) ≤ 0 := fun i ↦ by
        have hi := hx_Δ i
        rw [← sublevel_zero_fenchelConjugate_erealIndicator_eq_negPolar, mem_ofPred_eq,
          fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_neg
            (hf_ i).isProper (hf_ i).convex_epigraph (hf_ i).lowerSemicontinuous a hp_neg] at hi
        exact coe_pos_mul_nonpos_ereal (neg_pos.2 hp_neg) hi
      exact ⟨(-p)⁻¹ • a, mem_solutionSet_iff.2 ⟨hx_C, hx_fi⟩, hf_ntop⟩
    · rw [fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_zero,
        fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_zero,
        fenchelConjugate_erealIndicator_pointedCone_hull] at hap
      have hΔ_zero : erealIndicator
          (negPolar (prodPairing (weakDualPairing ℝ X).flip).flip (epiUnion f_)) (a, (0 : ℝ)) =
          fenchelConjugate (weakDualPairing ℝ X)
            (erealIndicator (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X))) a := by
        rw [fenchelConjugate_erealIndicator_pointedCone_hull]
        by_cases ha : (a, (0 : ℝ)) ∈
            negPolar (prodPairing (weakDualPairing ℝ X).flip).flip (epiUnion f_)
        · rw [erealIndicator_of_mem ha,
            erealIndicator_of_mem ((negPolar_epiUnion_zero_iff f_ a).1 ha)]
        · rw [erealIndicator_of_notMem ha,
            erealIndicator_of_notMem (fun hmem ↦ ha ((negPolar_epiUnion_zero_iff f_ a).2 hmem))]
      rw [hΔ_zero, ← barrierCone_def, ← fenchelConjugate_erealIndicator_add,
        add_comm (barrierCone (weakDualPairing ℝ X).flip C) _,
        ← fenchelConjugate_erealIndicator_add, ← add_assoc] at hap
      have hS_conv : Convex ℝ S :=
        ((convex_setOf_ne_top (convex_epigraph_fenchelConjugate (weakDualPairing ℝ X).flip f)).add
          (PointedCone.convex _)).add (convex_barrierCone _ C)
      rw [← hS_conv.convexHull_eq, closure_convexHull_weakDual_eq_setOf_le, mem_ofPred_eq]
        at haStar_cl
      have hle := haStar_cl a
      change (aStar a : EReal) ≤ fenchelConjugate (weakDualPairing ℝ X) (erealIndicator S) a at hle
      simp only [mul_zero, add_zero] at hap
      exact absurd (hle.trans_lt hap) (lt_irrefl _)
    · rw [fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_pos
          hCind.isProper hCind.convex_epigraph hCind.lowerSemicontinuous a hp_pos,
        EReal.top_add_of_ne_bot hΔ_ne_bot, EReal.add_top_of_ne_bot hf_ne_bot] at hap
      exact absurd hap not_top_lt

end Theorem2

/-! ### Remark 1: Cone union and sum reformulations -/

section Remark1

/-- First identity of Remark 1:
`\mathrm{cone}\,\Omega + \mathrm{barr}\, C = \mathrm{cone}(\Omega \cup \mathrm{barr}\, C)`. -/
theorem rem1_cone_add_barrierCone {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (C : Set X) (f_ : I → X → EReal) :
    (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
        barrierCone (weakDualPairing ℝ X).flip C =
      (PointedCone.hull ℝ (domUnion f_ ∪ barrierCone (weakDualPairing ℝ X).flip C) :
        Set (WeakDual ℝ X)) := by
  let KB : PointedCone ℝ (WeakDual ℝ X) :=
    { carrier := barrierCone (weakDualPairing ℝ X).flip C
      zero_mem' := zero_mem_barrierCone _ C
      add_mem' := fun hp hq ↦ add_mem_barrierCone hp hq
      smul_mem' := fun ⟨r, hr⟩ _ hp ↦ smul_mem_barrierCone hr hp }
  let KΩ : PointedCone ℝ (WeakDual ℝ X) := PointedCone.hull ℝ (domUnion f_)
  have hsum : (PointedCone.hull ℝ (domUnion f_ ∪ (KB : Set (WeakDual ℝ X))) :
      Set (WeakDual ℝ X)) = ((KΩ ⊔ KB : PointedCone ℝ (WeakDual ℝ X)) : Set (WeakDual ℝ X)) := by
    congr 1
    change Submodule.span (Nonneg ℝ) (domUnion f_ ∪ (KB : Set (WeakDual ℝ X))) = KΩ ⊔ KB
    rw [Submodule.span_union, Submodule.span_eq KB]
  rw [show barrierCone (weakDualPairing ℝ X).flip C = (KB : Set (WeakDual ℝ X)) from rfl, hsum]
  ext φ
  rw [Set.mem_add, SetLike.mem_coe, Submodule.mem_sup]
  rfl

/-- Second identity of Remark 1: when `I` is nonempty and `f_i \in \Gamma(X)`,
`\overline{\mathrm{cone}\,\Omega + \mathrm{barr}\, C} =
\overline{\mathrm{cone}}(\Omega + \mathrm{barr}\, C)`. -/
theorem rem1_closure_cone_add_barrierCone {I X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    [Nonempty I] (C : Set X) {f_ : I → X → EReal} (hf_ : ∀ i, IsLscConvexProper (f_ i)) :
    closure ((PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
        barrierCone (weakDualPairing ℝ X).flip C) =
      closure (PointedCone.hull ℝ
        (domUnion f_ + barrierCone (weakDualPairing ℝ X).flip C) : Set (WeakDual ℝ X)) := by
  let K : PointedCone ℝ (WeakDual ℝ X) :=
    PointedCone.hull ℝ (domUnion f_ + barrierCone (weakDualPairing ℝ X).flip C)
  have hsub1 : (PointedCone.hull ℝ (domUnion f_ + barrierCone (weakDualPairing ℝ X).flip C) :
      Set (WeakDual ℝ X)) ⊆
      (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
        barrierCone (weakDualPairing ℝ X).flip C := by
    rw [rem1_cone_add_barrierCone]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ω, hω, b, hb, rfl⟩
    exact (PointedCone.hull ℝ _).add_mem
      (PointedCone.subset_hull (subset_union_left hω))
      (PointedCone.subset_hull (subset_union_right hb))
  have hsub2 : (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
      barrierCone (weakDualPairing ℝ X).flip C ⊆ closure (K : Set (WeakDual ℝ X)) := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    obtain ⟨ω₀, hω₀⟩ := exists_mem_dom_fenchelConjugate_of_lsc (hf_ i₀)
    have hω₀_mem : ω₀ ∈ domUnion f_ := mem_domUnion_iff.2 ⟨i₀, hω₀⟩
    have hΩ_sub : (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) ⊆
        (K : Set (WeakDual ℝ X)) := by
      refine Submodule.span_le.mpr fun ω hω ↦ ?_
      have hadd : ω + 0 ∈ domUnion f_ + barrierCone (weakDualPairing ℝ X).flip C :=
        ⟨ω, hω, 0, zero_mem_barrierCone _ C, rfl⟩
      rw [add_zero] at hadd
      exact PointedCone.subset_hull hadd
    rintro _ ⟨u, hu, b, hb, rfl⟩
    have huK : u ∈ (K : Set (WeakDual ℝ X)) := hΩ_sub hu
    have hseq : ∀ n : ℕ,
        u + (b + ((n + 1 : ℝ)⁻¹) • ω₀) ∈ (K : Set (WeakDual ℝ X)) := fun n ↦ by
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hinv : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.2 hpos.le
      have hmem : ω₀ + (n + 1 : ℝ) • b ∈
          domUnion f_ + barrierCone (weakDualPairing ℝ X).flip C :=
        ⟨ω₀, hω₀_mem, (n + 1 : ℝ) • b, smul_mem_barrierCone hpos.le hb, rfl⟩
      have hsmul : ((n + 1 : ℝ)⁻¹) • (ω₀ + (n + 1 : ℝ) • b) ∈ (K : Set (WeakDual ℝ X)) :=
        PointedCone.smul_mem _ hinv (PointedCone.subset_hull hmem)
      rw [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, add_comm] at hsmul
      exact K.add_mem huK hsmul
    have htend : Tendsto (fun n : ℕ ↦ u + (b + ((n + 1 : ℝ)⁻¹) • ω₀)) atTop (𝓝 (u + b)) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • ω₀) atTop (𝓝 ((0 : ℝ) • ω₀)) :=
        h1.smul_const ω₀
      rw [zero_smul] at h2
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.add h2))
    exact mem_closure_of_tendsto htend (Eventually.of_forall hseq)
  exact Subset.antisymm (closure_minimal hsub2 isClosed_closure) (closure_mono hsub1)

/-- First Remark 1 formulation of Theorem `\ref{thm2}`: replacing `\mathrm{cone}\,\Omega +
\mathrm{barr}\, C` by `\mathrm{cone}(\Omega \cup \mathrm{barr}\, C)`. -/
theorem rem1_union {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCc : Convex ℝ C)
    (hf_ : ∀ i, IsLscConvexProper (f_ i)) (hf : IsLscConvexProper f) :
    solutionSet C f_ ∩ {x : X | f x ≠ ⊤} = ∅ ↔
      closure ({p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} +
        charCone C f_) =
        closure ({φ : WeakDual ℝ X |
            fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
          (PointedCone.hull ℝ (domUnion f_ ∪ barrierCone (weakDualPairing ℝ X).flip C) :
            Set (WeakDual ℝ X))) ×ˢ (univ : Set ℝ) := by
  rw [thm2 hCne hCcl hCc hf_ hf, add_assoc, rem1_cone_add_barrierCone]

/-- Second Remark 1 formulation of Theorem `\ref{thm2}` (for `[Nonempty I]`): replacing
`\mathrm{cone}\,\Omega + \mathrm{barr}\, C` by `\mathrm{cone}(\Omega + \mathrm{barr}\, C)`. -/
theorem rem1_add {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [Nonempty I]
    {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCc : Convex ℝ C)
    (hf_ : ∀ i, IsLscConvexProper (f_ i)) (hf : IsLscConvexProper f) :
    solutionSet C f_ ∩ {x : X | f x ≠ ⊤} = ∅ ↔
      closure ({p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} +
        charCone C f_) =
        closure ({φ : WeakDual ℝ X |
            fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
          (PointedCone.hull ℝ (domUnion f_ + barrierCone (weakDualPairing ℝ X).flip C) :
            Set (WeakDual ℝ X))) ×ˢ (univ : Set ℝ) := by
  have hcl : closure ({φ : WeakDual ℝ X |
        fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
      ((PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
        barrierCone (weakDualPairing ℝ X).flip C)) =
      closure ({φ : WeakDual ℝ X |
        fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
      (PointedCone.hull ℝ (domUnion f_ + barrierCone (weakDualPairing ℝ X).flip C) :
        Set (WeakDual ℝ X))) := by
    rw [← closure_add_closure, rem1_closure_cone_add_barrierCone C hf_, closure_add_closure]
  rw [thm2 hCne hCcl hCc hf_ hf, add_assoc, hcl]

/-- **Remark 1**: cone union and closure identities together with the two
equivalent formulations of Theorem `\ref{thm2}`. -/
theorem rem1 {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [Nonempty I]
    {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCc : Convex ℝ C)
    (hf_ : ∀ i, IsLscConvexProper (f_ i)) (hf : IsLscConvexProper f) :
    ((PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
        barrierCone (weakDualPairing ℝ X).flip C =
      (PointedCone.hull ℝ (domUnion f_ ∪ barrierCone (weakDualPairing ℝ X).flip C) :
        Set (WeakDual ℝ X))) ∧
    (closure ((PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
        barrierCone (weakDualPairing ℝ X).flip C) =
      closure (PointedCone.hull ℝ
        (domUnion f_ + barrierCone (weakDualPairing ℝ X).flip C) : Set (WeakDual ℝ X))) ∧
    (solutionSet C f_ ∩ {x : X | f x ≠ ⊤} = ∅ ↔
      closure ({p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} +
        charCone C f_) =
        closure ({φ : WeakDual ℝ X |
            fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
          (PointedCone.hull ℝ (domUnion f_ ∪ barrierCone (weakDualPairing ℝ X).flip C) :
            Set (WeakDual ℝ X))) ×ˢ (univ : Set ℝ)) ∧
    (solutionSet C f_ ∩ {x : X | f x ≠ ⊤} = ∅ ↔
      closure ({p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} +
        charCone C f_) =
        closure ({φ : WeakDual ℝ X |
            fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
          (PointedCone.hull ℝ (domUnion f_ + barrierCone (weakDualPairing ℝ X).flip C) :
            Set (WeakDual ℝ X))) ×ˢ (univ : Set ℝ)) :=
  ⟨rem1_cone_add_barrierCone C f_, rem1_closure_cone_add_barrierCone C hf_,
    rem1_union hCne hCcl hCc hf_ hf, rem1_add hCne hCcl hCc hf_ hf⟩

end Remark1

end Papers.arxiv_2305_18749

end
end
