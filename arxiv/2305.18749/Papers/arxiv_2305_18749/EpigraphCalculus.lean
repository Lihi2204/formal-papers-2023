module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Dinh, Miguel A. Goberna, M. Volle, "Around a Farkas type Lemma", arXiv:2305.18749 (v1,
2023-05-30), https://arxiv.org/abs/2305.18749v1. Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_18749.Defs

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Epigraph, Characteristic Cone, and Dual Projection Calculus (arXiv:2305.18749v1)

Algebraic, topological, and dual-projection lemmas for epigraphs, the characteristic cone `K`,
the normal cone `N_D(a)`, and perturbed reverse Farkas inequalities in N. Dinh, M. A. Goberna,
and M. Volle, *Around a Farkas type Lemma* (`arXiv:2305.18749v1`).

## Main declarations

* `Papers.arxiv_2305_18749.fst_image_pointedCone_hull`,
  `Papers.arxiv_2305_18749.zero_mem_epigraph_fenchelConjugate_erealIndicator`,
  `Papers.arxiv_2305_18749.add_mem_epigraph_fenchelConjugate_erealIndicator`,
  `Papers.arxiv_2305_18749.smul_mem_epigraph_fenchelConjugate_erealIndicator`: conic and
  projection identities for support-function epigraphs.
* `Papers.arxiv_2305_18749.convex_charCone`, `Papers.arxiv_2305_18749.charCone_eq_add`,
  `Papers.arxiv_2305_18749.epigraph_erealIndicator_add_charCone_eq`,
  `Papers.arxiv_2305_18749.charCone_add_zero_nonneg_eq`: structural and invariance properties
  of the characteristic cone `K`.
* `Papers.arxiv_2305_18749.mem_normalCone_iff`,
  `Papers.arxiv_2305_18749.mem_normalCone_iff_forall_le`,
  `Papers.arxiv_2305_18749.mem_normalCone_iff_fenchelConjugate_eq`: characterizations of the
  normal cone `N_D(a)`.
* `Papers.arxiv_2305_18749.ineq_iff_mem_epigraph_fenchelConjugate_add_erealIndicator`,
  `Papers.arxiv_2305_18749.ineq_zero_iff_mem_epigraph`,
* `Papers.arxiv_2305_18749.pointedCone_hull_epiUnion_eq_of_nonempty`,
  `Papers.arxiv_2305_18749.pointedCone_hull_epiUnion_eq`,
  `Papers.arxiv_2305_18749.pointedCone_hull_epiUnion_eq_finset`,
  `Papers.arxiv_2305_18749.pointedCone_hull_epiUnion_eq_empty_false`,
  `Papers.arxiv_2305_18749.fst_image_epigraph_add_charCone`,
  `Papers.arxiv_2305_18749.closure_epigraph_add_charCone_subset_prod_univ`,
  `Papers.arxiv_2305_18749.negPolar_epiUnion_eq_iInter`,
  `Papers.arxiv_2305_18749.iSup_pos_smul_eq_erealIndicator_inequalitySolutionSet`: Section 2–5
  epigraph, polar, and projection identities.

## Source correspondence

`main.tex` (Sections 2–5):
* Section 2 (lines 1261–1445): `fst_image_pointedCone_hull`,
  `zero_mem_epigraph_fenchelConjugate_erealIndicator`,
  `add_mem_epigraph_fenchelConjugate_erealIndicator`,
  `smul_mem_epigraph_fenchelConjugate_erealIndicator`, `normalCone` characterizations,
  `ineq_iff_mem_epigraph_fenchelConjugate_add_erealIndicator`,
  `ineq_zero_iff_mem_epigraph`, Eq. (2.11) (`charCone_eq_add`), Eq. (2.12)
  (`pointedCone_hull_epiUnion_eq`, `pointedCone_hull_epiUnion_eq_finset`).
* Section 4 (lines 1578–1580, 1840–1885):
  `iSup_pos_smul_eq_erealIndicator_inequalitySolutionSet`, `domUnion_eq_fst_image_epiUnion`,
  `fst_image_epigraph_add_charCone`, Eq. (4.3)
  (`closure_epigraph_add_charCone_subset_prod_univ`), Eq. (4.4)
  (`negPolar_epiUnion_eq_iInter`).
* Section 5 (lines 2110–2115, 2149–2165): `fenchelConjugate_zero_weakDualPairing`,
  `epigraph_fenchelConjugate_zero_weakDualPairing`, `charCone_add_zero_nonneg_eq`,
  `IsOptimalPerturbed.mem_solutionSet`, `IsOptimalPerturbed.isMinOn`.

## Formalization Notes

* Eq. (2.12) (`main.tex`, lines 1430–1436) writes `\mathrm{cone}\,\Delta` as a union over
  nonempty finite subsets `J ∈ \mathcal{J}` of `I`, which fails when `I = \emptyset`
  (`pointedCone_hull_epiUnion_eq_empty_false`). `pointedCone_hull_epiUnion_eq` requires
  `[Nonempty I]`, while `pointedCone_hull_epiUnion_eq_finset` holds for arbitrary `I` by allowing
  empty `J : Finset I`.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_18749

open Filter Set Topology TauCeti
open scoped BigOperators Pointwise

/-! ### Conic projection and support-function epigraph properties -/

section EpigraphAndProjection

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- First-coordinate projection commutes with `PointedCone.hull ℝ`. -/
theorem fst_image_pointedCone_hull (S : Set (E × ℝ)) :
    Prod.fst '' (PointedCone.hull ℝ S : Set (E × ℝ)) =
      (PointedCone.hull ℝ (Prod.fst '' S) : Set E) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    change p.1 ∈ PointedCone.hull ℝ (Prod.fst '' S)
    have hp' : p ∈ (PointedCone.hull ℝ (Prod.fst '' S)).comap (LinearMap.fst ℝ E ℝ) := by
      refine Submodule.span_le.mpr (fun q hq ↦ ?_) hp
      exact PointedCone.subset_hull ⟨q, hq, rfl⟩
    exact hp'
  · have hS : Prod.fst '' S ⊆ ((PointedCone.hull ℝ S).map (LinearMap.fst ℝ E ℝ) : Set E) := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, PointedCone.subset_hull hq, rfl⟩
    have hle : (PointedCone.hull ℝ (Prod.fst '' S) : Set E) ⊆
        ((PointedCone.hull ℝ S).map (LinearMap.fst ℝ E ℝ) : Set E) :=
      Submodule.span_le.mpr hS
    rwa [PointedCone.coe_map] at hle

/-- `(0, 0)` belongs to the real epigraph of `\delta_D^\star`. -/
theorem zero_mem_epigraph_fenchelConjugate_erealIndicator
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (D : Set E) :
    ((0 : F), (0 : ℝ)) ∈
      {p : F × ℝ | fenchelConjugate B (erealIndicator D) p.1 ≤ (p.2 : EReal)} := by
  rw [mem_ofPred_eq, EReal.coe_zero]
  refine fenchelConjugate_le B fun x ↦ ?_
  rw [map_zero, EReal.coe_zero]
  by_cases hx : x ∈ D
  · simp [erealIndicator_of_mem hx]
  · simp [erealIndicator_of_notMem hx]

/-- The real epigraph of `\delta_D^\star` is closed under addition. -/
theorem add_mem_epigraph_fenchelConjugate_erealIndicator
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {D : Set E} {p q : F × ℝ}
    (hp : p ∈ {p : F × ℝ | fenchelConjugate B (erealIndicator D) p.1 ≤ (p.2 : EReal)})
    (hq : q ∈ {p : F × ℝ | fenchelConjugate B (erealIndicator D) p.1 ≤ (p.2 : EReal)}) :
    p + q ∈ {p : F × ℝ | fenchelConjugate B (erealIndicator D) p.1 ≤ (p.2 : EReal)} := by
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, EReal.coe_add] at hp hq ⊢
  refine fenchelConjugate_le B fun x ↦ ?_
  by_cases hx : x ∈ D
  · rw [erealIndicator_of_mem hx, sub_zero, map_add, EReal.coe_add]
    have hx1 := (sub_le_fenchelConjugate B (erealIndicator D) x p.1).trans hp
    have hx2 := (sub_le_fenchelConjugate B (erealIndicator D) x q.1).trans hq
    rw [erealIndicator_of_mem hx, sub_zero] at hx1 hx2
    exact add_le_add hx1 hx2
  · rw [erealIndicator_of_notMem hx, EReal.sub_top]
    exact bot_le

/-- The real epigraph of `\delta_D^\star` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_epigraph_fenchelConjugate_erealIndicator
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {D : Set E} {r : ℝ} (hr : 0 ≤ r) {p : F × ℝ}
    (hp : p ∈ {p : F × ℝ | fenchelConjugate B (erealIndicator D) p.1 ≤ (p.2 : EReal)}) :
    r • p ∈ {p : F × ℝ | fenchelConjugate B (erealIndicator D) p.1 ≤ (p.2 : EReal)} := by
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, EReal.coe_mul] at hp ⊢
  refine fenchelConjugate_le B fun x ↦ ?_
  by_cases hx : x ∈ D
  · rw [erealIndicator_of_mem hx, sub_zero, map_smul, smul_eq_mul, EReal.coe_mul]
    have hx1 := (sub_le_fenchelConjugate B (erealIndicator D) x p.1).trans hp
    rw [erealIndicator_of_mem hx, sub_zero] at hx1
    exact mul_le_mul_of_nonneg_left hx1 (EReal.coe_nonneg.2 hr)
  · rw [erealIndicator_of_notMem hx, EReal.sub_top]
    exact bot_le

end EpigraphAndProjection

/-! ### Characteristic cone, normal cone, and Section 2–5 identities -/

section CharacteristicConeCalculus

variable {I X : Type*}

section WeakDualObjects

variable [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

/-- The characteristic cone `charCone C f_` is convex. -/
theorem convex_charCone (C : Set X) (f_ : I → X → EReal) : Convex ℝ (charCone C f_) := by
  rw [charCone_def]
  exact PointedCone.convex _

/-- `(0, 0)` belongs to `charCone C f_`. -/
theorem zero_mem_charCone (C : Set X) (f_ : I → X → EReal) :
    (0 : WeakDual ℝ X × ℝ) ∈ charCone C f_ := by
  rw [mem_charCone_iff]
  exact (PointedCone.hull ℝ _).zero_mem

/-- `charCone C f_` is closed under addition. -/
theorem add_mem_charCone {C : Set X} {f_ : I → X → EReal} {p q : WeakDual ℝ X × ℝ}
    (hp : p ∈ charCone C f_) (hq : q ∈ charCone C f_) : p + q ∈ charCone C f_ := by
  rw [mem_charCone_iff] at hp hq ⊢
  exact (PointedCone.hull ℝ _).add_mem hp hq

/-- `charCone C f_` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_charCone {C : Set X} {f_ : I → X → EReal} {r : ℝ} (hr : 0 ≤ r)
    {p : WeakDual ℝ X × ℝ} (hp : p ∈ charCone C f_) : r • p ∈ charCone C f_ := by
  rw [mem_charCone_iff] at hp ⊢
  exact PointedCone.smul_mem _ hr hp

/-- Eq. (2.11): `K = \mathrm{epi}\,\delta_C^\star + \mathrm{cone}\,\Delta`. -/
theorem charCone_eq_add (C : Set X) (f_ : I → X → EReal) :
    charCone C f_ =
      {p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)} +
        (PointedCone.hull ℝ (epiUnion f_) : Set (WeakDual ℝ X × ℝ)) := by
  let EC : Set (WeakDual ℝ X × ℝ) := {p : WeakDual ℝ X × ℝ |
    fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)}
  let KC : PointedCone ℝ (WeakDual ℝ X × ℝ) :=
    { carrier := EC
      zero_mem' := zero_mem_epigraph_fenchelConjugate_erealIndicator _ C
      add_mem' := fun hp hq ↦ add_mem_epigraph_fenchelConjugate_erealIndicator hp hq
      smul_mem' := fun ⟨r, hr⟩ _ hp ↦ smul_mem_epigraph_fenchelConjugate_erealIndicator hr hp }
  let KD : PointedCone ℝ (WeakDual ℝ X × ℝ) := PointedCone.hull ℝ (epiUnion f_)
  have hsum : (PointedCone.hull ℝ (EC ∪ epiUnion f_) : Set (WeakDual ℝ X × ℝ)) =
      ((KC ⊔ KD : PointedCone ℝ (WeakDual ℝ X × ℝ)) : Set (WeakDual ℝ X × ℝ)) := by
    congr 1
    change Submodule.span (Nonneg ℝ) (EC ∪ epiUnion f_) = KC ⊔ KD
    rw [Submodule.span_union, show Submodule.span (Nonneg ℝ) EC = KC from Submodule.span_eq KC]
  rw [charCone_def, hsum]
  ext p
  rw [SetLike.mem_coe, Submodule.mem_sup, Set.mem_add]
  rfl

/-- Adding `\mathrm{epi}\,\delta_C^\star` leaves `charCone C f_` invariant:
`\mathrm{epi}\,\delta_C^\star + K = K`. -/
theorem epigraph_erealIndicator_add_charCone_eq (C : Set X) (f_ : I → X → EReal) :
    {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)} +
      charCone C f_ = charCone C f_ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, q, hq, rfl⟩
    have hpK : p ∈ charCone C f_ :=
      mem_charCone_iff.2 (PointedCone.subset_hull (subset_union_left hp))
    exact add_mem_charCone hpK hq
  · intro p hp
    refine ⟨0, zero_mem_epigraph_fenchelConjugate_erealIndicator _ C, p, hp, zero_add p⟩

/-- `charCone C f_` is invariant under adding `{0} × [0, ∞)`:
`K + (\{0_{X^\ast}\} \times \mathbb{R}_+) = K`. -/
theorem charCone_add_zero_nonneg_eq (C : Set X) (f_ : I → X → EReal) :
    charCone C f_ + ({(0 : WeakDual ℝ X)} ×ˢ Ici (0 : ℝ)) = charCone C f_ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, q, hq, rfl⟩
    rcases q with ⟨φ, r⟩
    simp only [mem_prod, mem_singleton_iff, mem_Ici] at hq
    obtain ⟨rfl, hr⟩ := hq
    have hq_epi : ((0 : WeakDual ℝ X), r) ∈ {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)} := by
      have h0 := zero_mem_epigraph_fenchelConjugate_erealIndicator
        (weakDualPairing ℝ X).flip C
      rw [mem_ofPred_eq, EReal.coe_zero] at h0
      exact h0.trans (EReal.coe_nonneg.2 hr)
    exact add_mem_charCone hp
      (mem_charCone_iff.2 (PointedCone.subset_hull (subset_union_left hq_epi)))
  · intro p hp
    exact ⟨p, hp, 0, by simp, add_zero p⟩

/-- `\Omega` is the first-coordinate projection of `\Delta = \mathrm{epiUnion}\, f_`. -/
theorem domUnion_eq_fst_image_epiUnion (f_ : I → X → EReal) :
    domUnion f_ = Prod.fst '' epiUnion f_ := by
  ext φ
  simp only [mem_domUnion_iff, mem_image, mem_epiUnion_iff, Prod.exists]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨φ, (fenchelConjugate (weakDualPairing ℝ X).flip (f_ i) φ).toReal,
      ⟨i, EReal.le_coe_toReal hi⟩, rfl⟩
  · rintro ⟨_, r, ⟨i, hi⟩, rfl⟩
    exact ⟨i, ne_top_of_le_ne_top (EReal.coe_ne_top r) hi⟩

/-- Equivalence characterization of membership in `normalCone`. -/
@[grind =]
theorem mem_normalCone_iff {D : Set X} {a : X} {φ : WeakDual ℝ X} :
    φ ∈ normalCone D a ↔ a ∈ D ∧ ∀ x ∈ D, φ (x - a) ≤ 0 := by
  rw [normalCone_def, mem_subdifferential_iff]
  constructor
  · rintro ⟨_, ha, h⟩
    have ha' : a ∈ D := by_contra fun hnot ↦ ha (erealIndicator_of_notMem hnot)
    refine ⟨ha', fun x hx ↦ ?_⟩
    have hx' := h x
    simpa only [erealIndicator_of_mem ha', erealIndicator_of_mem hx, zero_add,
      weakDualPairing_flip_apply, EReal.coe_nonpos] using hx'
  · rintro ⟨ha, h⟩
    refine ⟨erealIndicator_ne_bot D a, ?_, fun x ↦ ?_⟩
    · rw [erealIndicator_of_mem ha]
      exact EReal.zero_ne_top
    · by_cases hx : x ∈ D
      · simpa only [erealIndicator_of_mem ha, erealIndicator_of_mem hx, zero_add,
          weakDualPairing_flip_apply, EReal.coe_nonpos] using h x hx
      · rw [erealIndicator_of_notMem hx]
        exact le_top

/-- When `a ∈ D`, `φ ∈ N_D(a)` if and only if `φ (x - a) ≤ 0` for all `x ∈ D`. -/
theorem mem_normalCone_iff_forall_le {D : Set X} {a : X} (ha : a ∈ D) {φ : WeakDual ℝ X} :
    φ ∈ normalCone D a ↔ ∀ x ∈ D, φ (x - a) ≤ 0 := by
  simp [mem_normalCone_iff, ha]

/-- Support-function characterization of the normal cone: `φ ∈ N_D(a)` if and only if `a ∈ D`
and `\delta_D^\star(\varphi) = \varphi(a)`. -/
theorem mem_normalCone_iff_fenchelConjugate_eq {D : Set X} {a : X} {φ : WeakDual ℝ X} :
    φ ∈ normalCone D a ↔
      a ∈ D ∧
        fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator D) φ = (φ a : EReal) := by
  rw [normalCone_def, mem_subdifferential_iff_add_fenchelConjugate_eq, weakDualPairing_flip_apply]
  constructor
  · intro h
    have ha : a ∈ D := by
      by_contra ha_not
      rw [erealIndicator_of_notMem ha_not] at h
      rcases eq_or_ne (fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator D) φ) ⊥ with
        hbot | hbot
      · rw [hbot, EReal.add_bot] at h
        exact EReal.coe_ne_bot _ h.symm
      · rw [EReal.top_add_of_ne_bot hbot] at h
        exact EReal.coe_ne_top _ h.symm
    rw [erealIndicator_of_mem ha, zero_add] at h
    exact ⟨ha, h⟩
  · rintro ⟨ha, h⟩
    rw [erealIndicator_of_mem ha, zero_add, h]

/-- An optimal point of `(P_{x^*})` belongs to `solutionSet C f_`. -/
theorem IsOptimalPerturbed.mem_solutionSet {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    {xStar : WeakDual ℝ X} {xBar : X} (h : IsOptimalPerturbed C f_ f xStar xBar) :
    xBar ∈ solutionSet C f_ :=
  (isOptimalPerturbed_iff.1 h).1

/-- An optimal point of `(P_{x^*})` minimizes `x ↦ f x - xStar x` on `solutionSet C f_`. -/
theorem IsOptimalPerturbed.isMinOn {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    {xStar : WeakDual ℝ X} {xBar : X} (h : IsOptimalPerturbed C f_ f xStar xBar) :
    IsMinOn (fun x ↦ f x - (xStar x : EReal)) (solutionSet C f_) xBar :=
  (isOptimalPerturbed_iff.1 h).2

/-- Perturbed reverse Farkas inequality equivalence (Eq. (2.10) for arbitrary `x^*`): when
`f` never takes `⊥`, `(∀ x ∈ A, s ≤ f x - x^* x)` iff
`(x^*, -s) ∈ \mathrm{epi}\,(f + \delta_A)^\star`. -/
theorem ineq_iff_mem_epigraph_fenchelConjugate_add_erealIndicator {C : Set X} {f_ : I → X → EReal}
    {f : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (xStar : WeakDual ℝ X) (s : ℝ) :
    (∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x - (xStar x : EReal)) ↔
      (xStar, -s) ∈ {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip
          (f + erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} := by
  rw [mem_ofPred_eq, fenchelConjugate_le_iff]
  dsimp only
  refine ⟨fun h x ↦ ?_, fun h x hx ↦ ?_⟩
  · by_cases hx : x ∈ solutionSet C f_
    · rw [Pi.add_apply, erealIndicator_of_mem hx, add_zero, weakDualPairing_flip_apply]
      have hx' := h x hx
      induction hfx : f x with
      | bot => exact absurd hfx (hf_bot x)
      | top => simp
      | coe r =>
        rw [hfx, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hx'
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    · rw [Pi.add_apply, erealIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hf_bot x),
        EReal.sub_top]
      exact bot_le
  · have hx' := h x
    rw [Pi.add_apply, erealIndicator_of_mem hx, add_zero, weakDualPairing_flip_apply] at hx'
    induction hfx : f x with
    | bot => exact absurd hfx (hf_bot x)
    | top => simp
    | coe r =>
      rw [hfx, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hx'
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

/-- Eq. (2.10): when `f` never takes `⊥`, `(∀ x ∈ A, s ≤ f x)` iff
`(0_{X^*}, -s) ∈ \mathrm{epi}\,(f + \delta_A)^\star`. -/
theorem ineq_zero_iff_mem_epigraph {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (s : ℝ) :
    (∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x) ↔
      ((0 : WeakDual ℝ X), -s) ∈ {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip
          (f + erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} := by
  have h := ineq_iff_mem_epigraph_fenchelConjugate_add_erealIndicator (C := C) (f_ := f_)
    hf_bot 0 s
  have heq : (∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x - (((0 : WeakDual ℝ X) x : ℝ) : EReal)) ↔
      (∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x) := by
    refine forall₂_congr fun x _ ↦ ?_
    rw [show (0 : WeakDual ℝ X) x = 0 from rfl, EReal.coe_zero, sub_zero]
  exact heq.symm.trans h

/-- Eq. (2.12), finite-sum characterization of `\mathrm{cone}\,\Delta` whenever `\Delta` is
nonempty. -/
theorem pointedCone_hull_epiUnion_eq_of_nonempty {f_ : I → X → EReal}
    (hne : (epiUnion f_).Nonempty) :
    (PointedCone.hull ℝ (epiUnion f_) : Set (WeakDual ℝ X × ℝ)) =
      {p : WeakDual ℝ X × ℝ | ∃ J : Finset I, J.Nonempty ∧
        ∃ (lam : I → ℝ) (q : I → WeakDual ℝ X × ℝ),
          (∀ j ∈ J, 0 ≤ lam j ∧
            fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (q j).1 ≤ ((q j).2 : EReal)) ∧
          p = ∑ j ∈ J, lam j • q j} := by
  classical
  let S : Set (WeakDual ℝ X × ℝ) :=
    {p : WeakDual ℝ X × ℝ | ∃ J : Finset I, J.Nonempty ∧
      ∃ (lam : I → ℝ) (q : I → WeakDual ℝ X × ℝ),
        (∀ j ∈ J, 0 ≤ lam j ∧
          fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (q j).1 ≤ ((q j).2 : EReal)) ∧
        p = ∑ j ∈ J, lam j • q j}
  let K : PointedCone ℝ (WeakDual ℝ X × ℝ) :=
    { carrier := S
      zero_mem' := by
        obtain ⟨p₀, hp₀⟩ := hne
        rw [mem_epiUnion_iff] at hp₀
        obtain ⟨i₀, hi₀⟩ := hp₀
        refine ⟨{i₀}, Finset.singleton_nonempty i₀, fun _ ↦ 0, fun _ ↦ p₀, fun j hj ↦ ?_, by simp⟩
        rw [Finset.mem_singleton] at hj
        subst hj
        exact ⟨le_rfl, hi₀⟩
      add_mem' := by
        rintro _ _ ⟨J₁, hJ₁, lam₁, q₁, h₁, rfl⟩ ⟨J₂, hJ₂, lam₂, q₂, h₂, rfl⟩
        let l₁ : I → ℝ := fun j ↦ if j ∈ J₁ then lam₁ j else 0
        let l₂ : I → ℝ := fun j ↦ if j ∈ J₂ then lam₂ j else 0
        have hl₁_nn : ∀ j, 0 ≤ l₁ j := fun j ↦ by
          by_cases hj : j ∈ J₁
          · simp only [l₁, hj, ↓reduceIte]; exact (h₁ j hj).1
          · simp only [l₁, hj, ↓reduceIte, le_rfl]
        have hl₂_nn : ∀ j, 0 ≤ l₂ j := fun j ↦ by
          by_cases hj : j ∈ J₂
          · simp only [l₂, hj, ↓reduceIte]; exact (h₂ j hj).1
          · simp only [l₂, hj, ↓reduceIte, le_rfl]
        let lam : I → ℝ := fun j ↦ l₁ j + l₂ j
        let q : I → WeakDual ℝ X × ℝ := fun j ↦
          if j ∈ J₁ then
            if j ∈ J₂ then
              if l₁ j + l₂ j = 0 then q₁ j
              else (l₁ j / (l₁ j + l₂ j)) • q₁ j + (l₂ j / (l₁ j + l₂ j)) • q₂ j
            else q₁ j
          else q₂ j
        refine ⟨J₁ ∪ J₂, hJ₁.mono Finset.subset_union_left, lam, q, fun j hj ↦ ?_, ?_⟩
        · refine ⟨add_nonneg (hl₁_nn j) (hl₂_nn j), ?_⟩
          rcases Finset.mem_union.1 hj with hj₁ | hj₂
          · by_cases hj₂ : j ∈ J₂
            · simp only [q, hj₁, hj₂, ↓reduceIte]
              split_ifs with hl0
              · exact (h₁ j hj₁).2
              · have hpos : 0 < l₁ j + l₂ j :=
                  lt_of_le_of_ne (add_nonneg (hl₁_nn j) (hl₂_nn j)) (Ne.symm hl0)
                exact (convex_epigraph_fenchelConjugate (weakDualPairing ℝ X).flip (f_ j))
                  (h₁ j hj₁).2 (h₂ j hj₂).2 (div_nonneg (hl₁_nn j) hpos.le)
                  (div_nonneg (hl₂_nn j) hpos.le) (by rw [← add_div, div_self hpos.ne'])
            · simp only [q, hj₁, hj₂, ↓reduceIte]; exact (h₁ j hj₁).2
          · by_cases hj₁ : j ∈ J₁
            · simp only [q, hj₁, hj₂, ↓reduceIte]
              split_ifs with hl0
              · exact (h₁ j hj₁).2
              · have hpos : 0 < l₁ j + l₂ j :=
                  lt_of_le_of_ne (add_nonneg (hl₁_nn j) (hl₂_nn j)) (Ne.symm hl0)
                exact (convex_epigraph_fenchelConjugate (weakDualPairing ℝ X).flip (f_ j))
                  (h₁ j hj₁).2 (h₂ j hj₂).2 (div_nonneg (hl₁_nn j) hpos.le)
                  (div_nonneg (hl₂_nn j) hpos.le) (by rw [← add_div, div_self hpos.ne'])
            · simp only [q, hj₁, ↓reduceIte]; exact (h₂ j hj₂).2
        · have hterm (j : I) : lam j • q j = l₁ j • q₁ j + l₂ j • q₂ j := by
            by_cases hj₁ : j ∈ J₁ <;> by_cases hj₂ : j ∈ J₂
            · simp only [lam, q, hj₁, hj₂, ↓reduceIte]
              split_ifs with hl0
              · have hl₁0 : l₁ j = 0 := by linarith [hl₁_nn j, hl₂_nn j]
                have hl₂0 : l₂ j = 0 := by linarith [hl₁_nn j, hl₂_nn j]
                simp [hl₁0, hl₂0]
              · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hl0, mul_div_cancel₀ _ hl0]
            · simp only [lam, q, l₂, hj₁, hj₂, ↓reduceIte, add_zero, zero_smul]
            · simp only [lam, q, l₁, hj₁, ↓reduceIte, zero_add, zero_smul]
            · simp only [lam, q, l₁, l₂, hj₁, hj₂, ↓reduceIte, add_zero, zero_smul]
          have hsub1 : (∑ j ∈ J₁, l₁ j • q₁ j) = ∑ j ∈ J₁ ∪ J₂, l₁ j • q₁ j := by
            refine Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ ?_
            simp [l₁, hj]
          have hsub2 : (∑ j ∈ J₂, l₂ j • q₂ j) = ∑ j ∈ J₁ ∪ J₂, l₂ j • q₂ j := by
            refine Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ ?_
            simp [l₂, hj]
          calc
            (∑ j ∈ J₁, lam₁ j • q₁ j) + ∑ j ∈ J₂, lam₂ j • q₂ j
                = (∑ j ∈ J₁, l₁ j • q₁ j) + ∑ j ∈ J₂, l₂ j • q₂ j := by
                  congr 1
                  · exact Finset.sum_congr rfl fun j hj ↦ by simp [l₁, hj]
                  · exact Finset.sum_congr rfl fun j hj ↦ by simp [l₂, hj]
            _ = (∑ j ∈ J₁ ∪ J₂, l₁ j • q₁ j) + ∑ j ∈ J₁ ∪ J₂, l₂ j • q₂ j := by
                  rw [hsub1, hsub2]
            _ = ∑ j ∈ J₁ ∪ J₂, (l₁ j • q₁ j + l₂ j • q₂ j) := Finset.sum_add_distrib.symm
            _ = ∑ j ∈ J₁ ∪ J₂, lam j • q j := Finset.sum_congr rfl fun j _ ↦ (hterm j).symm
      smul_mem' := by
        rintro ⟨c, hc⟩ _ ⟨J, hJ, lam, q, h, rfl⟩
        refine ⟨J, hJ, fun j ↦ c * lam j, q, fun j hj ↦ ⟨mul_nonneg hc (h j hj).1, (h j hj).2⟩, ?_⟩
        rw [← Nonneg.coe_smul, Finset.smul_sum]
        dsimp only
        exact Finset.sum_congr rfl fun j _ ↦ smul_smul c (lam j) (q j) }
  refine Subset.antisymm ?_ ?_
  · have hsub : epiUnion f_ ⊆ (K : Set (WeakDual ℝ X × ℝ)) := fun p hp ↦ by
      rw [mem_epiUnion_iff] at hp
      obtain ⟨i, hi⟩ := hp
      refine ⟨{i}, Finset.singleton_nonempty i, fun _ ↦ 1, fun _ ↦ p, fun j hj ↦ ?_, by simp⟩
      rw [Finset.mem_singleton] at hj
      subst hj
      exact ⟨zero_le_one, hi⟩
    exact Submodule.span_le.mpr hsub
  · rintro _ ⟨J, -, lam, q, h, rfl⟩
    refine (PointedCone.hull ℝ (epiUnion f_)).sum_mem fun j hj ↦ ?_
    exact PointedCone.smul_mem _ (h j hj).1
      (PointedCone.subset_hull (mem_epiUnion_iff.2 ⟨j, (h j hj).2⟩))

private lemma exists_mem_dom_fenchelConjugate {g : X → EReal} (hg : IsLscConvexProper g)
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] :
    ∃ φ : WeakDual ℝ X, fenchelConjugate (weakDualPairing ℝ X).flip g φ ≠ ⊤ := by
  by_contra h
  push Not at h
  obtain ⟨hg_prop, hg_conv, hg_lsc⟩ := isLscConvexProper_iff.1 hg
  have hrec := recessionFun_eq_sSup_weakDual hg_prop hg_conv hg_lsc (0 : X)
  have hemp : {φ : WeakDual ℝ X |
      fenchelConjugate (weakDualPairing ℝ X).flip g φ ≠ ⊤} = ∅ := by
    ext φ; simp [h φ]
  rw [hemp, image_empty, sSup_empty, recessionFun_zero hg_prop] at hrec
  exact EReal.zero_ne_bot hrec

/-- Eq. (2.12): when `I` is nonempty and `f_i ∈ \Gamma(X)` for all `i ∈ I`,
`\mathrm{cone}\,\Delta` consists of all finite nonnegative combinations of elements of
`\mathrm{epi}\, f_j^\star`. -/
theorem pointedCone_hull_epiUnion_eq [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [Nonempty I] {f_ : I → X → EReal}
    (hf : ∀ i : I, IsLscConvexProper (f_ i)) :
    (PointedCone.hull ℝ (epiUnion f_) : Set (WeakDual ℝ X × ℝ)) =
      {p : WeakDual ℝ X × ℝ | ∃ J : Finset I, J.Nonempty ∧
        ∃ (lam : I → ℝ) (q : I → WeakDual ℝ X × ℝ),
          (∀ j ∈ J, 0 ≤ lam j ∧
            fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (q j).1 ≤ ((q j).2 : EReal)) ∧
          p = ∑ j ∈ J, lam j • q j} := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨φ₀, hφ₀⟩ := exists_mem_dom_fenchelConjugate (hf i₀)
  refine pointedCone_hull_epiUnion_eq_of_nonempty ?_
  exact ⟨(φ₀, (fenchelConjugate (weakDualPairing ℝ X).flip (f_ i₀) φ₀).toReal),
    mem_epiUnion_iff.2 ⟨i₀, EReal.le_coe_toReal hφ₀⟩⟩

/-- Variant of Eq. (2.12) (`pointedCone_hull_epiUnion_eq`) without `[Nonempty I]`, allowing the
finite index subset `J : Finset I` to be empty. -/
theorem pointedCone_hull_epiUnion_eq_finset [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {f_ : I → X → EReal}
    (hf : ∀ i : I, IsLscConvexProper (f_ i)) :
    (PointedCone.hull ℝ (epiUnion f_) : Set (WeakDual ℝ X × ℝ)) =
      {p : WeakDual ℝ X × ℝ | ∃ J : Finset I,
        ∃ (lam : I → ℝ) (q : I → WeakDual ℝ X × ℝ),
          (∀ j ∈ J, 0 ≤ lam j ∧
            fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (q j).1 ≤ ((q j).2 : EReal)) ∧
          p = ∑ j ∈ J, lam j • q j} := by
  by_cases hI : Nonempty I
  · rw [pointedCone_hull_epiUnion_eq hf]
    ext p
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨J, -, lam, q, hq, rfl⟩
      exact ⟨J, lam, q, hq, rfl⟩
    · rintro ⟨J, lam, q, hq, rfl⟩
      rcases J.eq_empty_or_nonempty with rfl | hJ
      · obtain ⟨i₀⟩ := hI
        obtain ⟨φ₀, hφ₀⟩ := exists_mem_dom_fenchelConjugate (hf i₀)
        refine ⟨{i₀}, Finset.singleton_nonempty i₀, fun _ ↦ 0,
          fun _ ↦ (φ₀, (fenchelConjugate (weakDualPairing ℝ X).flip (f_ i₀) φ₀).toReal),
          fun j hj ↦ ?_, by simp⟩
        simp only [Finset.mem_singleton] at hj
        subst hj
        exact ⟨le_rfl, EReal.le_coe_toReal hφ₀⟩
      · exact ⟨J, hJ, lam, q, hq, rfl⟩
  · have hEmpty : IsEmpty I := not_nonempty_iff.1 hI
    have hepi_empty : epiUnion f_ = ∅ := by
      ext p; simp only [mem_epiUnion_iff, mem_empty_iff_false, iff_false]
      rintro ⟨i, -⟩; exact hEmpty.elim i
    have hhull_bot : PointedCone.hull ℝ (epiUnion f_) = ⊥ := by
      rw [hepi_empty]; exact eq_bot_iff.2 (Submodule.span_le.2 (empty_subset _))
    rw [hhull_bot, Submodule.bot_coe]
    ext p
    simp only [mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨∅, fun _ ↦ 0, fun j ↦ hEmpty.elim j,
        fun j hj ↦ (Finset.notMem_empty j hj).elim, by simp⟩
    · rintro ⟨J, _, _, -, rfl⟩
      rw [Finset.eq_empty_of_isEmpty J, Finset.sum_empty]

/-- Counterexample to Eq. (2.12) (`pointedCone_hull_epiUnion_eq`) when `I` is empty:
`\mathrm{cone}\,\Delta = \{0\}`, whereas the union over nonempty finite subsets `J ∈ \mathcal{J}`
is empty. -/
theorem pointedCone_hull_epiUnion_eq_empty_false :
    ¬ ∀ (I : Type) (f_ : I → ℝ → EReal),
      (∀ i : I, IsLscConvexProper (f_ i)) →
        (PointedCone.hull ℝ (epiUnion f_) : Set (WeakDual ℝ ℝ × ℝ)) =
          {p : WeakDual ℝ ℝ × ℝ | ∃ J : Finset I, J.Nonempty ∧
            ∃ (lam : I → ℝ) (q : I → WeakDual ℝ ℝ × ℝ),
              (∀ j ∈ J, 0 ≤ lam j ∧
                fenchelConjugate (weakDualPairing ℝ ℝ).flip (f_ j) (q j).1 ≤ ((q j).2 : EReal)) ∧
              p = ∑ j ∈ J, lam j • q j} := by
  intro hall
  have heq := hall Empty Empty.elim fun i ↦ i.elim
  have h0 : (0 : WeakDual ℝ ℝ × ℝ) ∈
      (PointedCone.hull ℝ (epiUnion (Empty.elim : Empty → ℝ → EReal)) :
        Set (WeakDual ℝ ℝ × ℝ)) :=
    (PointedCone.hull ℝ _).zero_mem
  rw [heq, mem_ofPred_eq] at h0
  rcases h0 with ⟨J, ⟨j, -⟩, -⟩
  exact j.elim

private lemma fst_image_add {E' : Type*} [Add E'] (S T : Set (E' × ℝ)) :
    Prod.fst '' (S + T) = (Prod.fst '' S) + (Prod.fst '' T) := by
  ext x
  simp only [mem_image, Set.mem_add, Prod.exists]
  constructor
  · rintro ⟨_, r, ⟨x₁, r₁, h₁, x₂, r₂, h₂, hsum⟩, rfl⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hsum
    exact ⟨x₁, ⟨x₁, r₁, h₁, rfl⟩, x₂, ⟨x₂, r₂, h₂, rfl⟩, hsum.1⟩
  · rintro ⟨x₁, ⟨y₁, r₁, h₁, hy₁⟩, x₂, ⟨y₂, r₂, h₂, hy₂⟩, rfl⟩
    subst hy₁ hy₂
    exact ⟨y₁ + y₂, r₁ + r₂, ⟨y₁, r₁, h₁, y₂, r₂, h₂, rfl⟩, rfl⟩

private lemma fst_image_epigraph_fenchelConjugate (g : X → EReal) :
    Prod.fst '' {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip g p.1 ≤ (p.2 : EReal)} =
      {φ : WeakDual ℝ X | fenchelConjugate (weakDualPairing ℝ X).flip g φ ≠ ⊤} := by
  ext φ
  simp only [mem_image, mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨_, r, hle, rfl⟩
    exact ne_top_of_le_ne_top (EReal.coe_ne_top r) hle
  · intro hφ
    exact ⟨φ, (fenchelConjugate (weakDualPairing ℝ X).flip g φ).toReal,
      EReal.le_coe_toReal hφ, rfl⟩

/-- First-coordinate projection of `\mathrm{epi}\, f^\star + K`:
`L(\mathrm{epi}\, f^\star + K) = \mathrm{dom}\, f^\star + \mathrm{cone}\,\Omega +
\mathrm{barr}\, C`. -/
theorem fst_image_epigraph_add_charCone (C : Set X) (f_ : I → X → EReal) (f : X → EReal) :
    Prod.fst ''
        ({p : WeakDual ℝ X × ℝ |
            fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} +
          charCone C f_) =
      {φ : WeakDual ℝ X | fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
        (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
          barrierCone (weakDualPairing ℝ X).flip C := by
  rw [charCone_eq_add, fst_image_add, fst_image_add, fst_image_epigraph_fenchelConjugate f,
    fst_image_epigraph_fenchelConjugate (erealIndicator C), fst_image_pointedCone_hull,
    ← domUnion_eq_fst_image_epiUnion, ← barrierCone_def,
    add_comm (barrierCone (weakDualPairing ℝ X).flip C) _, ← add_assoc]

/-- Eq. (4.3): `closure (\mathrm{epi}\, f^\star + K) ⊆ closure (\mathrm{dom}\, f^\star +
\mathrm{cone}\,\Omega + \mathrm{barr}\, C) × ℝ`. -/
theorem closure_epigraph_add_charCone_subset_prod_univ (C : Set X) (f_ : I → X → EReal)
    (f : X → EReal) :
    closure ({p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_) ⊆
      closure ({φ : WeakDual ℝ X | fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
        (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
          barrierCone (weakDualPairing ℝ X).flip C) ×ˢ (univ : Set ℝ) := by
  have hsub : {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_ ⊆
      (Prod.fst '' ({p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} +
        charCone C f_)) ×ˢ (univ : Set ℝ) := by
    intro p hp
    exact ⟨⟨p, hp, rfl⟩, trivial⟩
  rw [fst_image_epigraph_add_charCone] at hsub
  simpa [closure_prod_eq, closure_univ] using closure_mono hsub

/-- Eq. (4.4): `\Delta^- = \bigcap_{i \in I} (\mathrm{epi}\, f_i^\star)^-` in `X × ℝ`. -/
theorem negPolar_epiUnion_eq_iInter (f_ : I → X → EReal) :
    negPolar (prodPairing (weakDualPairing ℝ X).flip).flip (epiUnion f_) =
      ⋂ i : I, negPolar (prodPairing (weakDualPairing ℝ X).flip).flip
        {p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip (f_ i) p.1 ≤ (p.2 : EReal)} := by
  ext y
  simp only [mem_negPolar_iff, epiUnion_def, mem_iUnion, exists_imp, mem_iInter]
  exact forall_comm

/-- Conjugate of the zero functional in `WeakDual ℝ X` is `\delta_{\{0\}}`. -/
theorem fenchelConjugate_zero_weakDualPairing (φ : WeakDual ℝ X) :
    fenchelConjugate (weakDualPairing ℝ X).flip (0 : X → EReal) φ =
      erealIndicator {(0 : WeakDual ℝ X)} φ := by
  by_cases hφ : φ = 0
  · subst hφ
    rw [erealIndicator_of_mem (mem_singleton 0)]
    refine le_antisymm (fenchelConjugate_le _ fun x ↦ by simp) ?_
    have h0 := sub_le_fenchelConjugate (weakDualPairing ℝ X).flip (0 : X → EReal) 0 0
    simpa using h0
  · rw [erealIndicator_of_notMem (by simpa using hφ)]
    have hne : ∃ x₀ : X, φ x₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hφ (DFunLike.ext φ 0 h0)
    obtain ⟨x₀, hx₀⟩ := hne
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)
    set t : ℝ := (z + 1) / φ x₀
    have hsub := sub_le_fenchelConjugate (weakDualPairing ℝ X).flip (0 : X → EReal) (t • x₀) φ
    simp only [Pi.zero_apply, sub_zero, map_smul, LinearMap.smul_apply, weakDualPairing_flip_apply,
      smul_eq_mul] at hsub
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
    rw [show t * φ x₀ = z + 1 from div_mul_cancel₀ (z + 1) hx₀]
    linarith

/-- Real epigraph of `0^\star` in `WeakDual ℝ X × ℝ` is `\{0\} × [0, ∞)`. -/
theorem epigraph_fenchelConjugate_zero_weakDualPairing :
    {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip (0 : X → EReal) p.1 ≤ (p.2 : EReal)} =
      {(0 : WeakDual ℝ X)} ×ˢ Ici (0 : ℝ) := by
  ext ⟨φ, r⟩
  simp only [mem_ofPred_eq, fenchelConjugate_zero_weakDualPairing, mem_prod, mem_singleton_iff,
    mem_Ici]
  by_cases hφ : φ = 0
  · subst hφ
    simp [EReal.coe_nonneg]
  · simp [hφ]

end WeakDualObjects

/-- Helper for Lemma 1: for `[Nonempty I]` and `∀ i, f_i x ≠ ⊥`,
`\sup_{i ∈ I, t > 0} t f_i(x) = \delta_B(x)`. -/
theorem iSup_pos_smul_eq_erealIndicator_inequalitySolutionSet [Nonempty I]
    {f_ : I → X → EReal} {x : X} (hf_bot : ∀ i : I, f_ i x ≠ ⊥) :
    (⨆ p : I × {t : ℝ // 0 < t}, ((p.2.1 : EReal) * f_ p.1 x)) =
      erealIndicator (inequalitySolutionSet f_) x := by
  by_cases hx : x ∈ inequalitySolutionSet f_
  · rw [erealIndicator_of_mem hx]
    rw [mem_inequalitySolutionSet_iff] at hx
    refine le_antisymm (iSup_le fun ⟨i, ⟨t, ht⟩⟩ ↦ ?_) ?_
    · exact EReal.mul_nonpos_iff.2 (.inl ⟨EReal.coe_nonneg.2 ht.le, hx i⟩)
    · refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
      have hz_neg : z < 0 := EReal.coe_neg'.1 hz
      obtain ⟨i₀⟩ := ‹Nonempty I›
      have hi₀_top : f_ i₀ x ≠ ⊤ := ne_top_of_le_ne_top EReal.zero_ne_top (hx i₀)
      set r : ℝ := (f_ i₀ x).toReal
      have hr_nonpos : r ≤ 0 := by
        have h := hx i₀
        rwa [← EReal.coe_toReal hi₀_top (hf_bot i₀), EReal.coe_nonpos] at h
      have hden : r - 1 < 0 := by linarith
      set t : ℝ := (z / 2) / (r - 1)
      have ht_pos : 0 < t := div_pos_of_neg_of_neg (by linarith) hden
      have hle := le_iSup (fun p : I × {s : ℝ // 0 < s} ↦ ((p.2.1 : EReal) * f_ p.1 x))
        (i₀, ⟨t, ht_pos⟩)
      dsimp only at hle
      refine le_trans ?_ hle
      rw [← EReal.coe_toReal hi₀_top (hf_bot i₀), ← EReal.coe_mul, EReal.coe_le_coe_iff]
      have hmul : t * (r - 1) = z / 2 := div_mul_cancel₀ (z / 2) hden.ne
      have hlt : t * (r - 1) < t * r := mul_lt_mul_of_pos_left (by linarith) ht_pos
      linarith
  · rw [erealIndicator_of_notMem hx]
    rw [mem_inequalitySolutionSet_iff] at hx
    push Not at hx
    obtain ⟨i, hi_pos⟩ := hx
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)
    rcases eq_or_ne (f_ i x) ⊤ with htop | htop
    · have hle := le_iSup (fun p : I × {s : ℝ // 0 < s} ↦ ((p.2.1 : EReal) * f_ p.1 x))
        (i, ⟨1, zero_lt_one⟩)
      rw [htop, EReal.coe_one, one_mul] at hle
      exact le_top.trans hle
    · set r : ℝ := (f_ i x).toReal
      have hr_pos : 0 < r := by
        rw [← EReal.coe_toReal htop (hf_bot i), EReal.coe_pos] at hi_pos
        exact hi_pos
      set t : ℝ := max 1 ((z + 1) / r)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hle := le_iSup (fun p : I × {s : ℝ // 0 < s} ↦ ((p.2.1 : EReal) * f_ p.1 x))
        (i, ⟨t, ht_pos⟩)
      dsimp only at hle
      refine le_trans ?_ hle
      rw [← EReal.coe_toReal htop (hf_bot i), ← EReal.coe_mul, EReal.coe_le_coe_iff]
      have hmul := (div_le_iff₀ hr_pos).1 (le_max_right (1 : ℝ) ((z + 1) / r))
      linarith

end CharacteristicConeCalculus

end Papers.arxiv_2305_18749

end
end
