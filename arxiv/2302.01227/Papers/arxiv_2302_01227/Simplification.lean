module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01227.Defs
public import Papers.arxiv_2302_01227.CutReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators

/-!
# Graph Simplification by Component Condensation (Section 6.2)

Formalizes graph simplification by cut-vertex condensation (`arXiv:2302.01227v1`, Section 6.2,
, lines 668–688):

1. **Bridge simplification (`SimplifiedBridgeHom`, `simplifiedBridgeCap`)**: replacing arrows in
   `T₂ ∪ {v}` across a cut vertex `v ∈ T₁` (`k ∈ T₁`, `v ≠ k`) with bridge arrows `t ⟶ v` of
   capacity `maxFlowVal cap t v` and `v ⟶ t` of capacity `maxFlowVal cap v t` preserves
   `weightedAllPairsVitality`, `allPairsVitality`, and `vitalityEffect` over any `S ⊆ T₁`.
2. **Component condensation (`weightedAllPairsVitality_condense_eq`,
   `weightedAllPairsVitality_condense_component_eq`,
   `weightedAllPairsVitality_condense_deleteVertsCap`)**: collapsing vertices in `T₂` sharing
   `(maxFlowVal cap t v, maxFlowVal cap v t)` into weighted representatives (`condenseWeightSum w`
   or `condenseWeight`) preserves `weightedAllPairsVitality`, both without deletions and under
   deletion of any `S ⊆ T₁` (including `v ∈ S` or `k ∈ S`).

## Main declarations

- **Bridge simplification**: `IsComponentBridgeCut`, `SimplifiedBridgeHom`,
  `simplifiedBridgeHom_isComponentBridgeCut`, `simplifiedBridgeCap`, `simplifiedBridgeCap_nonneg`,
  `weightedAllPairsVitality_simplifiedBridgeCap_deleteVertsCap`,
  `allPairsVitality_simplifiedBridgeCap_deleteVertsCap`,
  `vitalityEffect_simplifiedBridgeCap_deleteVertsCap`.
- **Component condensation**: `weightedAllPairsVitality_condense_eq`,
  `weightedAllPairsVitality_deleteVertsCap_of_mem`, `CondensedVert`, `condenseProj`,
  `condenseWeight`, `condenseWeightSum`, `condenseWeight_eq_condenseWeightSum`,
  `condensedBridgeHom_isComponentBridgeCut`, `condensedBridgeCap`, `condensedBridgeCap_nonneg`,
  `maxFlowVal_condensed_left_eq`, `maxFlowVal_condensed_toCut`, `maxFlowVal_condensed_fromCut`,
  `weightedAllPairsVitality_condense_component_eq`,
  `weightedAllPairsVitality_condense_deleteVertsCap`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Section 6.2,
  , lines 668–688).

## Formalization Notes

None in Section 6.2.
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset

universe u v w

/-! ### 1. Bridge Simplification Across a Cut Vertex -/

section BridgeSimplification

variable {V : Type u} {Q : V → V → Type v}

private lemma IsCutVertexSeparation.symm {v : V} {G₁ G₂ : Set V}
    (h : IsCutVertexSeparation Q v G₁ G₂) : IsCutVertexSeparation Q v G₂ G₁ where
  union_eq := Set.union_comm G₂ G₁ ▸ h.union_eq
  disjoint := h.disjoint.symm
  no_arrow_left_right := h.no_arrow_right_left
  no_arrow_right_left := h.no_arrow_left_right

/-- `v ∈ T₁` is a cut vertex separating `T₁` from `T₂` in `Q`: `T₁` and `T₂` partition `V` and
no directed arrows cross between `T₁ \ {v}` and `T₂` in either direction. -/
structure IsComponentBridgeCut (Q : V → V → Type v) (v : V) (T₁ T₂ : Set V) : Prop where
  mem_cut : v ∈ T₁
  union_eq : T₁ ∪ T₂ = Set.univ
  disjoint : Disjoint T₁ T₂
  no_arrow_left_right : ∀ x ∈ T₁, x ≠ v → ∀ y ∈ T₂, IsEmpty (Q x y)
  no_arrow_right_left : ∀ x ∈ T₂, ∀ y ∈ T₁, y ≠ v → IsEmpty (Q x y)

theorem IsComponentBridgeCut.notMem_right {v : V} {T₁ T₂ : Set V}
    (h : IsComponentBridgeCut Q v T₁ T₂) : v ∉ T₂ :=
  Set.disjoint_left.mp h.disjoint h.mem_cut

theorem IsComponentBridgeCut.mem_cases {v : V} {T₁ T₂ : Set V}
    (h : IsComponentBridgeCut Q v T₁ T₂) (x : V) :
    x ∈ T₁ ∨ x ∈ T₂ :=
  (Set.mem_union x T₁ T₂).mp (h.union_eq.symm ▸ Set.mem_univ x)

theorem IsComponentBridgeCut.toCutVertexSeparation {v : V} {T₁ T₂ : Set V}
    (h : IsComponentBridgeCut Q v T₁ T₂) :
    IsCutVertexSeparation Q v (T₁ \ {v}) T₂ where
  union_eq := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff]
    rcases h.mem_cases x with hx1 | hx2
    · by_cases hxv : x = v <;> simp [hx1, hxv, h.notMem_right]
    · have hxv : x ≠ v := fun hEq ↦ h.notMem_right (hEq ▸ hx2)
      simp [hx2, hxv]
  disjoint := h.disjoint.mono_left Set.sdiff_subset
  no_arrow_left_right := fun x hx y hy ↦ h.no_arrow_left_right x hx.1 hx.2 y hy
  no_arrow_right_left := fun x hx y hy ↦ h.no_arrow_right_left x hx y hy.1 hy.2

/-- Arrow family of the bridge-simplified network (`arXiv:2302.01227v1`, Section 6.2): arrows
with both endpoints outside `T₂` (and not both equal to `v`) are inherited from `Q`, while all
arrows in `T₂ ∪ {v}` are replaced by single bridge arrows `t ⟶ v` and `v ⟶ t` for `t ∈ T₂`. -/
inductive SimplifiedBridgeHom {V : Type u} (Q : V → V → Type v) (v : V) (T₂ : Set V) :
    V → V → Type (max u v)
  | orig {x y : V} (hx : x ∉ T₂) (hy : y ∉ T₂) (hvv : ¬ (x = v ∧ y = v)) (e : Q x y) :
      SimplifiedBridgeHom Q v T₂ x y
  | toCut {t : V} (ht : t ∈ T₂) :
      SimplifiedBridgeHom Q v T₂ t v
  | fromCut {t : V} (ht : t ∈ T₂) :
      SimplifiedBridgeHom Q v T₂ v t

/-- Finite instance on `SimplifiedBridgeHom Q v T₂ x y` induced from `Q x y`. -/
noncomputable scoped instance instFintypeSimplifiedBridgeHom [∀ x y, Fintype (Q x y)]
    (v : V) (T₂ : Set V) (x y : V) :
    Fintype (SimplifiedBridgeHom Q v T₂ x y) := by
  classical
  refine Fintype.ofEquiv
    ((PLift (x ∉ T₂ ∧ y ∉ T₂ ∧ ¬ (x = v ∧ y = v)) × Q x y) ⊕
      (PLift (x ∈ T₂ ∧ y = v) ⊕ PLift (x = v ∧ y ∈ T₂)))
    { toFun := fun
        | .inl ⟨⟨hx, hy, hvv⟩, e⟩ => .orig hx hy hvv e
        | .inr (.inl ⟨ht, hy⟩) => hy ▸ .toCut ht
        | .inr (.inr ⟨hx, ht⟩) => hx ▸ .fromCut ht
      invFun := fun
        | .orig hx hy hvv e => .inl ⟨⟨hx, hy, hvv⟩, e⟩
        | .toCut ht => .inr (.inl ⟨ht, rfl⟩)
        | .fromCut ht => .inr (.inr ⟨rfl, ht⟩)
      left_inv := fun
        | .inl ⟨⟨_, _, _⟩, _⟩ => rfl
        | .inr (.inl ⟨_, hy⟩) => by subst hy; rfl
        | .inr (.inr ⟨hx, _⟩) => by subst hx; rfl
      right_inv := fun e ↦ by cases e <;> rfl }

theorem simplifiedBridgeHom_isComponentBridgeCut {v : V} {T₁ T₂ : Set V}
    (hCut : IsComponentBridgeCut Q v T₁ T₂) :
    IsComponentBridgeCut (SimplifiedBridgeHom Q v T₂) v T₁ T₂ where
  mem_cut := hCut.mem_cut
  union_eq := hCut.union_eq
  disjoint := hCut.disjoint
  no_arrow_left_right := fun x _ hxv y hy ↦ ⟨fun e ↦ by
    cases e with
    | orig _ hy' _ _ => exact hy' hy
    | toCut _ => exact hCut.notMem_right hy
    | fromCut _ => exact hxv rfl⟩
  no_arrow_right_left := fun x hx y _ hyv ↦ ⟨fun e ↦ by
    cases e with
    | orig hx' _ _ _ => exact hx' hx
    | toCut _ => exact hyv rfl
    | fromCut _ => exact hCut.notMem_right hx⟩

private def origBridgeArcEquiv {v : V} {T₂ : Set V} {x y : V}
    (hx2 : x ∉ T₂) (hy2 : y ∉ T₂) (hvv : ¬ (x = v ∧ y = v)) :
    Q x y ≃ SimplifiedBridgeHom Q v T₂ x y where
  toFun := .orig hx2 hy2 hvv
  invFun := fun
    | .orig _ _ _ e₀ => e₀
    | .toCut ht => False.elim (hx2 ht)
    | .fromCut ht => False.elim (hy2 ht)
  left_inv _ := rfl
  right_inv e := by
    cases e with
    | orig _ _ _ _ => rfl
    | toCut ht => exact False.elim (hx2 ht)
    | fromCut ht => exact False.elim (hy2 ht)

variable {K : Type w} [Fintype V] [∀ x y, Fintype (Q x y)]
  [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Capacity assignment on `SimplifiedBridgeHom Q v T₂` (`arXiv:2302.01227v1`, Section 6.2):
inherited `T₁`-arrows keep `cap e`, bridge arrows `t ⟶ v` receive `maxFlowVal cap t v`, and
bridge arrows `v ⟶ t` receive `maxFlowVal cap v t`. -/
noncomputable def simplifiedBridgeCap (cap : Assignment Q K) (v : V) (T₂ : Set V) :
    Assignment (SimplifiedBridgeHom Q v T₂) K :=
  fun x y e ↦ match e with
  | .orig _ _ _ e₀ => cap e₀
  | .toCut _ => maxFlowVal cap x v
  | .fromCut _ => maxFlowVal cap v y

omit [IsOrderedAddMonoid K] in
@[simp]
theorem simplifiedBridgeCap_orig (cap : Assignment Q K) (v : V) (T₂ : Set V)
    {x y : V} (hx : x ∉ T₂) (hy : y ∉ T₂) (hvv : ¬ (x = v ∧ y = v)) (e₀ : Q x y) :
    simplifiedBridgeCap cap v T₂ (SimplifiedBridgeHom.orig hx hy hvv e₀) = cap e₀ := by rfl

omit [IsOrderedAddMonoid K] in
@[simp]
theorem simplifiedBridgeCap_toCut (cap : Assignment Q K) (v : V) (T₂ : Set V)
    {t : V} (ht : t ∈ T₂) :
    simplifiedBridgeCap cap v T₂ (SimplifiedBridgeHom.toCut (Q := Q) (v := v) ht) =
      maxFlowVal cap t v := by rfl

omit [IsOrderedAddMonoid K] in
@[simp]
theorem simplifiedBridgeCap_fromCut (cap : Assignment Q K) (v : V) (T₂ : Set V)
    {t : V} (ht : t ∈ T₂) :
    simplifiedBridgeCap cap v T₂ (SimplifiedBridgeHom.fromCut (Q := Q) (v := v) ht) =
      maxFlowVal cap v t := by rfl

omit [IsOrderedAddMonoid K] in
theorem simplifiedBridgeCap_nonneg {cap : Assignment Q K} (hcap : 0 ≤ cap) (v : V) (T₂ : Set V) :
    0 ≤ simplifiedBridgeCap cap v T₂ := by
  intro x y e
  cases e with
  | orig _ _ _ e => exact hcap x y e
  | toCut _ => exact maxFlowVal_nonneg cap x v
  | fromCut _ => exact maxFlowVal_nonneg cap v y

private lemma exists_monochromatic_cut_eq_maxFlowVal [DecidableEq V] {R : V → V → Type*}
    [∀ x y, Fintype (R x y)] {d : Assignment R K} (hd : 0 ≤ d)
    {v : V} {T₁ T₂ : Set V} (hR : IsComponentBridgeCut R v T₁ T₂)
    {s t : V} (hst : s ≠ t) (hs : s ∈ T₁) (ht : t ∈ T₁) :
    ∃ C : Finset V, s ∈ C ∧ t ∉ C ∧
      (∀ u ∈ T₂, u ∈ C ↔ v ∈ C) ∧ maxFlowVal d s t = arrowSum d C Cᶜ := by
  classical
  obtain ⟨C, hsC, htC, hC⟩ := exists_cut_arrowSum_eq_maxFlowVal hst hd
  let B : Finset V := univ.filter (· ∈ T₂)
  let C' : Finset V := if v ∈ C then C ∪ B else C \ B
  have hMemB : ∀ u : V, u ∈ B ↔ u ∈ T₂ := fun u ↦ by simp [B]
  have hsC' : s ∈ C' := by
    dsimp only [C']; split_ifs <;> simp [hsC, hMemB, Set.disjoint_left.mp hR.disjoint hs]
  have htC' : t ∉ C' := by
    dsimp only [C']; split_ifs <;> simp [htC, hMemB, Set.disjoint_left.mp hR.disjoint ht]
  have hMono : ∀ u ∈ T₂, u ∈ C' ↔ v ∈ C' := fun u hu ↦ by
    dsimp only [C']; split_ifs with hvC <;> simp [(hMemB u).mpr hu, hMemB v, hR.notMem_right, hvC]
  have hCutLe : arrowSum d C' C'ᶜ ≤ arrowSum d C Cᶜ := by
    rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
    refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun e _ ↦ ?_
    split_ifs with hxy' hxy
    · exact le_rfl
    · exfalso; apply hxy
      have hxNotB : x ∉ B := fun hxB ↦ by
        have hx2 := (hMemB x).mp hxB; have hvC' : v ∈ C' := (hMono x hx2).mp hxy'.1
        have hyNot2 : y ∉ T₂ := fun hy2 ↦ mem_compl.mp hxy'.2 ((hMono y hy2).mpr hvC')
        have hyv : y ≠ v := fun hyv ↦ mem_compl.mp hxy'.2 (hyv ▸ hvC')
        exact (hR.no_arrow_right_left x hx2 y ((hR.mem_cases y).resolve_right hyNot2) hyv).false e
      have hyNotB : y ∉ B := fun hyB ↦ by
        have hy2 := (hMemB y).mp hyB
        have hvNotC' : v ∉ C' := fun hvC' ↦ mem_compl.mp hxy'.2 ((hMono y hy2).mpr hvC')
        have hxNot2 : x ∉ T₂ := fun hx2 ↦ hvNotC' ((hMono x hx2).mp hxy'.1)
        have hxv : x ≠ v := fun hxv ↦ hvNotC' (hxv ▸ hxy'.1)
        exact (hR.no_arrow_left_right x ((hR.mem_cases x).resolve_right hxNot2) hxv y hy2).false e
      have hxC : x ∈ C := by
        have hxIn := hxy'.1; dsimp only [C'] at hxIn; split_ifs at hxIn <;> simp_all
      exact ⟨hxC, mem_compl.mpr fun hyC ↦ mem_compl.mp hxy'.2 (by
        dsimp only [C']; split_ifs <;> simp [hyC, hyNotB])⟩
    · exact hd x y e
    · exact le_rfl
  refine ⟨C', hsC', htC', hMono,
    le_antisymm (maxFlowVal_le_arrowSum hd hsC' htC') (hCutLe.trans_eq hC.symm)⟩

private lemma maxFlowVal_simplifiedBridgeCap_left_eq {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂)
    {s t : V} (hs : s ∈ T₁) (ht : t ∈ T₁) :
    maxFlowVal (simplifiedBridgeCap c v T₂) s t = maxFlowVal c s t := by
  classical
  have hCut' := simplifiedBridgeHom_isComponentBridgeCut hCut
  let c' := simplifiedBridgeCap c v T₂
  rcases eq_or_ne s t with rfl | hst
  · simp
  · have hCutSumEq : ∀ C : Finset V, (∀ u ∈ T₂, u ∈ C ↔ v ∈ C) →
        arrowSum c' C Cᶜ = arrowSum c C Cᶜ := fun C hMono ↦ by
      rw [arrowSum_def, arrowSum_def]
      refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
      by_cases hx2 : x ∈ T₂
      · have hy2 : y ∉ T₂ := fun hy2 ↦ mem_compl.mp hy ((hMono y hy2).mpr ((hMono x hx2).mp hx))
        have hyv : y ≠ v := fun hyv ↦ mem_compl.mp hy (hyv ▸ (hMono x hx2).mp hx)
        have := hCut'.no_arrow_right_left x hx2 y ((hCut.mem_cases y).resolve_right hy2) hyv
        have := hCut.no_arrow_right_left x hx2 y ((hCut.mem_cases y).resolve_right hy2) hyv; simp
      · by_cases hy2 : y ∈ T₂
        · have hxv : x ≠ v := fun hxv ↦ mem_compl.mp hy ((hMono y hy2).mpr (hxv ▸ hx))
          have := hCut'.no_arrow_left_right x ((hCut.mem_cases x).resolve_right hx2) hxv y hy2
          have := hCut.no_arrow_left_right x ((hCut.mem_cases x).resolve_right hx2) hxv y hy2
          simp
        · have hvv : ¬ (x = v ∧ y = v) := fun ⟨h1, h2⟩ ↦
            mem_compl.mp hy ((h2.trans h1.symm) ▸ hx)
          exact (Fintype.sum_equiv (origBridgeArcEquiv hx2 hy2 hvv)
            (fun e ↦ c e) (fun e ↦ c' e) fun _ ↦ rfl).symm
    refine le_antisymm
      (let ⟨C, hsC, htC, hMono, hC⟩ := exists_monochromatic_cut_eq_maxFlowVal hc hCut hst hs ht
       (maxFlowVal_le_arrowSum (simplifiedBridgeCap_nonneg hc v T₂) hsC htC).trans_eq
         ((hCutSumEq C hMono).trans hC.symm))
      (let ⟨C, hsC, htC, hMono, hC⟩ := exists_monochromatic_cut_eq_maxFlowVal
         (simplifiedBridgeCap_nonneg hc v T₂) hCut' hst hs ht
       (maxFlowVal_le_arrowSum hc hsC htC).trans_eq ((hCutSumEq C hMono).symm.trans hC.symm))

omit [IsOrderedAddMonoid K] in
private lemma arrowSum_simplifiedBridgeCap_fromCut_cut [DecidableEq V] {c : Assignment Q K}
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂) {t : V} (ht : t ∈ T₂) :
    arrowSum (simplifiedBridgeCap c v T₂) ({t}ᶜ : Finset V) ({t}ᶜ)ᶜ = maxFlowVal c v t := by
  classical
  have hvt : v ≠ t := fun h ↦ hCut.notMem_right (h ▸ ht)
  rw [compl_compl, arrowSum_def, sum_eq_single v
    (fun u _ huv ↦ by
      have : IsEmpty (SimplifiedBridgeHom Q v T₂ u t) := ⟨fun
        | .orig _ hy _ _ => hy ht | .toCut _ => hCut.notMem_right ht | .fromCut _ => huv rfl⟩
      simp)
    (fun hvNot ↦ False.elim (hvNot (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hvt)))),
    sum_singleton]
  refine sum_eq_single (SimplifiedBridgeHom.fromCut ht) (fun e _ he ↦ by
    cases e with
    | orig _ hy _ _ => exact absurd ht hy
    | toCut hv2 => exact absurd hv2 hCut.notMem_right
    | fromCut _ => exact absurd rfl he) (fun h ↦ absurd (mem_univ _) h)

omit [IsOrderedAddMonoid K] in
private lemma arrowSum_simplifiedBridgeCap_toCut_cut [DecidableEq V] {c : Assignment Q K}
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂) {s : V} (hs : s ∈ T₂) :
    arrowSum (simplifiedBridgeCap c v T₂) {s} ({s}ᶜ : Finset V) = maxFlowVal c s v := by
  classical
  have hsv : s ≠ v := fun h ↦ hCut.notMem_right (h.symm ▸ hs)
  rw [arrowSum_def, sum_singleton, sum_eq_single v
    (fun w _ hwv ↦ by
      have : IsEmpty (SimplifiedBridgeHom Q v T₂ s w) := ⟨fun
        | .orig hx _ _ _ => hx hs | .toCut _ => hwv rfl | .fromCut _ => hCut.notMem_right hs⟩
      simp)
    (fun hvNot ↦
      False.elim (hvNot (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hsv.symm))))]
  refine sum_eq_single (SimplifiedBridgeHom.toCut hs) (fun e _ he ↦ by
    cases e with
    | orig hx _ _ _ => exact absurd hs hx
    | toCut _ => exact absurd rfl he
    | fromCut hv2 => exact absurd hv2 hCut.notMem_right) (fun h ↦ absurd (mem_univ _) h)

private lemma maxFlowVal_simplifiedBridgeCap_fromCut_eq {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂) {t : V} (ht : t ∈ T₂) :
    maxFlowVal (simplifiedBridgeCap c v T₂) v t = maxFlowVal c v t := by
  classical
  have hc' : 0 ≤ simplifiedBridgeCap c v T₂ := simplifiedBridgeCap_nonneg hc v T₂
  have hvt : v ≠ t := fun h ↦ hCut.notMem_right (h ▸ ht)
  refine le_antisymm
    ((maxFlowVal_le_arrowSum hc' (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hvt))
      (fun h ↦ Finset.mem_compl.mp h (mem_singleton_self t))).trans_eq
      (arrowSum_simplifiedBridgeCap_fromCut_cut hCut ht)) ?_
  obtain ⟨C, hvC, htC, hC⟩ := exists_cut_arrowSum_eq_maxFlowVal hvt hc'
  rw [← simplifiedBridgeCap_fromCut c v T₂ ht]
  exact (single_le_arrowSum hc' hvC (mem_compl.mpr htC) (.fromCut ht)).trans_eq hC.symm

private lemma maxFlowVal_simplifiedBridgeCap_toCut_eq {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂) {s : V} (hs : s ∈ T₂) :
    maxFlowVal (simplifiedBridgeCap c v T₂) s v = maxFlowVal c s v := by
  classical
  have hc' : 0 ≤ simplifiedBridgeCap c v T₂ := simplifiedBridgeCap_nonneg hc v T₂
  have hsv : s ≠ v := fun h ↦ hCut.notMem_right (h.symm ▸ hs)
  refine le_antisymm
    ((maxFlowVal_le_arrowSum hc' (mem_singleton_self s)
      (Finset.notMem_singleton.mpr hsv.symm)).trans_eq
      (arrowSum_simplifiedBridgeCap_toCut_cut hCut hs)) ?_
  obtain ⟨C, hsC, hvC, hC⟩ := exists_cut_arrowSum_eq_maxFlowVal hsv hc'
  rw [← simplifiedBridgeCap_toCut c v T₂ hs]
  exact (single_le_arrowSum hc' hsC (mem_compl.mpr hvC) (.toCut hs)).trans_eq hC.symm

private lemma maxFlowVal_simplifiedBridgeCap_between_right {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂)
    {s t : V} (hst : s ≠ t) (hs : s ∈ T₂) (ht : t ∈ T₂) :
    maxFlowVal (simplifiedBridgeCap c v T₂) s t = min (maxFlowVal c s v) (maxFlowVal c v t) := by
  classical
  let c' := simplifiedBridgeCap c v T₂
  have hc' : 0 ≤ c' := simplifiedBridgeCap_nonneg hc v T₂
  refine le_antisymm (le_min
    ((maxFlowVal_le_arrowSum hc' (mem_singleton_self s)
      (Finset.notMem_singleton.mpr hst.symm)).trans_eq
      (arrowSum_simplifiedBridgeCap_toCut_cut hCut hs))
    ((maxFlowVal_le_arrowSum hc' (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hst))
      (fun h ↦ Finset.mem_compl.mp h (mem_singleton_self t))).trans_eq
      (arrowSum_simplifiedBridgeCap_fromCut_cut hCut ht))) ?_
  obtain ⟨C, hsC, htC, hC⟩ := exists_cut_arrowSum_eq_maxFlowVal hst hc'
  by_cases hvC : v ∈ C
  · exact (min_le_right _ _).trans ((maxFlowVal_simplifiedBridgeCap_fromCut_eq hc hCut ht).symm ▸
      (maxFlowVal_le_arrowSum hc' hvC htC).trans_eq hC.symm)
  · exact (min_le_left _ _).trans ((maxFlowVal_simplifiedBridgeCap_toCut_eq hc hCut hs).symm ▸
      (maxFlowVal_le_arrowSum hc' hsC hvC).trans_eq hC.symm)

private lemma maxFlowVal_simplifiedBridgeCap_eq_of_not_both_right {c : Assignment Q K}
    (hc : 0 ≤ c) {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂)
    {s t : V} (hNotBoth : ¬ (s ∈ T₂ ∧ t ∈ T₂)) :
    maxFlowVal (simplifiedBridgeCap c v T₂) s t = maxFlowVal c s t := by
  have hCut' := simplifiedBridgeHom_isComponentBridgeCut hCut
  rcases hCut.mem_cases s with hs1 | hs2 <;> rcases hCut.mem_cases t with ht1 | ht2
  · exact maxFlowVal_simplifiedBridgeCap_left_eq hc hCut hs1 ht1
  · by_cases hsv : s = v
    · subst hsv; exact maxFlowVal_simplifiedBridgeCap_fromCut_eq hc hCut ht2
    · rw [maxFlowVal_eq_min_of_cutVertex (simplifiedBridgeCap_nonneg hc v T₂)
          hCut'.toCutVertexSeparation ⟨hs1, hsv⟩ ht2,
        maxFlowVal_eq_min_of_cutVertex hc hCut.toCutVertexSeparation ⟨hs1, hsv⟩ ht2,
        maxFlowVal_simplifiedBridgeCap_left_eq hc hCut hs1 hCut.mem_cut,
        maxFlowVal_simplifiedBridgeCap_fromCut_eq hc hCut ht2]
  · by_cases htv : t = v
    · subst htv; exact maxFlowVal_simplifiedBridgeCap_toCut_eq hc hCut hs2
    · rw [maxFlowVal_eq_min_of_cutVertex (simplifiedBridgeCap_nonneg hc v T₂)
          hCut'.toCutVertexSeparation.symm hs2 ⟨ht1, htv⟩,
        maxFlowVal_eq_min_of_cutVertex hc hCut.toCutVertexSeparation.symm hs2 ⟨ht1, htv⟩,
        maxFlowVal_simplifiedBridgeCap_toCut_eq hc hCut hs2,
        maxFlowVal_simplifiedBridgeCap_left_eq hc hCut hCut.mem_cut ht1]
  · exact False.elim (hNotBoth ⟨hs2, ht2⟩)

private lemma maxFlowVal_deleteVertsCap_side_component {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂)
    {S : Set V} (hSub : S ⊆ T₁) (hvS : v ∉ S) {s t : V} (hs : s ∈ insert v T₂)
    (ht : t ∈ insert v T₂) :
    maxFlowVal (deleteVertsCap c S) s t = maxFlowVal c s t := by
  classical
  refine le_antisymm
    (maxFlowVal_mono (deleteVertsCap_nonneg hc S) (deleteVertsCap_le hc S) s t) ?_
  rcases eq_or_ne s t with rfl | hst
  · simp
  · obtain ⟨C, hsC, htC, hC⟩ :=
      exists_cut_arrowSum_eq_maxFlowVal hst (deleteVertsCap_nonneg hc S)
    let A : Finset V := univ.filter fun u ↦ u ∈ T₁ ∧ u ≠ v
    let C' : Finset V := if v ∈ C then C ∪ A else C \ A
    have hMemA : ∀ z : V, z ∈ A ↔ z ∈ T₁ ∧ z ≠ v := fun z ↦ by simp [A]
    have hNotA : ∀ u ∈ insert v T₂, u ∉ A := fun u hu ↦ by
      rcases Set.mem_insert_iff.mp hu with rfl | hu2
      · simp [hMemA]
      · exact fun h ↦ Set.disjoint_left.mp hCut.disjoint ((hMemA u).mp h).1 hu2
    have hSubA : ∀ u ∈ S, u ∈ A := fun u huS ↦ (hMemA u).mpr ⟨hSub huS, fun h ↦ hvS (h ▸ huS)⟩
    have hsC' : s ∈ C' := by dsimp only [C']; split_ifs <;> simp [hsC, hNotA s hs]
    have htC' : t ∉ C' := by dsimp only [C']; split_ifs <;> simp [htC, hNotA t ht]
    have hCutLe : arrowSum c C' C'ᶜ ≤ arrowSum (deleteVertsCap c S) C Cᶜ := by
      rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
      refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ sum_le_sum fun e₀ _ ↦ ?_
      by_cases hab' : a ∈ C' ∧ b ∈ C'ᶜ
      · have hP : a ∉ A ∧ b ∉ A ∧ a ∈ C ∧ b ∈ Cᶜ := by
          have ha1 := hab'.1; have hb1 := mem_compl.mp hab'.2
          dsimp only [C'] at ha1 hb1; split_ifs at ha1 hb1 with hvC
          · have hbA : b ∉ A := fun h ↦ hb1 (mem_union_right _ h)
            have haA : a ∉ A := fun haA ↦ by
              obtain ⟨haT, hav⟩ := (hMemA a).mp haA
              rcases hCut.mem_cases b with hbT | hb2
              · exact hb1 (by by_cases hbv : b = v <;> simp [hvC, hbv, hMemA, hbT])
              · exact (hCut.no_arrow_left_right a haT hav b hb2).false e₀
            exact ⟨haA, hbA, (mem_union.mp ha1).resolve_right haA,
              mem_compl.mpr fun h ↦ hb1 (mem_union_left _ h)⟩
          · have haA : a ∉ A := (mem_sdiff.mp ha1).2
            have hbA : b ∉ A := fun hbA ↦ by
              obtain ⟨hbT, hbv⟩ := (hMemA b).mp hbA
              rcases hCut.mem_cases a with haT | ha2
              · by_cases hav : a = v
                · exact hvC (hav ▸ (mem_sdiff.mp ha1).1)
                · exact haA ((hMemA a).mpr ⟨haT, hav⟩)
              · exact (hCut.no_arrow_right_left a ha2 b hbT hbv).false e₀
            exact ⟨haA, hbA, (mem_sdiff.mp ha1).1,
              mem_compl.mpr fun h ↦ hb1 (mem_sdiff.mpr ⟨h, hbA⟩)⟩
        have hab : a ∈ C ∧ b ∈ Cᶜ := ⟨hP.2.2.1, hP.2.2.2⟩
        simp only [hab', hab, and_self, ↓reduceIte]
        exact (deleteVertsCap_apply_of_notMem c (fun h ↦ hP.1 (hSubA a h))
          (fun h ↦ hP.2.1 (hSubA b h)) e₀).ge
      · simp only [hab', ↓reduceIte]
        split_ifs <;> [exact deleteVertsCap_nonneg hc S a b e₀; exact le_rfl]
    exact (maxFlowVal_le_arrowSum hc hsC' htC').trans (hCutLe.trans_eq hC.symm)

private lemma deleteVertsCap_simplifiedBridgeCap_of_notMem {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂)
    {S : Set V} (hSub : S ⊆ T₁) (hvS : v ∉ S) :
    deleteVertsCap (simplifiedBridgeCap c v T₂) S =
      simplifiedBridgeCap (deleteVertsCap c S) v T₂ := by
  classical
  have hSDisj : ∀ t ∈ T₂, t ∉ S := fun t ht htS ↦
    Set.disjoint_left.mp hCut.disjoint (hSub htS) ht
  funext x y e; rw [deleteVertsCap_apply]
  cases e with
  | orig hx hy hvv e₀ =>
    dsimp only [simplifiedBridgeCap]
    split_ifs with hxy
    · rcases hxy with hxS | hyS
      · exact (deleteVertsCap_apply_of_mem_left c hxS e₀).symm
      · exact (deleteVertsCap_apply_of_mem_right c hyS e₀).symm
    · rw [not_or] at hxy; exact (deleteVertsCap_apply_of_notMem c hxy.1 hxy.2 e₀).symm
  | toCut ht =>
    split_ifs with hMem
    · exact False.elim ((not_or.mpr ⟨hSDisj _ ht, hvS⟩) hMem)
    · exact (maxFlowVal_deleteVertsCap_side_component hc hCut hSub hvS
        (Set.mem_insert_of_mem v ht) (Set.mem_insert v T₂)).symm
  | fromCut ht =>
    split_ifs with hMem
    · exact False.elim ((not_or.mpr ⟨hvS, hSDisj _ ht⟩) hMem)
    · exact (maxFlowVal_deleteVertsCap_side_component hc hCut hSub hvS
        (Set.mem_insert v T₂) (Set.mem_insert_of_mem v ht)).symm

private lemma exists_left_restricted_cut_eq_maxFlowVal [DecidableEq V] {R : V → V → Type*}
    [∀ x y, Fintype (R x y)] {f : Assignment R K} (hf : 0 ≤ f)
    {v : V} {T₁ T₂ : Set V} (hR : IsComponentBridgeCut R v T₁ T₂)
    (hvOut : ∀ y (e : R v y), f e = 0)
    {a b : V} (hab : a ≠ b) (ha : a ∈ T₁) :
    ∃ C : Finset V, a ∈ C ∧ b ∉ C ∧ (∀ u ∈ T₂, u ∉ C) ∧
      maxFlowVal f a b = arrowSum f C Cᶜ := by
  classical
  obtain ⟨C, haC, hbC, hC⟩ := exists_cut_arrowSum_eq_maxFlowVal hab hf
  let B : Finset V := univ.filter (· ∈ T₂)
  let C' : Finset V := C \ B
  have haC' : a ∈ C' :=
    mem_sdiff.mpr ⟨haC, fun h ↦ Set.disjoint_left.mp hR.disjoint ha (mem_filter.mp h).2⟩
  have hbC' : b ∉ C' := fun h ↦ hbC (mem_sdiff.mp h).1
  have hCutLe : arrowSum f C' C'ᶜ ≤ arrowSum f C Cᶜ := by
    rw [arrowSum_eq_sum_ite, arrowSum_eq_sum_ite]
    refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ sum_le_sum fun e _ ↦ ?_
    split_ifs with hxy' hxy
    · exact le_rfl
    · by_cases hxv : x = v
      · subst hxv; exact (hvOut y e).le
      · exfalso; apply hxy; obtain ⟨hxC, hxNotB⟩ := mem_sdiff.mp hxy'.1
        have hx1 : x ∈ T₁ := (hR.mem_cases x).resolve_right fun hx2 ↦ hxNotB (by simp [B, hx2])
        have hyNot2 : y ∉ T₂ := fun hy2 ↦ (hR.no_arrow_left_right x hx1 hxv y hy2).false e
        exact ⟨hxC, mem_compl.mpr fun hyC ↦ mem_compl.mp hxy'.2
          (mem_sdiff.mpr ⟨hyC, fun hyB ↦ hyNot2 (mem_filter.mp hyB).2⟩)⟩
    · exact hf x y e
    · exact le_rfl
  refine ⟨C', haC', hbC', fun u hu hMem ↦ (mem_sdiff.mp hMem).2 (by simp [B, hu]),
    le_antisymm (maxFlowVal_le_arrowSum hf haC' hbC') (hCutLe.trans_eq hC.symm)⟩

private lemma maxFlowVal_deleteVertsCap_left_eq_of_cutMem {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂)
    {U : Set V} (hvU : v ∈ U) {a b : V} (ha : a ∈ T₁) :
    maxFlowVal (deleteVertsCap (simplifiedBridgeCap c v T₂) U) a b =
      maxFlowVal (deleteVertsCap c U) a b := by
  classical
  have hCut' := simplifiedBridgeHom_isComponentBridgeCut hCut
  let d' := deleteVertsCap (simplifiedBridgeCap c v T₂) U
  let d := deleteVertsCap c U
  have hd' : 0 ≤ d' := deleteVertsCap_nonneg (simplifiedBridgeCap_nonneg hc v T₂) U
  have hd : 0 ≤ d := deleteVertsCap_nonneg hc U
  rcases eq_or_ne a b with rfl | hab
  · simp
  · have hCutSumEq : ∀ C : Finset V, (∀ u ∈ T₂, u ∉ C) →
        arrowSum d' C Cᶜ = arrowSum d C Cᶜ := fun C hOut ↦ by
      rw [arrowSum_def, arrowSum_def]
      refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
      have hxNot2 : x ∉ T₂ := fun hx2 ↦ hOut x hx2 hx
      by_cases hy2 : y ∈ T₂
      · have hx1 : x ∈ T₁ := (hCut.mem_cases x).resolve_right hxNot2
        by_cases hxv : x = v
        · simp [d', d, hxv, hvU]
        · have := hCut'.no_arrow_left_right x hx1 hxv y hy2
          have := hCut.no_arrow_left_right x hx1 hxv y hy2; simp
      · have hvv : ¬ (x = v ∧ y = v) := fun ⟨h1, h2⟩ ↦ mem_compl.mp hy ((h2.trans h1.symm) ▸ hx)
        refine (Fintype.sum_equiv (origBridgeArcEquiv hxNot2 hy2 hvv)
          (fun e ↦ d e) (fun e ↦ d' e) fun e ↦ ?_).symm
        dsimp only [d', d]; rw [deleteVertsCap_apply, deleteVertsCap_apply]; split_ifs <;> rfl
    refine le_antisymm ?_ ?_
    · obtain ⟨C, haC, hbC, hOut, hC⟩ := exists_left_restricted_cut_eq_maxFlowVal hd hCut
        (fun y e ↦ deleteVertsCap_apply_of_mem_left c hvU e) hab ha
      exact (maxFlowVal_le_arrowSum hd' haC hbC).trans_eq ((hCutSumEq C hOut).trans hC.symm)
    · obtain ⟨C, haC, hbC, hOut, hC⟩ := exists_left_restricted_cut_eq_maxFlowVal hd' hCut'
        (fun y e ↦ deleteVertsCap_apply_of_mem_left (simplifiedBridgeCap c v T₂) hvU e) hab ha
      exact (maxFlowVal_le_arrowSum hd haC hbC).trans_eq ((hCutSumEq C hOut).symm.trans hC.symm)

private lemma maxFlowVal_deleteVertsCap_crossing_eq_zero_of_cutMem {R : V → V → Type*}
    [∀ x y, Fintype (R x y)] {f : Assignment R K} (hf : 0 ≤ f)
    {v : V} {T₁ T₂ : Set V} (hR : IsComponentBridgeCut R v T₁ T₂)
    {U : Set V} (hvU : v ∈ U) {k a b : V} (hk : k ∈ T₁ \ {v}) (hNotBoth : ¬ (a ∈ T₁ ∧ b ∈ T₁)) :
    maxFlowVal (deleteVertsCap f U) a b =
      maxFlowVal (deleteVertsCap (deleteVertsCap f U) {k}) a b := by
  have hf1 : 0 ≤ deleteVertsCap f U := deleteVertsCap_nonneg hf U
  have hf2 : 0 ≤ deleteVertsCap (deleteVertsCap f U) {k} := deleteVertsCap_nonneg hf1 {k}
  rcases hR.mem_cases a with ha1 | ha2 <;> rcases hR.mem_cases b with hb1 | hb2
  · exact False.elim (hNotBoth ⟨ha1, hb1⟩)
  · by_cases hav : a = v
    · rw [hav, maxFlowVal_deleteVertsCap_of_mem_left hf hvU b, deleteVertsCap_deleteVertsCap,
        maxFlowVal_deleteVertsCap_of_mem_left hf (Set.mem_union_left {k} hvU) b]
    · rw [maxFlowVal_eq_min_of_cutVertex hf1 hR.toCutVertexSeparation ⟨ha1, hav⟩ hb2,
        maxFlowVal_eq_min_of_cutVertex hf2 hR.toCutVertexSeparation ⟨ha1, hav⟩ hb2,
        maxFlowVal_deleteVertsCap_of_mem_left hf hvU b, deleteVertsCap_deleteVertsCap,
        maxFlowVal_deleteVertsCap_of_mem_left hf (Set.mem_union_left {k} hvU) b,
        min_eq_right (maxFlowVal_nonneg _ _ _), min_eq_right (maxFlowVal_nonneg _ _ _)]
  · by_cases hbv : b = v
    · rw [hbv, maxFlowVal_deleteVertsCap_of_mem_right hf a hvU, deleteVertsCap_deleteVertsCap,
        maxFlowVal_deleteVertsCap_of_mem_right hf a (Set.mem_union_left {k} hvU)]
    · rw [maxFlowVal_eq_min_of_cutVertex hf1 hR.toCutVertexSeparation.symm ha2 ⟨hb1, hbv⟩,
        maxFlowVal_eq_min_of_cutVertex hf2 hR.toCutVertexSeparation.symm ha2 ⟨hb1, hbv⟩,
        maxFlowVal_deleteVertsCap_of_mem_right hf a hvU, deleteVertsCap_deleteVertsCap,
        maxFlowVal_deleteVertsCap_of_mem_right hf a (Set.mem_union_left {k} hvU),
        min_eq_left (maxFlowVal_nonneg _ _ _), min_eq_left (maxFlowVal_nonneg _ _ _)]
  · rw [maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hf1 hR.toCutVertexSeparation.symm
      (Set.mem_insert_of_mem v ha2) (Set.mem_insert_of_mem v hb2) hk]

/-- **Weighted Bridge Simplification Theorem (`arXiv:2302.01227v1`, Section 6.2,
)**: if `v ∈ T₁` (`v ≠ k`) is a cut vertex separating `T₁` (`k ∈ T₁`)
from `T₂`, then replacing all arrows in `T₂ ∪ {v}` with single bridge arrows `(t, v)` of capacity
`maxFlowVal cap t v` and `(v, t)` of capacity `maxFlowVal cap v t` preserves
`weightedAllPairsVitality (deleteVertsCap _ S) w k` for every `w : V → ℕ` and `S ⊆ T₁`. -/
theorem weightedAllPairsVitality_simplifiedBridgeCap_deleteVertsCap {cap : Assignment Q K}
    (hcap : 0 ≤ cap) {v k : V} {T₁ T₂ : Set V}
    (hCut : IsComponentBridgeCut Q v T₁ T₂) (hk : k ∈ T₁) (hvk : v ≠ k)
    (w : V → ℕ) {S : Set V} (hSub : S ⊆ T₁) :
    weightedAllPairsVitality (deleteVertsCap (simplifiedBridgeCap cap v T₂) S) w k =
      weightedAllPairsVitality (deleteVertsCap cap S) w k := by
  classical
  have hCut' := simplifiedBridgeHom_isComponentBridgeCut hCut
  let d' := deleteVertsCap (simplifiedBridgeCap cap v T₂) S
  let d := deleteVertsCap cap S
  have hd' : 0 ≤ d' := deleteVertsCap_nonneg (simplifiedBridgeCap_nonneg hcap v T₂) S
  have hd : 0 ≤ d := deleteVertsCap_nonneg hcap S
  change weightedAllPairsVitality d' w k = weightedAllPairsVitality d w k
  rw [weightedAllPairsVitality_eq_sum, weightedAllPairsVitality_eq_sum]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
  suffices pairVitality d' k s t = pairVitality d k s t by rw [this]
  by_cases hvS : v ∈ S
  · by_cases hBoth : s ∈ T₁ ∧ t ∈ T₁
    · rw [pairVitality_def, pairVitality_def]; dsimp only [d', d]
      rw [maxFlowVal_deleteVertsCap_left_eq_of_cutMem hcap hCut hvS hBoth.1,
        deleteVertsCap_deleteVertsCap, deleteVertsCap_deleteVertsCap,
        maxFlowVal_deleteVertsCap_left_eq_of_cutMem hcap hCut
          (Set.mem_union_left {k} hvS) hBoth.1]
    · rw [pairVitality_def, pairVitality_def]; dsimp only [d', d]
      rw [← maxFlowVal_deleteVertsCap_crossing_eq_zero_of_cutMem
          (simplifiedBridgeCap_nonneg hcap v T₂) hCut' hvS ⟨hk, hvk.symm⟩ hBoth,
        ← maxFlowVal_deleteVertsCap_crossing_eq_zero_of_cutMem hcap hCut hvS ⟨hk, hvk.symm⟩ hBoth,
        sub_self, sub_self]
  · have hd'Eq : d' = simplifiedBridgeCap d v T₂ :=
      deleteVertsCap_simplifiedBridgeCap_of_notMem hcap hCut hSub hvS
    have hd'kEq : deleteVertsCap d' {k} = simplifiedBridgeCap (deleteVertsCap d {k}) v T₂ := by
      dsimp only [d', d]
      rw [deleteVertsCap_deleteVertsCap, deleteVertsCap_deleteVertsCap, Set.union_singleton]
      exact deleteVertsCap_simplifiedBridgeCap_of_notMem hcap hCut
        (Set.insert_subset hk hSub) (by simp [hvk, hvS])
    by_cases hBoth2 : s ∈ T₂ ∧ t ∈ T₂
    · rw [pairVitality_def, pairVitality_def,
        maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hd' hCut'.toCutVertexSeparation.symm
          (Set.mem_insert_of_mem v hBoth2.1) (Set.mem_insert_of_mem v hBoth2.2) ⟨hk, hvk.symm⟩,
        maxFlowVal_deleteVertsCap_eq_of_cutVertex_side hd hCut.toCutVertexSeparation.symm
          (Set.mem_insert_of_mem v hBoth2.1) (Set.mem_insert_of_mem v hBoth2.2) ⟨hk, hvk.symm⟩,
        sub_self, sub_self]
    · rw [pairVitality_def, pairVitality_def, hd'kEq, hd'Eq,
        maxFlowVal_simplifiedBridgeCap_eq_of_not_both_right hd hCut hBoth2,
        maxFlowVal_simplifiedBridgeCap_eq_of_not_both_right
          (deleteVertsCap_nonneg hd {k}) hCut hBoth2]

/-- **Bridge Simplification Theorem (`arXiv:2302.01227v1`, Section 6.2,
)**: if `v ∈ T₁` (`v ≠ k`) is a cut vertex separating `T₁` (`k ∈ T₁`)
from `T₂`, then replacing all arrows in `T₂ ∪ {v}` with single bridge arrows `(t, v)` of capacity
`maxFlowVal cap t v` and `(v, t)` of capacity `maxFlowVal cap v t` preserves
`allPairsVitality (deleteVertsCap _ S) k` for every `S ⊆ T₁`. -/
theorem allPairsVitality_simplifiedBridgeCap_deleteVertsCap {cap : Assignment Q K}
    (hcap : 0 ≤ cap) {v k : V} {T₁ T₂ : Set V}
    (hCut : IsComponentBridgeCut Q v T₁ T₂) (hk : k ∈ T₁) (hvk : v ≠ k)
    {S : Set V} (hSub : S ⊆ T₁) :
    allPairsVitality (deleteVertsCap (simplifiedBridgeCap cap v T₂) S) k =
      allPairsVitality (deleteVertsCap cap S) k := by
  rw [← weightedAllPairsVitality_ones, ← weightedAllPairsVitality_ones]
  exact weightedAllPairsVitality_simplifiedBridgeCap_deleteVertsCap hcap hCut hk hvk
    (fun _ ↦ 1) hSub

/-- **Bridge Simplification Vitality-Effect Equivalence (`arXiv:2302.01227v1`, Section 6.2)**:
for every `S ⊆ T₁`, `vitalityEffect` on `k` in the bridge-simplified graph equals
`vitalityEffect` on `k` in the original graph. -/
theorem vitalityEffect_simplifiedBridgeCap_deleteVertsCap {cap : Assignment Q K}
    (hcap : 0 ≤ cap) {v k : V} {T₁ T₂ : Set V}
    (hCut : IsComponentBridgeCut Q v T₁ T₂) (hk : k ∈ T₁) (hvk : v ≠ k)
    {S : Set V} (hSub : S ⊆ T₁) :
    vitalityEffect (simplifiedBridgeCap cap v T₂) k S = vitalityEffect cap k S := by
  rw [vitalityEffect_def, vitalityEffect_def,
    allPairsVitality_simplifiedBridgeCap_deleteVertsCap hcap hCut hk hvk hSub]
  have hEmpty :=
    allPairsVitality_simplifiedBridgeCap_deleteVertsCap hcap hCut hk hvk (Set.empty_subset T₁)
  simpa using congrArg (allPairsVitality (deleteVertsCap cap S) k - ·) hEmpty

end BridgeSimplification

/-! ### 2. Component Condensation -/

section Condensation

variable {V : Type u} {V' : Type*} {Q : V → V → Type v} {Q' : V' → V' → Type*} {K : Type w}
  [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
  [∀ x y, Fintype (Q x y)] [∀ x y, Fintype (Q' x y)]
  [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

omit [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
  [∀ x y, Fintype (Q x y)] [∀ x y, Fintype (Q' x y)] [LinearOrder K] [IsOrderedAddMonoid K] in
private lemma sum_erase_diag {α : Type*} [DecidableEq α] (g : α → α → K)
    (hg : ∀ a, g a a = 0) (s : Finset α) :
    (∑ x ∈ s, ∑ y ∈ s.erase x, g x y) = ∑ x ∈ s, ∑ y ∈ s, g x y :=
  sum_congr rfl fun x hx ↦ by rw [← sum_erase_add s (g x) hx, hg x, add_zero]

omit [IsOrderedAddMonoid K] in
/-- **General Weighted Vitality Condensation (`arXiv:2302.01227v1`, Section 6.2, line 674)**:
collapsing equivalence classes of vertices under `f : V → V'` (with `k` isolated in its fiber,
zero pairwise vitality within each fiber, and preserved pairwise vitality across distinct fibers)
into vertices weighted by fiber weight sums preserves `weightedAllPairsVitality`. -/
theorem weightedAllPairsVitality_condense_eq
    {cap : Assignment Q K} {cap' : Assignment Q' K} (f : V → V')
    (w : V → ℕ) (w' : V' → ℕ) (k : V)
    (hw : ∀ y : V', w' y = ∑ x ∈ univ.filter fun x ↦ f x = y, w x)
    (hk : ∀ x : V, f x = f k ↔ x = k)
    (hAcross : ∀ s ∈ univ.erase k, ∀ t ∈ univ.erase k, f s ≠ f t →
      pairVitality cap' (f k) (f s) (f t) = pairVitality cap k s t)
    (hWithin : ∀ s ∈ univ.erase k, ∀ t ∈ univ.erase k, f s = f t →
      pairVitality cap k s t = 0) :
    weightedAllPairsVitality cap' w' (f k) = weightedAllPairsVitality cap w k := by
  rw [weightedAllPairsVitality_eq_sum, weightedAllPairsVitality_eq_sum,
    sum_erase_diag (fun y z ↦ (w' y * w' z) • pairVitality cap' (f k) y z) (fun y ↦ by simp),
    sum_erase_diag (fun s t ↦ (w s * w t) • pairVitality cap k s t) (fun s ↦ by simp)]
  have hFiber : ∀ x : V, x ∈ univ.erase k ↔ f x ∈ univ.erase (f k) := fun x ↦ by simp [hk x]
  have hPart : ∀ g : V → K, (∑ x ∈ univ.erase k, g x) =
      ∑ y ∈ univ.erase (f k), ∑ x ∈ univ.filter fun x ↦ f x = y, g x := fun g ↦ by
    have hSub : univ.erase k =
        (univ.erase (f k)).biUnion fun y ↦ univ.filter fun x ↦ f x = y := by
      ext x; simp [hFiber x]
    rw [hSub, sum_biUnion]
    exact fun _ _ _ _ hne ↦ disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hPart]; refine sum_congr rfl fun y hy ↦ ?_
  rw [sum_congr rfl (fun _ _ ↦ hPart _), sum_comm]; refine sum_congr rfl fun z hz ↦ ?_
  by_cases hyz : y = z
  · subst hyz; simp only [pairVitality_self, smul_zero]; symm
    refine sum_eq_zero fun x hx ↦ sum_eq_zero fun t ht ↦ ?_
    have hfx := (mem_filter.mp hx).2; have hft := (mem_filter.mp ht).2
    rw [hWithin x ((hFiber x).mpr (hfx ▸ hy)) t ((hFiber t).mpr (hft ▸ hy)) (hfx.trans hft.symm),
      smul_zero]
  · rw [hw y, hw z, Finset.sum_mul, Finset.sum_smul]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mul_sum, Finset.sum_smul]
    refine sum_congr rfl fun t ht ↦ ?_
    have hfx := (mem_filter.mp hx).2; have hft := (mem_filter.mp ht).2
    rw [← hAcross x ((hFiber x).mpr (hfx ▸ hy)) t ((hFiber t).mpr (hft ▸ hz))
      (fun h ↦ hyz (hfx.symm.trans (h.trans hft))), hfx, hft]

end Condensation

section ComponentCondensation

variable {V : Type u} {Q : V → V → Type v}

/-- Vertex subtype of a condensed graph keeping `T₁` and a chosen set of representatives `R`. -/
abbrev CondensedVert (T₁ : Set V) (R : Finset V) : Type u :=
  { x : V // x ∈ T₁ ∨ x ∈ R }

/-- Projection onto `CondensedVert T₁ R` sending `T₁` identically to itself and `T₂` via `rep`. -/
def condenseProj {T₁ : Set V} {R : Finset V} (rep : V → V)
    (hMem : ∀ x : V, rep x ∈ T₁ ∨ rep x ∈ R) (x : V) :
    CondensedVert T₁ R :=
  ⟨rep x, hMem x⟩

theorem condenseProj_def {T₁ : Set V} {R : Finset V} (rep : V → V)
    (hMem : ∀ x : V, rep x ∈ T₁ ∨ rep x ∈ R) (x : V) :
    condenseProj rep hMem x = ⟨rep x, hMem x⟩ := by rfl

@[simp]
theorem condenseProj_val {T₁ : Set V} {R : Finset V} (rep : V → V)
    (hMem : ∀ x : V, rep x ∈ T₁ ∨ rep x ∈ R) (x : V) :
    (condenseProj rep hMem x).1 = rep x := by rfl

/-- Class-cardinality vertex weights for condensed representatives (`arXiv:2302.01227v1`,
Section 6.2, line 674). -/
noncomputable def condenseWeight [Fintype V] [DecidableEq V] {T₁ : Set V} {R : Finset V}
    (rep : V → V) (y : CondensedVert T₁ R) : ℕ :=
  (univ.filter fun x : V ↦ rep x = y.1).card

theorem condenseWeight_def [Fintype V] [DecidableEq V] {T₁ : Set V} {R : Finset V}
    (rep : V → V) (y : CondensedVert T₁ R) :
    condenseWeight rep y = (univ.filter fun x : V ↦ rep x = y.1).card := by rfl

/-- General fiber weight-sum vertex weights for condensed representatives (`arXiv:2302.01227v1`,
Section 6.2, line 674), assigning to `y` the sum of `w x` over its `rep`-fiber. -/
noncomputable def condenseWeightSum [Fintype V] [DecidableEq V] {T₁ : Set V} {R : Finset V}
    (w : V → ℕ) (rep : V → V) (y : CondensedVert T₁ R) : ℕ :=
  ∑ x ∈ univ.filter fun x : V ↦ rep x = y.1, w x

theorem condenseWeightSum_def [Fintype V] [DecidableEq V] {T₁ : Set V} {R : Finset V}
    (w : V → ℕ) (rep : V → V) (y : CondensedVert T₁ R) :
    condenseWeightSum w rep y = ∑ x ∈ univ.filter fun x : V ↦ rep x = y.1, w x := by rfl

theorem condenseWeight_eq_condenseWeightSum [Fintype V] [DecidableEq V] {T₁ : Set V}
    {R : Finset V} (rep : V → V) :
    condenseWeight (T₁ := T₁) (R := R) rep = condenseWeightSum (fun _ ↦ 1) rep := by
  funext y
  rw [condenseWeight_def, condenseWeightSum_def, card_eq_sum_ones]

theorem condensedBridgeHom_isComponentBridgeCut {v : V} {T₁ T₂ : Set V}
    (hCut : IsComponentBridgeCut Q v T₁ T₂) (R : Finset V) :
    IsComponentBridgeCut
      (SimplifiedBridgeHom (fun x y : CondensedVert T₁ R ↦ Q x.1 y.1)
        ⟨v, Or.inl hCut.mem_cut⟩ { x : CondensedVert T₁ R | x.1 ∉ T₁ })
      ⟨v, Or.inl hCut.mem_cut⟩
      { x : CondensedVert T₁ R | x.1 ∈ T₁ } { x : CondensedVert T₁ R | x.1 ∉ T₁ } where
  mem_cut := hCut.mem_cut
  union_eq := by ext x; simp [em]
  disjoint := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2 hx1
  no_arrow_left_right := fun _ _ hxv _ hy ↦ ⟨fun
    | .orig _ hy' _ _ => hy' hy | .toCut _ => hy hCut.mem_cut | .fromCut _ => hxv rfl⟩
  no_arrow_right_left := fun _ hx _ _ hyv ↦ ⟨fun
    | .orig hx' _ _ _ => hx' hx | .toCut _ => hyv rfl | .fromCut _ => hx hCut.mem_cut⟩

private def condensedLeftArcEquiv {v : V} {T₁ : Set V} (hv : v ∈ T₁) (R : Finset V)
    {x y : CondensedVert T₁ R} (hx1 : x.1 ∈ T₁) (hy1 : y.1 ∈ T₁)
    (hvv : ¬ (x = ⟨v, Or.inl hv⟩ ∧ y = ⟨v, Or.inl hv⟩)) :
    Q x.1 y.1 ≃ SimplifiedBridgeHom (fun p q : CondensedVert T₁ R ↦ Q p.1 q.1)
      ⟨v, Or.inl hv⟩ { p : CondensedVert T₁ R | p.1 ∉ T₁ } x y where
  toFun e₀ := SimplifiedBridgeHom.orig (by simp [hx1]) (by simp [hy1]) hvv e₀
  invFun := fun
    | .orig _ _ _ e₀ => e₀
    | .toCut ht => False.elim (ht hx1)
    | .fromCut ht => False.elim (ht hy1)
  left_inv _ := rfl
  right_inv e := by
    cases e with
    | orig _ _ _ _ => rfl
    | toCut ht => exact False.elim (ht hx1)
    | fromCut ht => exact False.elim (ht hy1)

private lemma condenseProj_eq_key_iff {v k : V} {T₁ T₂ : Set V}
    (hCut : IsComponentBridgeCut Q v T₁ T₂) (hk : k ∈ T₁) (R : Finset V)
    (hRSub : ∀ r ∈ R, r ∈ T₂) (rep : V → V)
    (hRepLeft : ∀ x ∈ T₁, rep x = x) (hRepRight : ∀ t ∈ T₂, rep t ∈ R)
    (hMem : ∀ x : V, rep x ∈ T₁ ∨ rep x ∈ R) (x : V) :
    condenseProj rep hMem x = ⟨k, Or.inl hk⟩ ↔ x = k := by
  rw [Subtype.ext_iff, condenseProj_val]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hRepLeft k hk⟩
  rcases hCut.mem_cases x with hx1 | hx2
  · exact (hRepLeft x hx1).symm.trans h
  · have hrk : rep x = k := h
    exact False.elim
      (Set.disjoint_left.mp hCut.disjoint hk (hrk ▸ hRSub (rep x) (hRepRight x hx2)))

variable {K : Type w} [Fintype V] [∀ x y, Fintype (Q x y)]
  [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

omit [IsOrderedAddMonoid K] in
/-- If `k ∈ S`, then `(G \ S) \ {k} = G \ S`, so
`weightedAllPairsVitality (deleteVertsCap cap S) w k = 0`. -/
@[simp]
theorem weightedAllPairsVitality_deleteVertsCap_of_mem (cap : Assignment Q K) (w : V → ℕ)
    {k : V} {S : Set V} (hk : k ∈ S) :
    weightedAllPairsVitality (deleteVertsCap cap S) w k = 0 := by
  classical
  have hEq : S ∪ {k} = S := Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hk)
  rw [weightedAllPairsVitality_eq_sum]
  refine sum_eq_zero fun s _ ↦ sum_eq_zero fun t _ ↦ ?_
  rw [pairVitality_def, deleteVertsCap_deleteVertsCap, hEq, sub_self, smul_zero]

/-- Bridge-simplified capacity assignment on the condensed graph `CondensedVert T₁ R`
(`arXiv:2302.01227v1`, Section 6.2), assigning `maxFlowVal cap t.1 v` and `maxFlowVal cap v t.1`
to the condensed bridge arcs incident to `t ∈ R`. -/
noncomputable def condensedBridgeCap
    (cap : Assignment Q K) (v : V) {T₁ : Set V} (hv : v ∈ T₁) (R : Finset V) :
    Assignment
      (SimplifiedBridgeHom (fun a b : CondensedVert T₁ R ↦ Q a.1 b.1)
        ⟨v, Or.inl hv⟩ { a : CondensedVert T₁ R | a.1 ∉ T₁ }) K :=
  fun x y e ↦ match e with
  | .orig _ _ _ e₀ => cap e₀
  | .toCut _ => maxFlowVal cap x.1 v
  | .fromCut _ => maxFlowVal cap v y.1

omit [IsOrderedAddMonoid K] in
@[simp]
theorem condensedBridgeCap_orig (cap : Assignment Q K) (v : V) {T₁ : Set V} (hv : v ∈ T₁)
    (R : Finset V) {x y : CondensedVert T₁ R}
    (hx : x ∉ { a : CondensedVert T₁ R | a.1 ∉ T₁ })
    (hy : y ∉ { a : CondensedVert T₁ R | a.1 ∉ T₁ })
    (hvv : ¬ (x = ⟨v, Or.inl hv⟩ ∧ y = ⟨v, Or.inl hv⟩)) (e₀ : Q x.1 y.1) :
    condensedBridgeCap cap v hv R (.orig hx hy hvv e₀) = cap e₀ := by rfl

omit [IsOrderedAddMonoid K] in
@[simp]
theorem condensedBridgeCap_toCut (cap : Assignment Q K) (v : V) {T₁ : Set V} (hv : v ∈ T₁)
    (R : Finset V) {t : CondensedVert T₁ R} (ht : t.1 ∉ T₁) :
    condensedBridgeCap cap v hv R (.toCut ht) = maxFlowVal cap t.1 v := by rfl

omit [IsOrderedAddMonoid K] in
@[simp]
theorem condensedBridgeCap_fromCut (cap : Assignment Q K) (v : V) {T₁ : Set V} (hv : v ∈ T₁)
    (R : Finset V) {t : CondensedVert T₁ R} (ht : t.1 ∉ T₁) :
    condensedBridgeCap cap v hv R (.fromCut ht) = maxFlowVal cap v t.1 := by rfl

omit [IsOrderedAddMonoid K] in
theorem condensedBridgeCap_nonneg
    {cap : Assignment Q K} (hcap : 0 ≤ cap) (v : V) {T₁ : Set V} (hv : v ∈ T₁) (R : Finset V) :
    0 ≤ condensedBridgeCap cap v hv R := fun x y e ↦ by
  cases e with
  | orig _ _ _ e => exact hcap x.1 y.1 e
  | toCut _ => exact maxFlowVal_nonneg cap x.1 v
  | fromCut _ => exact maxFlowVal_nonneg cap v y.1

omit [LinearOrder K] [IsOrderedAddMonoid K] in
private lemma arrowSum_condensed_filter_T₁_eq [DecidableEq V] {v : V} {T₁ : Set V}
    (hv : v ∈ T₁) (R : Finset V) [Fintype (CondensedVert T₁ R)]
    [DecidablePred fun u : V ↦ u ∈ T₁]
    [DecidablePred fun x : CondensedVert T₁ R ↦ x.1 ∈ T₁]
    (d' : Assignment (SimplifiedBridgeHom (fun p q : CondensedVert T₁ R ↦ Q p.1 q.1)
      ⟨v, Or.inl hv⟩ { p : CondensedVert T₁ R | p.1 ∉ T₁ }) K)
    (d : Assignment Q K) (C : Finset V) (C' : Finset (CondensedVert T₁ R))
    (hCorr : ∀ x : CondensedVert T₁ R, x.1 ∈ T₁ → (x ∈ C' ↔ x.1 ∈ C))
    (hAgree : ∀ {x y : CondensedVert T₁ R} (hx : x.1 ∈ T₁) (hy : y.1 ∈ T₁)
      (hvv : ¬ (x = ⟨v, Or.inl hv⟩ ∧ y = ⟨v, Or.inl hv⟩)) (e : Q x.1 y.1),
      d' (.orig (by simp [hx]) (by simp [hy]) hvv e) = d e) :
    (∑ x ∈ C'.filter (fun x : CondensedVert T₁ R ↦ x.1 ∈ T₁),
      ∑ y ∈ C'ᶜ.filter (fun y : CondensedVert T₁ R ↦ y.1 ∈ T₁),
        ∑ e : SimplifiedBridgeHom (fun p q : CondensedVert T₁ R ↦ Q p.1 q.1)
          ⟨v, Or.inl hv⟩ { p : CondensedVert T₁ R | p.1 ∉ T₁ } x y, d' e) =
    ∑ u ∈ C.filter (fun u : V ↦ u ∈ T₁),
      ∑ w ∈ Cᶜ.filter (fun w : V ↦ w ∈ T₁), ∑ e : Q u w, d e := by
  classical
  refine sum_bij (fun x _ ↦ x.1)
    (fun x hx ↦ mem_filter.mpr
      ⟨(hCorr x (mem_filter.mp hx).2).mp (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, Or.inl (mem_filter.mp hu).2⟩,
      mem_filter.mpr ⟨(hCorr _ (mem_filter.mp hu).2).mpr (mem_filter.mp hu).1,
        (mem_filter.mp hu).2⟩, rfl⟩)
    fun x hx ↦ ?_
  refine sum_bij (fun y _ ↦ y.1)
    (fun y hy ↦ mem_filter.mpr ⟨mem_compl.mpr fun hMem ↦
      mem_compl.mp (mem_filter.mp hy).1 ((hCorr y (mem_filter.mp hy).2).mpr hMem),
      (mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, Or.inl (mem_filter.mp hw).2⟩, mem_filter.mpr ⟨mem_compl.mpr fun hMem ↦
      mem_compl.mp (mem_filter.mp hw).1 ((hCorr _ (mem_filter.mp hw).2).mp hMem),
      (mem_filter.mp hw).2⟩, rfl⟩)
    fun y hy ↦ ?_
  have hx1 := (mem_filter.mp hx).2; have hy1 := (mem_filter.mp hy).2
  have hvv : ¬ (x = ⟨v, Or.inl hv⟩ ∧ y = ⟨v, Or.inl hv⟩) := fun ⟨h1, h2⟩ ↦
    mem_compl.mp (mem_filter.mp hy).1 ((h2.trans h1.symm) ▸ (mem_filter.mp hx).1)
  exact (Fintype.sum_equiv (condensedLeftArcEquiv hv R hx1 hy1 hvv)
    (fun e ↦ d e) (fun e ↦ d' e) fun e₀ ↦ (hAgree hx1 hy1 hvv e₀).symm).symm

omit [Fintype V] [∀ x y, Fintype (Q x y)] in
private lemma sum_filter_le_sum {α : Type*} (A B : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (g : α → α → K) (hg : ∀ x y, 0 ≤ g x y) :
    (∑ x ∈ A.filter p, ∑ y ∈ B.filter q, g x y) ≤ ∑ x ∈ A, ∑ y ∈ B, g x y :=
  (sum_le_sum fun x _ ↦ sum_le_sum_of_subset_of_nonneg (filter_subset q B)
    fun y _ _ ↦ hg x y).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset p A)
      fun x _ _ ↦ sum_nonneg fun y _ ↦ hg x y)

omit [Fintype V] [∀ x y, Fintype (Q x y)] [LinearOrder K] [IsOrderedAddMonoid K] in
private lemma arrowSum_eq_filter_of_tail {α : Type*} {R : α → α → Type*} [Fintype α]
    [∀ x y, Fintype (R x y)] [DecidableEq α] (d : Assignment R K) (A : Finset α)
    (p : α → Prop) [DecidablePred p]
    (hTail : ∀ x ∈ A, ∀ y ∈ Aᶜ, ¬ (p x ∧ p y) → (∑ e : R x y, d e) = 0) :
    arrowSum d A Aᶜ = ∑ x ∈ A.filter p, ∑ y ∈ Aᶜ.filter p, ∑ e : R x y, d e := by
  have h1 : (∑ x ∈ A.filter fun x ↦ ¬ p x, ∑ y ∈ Aᶜ, ∑ e : R x y, d e) = 0 :=
    sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦
      hTail x (mem_filter.mp hx).1 y hy fun h ↦ (mem_filter.mp hx).2 h.1
  rw [arrowSum_def, ← sum_filter_add_sum_filter_not A p, h1, add_zero]
  refine sum_congr rfl fun x hx ↦ ?_
  have h2 : (∑ y ∈ Aᶜ.filter fun y ↦ ¬ p y, ∑ e : R x y, d e) = 0 := sum_eq_zero fun y hy ↦
    hTail x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 fun h ↦ (mem_filter.mp hy).2 h.2
  rw [← sum_filter_add_sum_filter_not Aᶜ p, h2, add_zero]

theorem maxFlowVal_condensed_left_eq {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂)
    (R : Finset V) [Fintype (CondensedVert T₁ R)]
    {a b : CondensedVert T₁ R} (ha : a.1 ∈ T₁) (hb : b.1 ∈ T₁) :
    maxFlowVal (condensedBridgeCap c v hCut.mem_cut R) a b = maxFlowVal c a.1 b.1 := by
  classical
  let v' : CondensedVert T₁ R := ⟨v, Or.inl hCut.mem_cut⟩
  have hCut' := condensedBridgeHom_isComponentBridgeCut hCut R
  let c' := condensedBridgeCap c v hCut.mem_cut R
  have hc' : 0 ≤ c' := condensedBridgeCap_nonneg hc v hCut.mem_cut R
  rcases eq_or_ne a b with rfl | hab
  · simp
  · have hab1 : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    refine le_antisymm ?_ ?_
    · obtain ⟨C, haC, hbC, hMono, hC⟩ := exists_monochromatic_cut_eq_maxFlowVal hc hCut hab1 ha hb
      let C' : Finset (CondensedVert T₁ R) := univ.filter fun x ↦ x.1 ∈ C
      have hTail : ∀ x ∈ C', ∀ y ∈ C'ᶜ, ¬ (x.1 ∈ T₁ ∧ y.1 ∈ T₁) →
          (∑ e : SimplifiedBridgeHom _ _ _ x y, c' e) = 0 := fun x hx y hy hNot ↦ by
        have hxC : x.1 ∈ C := (mem_filter.mp hx).2
        have hyC : y.1 ∉ C := fun h ↦ mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _, h⟩)
        by_cases hx1 : x.1 ∈ T₁
        · have hy1 : y.1 ∉ T₁ := fun h ↦ hNot ⟨hx1, h⟩
          by_cases hxv : x.1 = v
          · exact absurd ((hMono y.1 ((hCut.mem_cases y.1).resolve_left hy1)).mpr (hxv ▸ hxC)) hyC
          · exact sum_eq_zero fun e _ ↦ (hCut'.no_arrow_left_right x hx1
              (fun h ↦ hxv (congrArg Subtype.val h)) y hy1).elim e
        · have hvC : v ∈ C := (hMono x.1 ((hCut.mem_cases x.1).resolve_left hx1)).mp hxC
          by_cases hy1 : y.1 ∈ T₁
          · by_cases hyv : y.1 = v
            · exact absurd (hyv ▸ hvC) hyC
            · exact sum_eq_zero fun e _ ↦ (hCut'.no_arrow_right_left x hx1 y hy1
                (fun h ↦ hyv (congrArg Subtype.val h))).elim e
          · exact absurd ((hMono y.1 ((hCut.mem_cases y.1).resolve_left hy1)).mpr hvC) hyC
      have hCutLe : arrowSum c' C' C'ᶜ ≤ arrowSum c C Cᶜ := by
        rw [arrowSum_eq_filter_of_tail c' C' (fun x ↦ x.1 ∈ T₁) hTail, arrowSum_def,
          arrowSum_condensed_filter_T₁_eq hCut.mem_cut R c' c C C'
            (fun _ _ ↦ by simp [C']) (fun _ _ _ _ ↦ rfl)]
        exact sum_filter_le_sum C Cᶜ _ _ _ fun _ _ ↦ sum_nonneg fun _ _ ↦ hc _ _ _
      exact (maxFlowVal_le_arrowSum hc' (by simp [C', haC]) (by simp [C', hbC])).trans
        (hCutLe.trans_eq hC.symm)
    · obtain ⟨C', haC', hbC', hMono', hC'⟩ :=
        exists_monochromatic_cut_eq_maxFlowVal hc' hCut' hab ha hb
      let C : Finset V := univ.filter fun u ↦
        (∃ x : CondensedVert T₁ R, x.1 = u ∧ x ∈ C') ∨ (u ∈ T₂ ∧ v' ∈ C')
      have hMemC : ∀ z : V, z ∈ C ↔
          (∃ x : CondensedVert T₁ R, x.1 = z ∧ x ∈ C') ∨ (z ∈ T₂ ∧ v' ∈ C') :=
        fun z ↦ by simp [C]
      have haC : a.1 ∈ C := (hMemC a.1).mpr (Or.inl ⟨a, rfl, haC'⟩)
      have hbC : b.1 ∉ C := fun hbMem ↦ by
        rcases (hMemC b.1).mp hbMem with ⟨x, hxVal, hxC'⟩ | ⟨hb2, _⟩
        · exact hbC' ((Subtype.ext hxVal : x = b) ▸ hxC')
        · exact Set.disjoint_left.mp hCut.disjoint hb hb2
      have hCorr : ∀ x : CondensedVert T₁ R, x.1 ∈ T₁ → (x ∈ C' ↔ x.1 ∈ C) := fun x hx1 ↦ by
        rw [hMemC]; refine ⟨fun hx ↦ Or.inl ⟨x, rfl, hx⟩, ?_⟩
        rintro (⟨z, hzVal, hzC'⟩ | ⟨hx2, _⟩)
        · exact (Subtype.ext hzVal : z = x) ▸ hzC'
        · exact False.elim (Set.disjoint_left.mp hCut.disjoint hx1 hx2)
      have hTail : ∀ u ∈ C, ∀ w ∈ Cᶜ, ¬ (u ∈ T₁ ∧ w ∈ T₁) → (∑ e : Q u w, c e) = 0 :=
        fun u hu w hw hNot ↦ by
        have hwC : w ∉ C := mem_compl.mp hw
        by_cases hu1 : u ∈ T₁
        · have hw2 : w ∈ T₂ := (hCut.mem_cases w).resolve_left fun hw1 ↦ hNot ⟨hu1, hw1⟩
          by_cases huv : u = v
          · exact absurd ((hMemC w).mpr (Or.inr ⟨hw2,
              (hCorr v' hCut.mem_cut).mpr (by simpa [v', huv] using hu)⟩)) hwC
          · exact sum_eq_zero fun e _ ↦ (hCut.no_arrow_left_right u hu1 huv w hw2).elim e
        · have hu2 : u ∈ T₂ := (hCut.mem_cases u).resolve_left hu1
          have hv'C' : v' ∈ C' := by
            rcases (hMemC u).mp hu with ⟨x, rfl, hxC'⟩ | ⟨_, hv'⟩
            · exact (hMono' x hu1).mp hxC'
            · exact hv'
          by_cases hw1 : w ∈ T₁
          · by_cases hwv : w = v
            · exact absurd ((hMemC w).mpr (Or.inl ⟨v', hwv.symm, hv'C'⟩)) hwC
            · exact sum_eq_zero fun e _ ↦ (hCut.no_arrow_right_left u hu2 w hw1 hwv).elim e
          · exact absurd ((hMemC w).mpr
              (Or.inr ⟨(hCut.mem_cases w).resolve_left hw1, hv'C'⟩)) hwC
      have hCutLe : arrowSum c C Cᶜ ≤ arrowSum c' C' C'ᶜ := by
        rw [arrowSum_eq_filter_of_tail c C (fun u ↦ u ∈ T₁) hTail, arrowSum_def,
          ← arrowSum_condensed_filter_T₁_eq hCut.mem_cut R c' c C C' hCorr fun _ _ _ _ ↦ rfl]
        exact sum_filter_le_sum C' C'ᶜ _ _ _ fun _ _ ↦ sum_nonneg fun _ _ ↦ hc' _ _ _
      exact (maxFlowVal_le_arrowSum hc haC hbC).trans (hCutLe.trans_eq hC'.symm)

omit [IsOrderedAddMonoid K] in
private lemma arrowSum_condensed_singleton [DecidableEq V] (c : Assignment Q K) {v : V}
    {T₁ : Set V} (hv : v ∈ T₁) (R : Finset V) [Fintype (CondensedVert T₁ R)]
    {z : CondensedVert T₁ R} (hz : z.1 ∉ T₁) :
    arrowSum (condensedBridgeCap c v hv R) ({z} : Finset _) ({z}ᶜ) = maxFlowVal c z.1 v := by
  classical
  rw [arrowSum_def, sum_singleton, sum_eq_single (⟨v, Or.inl hv⟩ : CondensedVert T₁ R)
    (fun w _ hw ↦ by
      have : IsEmpty (SimplifiedBridgeHom (fun p q : CondensedVert T₁ R ↦ Q p.1 q.1)
          ⟨v, Or.inl hv⟩ { p : CondensedVert T₁ R | p.1 ∉ T₁ } z w) :=
        ⟨fun | .orig h _ _ _ => h hz | .toCut _ => hw rfl | .fromCut _ => hz hv⟩
      simp)
    (fun h ↦ False.elim (h (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr
      fun e ↦ hz (congrArg Subtype.val e ▸ hv)))))]
  refine (sum_eq_single (SimplifiedBridgeHom.toCut hz) (fun e _ he ↦ by
    cases e with
    | orig h _ _ _ => exact False.elim (h hz)
    | toCut _ => exact absurd rfl he
    | fromCut _ => exact False.elim (hz hv)) (fun h ↦ absurd (mem_univ _) h)).trans rfl

omit [IsOrderedAddMonoid K] in
private lemma arrowSum_condensed_compl_singleton [DecidableEq V] (c : Assignment Q K)
    {v : V} {T₁ : Set V} (hv : v ∈ T₁) (R : Finset V) [Fintype (CondensedVert T₁ R)]
    {z : CondensedVert T₁ R} (hz : z.1 ∉ T₁) :
    arrowSum (condensedBridgeCap c v hv R) ({z}ᶜ : Finset _) ({z}ᶜ)ᶜ = maxFlowVal c v z.1 := by
  classical
  rw [compl_compl, arrowSum_def, sum_eq_single (⟨v, Or.inl hv⟩ : CondensedVert T₁ R)
    (fun u _ hu ↦ by
      have : IsEmpty (SimplifiedBridgeHom (fun p q : CondensedVert T₁ R ↦ Q p.1 q.1)
          ⟨v, Or.inl hv⟩ { p : CondensedVert T₁ R | p.1 ∉ T₁ } u z) :=
        ⟨fun | .orig _ h _ _ => h hz | .toCut _ => hz hv | .fromCut _ => hu rfl⟩
      simp)
    (fun h ↦ False.elim (h (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr
      fun e ↦ hz (congrArg Subtype.val e ▸ hv))))), sum_singleton]
  refine (sum_eq_single (SimplifiedBridgeHom.fromCut hz) (fun e _ he ↦ by
    cases e with
    | orig _ h _ _ => exact False.elim (h hz)
    | toCut _ => exact False.elim (hz hv)
    | fromCut _ => exact absurd rfl he) (fun h ↦ absurd (mem_univ _) h)).trans rfl

theorem maxFlowVal_condensed_toCut {c : Assignment Q K} (hc : 0 ≤ c) {v : V}
    {T₁ : Set V} (hv : v ∈ T₁) (R : Finset V) [Fintype (CondensedVert T₁ R)]
    {z : CondensedVert T₁ R} (hz : z.1 ∉ T₁) :
    maxFlowVal (condensedBridgeCap c v hv R) z ⟨v, Or.inl hv⟩ = maxFlowVal c z.1 v := by
  classical
  let c' := condensedBridgeCap c v hv R
  have hc' : 0 ≤ c' := condensedBridgeCap_nonneg hc v hv R
  have hzv : z ≠ ⟨v, Or.inl hv⟩ := fun h ↦ hz (congrArg Subtype.val h ▸ hv)
  refine le_antisymm
    ((maxFlowVal_le_arrowSum hc' (mem_singleton_self z)
      (Finset.notMem_singleton.mpr hzv.symm)).trans_eq
      (arrowSum_condensed_singleton c hv R hz)) ?_
  obtain ⟨C, hzC, hvC, hC⟩ := exists_cut_arrowSum_eq_maxFlowVal hzv hc'
  exact (single_le_arrowSum hc' hzC (mem_compl.mpr hvC)
    (SimplifiedBridgeHom.toCut hz)).trans_eq hC.symm

theorem maxFlowVal_condensed_fromCut {c : Assignment Q K} (hc : 0 ≤ c) {v : V}
    {T₁ : Set V} (hv : v ∈ T₁) (R : Finset V) [Fintype (CondensedVert T₁ R)]
    {z : CondensedVert T₁ R} (hz : z.1 ∉ T₁) :
    maxFlowVal (condensedBridgeCap c v hv R) ⟨v, Or.inl hv⟩ z = maxFlowVal c v z.1 := by
  classical
  let c' := condensedBridgeCap c v hv R
  have hc' : 0 ≤ c' := condensedBridgeCap_nonneg hc v hv R
  have hvz : (⟨v, Or.inl hv⟩ : CondensedVert T₁ R) ≠ z := fun h ↦ hz (congrArg Subtype.val h ▸ hv)
  refine le_antisymm
    ((maxFlowVal_le_arrowSum hc' (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hvz))
      (fun h ↦ Finset.mem_compl.mp h (mem_singleton_self z))).trans_eq
      (arrowSum_condensed_compl_singleton c hv R hz)) ?_
  obtain ⟨C, hvC, hzC, hC⟩ := exists_cut_arrowSum_eq_maxFlowVal hvz hc'
  exact (single_le_arrowSum hc' hvC (mem_compl.mpr hzC)
    (SimplifiedBridgeHom.fromCut hz)).trans_eq hC.symm

private lemma maxFlowVal_condensed_eq {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂)
    (R : Finset V) [Fintype (CondensedVert T₁ R)]
    (hRSub : ∀ r ∈ R, r ∈ T₂) (rep : V → V)
    (hRepLeft : ∀ x ∈ T₁, rep x = x)
    (hRepRight : ∀ t ∈ T₂, rep t ∈ R ∧
      maxFlowVal c t v = maxFlowVal c (rep t) v ∧
      maxFlowVal c v t = maxFlowVal c v (rep t))
    (hMem : ∀ x : V, rep x ∈ T₁ ∨ rep x ∈ R) {s t : V}
    (hne : condenseProj rep hMem s ≠ condenseProj rep hMem t) :
    maxFlowVal (condensedBridgeCap c v hCut.mem_cut R)
        (condenseProj rep hMem s) (condenseProj rep hMem t) =
      maxFlowVal (simplifiedBridgeCap c v T₂) s t := by
  classical
  let T₁' : Set (CondensedVert T₁ R) := { x | x.1 ∈ T₁ }
  let T₂' : Set (CondensedVert T₁ R) := { x | x.1 ∉ T₁ }
  let v' : CondensedVert T₁ R := ⟨v, Or.inl hCut.mem_cut⟩
  have hCut' := condensedBridgeHom_isComponentBridgeCut hCut R
  let c' := condensedBridgeCap c v hCut.mem_cut R
  have hc' : 0 ≤ c' := condensedBridgeCap_nonneg hc v hCut.mem_cut R
  have hProjLeft : ∀ x (hx : x ∈ T₁), condenseProj rep hMem x = ⟨x, Or.inl hx⟩ :=
    fun x hx ↦ Subtype.ext (hRepLeft x hx)
  have hProjRightMem : ∀ x ∈ T₂, condenseProj rep hMem x ∈ T₂' := fun x hx2 h1 ↦
    Set.disjoint_left.mp hCut.disjoint h1 (hRSub (rep x) (hRepRight x hx2).1)
  have hToCut : ∀ x (hx2 : x ∈ T₂),
      maxFlowVal c' (condenseProj rep hMem x) v' = maxFlowVal c x v := fun x hx2 ↦
    (maxFlowVal_condensed_toCut hc hCut.mem_cut R (hProjRightMem x hx2)).trans
      (hRepRight x hx2).2.1.symm
  have hFromCut : ∀ x (hx2 : x ∈ T₂),
      maxFlowVal c' v' (condenseProj rep hMem x) = maxFlowVal c v x := fun x hx2 ↦
    (maxFlowVal_condensed_fromCut hc hCut.mem_cut R (hProjRightMem x hx2)).trans
      (hRepRight x hx2).2.2.symm
  rcases hCut.mem_cases s with hs1 | hs2 <;> rcases hCut.mem_cases t with ht1 | ht2
  · rw [hProjLeft s hs1, hProjLeft t ht1, maxFlowVal_condensed_left_eq hc hCut R hs1 ht1,
      maxFlowVal_simplifiedBridgeCap_left_eq hc hCut hs1 ht1]
  · rw [maxFlowVal_simplifiedBridgeCap_eq_of_not_both_right hc hCut
      (fun h ↦ Set.disjoint_left.mp hCut.disjoint hs1 h.1)]
    by_cases hsv : s = v
    · rw [show condenseProj rep hMem s = v' from Subtype.ext ((hRepLeft s hs1).trans hsv),
        hFromCut t ht2, hsv]
    · have hsDiff : condenseProj rep hMem s ∈ T₁' \ {v'} := ⟨by simp [T₁', hRepLeft s hs1, hs1],
        fun h ↦ hsv (by simpa [hRepLeft s hs1] using congrArg Subtype.val h)⟩
      rw [maxFlowVal_eq_min_of_cutVertex hc' hCut'.toCutVertexSeparation hsDiff
          (hProjRightMem t ht2), hFromCut t ht2, hProjLeft s hs1,
        maxFlowVal_condensed_left_eq hc hCut R hs1 hCut.mem_cut]
      exact (maxFlowVal_eq_min_of_cutVertex hc hCut.toCutVertexSeparation ⟨hs1, hsv⟩ ht2).symm
  · rw [maxFlowVal_simplifiedBridgeCap_eq_of_not_both_right hc hCut
      (fun h ↦ Set.disjoint_left.mp hCut.disjoint ht1 h.2)]
    by_cases htv : t = v
    · rw [show condenseProj rep hMem t = v' from Subtype.ext ((hRepLeft t ht1).trans htv),
        hToCut s hs2, htv]
    · have htDiff : condenseProj rep hMem t ∈ T₁' \ {v'} := ⟨by simp [T₁', hRepLeft t ht1, ht1],
        fun h ↦ htv (by simpa [hRepLeft t ht1] using congrArg Subtype.val h)⟩
      rw [maxFlowVal_eq_min_of_cutVertex hc' hCut'.toCutVertexSeparation.symm
          (hProjRightMem s hs2) htDiff, hToCut s hs2, hProjLeft t ht1,
        maxFlowVal_condensed_left_eq hc hCut R hCut.mem_cut ht1]
      exact (maxFlowVal_eq_min_of_cutVertex hc
        hCut.toCutVertexSeparation.symm hs2 ⟨ht1, htv⟩).symm
  · rw [maxFlowVal_simplifiedBridgeCap_between_right hc hCut
      (fun h ↦ hne (congrArg (condenseProj rep hMem) h)) hs2 ht2]
    refine le_antisymm (le_min
      ((maxFlowVal_le_arrowSum hc' (mem_singleton_self _)
        (Finset.notMem_singleton.mpr hne.symm)).trans_eq
        ((arrowSum_condensed_singleton c hCut.mem_cut R (hProjRightMem s hs2)).trans
          (hRepRight s hs2).2.1.symm))
      ((maxFlowVal_le_arrowSum hc' (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hne))
        (fun h ↦ Finset.mem_compl.mp h (mem_singleton_self _))).trans_eq
        ((arrowSum_condensed_compl_singleton c hCut.mem_cut R (hProjRightMem t ht2)).trans
          (hRepRight t ht2).2.2.symm))) ?_
    obtain ⟨C, hxC, hyC, hC⟩ := exists_cut_arrowSum_eq_maxFlowVal hne hc'
    by_cases hv'C : v' ∈ C
    · exact ((min_le_right _ _).trans_eq (hFromCut t ht2).symm).trans
        ((maxFlowVal_le_arrowSum hc' hv'C hyC).trans_eq hC.symm)
    · exact ((min_le_left _ _).trans_eq (hToCut s hs2).symm).trans
        ((maxFlowVal_le_arrowSum hc' hxC hv'C).trans_eq hC.symm)

private lemma deleteVertsCap_condensedBridgeCap_of_notMem {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂)
    (R : Finset V) {S : Set V} (hSub : S ⊆ T₁) (hvS : v ∉ S) :
    deleteVertsCap (condensedBridgeCap c v hCut.mem_cut R)
        { x : CondensedVert T₁ R | x.1 ∈ S } =
      condensedBridgeCap (deleteVertsCap c S) v hCut.mem_cut R := by
  classical
  have hSide := fun {x y : V} (hx : x ∈ insert v T₂) (hy : y ∈ insert v T₂) ↦
    maxFlowVal_deleteVertsCap_side_component hc hCut hSub hvS hx hy
  funext x y e; rw [deleteVertsCap_apply]
  cases e with
  | orig _ _ _ e₀ =>
    dsimp only [condensedBridgeCap]; rw [deleteVertsCap_apply]; simp only [Set.mem_ofPred_eq]
  | toCut hx =>
    have hx2 : x.1 ∈ T₂ := (hCut.mem_cases x.1).resolve_left hx
    have hxS : x.1 ∉ S := fun hxS ↦ Set.disjoint_left.mp hCut.disjoint (hSub hxS) hx2
    dsimp only [condensedBridgeCap]
    simp only [Set.mem_ofPred_eq, hxS, hvS, or_self, ↓reduceIte]
    exact (hSide (Set.mem_insert_of_mem v hx2) (Set.mem_insert v T₂)).symm
  | fromCut hy =>
    have hy2 : y.1 ∈ T₂ := (hCut.mem_cases y.1).resolve_left hy
    have hyS : y.1 ∉ S := fun hyS ↦ Set.disjoint_left.mp hCut.disjoint (hSub hyS) hy2
    dsimp only [condensedBridgeCap]
    simp only [Set.mem_ofPred_eq, hyS, hvS, or_self, ↓reduceIte]
    exact (hSide (Set.mem_insert v T₂) (Set.mem_insert_of_mem v hy2)).symm

private lemma repRight_deleteVertsCap {c : Assignment Q K} (hc : 0 ≤ c)
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂)
    (R : Finset V) (hRSub : ∀ r ∈ R, r ∈ T₂) (rep : V → V)
    (hRepRight : ∀ t ∈ T₂, rep t ∈ R ∧
      maxFlowVal c t v = maxFlowVal c (rep t) v ∧ maxFlowVal c v t = maxFlowVal c v (rep t))
    {S : Set V} (hSub : S ⊆ T₁) (hvS : v ∉ S) :
    ∀ t ∈ T₂, rep t ∈ R ∧
      maxFlowVal (deleteVertsCap c S) t v = maxFlowVal (deleteVertsCap c S) (rep t) v ∧
      maxFlowVal (deleteVertsCap c S) v t = maxFlowVal (deleteVertsCap c S) v (rep t) := by
  have hSide := fun {x y : V} (hx : x ∈ insert v T₂) (hy : y ∈ insert v T₂) ↦
    maxFlowVal_deleteVertsCap_side_component hc hCut hSub hvS hx hy
  intro t ht2
  have hR := hRSub _ (hRepRight t ht2).1
  exact ⟨(hRepRight t ht2).1,
    (hSide (Set.mem_insert_of_mem v ht2) (Set.mem_insert v T₂)).trans
      ((hRepRight t ht2).2.1.trans (hSide (Set.mem_insert_of_mem v hR)
        (Set.mem_insert v T₂)).symm),
    (hSide (Set.mem_insert v T₂) (Set.mem_insert_of_mem v ht2)).trans
      ((hRepRight t ht2).2.2.trans (hSide (Set.mem_insert v T₂)
        (Set.mem_insert_of_mem v hR)).symm)⟩

/-- **Component Condensation Theorem (`arXiv:2302.01227v1`, Section 6.2, lines 672–674)**:
given a cut vertex `v ∈ T₁` (`v ≠ k`) separating `T₁` (`k ∈ T₁`) from `T₂`, collapsing vertices in
`T₂` with equal `(maxFlowVal cap t v, maxFlowVal cap v t)` into weighted representatives `R ⊆ T₂`
with fiber weight sum `condenseWeightSum w rep` preserves `weightedAllPairsVitality`. -/
theorem weightedAllPairsVitality_condense_component_eq [DecidableEq V]
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {v k : V} {T₁ T₂ : Set V}
    (hCut : IsComponentBridgeCut Q v T₁ T₂) (hk : k ∈ T₁) (hvk : v ≠ k)
    (R : Finset V) [Fintype (CondensedVert T₁ R)]
    (hRSub : ∀ r ∈ R, r ∈ T₂) (rep : V → V)
    (hRepLeft : ∀ x ∈ T₁, rep x = x)
    (hRepRight : ∀ t ∈ T₂, rep t ∈ R ∧
      maxFlowVal cap t v = maxFlowVal cap (rep t) v ∧
      maxFlowVal cap v t = maxFlowVal cap v (rep t))
    (w : V → ℕ) :
    weightedAllPairsVitality (condensedBridgeCap cap v hCut.mem_cut R)
      (condenseWeightSum w rep) ⟨k, Or.inl hk⟩ = weightedAllPairsVitality cap w k := by
  have hMem : ∀ x : V, rep x ∈ T₁ ∨ rep x ∈ R := fun x ↦
    (hCut.mem_cases x).elim (fun hx1 ↦ Or.inl (by rw [hRepLeft x hx1]; exact hx1))
      (fun hx2 ↦ Or.inr (hRepRight x hx2).1)
  let f : V → CondensedVert T₁ R := condenseProj rep hMem
  let cap' := condensedBridgeCap cap v hCut.mem_cut R
  have hfk : f k = ⟨k, Or.inl hk⟩ := Subtype.ext (hRepLeft k hk)
  have hkFiber : ∀ x : V, f x = f k ↔ x = k := fun x ↦ hfk.symm ▸
    condenseProj_eq_key_iff hCut hk R hRSub rep hRepLeft (fun t ht ↦ (hRepRight t ht).1) hMem x
  have hDelCap : deleteVertsCap cap' {f k} =
      condensedBridgeCap (deleteVertsCap cap {k}) v hCut.mem_cut R := by
    rw [show ({f k} : Set _) = { x | x.1 ∈ ({k} : Set V) } by ext x; simp [hfk, Subtype.ext_iff]]
    exact deleteVertsCap_condensedBridgeCap_of_notMem hcap hCut R
      (Set.singleton_subset_iff.mpr hk) hvk
  have hRepRightDel := repRight_deleteVertsCap hcap hCut R hRSub rep hRepRight
    (Set.singleton_subset_iff.mpr hk) hvk
  have hBridgeCut := simplifiedBridgeHom_isComponentBridgeCut hCut
  rw [← hfk]
  refine (weightedAllPairsVitality_condense_eq (cap := simplifiedBridgeCap cap v T₂)
    f w (condenseWeightSum w rep) k
    (fun y ↦ by simp only [condenseWeightSum_def, f, condenseProj_val, Subtype.ext_iff])
    hkFiber
    (fun s _ t _ hne ↦ by
      rw [pairVitality_def, pairVitality_def, hDelCap,
        maxFlowVal_condensed_eq hcap hCut R hRSub rep hRepLeft hRepRight hMem hne,
        maxFlowVal_condensed_eq (deleteVertsCap_nonneg hcap {k}) hCut R hRSub rep
          hRepLeft hRepRightDel hMem hne,
        deleteVertsCap_simplifiedBridgeCap_of_notMem hcap hCut
          (Set.singleton_subset_iff.mpr hk) hvk])
    (fun s _ t _ hEq ↦ by
      have hRepEq : rep s = rep t := congrArg Subtype.val hEq
      rcases hCut.mem_cases s with hs1 | hs2 <;> rcases hCut.mem_cases t with ht1 | ht2
      · have hst : s = t := (hRepLeft s hs1).symm.trans (hRepEq.trans (hRepLeft t ht1))
        subst hst; exact pairVitality_self _ _ _
      · exact False.elim (Set.disjoint_left.mp hCut.disjoint hs1
          ((hRepLeft s hs1) ▸ hRepEq ▸ hRSub _ (hRepRight t ht2).1))
      · exact False.elim (Set.disjoint_left.mp hCut.disjoint
          ((hRepEq.trans (hRepLeft t ht1)) ▸ ht1) (hRSub _ (hRepRight s hs2).1))
      · rw [pairVitality_def, maxFlowVal_deleteVertsCap_eq_of_cutVertex_side
          (simplifiedBridgeCap_nonneg hcap v T₂) hBridgeCut.toCutVertexSeparation.symm
          (Set.mem_insert_of_mem v hs2) (Set.mem_insert_of_mem v ht2)
          ⟨hk, fun h ↦ hvk h.symm⟩, sub_self])).trans ?_
  simpa [deleteVertsCap_empty] using
    weightedAllPairsVitality_simplifiedBridgeCap_deleteVertsCap hcap hCut hk hvk w
      (Set.empty_subset T₁)

omit [IsOrderedAddMonoid K] in
private lemma arrowSum_condensed_deleteVertsCap_eq [DecidableEq V] (c : Assignment Q K)
    {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂)
    (R : Finset V) [Fintype (CondensedVert T₁ R)]
    {U : Set V} (hvU : v ∈ U) (C : Finset V) (C' : Finset (CondensedVert T₁ R))
    (hCT₁ : ∀ u ∈ C, u ∈ T₁) (hC'T₁ : ∀ x ∈ C', x.1 ∈ T₁)
    (hCorr : ∀ x : CondensedVert T₁ R, x.1 ∈ T₁ → (x ∈ C' ↔ x.1 ∈ C)) :
    arrowSum (deleteVertsCap (condensedBridgeCap c v hCut.mem_cut R)
        { x : CondensedVert T₁ R | x.1 ∈ U }) C' C'ᶜ =
      arrowSum (deleteVertsCap c U) C Cᶜ := by
  classical
  let d' := deleteVertsCap (condensedBridgeCap c v hCut.mem_cut R)
    { x : CondensedVert T₁ R | x.1 ∈ U }
  let d := deleteVertsCap c U
  have hCut' := condensedBridgeHom_isComponentBridgeCut hCut R
  have hSplitL : arrowSum d' C' C'ᶜ = ∑ x ∈ C'.filter (fun x ↦ x.1 ∈ T₁),
      ∑ y ∈ C'ᶜ.filter (fun y ↦ y.1 ∈ T₁), ∑ e : SimplifiedBridgeHom _ _ _ x y, d' e := by
    refine arrowSum_eq_filter_of_tail d' C' (fun x ↦ x.1 ∈ T₁) fun x hx y _ hNot ↦ ?_
    have hy1 : y.1 ∉ T₁ := fun hy1 ↦ hNot ⟨hC'T₁ x hx, hy1⟩
    by_cases hxv : x = ⟨v, Or.inl hCut.mem_cut⟩
    · exact sum_eq_zero fun e _ ↦ deleteVertsCap_apply_of_mem_left _ (hxv ▸ hvU) e
    · have := hCut'.no_arrow_left_right x (hC'T₁ x hx) hxv y hy1; simp
  have hSplitR : arrowSum d C Cᶜ = ∑ u ∈ C.filter (fun u : V ↦ u ∈ T₁),
      ∑ w ∈ Cᶜ.filter (fun w : V ↦ w ∈ T₁), ∑ e : Q u w, d e := by
    refine arrowSum_eq_filter_of_tail d C (· ∈ T₁) fun u hu w _ hNot ↦ ?_
    have hw2 : w ∈ T₂ := (hCut.mem_cases w).resolve_left fun hw1 ↦ hNot ⟨hCT₁ u hu, hw1⟩
    by_cases huv : u = v
    · exact sum_eq_zero fun e _ ↦ deleteVertsCap_apply_of_mem_left c (huv ▸ hvU) e
    · have := hCut.no_arrow_left_right u (hCT₁ u hu) huv w hw2; simp
  change arrowSum d' C' C'ᶜ = arrowSum d C Cᶜ; rw [hSplitL, hSplitR]
  refine arrowSum_condensed_filter_T₁_eq hCut.mem_cut R d' d C C' hCorr fun hx hy hvv e ↦ ?_
  dsimp only [d', d]; rw [deleteVertsCap_apply, deleteVertsCap_apply]
  simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl

private lemma maxFlowVal_condensed_deleteVertsCap_left_eq_of_cutMem {c : Assignment Q K}
    (hc : 0 ≤ c) {v : V} {T₁ T₂ : Set V} (hCut : IsComponentBridgeCut Q v T₁ T₂)
    (R : Finset V) [Fintype (CondensedVert T₁ R)]
    {U : Set V} (hvU : v ∈ U) {a b : CondensedVert T₁ R} (ha : a.1 ∈ T₁) :
    maxFlowVal (deleteVertsCap (condensedBridgeCap c v hCut.mem_cut R)
        { x : CondensedVert T₁ R | x.1 ∈ U }) a b =
      maxFlowVal (deleteVertsCap c U) a.1 b.1 := by
  classical
  let d' := deleteVertsCap (condensedBridgeCap c v hCut.mem_cut R)
    { x : CondensedVert T₁ R | x.1 ∈ U }
  let d := deleteVertsCap c U
  have hd' : 0 ≤ d' := deleteVertsCap_nonneg (condensedBridgeCap_nonneg hc v hCut.mem_cut R) _
  have hd : 0 ≤ d := deleteVertsCap_nonneg hc U
  have hCut' := condensedBridgeHom_isComponentBridgeCut hCut R
  change maxFlowVal d' a b = maxFlowVal d a.1 b.1
  rcases eq_or_ne a b with rfl | hab
  · simp
  · have hab1 : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    refine le_antisymm ?_ ?_
    · obtain ⟨C, haC, hbC, hOut, hC⟩ := exists_left_restricted_cut_eq_maxFlowVal hd hCut
        (fun y e ↦ deleteVertsCap_apply_of_mem_left c hvU e) hab1 ha
      let C' : Finset (CondensedVert T₁ R) := univ.filter fun x ↦ x.1 ∈ C
      have hEq := arrowSum_condensed_deleteVertsCap_eq c hCut R hvU C C'
        (fun u hu ↦ (hCut.mem_cases u).resolve_right fun hu2 ↦ hOut u hu2 hu)
        (fun x hx ↦ (hCut.mem_cases x.1).resolve_right fun hx2 ↦
          hOut x.1 hx2 (mem_filter.mp hx).2)
        (fun x _ ↦ by simp [C'])
      exact (maxFlowVal_le_arrowSum hd' (by simp [C', haC]) (by simp [C', hbC])).trans_eq
        (hEq.trans hC.symm)
    · obtain ⟨C', haC', hbC', hOut', hC'⟩ := exists_left_restricted_cut_eq_maxFlowVal hd' hCut'
        (fun y e ↦ deleteVertsCap_apply_of_mem_left (condensedBridgeCap c v hCut.mem_cut R)
          (show (⟨v, Or.inl hCut.mem_cut⟩ : CondensedVert T₁ R) ∈ { x | x.1 ∈ U } from hvU) e)
        hab ha
      let C : Finset V := univ.filter fun u ↦ ∃ x : CondensedVert T₁ R, x.1 = u ∧ x ∈ C'
      have hMemC : ∀ z, z ∈ C ↔ ∃ x : CondensedVert T₁ R, x.1 = z ∧ x ∈ C' := fun z ↦ by simp [C]
      have hEq := arrowSum_condensed_deleteVertsCap_eq c hCut R hvU C C'
        (fun u hu ↦ by
          obtain ⟨x, rfl, hxC'⟩ := (hMemC u).mp hu; by_contra hx; exact hOut' x hx hxC')
        (fun x hx ↦ by by_contra hx1; exact hOut' x hx1 hx)
        (fun x _ ↦ ⟨fun hx ↦ (hMemC x.1).mpr ⟨x, rfl, hx⟩, fun h ↦ by
          obtain ⟨z, hz, hzC'⟩ := (hMemC x.1).mp h; exact (Subtype.ext hz : z = x) ▸ hzC'⟩)
      exact (maxFlowVal_le_arrowSum hd ((hMemC a.1).mpr ⟨a, rfl, haC'⟩) fun hbC ↦ by
        obtain ⟨x, hx, hxC'⟩ := (hMemC b.1).mp hbC
        exact hbC' ((Subtype.ext hx : x = b) ▸ hxC')).trans_eq (hEq.symm.trans hC'.symm)

/-- **Component Condensation under Vertex Deletion (`arXiv:2302.01227v1`, Section 6.2,
lines 672–676)**: for any removal set `S ⊆ T₁` and vertex weights `w : V → ℕ`, deleting the
image of `S` in the condensed weighted graph preserves `weightedAllPairsVitality`. -/
theorem weightedAllPairsVitality_condense_deleteVertsCap [DecidableEq V]
    {cap : Assignment Q K} (hcap : 0 ≤ cap) {v k : V} {T₁ T₂ : Set V}
    (hCut : IsComponentBridgeCut Q v T₁ T₂) (hk : k ∈ T₁) (hvk : v ≠ k)
    (R : Finset V) [Fintype (CondensedVert T₁ R)]
    (hRSub : ∀ r ∈ R, r ∈ T₂) (rep : V → V)
    (hRepLeft : ∀ x ∈ T₁, rep x = x)
    (hRepRight : ∀ t ∈ T₂, rep t ∈ R ∧
      maxFlowVal cap t v = maxFlowVal cap (rep t) v ∧
      maxFlowVal cap v t = maxFlowVal cap v (rep t))
    (w : V → ℕ) {S : Set V} (hSub : S ⊆ T₁) :
    weightedAllPairsVitality
        (deleteVertsCap (condensedBridgeCap cap v hCut.mem_cut R)
          { x : CondensedVert T₁ R | x.1 ∈ S })
        (condenseWeightSum w rep) ⟨k, Or.inl hk⟩ =
      weightedAllPairsVitality (deleteVertsCap cap S) w k := by
  classical
  by_cases hkS : k ∈ S
  · rw [weightedAllPairsVitality_deleteVertsCap_of_mem _ _
        (show (⟨k, Or.inl hk⟩ : CondensedVert T₁ R) ∈ { x | x.1 ∈ S } from hkS),
      weightedAllPairsVitality_deleteVertsCap_of_mem _ _ hkS]
  · by_cases hvS : v ∈ S
    · have hMem : ∀ x : V, rep x ∈ T₁ ∨ rep x ∈ R := fun x ↦
        (hCut.mem_cases x).elim (fun hx1 ↦ Or.inl (by rw [hRepLeft x hx1]; exact hx1))
          (fun hx2 ↦ Or.inr (hRepRight x hx2).1)
      let f : V → CondensedVert T₁ R := condenseProj rep hMem
      have hcap' := condensedBridgeCap_nonneg hcap v hCut.mem_cut R
      have hCut' := condensedBridgeHom_isComponentBridgeCut hCut R
      let v' : CondensedVert T₁ R := ⟨v, Or.inl hCut.mem_cut⟩
      have hfk : f k = ⟨k, Or.inl hk⟩ := Subtype.ext (hRepLeft k hk)
      have hkFiber : ∀ x : V, f x = f k ↔ x = k := fun x ↦ hfk.symm ▸ condenseProj_eq_key_iff
        hCut hk R hRSub rep hRepLeft (fun t ht ↦ (hRepRight t ht).1) hMem x
      have hkDiff' : f k ∈ { x : CondensedVert T₁ R | x.1 ∈ T₁ } \ {v'} :=
        ⟨by simp [f, hRepLeft k hk, hk],
          fun h ↦ hvk (congrArg Subtype.val (hfk.symm.trans h)).symm⟩
      have hfLeft_iff : ∀ x : V, (f x).1 ∈ T₁ ↔ x ∈ T₁ := fun x ↦
        (hCut.mem_cases x).elim (fun hx1 ↦ by simp [f, hRepLeft x hx1, hx1]) fun hx2 ↦
          ⟨fun h ↦ absurd (hRSub _ (hRepRight x hx2).1) (Set.disjoint_left.mp hCut.disjoint h),
            fun h ↦ absurd hx2 (Set.disjoint_left.mp hCut.disjoint h)⟩
      have hSUnion : { x : CondensedVert T₁ R | x.1 ∈ S } ∪ {f k} =
          { x : CondensedVert T₁ R | x.1 ∈ S ∪ {k} } := by
        ext x; simp [f, hRepLeft k hk, Subtype.ext_iff]
      rw [← hfk]
      refine weightedAllPairsVitality_condense_eq f w (condenseWeightSum w rep) k
        (fun y ↦ by simp only [condenseWeightSum_def, f, condenseProj_val, Subtype.ext_iff])
        hkFiber ?_ ?_
      · intro s _ t _ _
        by_cases hBoth : s ∈ T₁ ∧ t ∈ T₁
        · have hfs1 : (f s).1 ∈ T₁ := (hfLeft_iff s).mpr hBoth.1
          rw [pairVitality_def, pairVitality_def,
            maxFlowVal_condensed_deleteVertsCap_left_eq_of_cutMem hcap hCut R hvS hfs1,
            deleteVertsCap_deleteVertsCap, deleteVertsCap_deleteVertsCap, hSUnion,
            maxFlowVal_condensed_deleteVertsCap_left_eq_of_cutMem hcap hCut R
              (Set.mem_union_left {k} hvS) hfs1]
          simp only [f, condenseProj_val, hRepLeft s hBoth.1, hRepLeft t hBoth.2]
        · have hNotBoth' : ¬ (f s ∈ { x : CondensedVert T₁ R | x.1 ∈ T₁ } ∧
              f t ∈ { x : CondensedVert T₁ R | x.1 ∈ T₁ }) := by simpa [hfLeft_iff] using hBoth
          rw [pairVitality_def, pairVitality_def,
            ← maxFlowVal_deleteVertsCap_crossing_eq_zero_of_cutMem hcap' hCut' hvS hkDiff'
              hNotBoth',
            ← maxFlowVal_deleteVertsCap_crossing_eq_zero_of_cutMem hcap hCut hvS ⟨hk, hvk.symm⟩
              hBoth, sub_self, sub_self]
      · intro s _ t _ hEq
        by_cases hBoth : s ∈ T₁ ∧ t ∈ T₁
        · have hst : s = t := (hRepLeft s hBoth.1).symm.trans
            ((congrArg Subtype.val hEq).trans (hRepLeft t hBoth.2))
          subst hst; exact pairVitality_self _ _ _
        · rw [pairVitality_def, ← maxFlowVal_deleteVertsCap_crossing_eq_zero_of_cutMem hcap hCut
            hvS ⟨hk, hvk.symm⟩ hBoth, sub_self]
    · rw [deleteVertsCap_condensedBridgeCap_of_notMem hcap hCut R hSub hvS]
      exact weightedAllPairsVitality_condense_component_eq (deleteVertsCap_nonneg hcap S) hCut hk
        hvk R hRSub rep hRepLeft
        (repRight_deleteVertsCap hcap hCut R hRSub rep hRepRight hSub hvS) w

end ComponentCondensation

end Papers.arxiv_2302_01227
