module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Trinity Vittadello, "Transformations
   on hypergraph families", arXiv:2309.13641 (v1), https://arxiv.org/abs/2309.13641v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13641.HypergraphExamples
public import Papers.arxiv_2309_13641.QuotientAmenable

/-!
# Quotients of Hypergraph Addition Hypergraph Transformations

This module formalizes Section 4.2.2 (`subsubsec:QTransformations_Ex_HG`, Proposition `prop:HaTq`)
of Sean Trinity Vittadello, *Transformations on hypergraph families* (`arXiv:2309.13641v1`,
`main.tex`, lines 1023-1053), proved under standard Lean axioms.

Building directly on Lemma `lemma:RequivH` in `QuotientAmenable.lean`
(`vertDisjoint_ambQuotient_iff_of_isDisjointnessPreserving` and
`vertDisjoint_iff_of_ambQuotient_eq`), we prove that whenever `R` is `W`-disjointness
preserving with respect to `𝔛` (with `null ∈ 𝔛` and `W ≠ null`), the hypergraph addition
transformation `hypergraphAddHT W hW 𝔛 h0` is amenable with respect to `R`, and its quotient
hypergraph transformation equals `hypergraphAddHT (W.ambQuotient R) ...`.

## Main declarations

- `Papers.arxiv_2309_13641.ambQuotientFamily_hypergraphAddDist`: quotient image of `𝒮⁺ = {𝒩}`.
- `Papers.arxiv_2309_13641.hypergraphAddHT_quotWellDefined`: well-definedness of `π⁺_W / R`.
- `Papers.arxiv_2309_13641.hypergraphAddHT_partialQuot_eq`: identification of `π⁺_W / R` with
  `partialHypergraphAdd (W.ambQuotient R) (FinHypergraph.ambQuotientFamily 𝔛 R)`.
- `Papers.arxiv_2309_13641.hypergraphAddHT_DQuot_eq`: identification of `D⁺_X / R` with
  `hypergraphAddMaxSubset`.
- `Papers.arxiv_2309_13641.hypergraphAddHT_isAmenable`: amenability of `hypergraphAddHT`
  (`prop:HaTq`).
- `Papers.arxiv_2309_13641.hypergraphAddHT_quotTransform_eq`: equality of `𝒯⁺_W / R` and
  `𝒯⁺_{W // R}` (`prop:HaTq`).
- `Papers.arxiv_2309_13641.ambQuotientFamily_coincidenceSet_hypergraphAddHT_subset`:
  commutativity inclusion for families of `W_i`-disjointness-preserving hypergraph addition
  transformations.
- `Papers.arxiv_2309_13641.exists_nontrivial_quotient_hypergraphAdd_witness`: concrete `Fin 4`
  non-vacuity witness.
- `Papers.arxiv_2309_13641.exists_not_isDisjointnessPreserving_not_quotWellDefined`: sharpness
  witness on `Fin 4` showing `IsDisjointnessPreserving` cannot be omitted.

## Source correspondence

- `main.tex` (`arXiv:2309.13641v1`, lines 1023-1053):
  - `\label{lemma:RequivH}`: formalized in `QuotientAmenable.lean`.
  - `\label{prop:HaTq}`: `hypergraphAddHT_quotWellDefined`, `hypergraphAddHT_partialQuot_eq`,
    `ambQuotientFamily_hypergraphAddDist`, `hypergraphAddHT_DQuot_eq`,
    `hypergraphAddHT_isAmenable`, `hypergraphAddHT_quotTransform_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_13641

open scoped Finset

/-! ### Quotients of Hypergraph Addition Hypergraph Transformations (`prop:HaTq`) -/

section QuotientHypergraphAdd

variable {V M : Type*} {loops : Bool}

/-- The ambient quotient family of `hypergraphAddDist = {null}` equals `hypergraphAddDist`. -/
@[simp] theorem ambQuotientFamily_hypergraphAddDist (R : Setoid V) :
    FinHypergraph.ambQuotientFamily (hypergraphAddDist : Set (FinHypergraph V M loops)) R =
      hypergraphAddDist := by
  ext S'
  rw [FinHypergraph.mem_ambQuotientFamily_iff, mem_hypergraphAddDist_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    rw [mem_hypergraphAddDist_iff.mp hS, FinHypergraph.ambQuotient_null]
  · rintro rfl
    exact ⟨FinHypergraph.null, mem_hypergraphAddDist_iff.mpr rfl,
      FinHypergraph.ambQuotient_null R⟩

/-- Under a `W`-disjointness-preserving equivalence relation `R`, the quotient partial map
`π⁺_W / R` is well defined (`prop:HaTq`). -/
theorem hypergraphAddHT_quotWellDefined (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (R : Setoid V)
    (hpres : IsDisjointnessPreserving R W 𝔛) :
    (hypergraphAddHT W hW 𝔛 h0).QuotWellDefined R := by
  rw [HypergraphTransform.quotWellDefined_iff]
  intro X Y hX hY heq
  have hX' : X ∈ 𝔛 := hypergraphAddHT_dom W hW 𝔛 h0 ▸ hX
  have hY' : Y ∈ 𝔛 := hypergraphAddHT_dom W hW 𝔛 h0 ▸ hY
  have hiff : W.VertDisjoint X ↔ W.VertDisjoint Y :=
    vertDisjoint_iff_of_ambQuotient_eq hpres hX' hY' heq
  by_cases hdisj : W.VertDisjoint X
  · have hdisjY : W.VertDisjoint Y := hiff.mp hdisj
    rw [hypergraphAddHT_apply_of_vertDisjoint hX hdisj,
      hypergraphAddHT_apply_of_vertDisjoint hY hdisjY,
      FinHypergraph.ambQuotient_oplus, FinHypergraph.ambQuotient_oplus, heq]
  · have hndisjY : ¬ W.VertDisjoint Y := fun h ↦ hdisj (hiff.mpr h)
    rw [hypergraphAddHT_apply_of_not_vertDisjoint hX hdisj,
      hypergraphAddHT_apply_of_not_vertDisjoint hY hndisjY, heq]

/-- Under a `W`-disjointness-preserving equivalence relation `R`,
`(hypergraphAddHT ...).partialQuot R` equals
`partialHypergraphAdd (W.ambQuotient R) (FinHypergraph.ambQuotientFamily 𝔛 R)` (`prop:HaTq`). -/
theorem hypergraphAddHT_partialQuot_eq (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (R : Setoid V)
    (hpres : IsDisjointnessPreserving R W 𝔛) :
    (hypergraphAddHT W hW 𝔛 h0).partialQuot R =
      partialHypergraphAdd (W.ambQuotient R) (FinHypergraph.ambQuotientFamily 𝔛 R) := by
  let T := hypergraphAddHT W hW 𝔛 h0
  have hwd : T.QuotWellDefined R := hypergraphAddHT_quotWellDefined W hW 𝔛 h0 R hpres
  have hdom : (T.partialQuot R).dom =
      (partialHypergraphAdd (W.ambQuotient R) (FinHypergraph.ambQuotientFamily 𝔛 R)).dom := by
    rw [HypergraphTransform.partialQuot_dom, hypergraphAddHT_dom, partialHypergraphAdd_dom]
  refine PartialTransform.ext hdom fun X' hX'₁ hX'₂ ↦ ?_
  obtain ⟨X, hX, rfl⟩ := HypergraphTransform.mem_partialQuot_dom_iff.mp hX'₁
  have hX' : X ∈ 𝔛 := hypergraphAddHT_dom W hW 𝔛 h0 ▸ hX
  rw [HypergraphTransform.partialQuot_apply hwd hX hX'₁]
  have hiff : W.VertDisjoint X ↔ (W.ambQuotient R).VertDisjoint (X.ambQuotient R) :=
    vertDisjoint_ambQuotient_iff_of_isDisjointnessPreserving hpres hX'
  by_cases hdisj : W.VertDisjoint X
  · rw [show T.apply X hX = X.oplus W from hypergraphAddHT_apply_of_vertDisjoint hX hdisj,
      FinHypergraph.ambQuotient_oplus,
      partialHypergraphAdd_apply_of_vertDisjoint hX'₂ (hiff.mp hdisj)]
  · rw [show T.apply X hX = X from hypergraphAddHT_apply_of_not_vertDisjoint hX hdisj,
      partialHypergraphAdd_apply_of_not_vertDisjoint hX'₂ (fun h ↦ hdisj (hiff.mpr h))]

/-- For every `X ∈ (hypergraphAddHT W hW 𝔛 h0).dom`, the quotient maximal subset `D⁺_X / R`
equals `hypergraphAddMaxSubset = {null}` (`prop:HaTq`). -/
@[simp] theorem hypergraphAddHT_DQuot_eq (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (R : Setoid V) {X : FinHypergraph V M loops}
    (hX : X ∈ (hypergraphAddHT W hW 𝔛 h0).dom) :
    (hypergraphAddHT W hW 𝔛 h0).DQuot R X hX = hypergraphAddMaxSubset := by
  ext S'
  simp only [HypergraphTransform.mem_DQuot_iff, hypergraphAddHT_D_eq,
    mem_hypergraphAddMaxSubset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, rfl, rfl⟩
    exact FinHypergraph.ambQuotient_null R
  · rintro rfl
    exact ⟨FinHypergraph.null, rfl, FinHypergraph.ambQuotient_null R⟩

/-- If `R` is `W`-disjointness preserving with respect to `𝔛` (with `null ∈ 𝔛` and `W ≠ null`),
then `hypergraphAddHT W hW 𝔛 h0` is amenable with respect to `R` (`prop:HaTq`). -/
theorem hypergraphAddHT_isAmenable (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (R : Setoid V)
    (hpres : IsDisjointnessPreserving R W 𝔛) :
    (hypergraphAddHT W hW 𝔛 h0).IsAmenable R := by
  have hWq : W.ambQuotient R ≠ FinHypergraph.null := mt FinHypergraph.ambQuotient_null_iff.mp hW
  have h0q : FinHypergraph.null ∈ FinHypergraph.ambQuotientFamily 𝔛 R :=
    FinHypergraph.mem_ambQuotientFamily_iff.mpr
      ⟨FinHypergraph.null, h0, FinHypergraph.ambQuotient_null R⟩
  rw [HypergraphTransform.isAmenable_iff]
  refine ⟨hypergraphAddHT_quotWellDefined W hW 𝔛 h0 R hpres, ?_, fun X hX ↦ ?_⟩
  · rw [hypergraphAddHT_partialQuot_eq W hW 𝔛 h0 R hpres, hypergraphAddHT_dist,
      ambQuotientFamily_hypergraphAddDist]
    exact partialHypergraphAdd_isHypergraphTransform (W.ambQuotient R) hWq
      (FinHypergraph.ambQuotientFamily 𝔛 R) h0q
  · rw [hypergraphAddHT_dist, ambQuotientFamily_hypergraphAddDist, hypergraphAddHT_DQuot_eq]
    exact hypergraphAddDist_isCompMaxSubset (X.ambQuotient R)

/-- Equality of the quotient hypergraph transformation `𝒯⁺_W / R` with the hypergraph addition
transformation `𝒯⁺_{W // R}` on `𝔛 / R` (`prop:HaTq`). -/
theorem hypergraphAddHT_quotTransform_eq (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (R : Setoid V)
    (hpres : IsDisjointnessPreserving R W 𝔛) :
    (hypergraphAddHT W hW 𝔛 h0).quotTransform R
        (hypergraphAddHT_isAmenable W hW 𝔛 h0 R hpres) =
      hypergraphAddHT (W.ambQuotient R) (mt FinHypergraph.ambQuotient_null_iff.mp hW)
        (FinHypergraph.ambQuotientFamily 𝔛 R)
        ⟨FinHypergraph.null, h0, FinHypergraph.ambQuotient_null R⟩ := by
  have h0q : FinHypergraph.null ∈ FinHypergraph.ambQuotientFamily 𝔛 R :=
    FinHypergraph.mem_ambQuotientFamily_iff.mpr
      ⟨FinHypergraph.null, h0, FinHypergraph.ambQuotient_null R⟩
  change _ = hypergraphAddHT (W.ambQuotient R) (mt FinHypergraph.ambQuotient_null_iff.mp hW)
    (FinHypergraph.ambQuotientFamily 𝔛 R) h0q
  refine HypergraphTransform.ext ?_ ?_
  · rw [HypergraphTransform.quotTransform_partialMap,
      hypergraphAddHT_partialQuot_eq W hW 𝔛 h0 R hpres, hypergraphAddHT_partialMap]
  · rw [HypergraphTransform.quotTransform_dist, hypergraphAddHT_dist,
      ambQuotientFamily_hypergraphAddDist, hypergraphAddHT_dist]

private lemma hypergraphAddHT_apply_congr {U N : Type*} {b : Bool}
    {T₁ T₂ : HypergraphTransform U N b} (hT : T₁ = T₂) {X : FinHypergraph U N b}
    (h₁ : X ∈ T₁.dom) (h₂ : X ∈ T₂.dom) :
    T₁.apply X h₁ = T₂.apply X h₂ := by
  subst hT; rfl

/-- Explicit evaluation of `(hypergraphAddHT W hW 𝔛 h0).quotTransform R ...` on `X // R`
via `prop:HaTq`. -/
theorem hypergraphAddHT_quotTransform_apply (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (R : Setoid V)
    (hpres : IsDisjointnessPreserving R W 𝔛) {X' : FinHypergraph (Quotient R) Unit loops}
    (hX' : X' ∈ ((hypergraphAddHT W hW 𝔛 h0).quotTransform R
      (hypergraphAddHT_isAmenable W hW 𝔛 h0 R hpres)).dom) :
    ((hypergraphAddHT W hW 𝔛 h0).quotTransform R
        (hypergraphAddHT_isAmenable W hW 𝔛 h0 R hpres)).apply X' hX' =
      (have _ := Classical.propDecidable ((W.ambQuotient R).VertDisjoint X')
       if (W.ambQuotient R).VertDisjoint X' then X'.oplus (W.ambQuotient R) else X') := by
  have hWq : W.ambQuotient R ≠ FinHypergraph.null := mt FinHypergraph.ambQuotient_null_iff.mp hW
  have h0q : FinHypergraph.null ∈ FinHypergraph.ambQuotientFamily 𝔛 R :=
    FinHypergraph.mem_ambQuotientFamily_iff.mpr
      ⟨FinHypergraph.null, h0, FinHypergraph.ambQuotient_null R⟩
  have heq : (hypergraphAddHT W hW 𝔛 h0).quotTransform R
        (hypergraphAddHT_isAmenable W hW 𝔛 h0 R hpres) =
      hypergraphAddHT (W.ambQuotient R) hWq (FinHypergraph.ambQuotientFamily 𝔛 R) h0q :=
    hypergraphAddHT_quotTransform_eq W hW 𝔛 h0 R hpres
  have hX'' : X' ∈ (hypergraphAddHT (W.ambQuotient R) hWq
      (FinHypergraph.ambQuotientFamily 𝔛 R) h0q).dom := by
    rw [← heq]; exact hX'
  exact (hypergraphAddHT_apply_congr heq hX' hX'').trans
    (hypergraphAddHT_apply _ _ _ _ hX'')

/-- When `W` and `X` are vertex disjoint (with `X ∈ 𝔛`), `𝒯⁺_W / R` maps `X // R` to
`(X // R) ⊕ (W // R)`. -/
theorem hypergraphAddHT_quotTransform_apply_of_vertDisjoint (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (R : Setoid V)
    (hpres : IsDisjointnessPreserving R W 𝔛) {X : FinHypergraph V M loops} (hX : X ∈ 𝔛)
    (hdisj : W.VertDisjoint X)
    (hXq : X.ambQuotient R ∈ ((hypergraphAddHT W hW 𝔛 h0).quotTransform R
      (hypergraphAddHT_isAmenable W hW 𝔛 h0 R hpres)).dom) :
    ((hypergraphAddHT W hW 𝔛 h0).quotTransform R
        (hypergraphAddHT_isAmenable W hW 𝔛 h0 R hpres)).apply (X.ambQuotient R) hXq =
      (X.ambQuotient R).oplus (W.ambQuotient R) := by
  have hXdom : X ∈ (hypergraphAddHT W hW 𝔛 h0).dom :=
    (hypergraphAddHT_dom W hW 𝔛 h0).symm ▸ hX
  rw [HypergraphTransform.quotTransform_apply _ hXdom hXq,
    hypergraphAddHT_apply_of_vertDisjoint hXdom hdisj, FinHypergraph.ambQuotient_oplus]

/-- When `W` and `X` are not vertex disjoint (with `X ∈ 𝔛`), `𝒯⁺_W / R` fixes `X // R`. -/
theorem hypergraphAddHT_quotTransform_apply_of_not_vertDisjoint (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (R : Setoid V)
    (hpres : IsDisjointnessPreserving R W 𝔛) {X : FinHypergraph V M loops} (hX : X ∈ 𝔛)
    (hndisj : ¬ W.VertDisjoint X)
    (hXq : X.ambQuotient R ∈ ((hypergraphAddHT W hW 𝔛 h0).quotTransform R
      (hypergraphAddHT_isAmenable W hW 𝔛 h0 R hpres)).dom) :
    ((hypergraphAddHT W hW 𝔛 h0).quotTransform R
        (hypergraphAddHT_isAmenable W hW 𝔛 h0 R hpres)).apply (X.ambQuotient R) hXq =
      X.ambQuotient R := by
  have hXdom : X ∈ (hypergraphAddHT W hW 𝔛 h0).dom :=
    (hypergraphAddHT_dom W hW 𝔛 h0).symm ▸ hX
  rw [HypergraphTransform.quotTransform_apply _ hXdom hXq,
    hypergraphAddHT_apply_of_not_vertDisjoint hXdom hndisj]

/-- Support characterization for `(hypergraphAddHT W hW 𝔛 h0).quotTransform R ...` (`prop:HaTq`).
-/
theorem mem_hypergraphAddHT_quotTransform_support_iff (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (R : Setoid V)
    (hpres : IsDisjointnessPreserving R W 𝔛) {X' : FinHypergraph (Quotient R) Unit loops} :
    X' ∈ ((hypergraphAddHT W hW 𝔛 h0).quotTransform R
        (hypergraphAddHT_isAmenable W hW 𝔛 h0 R hpres)).support ↔
      X' ∈ FinHypergraph.ambQuotientFamily 𝔛 R ∧ (W.ambQuotient R).VertDisjoint X' := by
  have hWq : W.ambQuotient R ≠ FinHypergraph.null := mt FinHypergraph.ambQuotient_null_iff.mp hW
  have h0q : FinHypergraph.null ∈ FinHypergraph.ambQuotientFamily 𝔛 R :=
    FinHypergraph.mem_ambQuotientFamily_iff.mpr
      ⟨FinHypergraph.null, h0, FinHypergraph.ambQuotient_null R⟩
  have heq : (hypergraphAddHT W hW 𝔛 h0).quotTransform R
        (hypergraphAddHT_isAmenable W hW 𝔛 h0 R hpres) =
      hypergraphAddHT (W.ambQuotient R) hWq (FinHypergraph.ambQuotientFamily 𝔛 R) h0q :=
    hypergraphAddHT_quotTransform_eq W hW 𝔛 h0 R hpres
  rw [heq, mem_hypergraphAddHT_support_iff]

/-- For `X ∈ 𝔛`, `X // R` lies in the support of `𝒯⁺_W / R` if and only if `W` and `X` are vertex
disjoint (`lemma:RequivH` and `prop:HaTq`). -/
theorem ambQuotient_mem_hypergraphAddHT_quotTransform_support_iff (W : FinHypergraph V M loops)
    (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph V M loops))
    (h0 : FinHypergraph.null ∈ 𝔛) (R : Setoid V)
    (hpres : IsDisjointnessPreserving R W 𝔛) {X : FinHypergraph V M loops} (hX : X ∈ 𝔛) :
    X.ambQuotient R ∈ ((hypergraphAddHT W hW 𝔛 h0).quotTransform R
        (hypergraphAddHT_isAmenable W hW 𝔛 h0 R hpres)).support ↔
      W.VertDisjoint X := by
  rw [mem_hypergraphAddHT_quotTransform_support_iff W hW 𝔛 h0 R hpres,
    ← vertDisjoint_ambQuotient_iff_of_isDisjointnessPreserving hpres hX]
  exact ⟨And.right, fun h ↦ ⟨FinHypergraph.mem_ambQuotientFamily_iff.mpr ⟨X, hX, rfl⟩, h⟩⟩

/-- Combining `Proposition:CommQuotHT` with `prop:HaTq`: for any finite family of hypergraph
addition transformations `(𝒯⁺_{W_i})` whose relations preserve `W_i`-disjointness, the quotient
of their coincidence set is contained in the coincidence set of `(𝒯⁺_{W_i // R})`. -/
theorem ambQuotientFamily_coincidenceSet_hypergraphAddHT_subset {n : ℕ}
    (W : Fin n → FinHypergraph V M loops) (hW : ∀ i : Fin n, W i ≠ FinHypergraph.null)
    (𝔛 : Fin n → Set (FinHypergraph V M loops)) (h0 : ∀ i : Fin n, FinHypergraph.null ∈ 𝔛 i)
    (R : Setoid V) (hpres : ∀ i : Fin n, IsDisjointnessPreserving R (W i) (𝔛 i)) :
    FinHypergraph.ambQuotientFamily
        (coincidenceSet fun i ↦ (hypergraphAddHT (W i) (hW i) (𝔛 i) (h0 i)).partialMap) R ⊆
      coincidenceSet fun i ↦
        (hypergraphAddHT ((W i).ambQuotient R) (mt FinHypergraph.ambQuotient_null_iff.mp (hW i))
          (FinHypergraph.ambQuotientFamily (𝔛 i) R)
          ⟨FinHypergraph.null, h0 i, FinHypergraph.ambQuotient_null R⟩).partialMap := by
  let T : Fin n → HypergraphTransform V M loops :=
    fun i ↦ hypergraphAddHT (W i) (hW i) (𝔛 i) (h0 i)
  have ham : ∀ i : Fin n, (T i).IsAmenable R :=
    fun i ↦ hypergraphAddHT_isAmenable (W i) (hW i) (𝔛 i) (h0 i) R (hpres i)
  have hsub := ambQuotientFamily_coincidenceSet_subset T R ham
  have hfun : (fun i ↦ ((T i).quotTransform R (ham i)).partialMap) =
      fun i ↦ (hypergraphAddHT ((W i).ambQuotient R)
        (mt FinHypergraph.ambQuotient_null_iff.mp (hW i))
        (FinHypergraph.ambQuotientFamily (𝔛 i) R)
        ⟨FinHypergraph.null, h0 i, FinHypergraph.ambQuotient_null R⟩).partialMap := by
    funext i
    exact congrArg HypergraphTransform.partialMap
      (hypergraphAddHT_quotTransform_eq (W i) (hW i) (𝔛 i) (h0 i) R (hpres i))
  simpa only [hfun] using hsub

end QuotientHypergraphAdd

/-! ### Concrete Non-Vacuity and Sharpness Witnesses on `Fin 4` -/

section Witnesses

private def edgeHG4 (vs : Finset (Fin 4)) (hvs : 2 ≤ vs.card) :
    FinHypergraph (Fin 4) Unit false :=
  ⟨vs, {⟨vs, (), hvs⟩}, fun _ h ↦ by rw [Finset.mem_singleton.mp h]⟩

private def ptHG4 (a : Fin 4) : FinHypergraph (Fin 4) Unit false :=
  ⟨{a}, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

private lemma edgeHG4_ne_null (vs : Finset (Fin 4)) (hvs : 2 ≤ vs.card) (hne : vs.Nonempty) :
    edgeHG4 vs hvs ≠ FinHypergraph.null :=
  FinHypergraph.ne_null_iff_verts_nonempty.mpr hne

private lemma edgeHG4_ambQuotient_edges_card {a b : Fin 4} (hcard : 2 ≤ ({a, b} : Finset _).card)
    {R : Setoid (Fin 4)} (habR : Quotient.mk R a ≠ Quotient.mk R b) :
    ((edgeHG4 {a, b} hcard).ambQuotient R).edges.card = 1 := by
  classical
  let e : TaggedEdge (Fin 4) Unit false := ⟨{a, b}, (), hcard⟩
  have hce : minEdgeCard false ≤ (e.quotientVerts R).card := by
    have hsub : ({Quotient.mk R a, Quotient.mk R b} : Finset (Quotient R)) ⊆
        e.verts.image (Quotient.mk R) := fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Finset.mem_image_of_mem _ (Finset.mem_insert_self a _)
      · rw [Finset.mem_singleton.mp hq']
        exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rw [e.quotientVerts_eq_image R]
    exact (Finset.card_pair habR).symm.trans_le (Finset.card_le_card hsub)
  let f₀ : TaggedEdge (Quotient R) Unit false := e.quotient R hce
  have hedges : ((edgeHG4 {a, b} hcard).ambQuotient R).edges = {f₀} := by
    ext f; rw [FinHypergraph.mem_ambQuotient_edges_iff, Finset.mem_singleton]
    refine ⟨fun ⟨e', he', hf⟩ ↦ ?_,
      fun h ↦ h ▸ ⟨e, Finset.mem_singleton_self _, e.quotient_verts_eq_image R hce⟩⟩
    have heq : e' = e := by simpa [edgeHG4, e] using he'
    subst heq
    exact TaggedEdge.ext (hf.trans (e.quotient_verts_eq_image R hce).symm) (Subsingleton.elim _ _)
  rw [hedges, Finset.card_singleton]

private lemma edgeHG4_ambQuotient_pair_eq {a₁ a₂ b : Fin 4}
    (h₁ : 2 ≤ ({a₁, b} : Finset _).card) (h₂ : 2 ≤ ({a₂, b} : Finset _).card)
    {R : Setoid (Fin 4)} (ha : Quotient.mk R a₁ = Quotient.mk R a₂) :
    (edgeHG4 {a₁, b} h₁).ambQuotient R = (edgeHG4 {a₂, b} h₂).ambQuotient R := by
  classical
  have himg : ({a₁, b} : Finset (Fin 4)).image (Quotient.mk R) =
      ({a₂, b} : Finset (Fin 4)).image (Quotient.mk R) := by
    ext q; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨v, hv, hqv⟩ ↦ hv.elim (fun h ↦ ⟨a₂, Or.inl rfl, ha.symm.trans (h ▸ hqv)⟩)
        (fun h ↦ ⟨b, Or.inr rfl, h ▸ hqv⟩),
      fun ⟨v, hv, hqv⟩ ↦ hv.elim (fun h ↦ ⟨a₁, Or.inl rfl, ha.trans (h ▸ hqv)⟩)
        (fun h ↦ ⟨b, Or.inr rfl, h ▸ hqv⟩)⟩
  apply FinHypergraph.ext
  · rw [FinHypergraph.ambQuotient_verts, FinHypergraph.ambQuotient_verts]; exact himg
  · ext f; simp only [FinHypergraph.mem_ambQuotient_edges_iff, edgeHG4, Finset.mem_singleton,
      exists_eq_left]
    rw [himg]

private lemma edgeHG4_ambQuotient_collapse_eq {a₁ a₂ : Fin 4}
    (h : 2 ≤ ({a₁, a₂} : Finset _).card) {R : Setoid (Fin 4)}
    (ha : Quotient.mk R a₁ = Quotient.mk R a₂) :
    (edgeHG4 {a₁, a₂} h).ambQuotient R = (ptHG4 a₁).ambQuotient R := by
  classical
  apply FinHypergraph.ext
  · ext q; rw [FinHypergraph.mem_ambQuotient_verts_iff, FinHypergraph.mem_ambQuotient_verts_iff]
    refine ⟨fun ⟨v, hv, hqv⟩ ↦ ⟨a₁, by simp [ptHG4], ?_⟩,
      fun ⟨v, hv, hqv⟩ ↦ ⟨a₁, Finset.mem_insert_self _ _, ?_⟩⟩
    · rcases (by simpa [edgeHG4] using hv : v = a₁ ∨ v = a₂) with rfl | rfl
      · exact hqv
      · exact ha.trans hqv
    · exact (by simpa [ptHG4] using hv : v = a₁) ▸ hqv
  · ext f; rw [FinHypergraph.mem_ambQuotient_edges_iff, FinHypergraph.mem_ambQuotient_edges_iff]
    refine ⟨fun ⟨e, he, hf⟩ ↦ ?_, fun ⟨e, he, _⟩ ↦ False.elim (Finset.notMem_empty e he)⟩
    have hev : e.verts = {a₁, a₂} := by
      have h1 : e = ⟨{a₁, a₂}, (), h⟩ := by simpa [edgeHG4] using he
      rw [h1]
    have hsub : f.verts = {Quotient.mk R a₁} := by
      ext q; rw [hf, hev, Finset.mem_image, Finset.mem_singleton]
      refine ⟨fun ⟨v, hv, hqv⟩ ↦ ?_, fun hq ↦ ⟨a₁, Finset.mem_insert_self _ _, hq.symm⟩⟩
      rcases Finset.mem_insert.mp hv with rfl | h2
      · exact hqv.symm
      · obtain rfl := Finset.mem_singleton.mp h2; exact (ha.trans hqv).symm
    have hc := f.card_ge; rw [hsub, Finset.card_singleton] at hc; exact absurd hc (by decide)

/-- Concrete `Fin 4` non-vacuity witness for `prop:HaTq`: `R` merges `{0, 1}` while leaving `2, 3`
distinct, `W` is the edge `{2, 3}` (`W ∉ 𝔛`), `𝔛` contains `null`, both `W`-disjoint hypergraphs
`X₁ ≠ X₃` with `X₁ // R = X₃ // R`, and both non-`W`-disjoint hypergraphs `X₂ ≠ X₄` with
`X₂ // R = X₄ // R`. Verifies `IsDisjointnessPreserving`, `hypergraphAddHT_isAmenable`,
`hypergraphAddHT_quotTransform_eq`, nontrivial quotient addition on `X₁ // R`, and fixed-point
behavior on `X₂ // R`. -/
theorem exists_nontrivial_quotient_hypergraphAdd_witness :
    ∃ (R : Setoid (Fin 4)) (W : FinHypergraph (Fin 4) Unit false)
      (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph (Fin 4) Unit false))
      (h0 : FinHypergraph.null ∈ 𝔛) (X₁ X₂ X₃ X₄ : FinHypergraph (Fin 4) Unit false)
      (hpres : IsDisjointnessPreserving R W 𝔛),
      Quotient.mk R 0 = Quotient.mk R 1 ∧
      Quotient.mk R 0 ≠ Quotient.mk R 2 ∧
      Quotient.mk R 2 ≠ Quotient.mk R 3 ∧
      W ∉ 𝔛 ∧ X₁ ∈ 𝔛 ∧ X₂ ∈ 𝔛 ∧ X₃ ∈ 𝔛 ∧ X₄ ∈ 𝔛 ∧
      X₁ ≠ X₃ ∧ X₁.ambQuotient R = X₃.ambQuotient R ∧
      X₂ ≠ X₄ ∧ X₂.ambQuotient R = X₄.ambQuotient R ∧
      W.VertDisjoint X₁ ∧ ¬ W.VertDisjoint X₂ ∧
      (W.ambQuotient R).edges.card = 1 ∧
      (X₂.ambQuotient R).edges.card = 1 ∧
      let T := hypergraphAddHT W hW 𝔛 h0
      let ham := hypergraphAddHT_isAmenable W hW 𝔛 h0 R hpres
      T.quotTransform R ham =
        hypergraphAddHT (W.ambQuotient R) (mt FinHypergraph.ambQuotient_null_iff.mp hW)
          (FinHypergraph.ambQuotientFamily 𝔛 R)
          ⟨FinHypergraph.null, h0, FinHypergraph.ambQuotient_null R⟩ ∧
      (∃ hq₁, (T.quotTransform R ham).apply (X₁.ambQuotient R) hq₁ =
        (X₁.ambQuotient R).oplus (W.ambQuotient R) ∧
        (T.quotTransform R ham).apply (X₁.ambQuotient R) hq₁ ≠ X₁.ambQuotient R) ∧
      (∃ hq₂, (T.quotTransform R ham).apply (X₂.ambQuotient R) hq₂ = X₂.ambQuotient R) ∧
      X₁.ambQuotient R ∈ (T.quotTransform R ham).support ∧
      X₂.ambQuotient R ∉ (T.quotTransform R ham).support := by
  classical
  let cl : Fin 4 → Fin 4 := fun v ↦ if v = 1 then 0 else v
  let R : Setoid (Fin 4) := Setoid.ker cl
  have h01R : Quotient.mk R 0 = Quotient.mk R 1 := Quotient.sound (by simp [R, cl])
  have h02R : Quotient.mk R 0 ≠ Quotient.mk R 2 :=
    fun h ↦ by have h' := Quotient.exact h; simp [R, cl] at h'
  have h12R : Quotient.mk R 1 ≠ Quotient.mk R 2 := fun h ↦ h02R (h01R.trans h)
  have h23R : Quotient.mk R 2 ≠ Quotient.mk R 3 :=
    fun h ↦ by have h' := Quotient.exact h; simp [R, cl] at h'
  let W := edgeHG4 {2, 3} (by decide)
  let X₁ := edgeHG4 {0, 1} (by decide)
  let X₂ := edgeHG4 {1, 2} (by decide)
  let X₃ := ptHG4 0
  let X₄ := edgeHG4 {0, 2} (by decide)
  have hW : W ≠ FinHypergraph.null := edgeHG4_ne_null {2, 3} (by decide) ⟨2, by decide⟩
  let 𝔛 : Set (FinHypergraph (Fin 4) Unit false) := {FinHypergraph.null, X₁, X₂, X₃, X₄}
  have h0 : FinHypergraph.null ∈ 𝔛 := by simp [𝔛]
  have hX₁ : X₁ ∈ 𝔛 := by simp [𝔛]
  have hX₂ : X₂ ∈ 𝔛 := by simp [𝔛]
  have hX₃ : X₃ ∈ 𝔛 := by simp [𝔛]
  have hX₄ : X₄ ∈ 𝔛 := by simp [𝔛]
  have hWn : W ∉ 𝔛 := by
    intro hmem
    rcases hmem with h | h | h | h | h
    · exact hW h
    · have h2 : (2 : Fin 4) ∈ X₁.verts := h ▸ (by decide : (2 : Fin 4) ∈ W.verts)
      revert h2; decide
    · have h3 : (3 : Fin 4) ∈ X₂.verts := h ▸ (by decide : (3 : Fin 4) ∈ W.verts)
      revert h3; decide
    · have h2 : (2 : Fin 4) ∈ X₃.verts := h ▸ (by decide : (2 : Fin 4) ∈ W.verts)
      revert h2; decide
    · have h3 : (3 : Fin 4) ∈ X₄.verts := h ▸ (by decide : (3 : Fin 4) ∈ W.verts)
      revert h3; decide
  have hX₁_ne_X₃ : X₁ ≠ X₃ := fun h ↦ by
    have h1 : (1 : Fin 4) ∈ X₃.verts := h ▸ (by decide : (1 : Fin 4) ∈ X₁.verts)
    revert h1; decide
  have hX₂_ne_X₄ : X₂ ≠ X₄ := fun h ↦ by
    have h1 : (1 : Fin 4) ∈ X₄.verts := h ▸ (by decide : (1 : Fin 4) ∈ X₂.verts)
    revert h1; decide
  have hdisj₁ : W.VertDisjoint X₁ := by rw [FinHypergraph.vertDisjoint_iff]; decide
  have hndisj₂ : ¬ W.VertDisjoint X₂ := fun h ↦
    Finset.disjoint_left.mp h (by decide : (2 : Fin 4) ∈ W.verts)
      (by decide : (2 : Fin 4) ∈ X₂.verts)
  have hpres : IsDisjointnessPreserving R W 𝔛 := by
    rw [isDisjointnessPreserving_iff]
    intro X _ hWX
    rw [FinHypergraph.vertDisjoint_iff, Finset.disjoint_left] at hWX ⊢
    intro q hqW hqX
    obtain ⟨w, hwW, rfl⟩ := FinHypergraph.mem_ambQuotient_verts_iff.mp hqW
    obtain ⟨x, hxX, hxw⟩ := FinHypergraph.mem_ambQuotient_verts_iff.mp hqX
    have hcl := Quotient.exact hxw
    have hwx : w = x := by
      have hw23 : w = 2 ∨ w = 3 := by simpa [W, edgeHG4] using hwW
      rcases hw23 with rfl | rfl <;> fin_cases x <;> simp [cl] at hcl <;> rfl
    exact hWX hwW (hwx ▸ hxX)
  refine ⟨R, W, hW, 𝔛, h0, X₁, X₂, X₃, X₄, hpres,
    h01R, h02R, h23R, hWn, hX₁, hX₂, hX₃, hX₄, hX₁_ne_X₃,
    edgeHG4_ambQuotient_collapse_eq (by decide) h01R, hX₂_ne_X₄,
    edgeHG4_ambQuotient_pair_eq (by decide) (by decide) h01R.symm,
    hdisj₁, hndisj₂, edgeHG4_ambQuotient_edges_card (by decide) h23R,
    edgeHG4_ambQuotient_edges_card (by decide) h12R, ?_⟩
  intro T ham
  have hq₁ : X₁.ambQuotient R ∈ (T.quotTransform R ham).dom :=
    (HypergraphTransform.quotTransform_dom T R ham).symm ▸
      FinHypergraph.mem_ambQuotientFamily_iff.mpr
        ⟨X₁, (hypergraphAddHT_dom W hW 𝔛 h0).symm ▸ hX₁, rfl⟩
  have hq₂ : X₂.ambQuotient R ∈ (T.quotTransform R ham).dom :=
    (HypergraphTransform.quotTransform_dom T R ham).symm ▸
      FinHypergraph.mem_ambQuotientFamily_iff.mpr
        ⟨X₂, (hypergraphAddHT_dom W hW 𝔛 h0).symm ▸ hX₂, rfl⟩
  have happ₁ : (T.quotTransform R ham).apply (X₁.ambQuotient R) hq₁ =
      (X₁.ambQuotient R).oplus (W.ambQuotient R) :=
    hypergraphAddHT_quotTransform_apply_of_vertDisjoint W hW 𝔛 h0 R hpres hX₁ hdisj₁ hq₁
  have hne₁ : (T.quotTransform R ham).apply (X₁.ambQuotient R) hq₁ ≠ X₁.ambQuotient R := by
    rw [happ₁]; intro h
    have h2mem : Quotient.mk R 2 ∈ (X₁.ambQuotient R).verts := by
      rw [← h, FinHypergraph.oplus_eq_union, FinHypergraph.mem_union_verts_iff]
      exact Or.inr (FinHypergraph.mem_ambQuotient_verts_iff.mpr ⟨2, by decide, rfl⟩)
    obtain ⟨v, hv, hv2⟩ := FinHypergraph.mem_ambQuotient_verts_iff.mp h2mem
    have hv' : v = 0 ∨ v = 1 := by simpa [X₁, edgeHG4] using hv
    rcases hv' with rfl | rfl
    · exact h02R hv2
    · exact h02R (h01R.trans hv2)
  have happ₂ : (T.quotTransform R ham).apply (X₂.ambQuotient R) hq₂ = X₂.ambQuotient R :=
    hypergraphAddHT_quotTransform_apply_of_not_vertDisjoint W hW 𝔛 h0 R hpres hX₂ hndisj₂ hq₂
  refine ⟨hypergraphAddHT_quotTransform_eq W hW 𝔛 h0 R hpres, ⟨hq₁, happ₁, hne₁⟩,
    ⟨hq₂, happ₂⟩, ?_, ?_⟩
  · exact (ambQuotient_mem_hypergraphAddHT_quotTransform_support_iff W hW 𝔛 h0 R hpres hX₁).mpr
      hdisj₁
  · rw [ambQuotient_mem_hypergraphAddHT_quotTransform_support_iff W hW 𝔛 h0 R hpres hX₂]
    exact hndisj₂

/-- Sharpness witness on `Fin 4`: if `R` identifies a vertex outside `W` with a vertex inside `W`,
then `IsDisjointnessPreserving R W 𝔛` fails and `hypergraphAddHT W hW 𝔛 h0` is neither
quotient well-defined nor amenable with respect to `R`. -/
theorem exists_not_isDisjointnessPreserving_not_quotWellDefined :
    ∃ (R : Setoid (Fin 4)) (W : FinHypergraph (Fin 4) Unit false)
      (hW : W ≠ FinHypergraph.null) (𝔛 : Set (FinHypergraph (Fin 4) Unit false))
      (h0 : FinHypergraph.null ∈ 𝔛),
      ¬ IsDisjointnessPreserving R W 𝔛 ∧
      ¬ (hypergraphAddHT W hW 𝔛 h0).QuotWellDefined R ∧
      ¬ (hypergraphAddHT W hW 𝔛 h0).IsAmenable R := by
  classical
  let cl : Fin 4 → Fin 4 := fun v ↦ if v = 2 then 1 else v
  let R : Setoid (Fin 4) := Setoid.ker cl
  have h12R : Quotient.mk R 1 = Quotient.mk R 2 := Quotient.sound (by simp [R, cl])
  have h13R : Quotient.mk R 1 ≠ Quotient.mk R 3 :=
    fun h ↦ by have h' := Quotient.exact h; simp [R, cl] at h'
  let W := edgeHG4 {2, 3} (by decide)
  let X₁ := ptHG4 1
  let X₂ := ptHG4 2
  have hW : W ≠ FinHypergraph.null := edgeHG4_ne_null {2, 3} (by decide) ⟨2, by decide⟩
  let 𝔛 : Set (FinHypergraph (Fin 4) Unit false) := {FinHypergraph.null, X₁, X₂}
  have h0 : FinHypergraph.null ∈ 𝔛 := Set.mem_insert _ _
  have hX₁ : X₁ ∈ 𝔛 := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hX₂ : X₂ ∈ 𝔛 := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have hdisj₁ : W.VertDisjoint X₁ := by rw [FinHypergraph.vertDisjoint_iff]; decide
  have hndisj₂ : ¬ W.VertDisjoint X₂ := fun h ↦
    Finset.disjoint_left.mp h (by decide : (2 : Fin 4) ∈ W.verts)
      (by decide : (2 : Fin 4) ∈ X₂.verts)
  have hXeq : X₁.ambQuotient R = X₂.ambQuotient R := by
    apply FinHypergraph.ext
    · ext q; rw [FinHypergraph.mem_ambQuotient_verts_iff, FinHypergraph.mem_ambQuotient_verts_iff]
      refine ⟨fun ⟨v, hv, hq⟩ ↦ ?_, fun ⟨v, hv, hq⟩ ↦ ?_⟩
      · have h1 : v = 1 := by simpa [X₁, ptHG4] using hv
        subst h1; exact ⟨2, by decide, h12R.symm.trans hq⟩
      · have h2 : v = 2 := by simpa [X₂, ptHG4] using hv
        subst h2; exact ⟨1, by decide, h12R.trans hq⟩
    · ext f; rw [FinHypergraph.mem_ambQuotient_edges_iff, FinHypergraph.mem_ambQuotient_edges_iff]
      simp [X₁, X₂, ptHG4]
  have hnotPres : ¬ IsDisjointnessPreserving R W 𝔛 := by
    rw [isDisjointnessPreserving_iff]
    intro hpres
    have hq := hpres X₁ hX₁ hdisj₁
    rw [FinHypergraph.vertDisjoint_iff, Finset.disjoint_left] at hq
    exact hq (FinHypergraph.mem_ambQuotient_verts_iff.mpr ⟨2, by decide, rfl⟩)
      (FinHypergraph.mem_ambQuotient_verts_iff.mpr ⟨1, by decide, h12R⟩)
  have hnotWd : ¬ (hypergraphAddHT W hW 𝔛 h0).QuotWellDefined R := by
    rw [HypergraphTransform.quotWellDefined_iff]
    intro hwd
    have hX₁dom : X₁ ∈ (hypergraphAddHT W hW 𝔛 h0).dom :=
      (hypergraphAddHT_dom W hW 𝔛 h0).symm ▸ hX₁
    have hX₂dom : X₂ ∈ (hypergraphAddHT W hW 𝔛 h0).dom :=
      (hypergraphAddHT_dom W hW 𝔛 h0).symm ▸ hX₂
    have heq := hwd X₁ X₂ hX₁dom hX₂dom hXeq
    rw [hypergraphAddHT_apply_of_vertDisjoint hX₁dom hdisj₁,
      hypergraphAddHT_apply_of_not_vertDisjoint hX₂dom hndisj₂] at heq
    have h3mem : Quotient.mk R 3 ∈ (X₂.ambQuotient R).verts := by
      rw [← heq, FinHypergraph.ambQuotient_oplus, FinHypergraph.oplus_eq_union,
        FinHypergraph.mem_union_verts_iff]
      exact Or.inr (FinHypergraph.mem_ambQuotient_verts_iff.mpr ⟨3, by decide, rfl⟩)
    obtain ⟨v, hv, hv3⟩ := FinHypergraph.mem_ambQuotient_verts_iff.mp h3mem
    have hv2 : v = 2 := by simpa [X₂, ptHG4] using hv
    subst hv2; exact h13R (h12R.trans hv3)
  exact ⟨R, W, hW, 𝔛, h0, hnotPres, hnotWd, fun ham ↦ hnotWd ham.quotWellDefined⟩

end Witnesses

end Papers.arxiv_2309_13641
