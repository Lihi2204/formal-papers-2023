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
public import Papers.arxiv_2305_18749.HiddenAssumption
public import Papers.arxiv_2305_18749.ReverseFarkas

/-!
# Inconsistency, Existence, and Asymptotic Optimality (arXiv:2305.18749v1)

Formalization of Section 5 (`Proposition \ref{prop1}`, `Corollary \ref{corol2}`, and
`Proposition \ref{prop2}`) from N. Dinh, M. A. Goberna, and M. Volle,
*Around a Farkas type Lemma* (`arXiv:2305.18749v1`), characterizing system inconsistency,
system consistency via Fenchel conjugate graphs and epigraphs, and asymptotic optimality for the
linearly perturbed problem `(P_{x^*})`.

## Main declarations

* `Papers.arxiv_2305_18749.prop1`: four-way equivalence characterizing inconsistency
  (`A = \emptyset`) via the weak-$*$ closure of the characteristic cone `charCone C f_`.
* `Papers.arxiv_2305_18749.corol2`: four-way existence theorem (`A.Nonempty`) in terms of the
  graphs and epigraphs of conjugates.
* `Papers.arxiv_2305_18749.prop2`: asymptotic optimality characterization for the linearly
  perturbed problem `(P_{x^*})`.

## Source correspondence

`main.tex` (Section 5, lines 2098–2187):
* `Proposition \ref{prop1}` (lines 2098–2116): `Papers.arxiv_2305_18749.prop1`.
* `Corollary \ref{corol2}` (lines 2121–2143): `Papers.arxiv_2305_18749.corol2`.
* `Proposition \ref{prop2}` (lines 2162–2187): `Papers.arxiv_2305_18749.prop2`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_18749

open Filter Set Topology TauCeti
open scoped BigOperators Pointwise

/-! ### Private helper lemmas -/

section Helpers

private lemma zero_neg_one_notMem_closure_charCone_of_nonempty {I X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {C : Set X} {f_ : I → X → EReal} (hAne : (solutionSet C f_).Nonempty) :
    ((0 : WeakDual ℝ X), (-1 : ℝ)) ∉ closure (charCone C f_) := by
  intro hmem
  have hsub : closure (charCone C f_) ⊆ {p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip
        (erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} :=
    closure_minimal (charCone_subset_epigraph_erealIndicator_solutionSet C f_)
      (isClosed_epigraph_fenchelConjugate_weakDual _)
  have hepi := hsub hmem
  rw [mem_ofPred_eq] at hepi
  obtain ⟨x₀, hx₀A⟩ := hAne
  have hle := (sub_le_fenchelConjugate (weakDualPairing ℝ X).flip
    (erealIndicator (solutionSet C f_)) x₀ 0).trans hepi
  rw [erealIndicator_of_mem hx₀A, sub_zero, weakDualPairing_flip_apply] at hle
  have h0 : (((0 : WeakDual ℝ X) x₀ : ℝ) : EReal) = (0 : EReal) := by
    change ((0 : ℝ) : EReal) = (0 : EReal)
    rfl
  rw [h0, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
  linarith

private lemma zero_neg_one_mem_closure_prod_univ {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {S : Set (WeakDual ℝ X)} (h0 : (0 : WeakDual ℝ X) ∈ S) :
    ((0 : WeakDual ℝ X), (-1 : ℝ)) ∈ closure S ×ˢ (univ : Set ℝ) :=
  ⟨subset_closure h0, trivial⟩

private lemma fenchelConjugate_zero_dom_eq {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] :
    {φ : WeakDual ℝ X | fenchelConjugate (weakDualPairing ℝ X).flip (0 : X → EReal) φ ≠ ⊤} =
      {(0 : WeakDual ℝ X)} := by
  ext φ
  rw [mem_ofPred_eq, fenchelConjugate_zero_weakDualPairing, ne_eq, erealIndicator_eq_top_iff,
    not_not]

private lemma singleton_zero_add_set {M : Type*} [AddMonoid M] (S : Set M) :
    ({(0 : M)} : Set M) + S = S := by
  ext x
  simp

private lemma apply_le_zero_of_negPolar_graph {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {g : X → EReal} (hg : IsLscConvexProper g) {x : X} {r : ℝ} (hr : r < 0)
    (hpol : ∀ p ∈ {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip g p.1 = (p.2 : EReal)},
      (prodPairing (weakDualPairing ℝ X).flip).flip p (x, r) ≤ 0) :
    g ((-r)⁻¹ • x) ≤ 0 := by
  have hbi := fenchelConjugate_flip_fenchelConjugate_weakDualPairing_eq
    hg.convex_epigraph hg.lowerSemicontinuous hg.isProper.ne_bot
  rw [← hbi]
  refine fenchelConjugate_le (weakDualPairing ℝ X) fun φ ↦ ?_
  rcases eq_or_ne (fenchelConjugate (weakDualPairing ℝ X).flip g φ) ⊤ with htop | htop
  · rw [htop, EReal.sub_top]
    exact bot_le
  · have hbot := hg.isProper.fenchelConjugate_ne_bot (weakDualPairing ℝ X).flip φ
    set s : ℝ := (fenchelConjugate (weakDualPairing ℝ X).flip g φ).toReal
    have hs : fenchelConjugate (weakDualPairing ℝ X).flip g φ = (s : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    have hp_mem : (φ, s) ∈ {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip g p.1 = (p.2 : EReal)} := hs
    have hineq := hpol (φ, s) hp_mem
    rw [LinearMap.flip_apply, prodPairing_apply, weakDualPairing_flip_apply] at hineq
    have hnr : 0 < -r := neg_pos.2 hr
    rw [hs, weakDualPairing_apply, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff,
      map_smul, smul_eq_mul]
    have hmul : (-r)⁻¹ * (φ x + r * s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hnr).le hineq
    have heq : (-r)⁻¹ * φ x - s = (-r)⁻¹ * (φ x + r * s) := by
      field_simp [hnr.ne', hr.ne]
      ring
    linarith

end Helpers

/-! ### Proposition 1 and Corollary 2: Inconsistency and existence theorem -/

section ConsistencyAndExistence

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

/-- **Proposition 1** (`\label{prop1}`, The closure of the characteristic cone of inconsistent
systems): four-way equivalence characterizing `solutionSet C f_ = ∅` via `closure (charCone C f_)`
and the dual cones built from `domUnion f_` and `barrierCone _ C`. -/
theorem prop1 {C : Set X} {f_ : I → X → EReal}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCc : Convex ℝ C)
    (hf_ : ∀ i, IsLscConvexProper (f_ i)) :
    List.TFAE [
      solutionSet C f_ = ∅,
      closure (charCone C f_) =
        closure ((PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
          barrierCone (weakDualPairing ℝ X).flip C) ×ˢ (univ : Set ℝ),
      closure (charCone C f_) =
        closure (PointedCone.hull ℝ
          (domUnion f_ ∪ barrierCone (weakDualPairing ℝ X).flip C) : Set (WeakDual ℝ X)) ×ˢ
          (univ : Set ℝ),
      closure (charCone C f_) =
        closure (PointedCone.hull ℝ
          (domUnion f_ + barrierCone (weakDualPairing ℝ X).flip C) : Set (WeakDual ℝ X)) ×ˢ
          (univ : Set ℝ)
    ] := by
  by_cases hI : Nonempty I
  · have hzero_epi : {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip (0 : X → EReal) p.1 ≤ (p.2 : EReal)} +
        charCone C f_ = charCone C f_ := by
      rw [epigraph_fenchelConjugate_zero_weakDualPairing, add_comm,
        charCone_add_zero_nonneg_eq C f_]
    have hdisj : solutionSet C f_ ∩ {x : X | (0 : X → EReal) x ≠ ⊤} =
        solutionSet C f_ := by
      ext x
      simp [EReal.zero_ne_top]
    tfae_have 1 ↔ 2 := by
      have h := thm2 hCne hCcl hCc hf_ (isLscConvexProper_zero (X := X))
      rwa [hdisj, hzero_epi, fenchelConjugate_zero_dom_eq, singleton_zero_add_set] at h
    tfae_have 1 ↔ 3 := by
      have h := rem1_union hCne hCcl hCc hf_ (isLscConvexProper_zero (X := X))
      rwa [hdisj, hzero_epi, fenchelConjugate_zero_dom_eq, singleton_zero_add_set] at h
    tfae_have 1 ↔ 4 := by
      have h := rem1_add hCne hCcl hCc hf_ (isLscConvexProper_zero (X := X))
      rwa [hdisj, hzero_epi, fenchelConjugate_zero_dom_eq, singleton_zero_add_set] at h
    tfae_finish
  · have hEmpty : IsEmpty I := not_nonempty_iff.1 hI
    obtain ⟨x₀, hx₀C⟩ := hCne
    have hAne : (solutionSet C f_).Nonempty :=
      ⟨x₀, mem_solutionSet_iff.2 ⟨hx₀C, fun i ↦ hEmpty.elim i⟩⟩
    have hnot_mem := zero_neg_one_notMem_closure_charCone_of_nonempty hAne
    have h1 : ¬ (solutionSet C f_ = ∅) := hAne.ne_empty
    have h2 : ¬ (closure (charCone C f_) =
        closure ((PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
          barrierCone (weakDualPairing ℝ X).flip C) ×ˢ (univ : Set ℝ)) := by
      intro heq
      apply hnot_mem
      rw [heq]
      refine zero_neg_one_mem_closure_prod_univ ?_
      rw [← add_zero (0 : WeakDual ℝ X)]
      exact Set.add_mem_add (PointedCone.hull ℝ _).zero_mem (zero_mem_barrierCone _ C)
    have h3 : ¬ (closure (charCone C f_) =
        closure (PointedCone.hull ℝ
          (domUnion f_ ∪ barrierCone (weakDualPairing ℝ X).flip C) : Set (WeakDual ℝ X)) ×ˢ
          (univ : Set ℝ)) := by
      intro heq
      apply hnot_mem
      rw [heq]
      exact zero_neg_one_mem_closure_prod_univ (PointedCone.hull ℝ _).zero_mem
    have h4 : ¬ (closure (charCone C f_) =
        closure (PointedCone.hull ℝ
          (domUnion f_ + barrierCone (weakDualPairing ℝ X).flip C) : Set (WeakDual ℝ X)) ×ˢ
          (univ : Set ℝ)) := by
      intro heq
      apply hnot_mem
      rw [heq]
      exact zero_neg_one_mem_closure_prod_univ (PointedCone.hull ℝ _).zero_mem
    tfae_have 1 ↔ 2 := iff_of_false h1 h2
    tfae_have 1 ↔ 3 := iff_of_false h1 h3
    tfae_have 1 ↔ 4 := iff_of_false h1 h4
    tfae_finish

/-- **Corollary 2** (`\label{corol2}`, Existence theorem, Dinh–Goberna–López [Theorem 3.1]):
four-way characterization of consistency `(solutionSet C f_).Nonempty` via graphs and epigraphs of
Fenchel conjugates. -/
theorem corol2 {C : Set X} {f_ : I → X → EReal}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCc : Convex ℝ C)
    (hf_ : ∀ i, IsLscConvexProper (f_ i)) :
    List.TFAE [
      (solutionSet C f_).Nonempty,
      ((0 : WeakDual ℝ X), (-1 : ℝ)) ∉ closure (PointedCone.hull ℝ
        ((⋃ i : I, {p : WeakDual ℝ X × ℝ |
            fenchelConjugate (weakDualPairing ℝ X).flip (f_ i) p.1 = (p.2 : EReal)}) ∪
          {p : WeakDual ℝ X × ℝ |
            fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 = (p.2 : EReal)}) :
        Set (WeakDual ℝ X × ℝ)),
      ((0 : WeakDual ℝ X), (-1 : ℝ)) ∉ closure (charCone C f_),
      closure (charCone C f_) ≠
        closure (PointedCone.hull ℝ
          (domUnion f_ ∪ barrierCone (weakDualPairing ℝ X).flip C) : Set (WeakDual ℝ X)) ×ˢ
          (univ : Set ℝ)
    ] := by
  tfae_have 1 → 3 := fun hAne ↦ zero_neg_one_notMem_closure_charCone_of_nonempty hAne
  tfae_have 3 → 2 := by
    intro hnot hmem
    apply hnot
    have hsub : (PointedCone.hull ℝ
        ((⋃ i : I, {p : WeakDual ℝ X × ℝ |
            fenchelConjugate (weakDualPairing ℝ X).flip (f_ i) p.1 = (p.2 : EReal)}) ∪
          {p : WeakDual ℝ X × ℝ |
            fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 = (p.2 : EReal)}) :
        Set (WeakDual ℝ X × ℝ)) ⊆ charCone C f_ := by
      rw [charCone_def]
      refine Submodule.span_le.mpr (union_subset ?_ ?_)
      · refine iUnion_subset fun i p hp ↦ ?_
        rw [mem_ofPred_eq] at hp
        exact PointedCone.subset_hull (subset_union_right (mem_epiUnion_iff.2 ⟨i, le_of_eq hp⟩))
      · intro p hp
        rw [mem_ofPred_eq] at hp
        exact PointedCone.subset_hull (subset_union_left (le_of_eq hp))
    exact closure_mono hsub hmem
  tfae_have 2 → 1 := by
    intro hnot
    by_contra hEmpty
    rw [not_nonempty_iff_eq_empty] at hEmpty
    let G : Set (WeakDual ℝ X × ℝ) :=
      (⋃ i : I, {p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip (f_ i) p.1 = (p.2 : EReal)}) ∪
        {p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 = (p.2 : EReal)}
    let KG : Set (WeakDual ℝ X × ℝ) := (PointedCone.hull ℝ G : Set (WeakDual ℝ X × ℝ))
    change ((0 : WeakDual ℝ X), (-1 : ℝ)) ∉ closure KG at hnot
    have hKG_conv : Convex ℝ KG := PointedCone.convex _
    rw [← hKG_conv.convexHull_eq, closure_convexHull_weakDual_prod_eq_setOf_le,
      mem_ofPred_eq] at hnot
    push Not at hnot
    obtain ⟨⟨x, r⟩, hxr⟩ := hnot
    rw [fenchelConjugate_erealIndicator_pointedCone_hull] at hxr
    have hmem_pol : (x, r) ∈
        negPolar (prodPairing (weakDualPairing ℝ X).flip).flip G := by
      by_contra hnot_pol
      rw [erealIndicator_of_notMem hnot_pol] at hxr
      exact not_top_lt hxr
    rw [erealIndicator_of_mem hmem_pol] at hxr
    have hr_neg : r < 0 := by
      have h0 : (((0 : WeakDual ℝ X) x + (-1) * r : ℝ) : EReal) = ((-r : ℝ) : EReal) := by
        congr 1
        change (0 : ℝ) + (-1) * r = -r
        ring
      rw [h0, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hxr
      linarith
    rw [mem_negPolar_iff] at hmem_pol
    have hCind : IsLscConvexProper (erealIndicator C) :=
      isLscConvexProper_erealIndicator_iff.2 ⟨hCne, hCc, hCcl⟩
    have hyC_ind : erealIndicator C ((-r)⁻¹ • x) ≤ 0 :=
      apply_le_zero_of_negPolar_graph hCind hr_neg fun p hp ↦
        hmem_pol p (subset_union_right hp)
    have hyC : (-r)⁻¹ • x ∈ C := by
      by_contra hnotC
      rw [erealIndicator_of_notMem hnotC] at hyC_ind
      exact not_le_of_gt EReal.zero_lt_top hyC_ind
    have hyB : ∀ i : I, f_ i ((-r)⁻¹ • x) ≤ 0 := fun i ↦
      apply_le_zero_of_negPolar_graph (hf_ i) hr_neg fun p hp ↦
        hmem_pol p (subset_union_left (mem_iUnion.2 ⟨i, hp⟩))
    have hyA : (-r)⁻¹ • x ∈ solutionSet C f_ := mem_solutionSet_iff.2 ⟨hyC, hyB⟩
    rw [hEmpty] at hyA
    exact hyA
  tfae_have 1 ↔ 4 := by
    rw [← not_iff_not, not_nonempty_iff_eq_empty, ne_eq, not_not]
    exact (prop1 hCne hCcl hCc hf_).out 1 3
  tfae_finish

end ConsistencyAndExistence

/-! ### Proposition 2: Asymptotic optimality condition -/

section Optimality

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

/-- **Proposition 2** (`\label{prop2}`, Asymptotic optimality condition): for `\overline{x} ∈
A ∩ dom f` and `x^* ∈ X^*`, `\overline{x}` is optimal for `(P_{x^*})` iff
`(x^*, x^*(\overline{x}) - f(\overline{x})) ∈ closure (epi f^\star + K)`. -/
theorem prop2 {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hf_ : ∀ i, IsLscConvexProper (f_ i))
    (hf : IsLscConvexProper f) {xBar : X} (hxBar : xBar ∈ solutionSet C f_)
    (hxBar_dom : f xBar ≠ ⊤) (xStar : WeakDual ℝ X) :
    IsOptimalPerturbed C f_ f xStar xBar ↔
      (xStar, xStar xBar - (f xBar).toReal) ∈
        closure ({p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_) := by
  let s : ℝ := (f xBar).toReal - xStar xBar
  have hs : (s : EReal) = f xBar - (xStar xBar : EReal) := by
    dsimp only [s]
    rw [EReal.coe_sub, EReal.coe_toReal hxBar_dom (hf.isProper.ne_bot xBar)]
  have hneg_s : -s = xStar xBar - (f xBar).toReal := by
    dsimp only [s]
    ring
  have hopt_iff : IsOptimalPerturbed C f_ f xStar xBar ↔
      ∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x - (xStar x : EReal) := by
    rw [isOptimalPerturbed_iff, isMinOn_iff, hs]
    exact ⟨fun h x hx ↦ h.2 x hx, fun h ↦ ⟨hxBar, h⟩⟩
  rw [hopt_iff, ← hneg_s]
  exact thm1 hCcl hCc hf_ hf ⟨xBar, hxBar, hxBar_dom⟩ xStar s

end Optimality

end Papers.arxiv_2305_18749
