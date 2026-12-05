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

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Recession-Cone Characterization of Hidden Assumption Failure (arXiv:2305.18749v1)

Formalization of the second part of Section 4 (lines 1999–2092) of N. Dinh, M. A. Goberna, and
M. Volle, *Around a Farkas type Lemma* (`arXiv:2305.18749v1`), characterizing failure of the
hidden qualification at a point `x^\ast` via recession directions.

## Main declarations

* `Papers.arxiv_2305_18749.thm3`: four-way `List.TFAE` characterization of failure of the hidden
  assumption at `x^\ast` with or without consistency.
* `Papers.arxiv_2305_18749.recessionCone_solutionSet_eq`,
  `Papers.arxiv_2305_18749.thm3_iv_iff_v`, and `Papers.arxiv_2305_18749.thm3_of_nonempty`:
  recession-cone equivalence `(iv) ↔ (v)` and five-way `List.TFAE` characterization when the
  constraint system is consistent (`A \neq \emptyset`).

## Source correspondence

`main.tex` (Section 4, lines 1999–2092):
* Theorem `\label{thm3}` (lines 1999–2085): `Papers.arxiv_2305_18749.thm3`,
  `Papers.arxiv_2305_18749.recessionCone_solutionSet_eq`,
  `Papers.arxiv_2305_18749.thm3_iv_iff_v`, `Papers.arxiv_2305_18749.thm3_of_nonempty`.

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

private lemma negPolar_domUnion_eq_iInter {I X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {f_ : I → X → EReal} (hf_ : ∀ i, IsLscConvexProper (f_ i)) :
    negPolar (weakDualPairing ℝ X) (domUnion f_) =
      ⋂ i : I, {x : X | recessionFun (f_ i) x ≤ 0} := by
  ext d
  simp only [mem_negPolar_iff, weakDualPairing_apply, mem_domUnion_iff, mem_iInter,
    mem_ofPred_eq]
  have hsub (i : I) : recessionFun (f_ i) d ≤ 0 ↔
      ∀ φ : WeakDual ℝ X, fenchelConjugate (weakDualPairing ℝ X).flip (f_ i) φ ≠ ⊤ → φ d ≤ 0 := by
    have h := congrArg (d ∈ ·) (sublevel_zero_recessionFun_eq_negPolar (hf_ i).isProper
      (hf_ i).convex_epigraph (hf_ i).lowerSemicontinuous)
    simpa only [mem_ofPred_eq, eq_iff_iff] using h
  constructor
  · intro hd i
    exact (hsub i).2 fun φ hφ ↦ hd φ ⟨i, hφ⟩
  · rintro hd φ ⟨i, hφ⟩
    exact (hsub i).1 (hd i) φ hφ

private lemma negPolar_barrierCone_eq_recessionCone {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {C : Set X} (hCne : C.Nonempty) (hCcl : IsClosed C) (hCc : Convex ℝ C) :
    negPolar (weakDualPairing ℝ X) (barrierCone (weakDualPairing ℝ X).flip C) =
      (Set.recessionCone ℝ C : Set X) := by
  have hCind : IsLscConvexProper (erealIndicator C) :=
    isLscConvexProper_erealIndicator_iff.2 ⟨hCne, hCc, hCcl⟩
  have hCsub : {x : X | erealIndicator C x ≤ (0 : EReal)} = C := by
    ext x
    by_cases hx : x ∈ C <;> simp [erealIndicator_of_mem, erealIndicator_of_notMem, hx]
  have hrec := recessionCone_sublevel_eq hCind.isProper hCind.convex_epigraph
    hCind.lowerSemicontinuous (r := 0) (by simpa [hCsub] using hCne)
  rw [EReal.coe_zero, hCsub] at hrec
  rw [hrec, sublevel_zero_recessionFun_eq_negPolar hCind.isProper hCind.convex_epigraph
    hCind.lowerSemicontinuous]
  ext d
  simp [mem_negPolar_iff, mem_barrierCone_iff]

private lemma barrierCone_pointedCone_eq {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (C : Set X) :
    (PointedCone.hull ℝ (barrierCone (weakDualPairing ℝ X).flip C) : Set (WeakDual ℝ X)) =
      barrierCone (weakDualPairing ℝ X).flip C := by
  let KB : PointedCone ℝ (WeakDual ℝ X) :=
    { carrier := barrierCone (weakDualPairing ℝ X).flip C
      zero_mem' := zero_mem_barrierCone _ C
      add_mem' := fun hp hq ↦ add_mem_barrierCone hp hq
      smul_mem' := fun ⟨r, hr⟩ _ hp ↦ smul_mem_barrierCone hr hp }
  change ((Submodule.span (Nonneg ℝ) (KB : Set (WeakDual ℝ X)) :
    PointedCone ℝ (WeakDual ℝ X)) : Set (WeakDual ℝ X)) = (KB : Set (WeakDual ℝ X))
  rw [Submodule.span_eq KB]

end PrivateHelpers

/-! ### Theorem 3: Failure of the hidden assumption with or without consistency -/

section Theorem3

/-- **On the failure of the hidden assumption with or without consistency**:
when `A \cap \mathrm{dom}\, f = \emptyset`, the vertical slice at `x^\ast` fails to match
`\mathrm{epi}(f + \delta_A)^\ast` iff `\{x^\ast\} \times \mathbb{R} \not\subseteq
\overline{\mathrm{epi}\, f^\ast + K}` iff `x^\ast \notin \overline{\mathrm{dom}\, f^\ast +
\mathrm{cone}\,\Omega + \mathrm{barr}\, C}` iff there exists a common recession direction `d`
with `f^\infty(d) < \langle x^\ast, d\rangle`. -/
theorem thm3 {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCc : Convex ℝ C)
    (hf_ : ∀ i, IsLscConvexProper (f_ i)) (hf : IsLscConvexProper f)
    (hdisj : solutionSet C f_ ∩ {x : X | f x ≠ ⊤} = ∅) (xStar : WeakDual ℝ X) :
    List.TFAE
      [ ({p : WeakDual ℝ X × ℝ |
            fenchelConjugate (weakDualPairing ℝ X).flip
              (f + erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} ∩
            ({xStar} ×ˢ (univ : Set ℝ))) ≠
          (closure ({p : WeakDual ℝ X × ℝ |
              fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} +
            charCone C f_) ∩ ({xStar} ×ˢ (univ : Set ℝ))),
        ¬ (({xStar} ×ˢ (univ : Set ℝ)) ⊆
          closure ({p : WeakDual ℝ X × ℝ |
              fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} +
            charCone C f_)),
        xStar ∉ closure ({φ : WeakDual ℝ X |
            fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
          (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
            barrierCone (weakDualPairing ℝ X).flip C),
        ∃ d ∈ (⋂ i : I, {x : X | recessionFun (f_ i) x ≤ 0}) ∩
            (Set.recessionCone ℝ C : Set X),
          recessionFun f d < (xStar d : EReal) ] := by
  have hsum_top : f + erealIndicator (solutionSet C f_) = ⊤ := funext fun x ↦ by
    rw [Pi.add_apply, Pi.top_apply]
    by_cases hx : x ∈ solutionSet C f_
    · have hfx_top : f x = ⊤ := by
        by_contra hne
        exact (eq_empty_iff_forall_notMem.1 hdisj) x ⟨hx, hne⟩
      rw [erealIndicator_of_mem hx, hfx_top, add_zero]
    · rw [erealIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hf.isProper.ne_bot x)]
  have hepi_univ : {p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip
        (f + erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} = univ := by
    ext p
    simp [hsum_top]
  let S : Set (WeakDual ℝ X) :=
    {φ : WeakDual ℝ X | fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
      (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
        barrierCone (weakDualPairing ℝ X).flip C
  tfae_have 1 ↔ 2 := by
    rw [hepi_univ, univ_inter, ne_eq, eq_comm, Set.inter_eq_right]
  tfae_have 2 ↔ 3 := by
    rw [(thm2 hCne hCcl hCc hf_ hf).1 hdisj]
    change ¬ (({xStar} ×ˢ (univ : Set ℝ)) ⊆ closure S ×ˢ (univ : Set ℝ)) ↔ xStar ∉ closure S
    refine not_congr ⟨fun h ↦ (@h (xStar, (0 : ℝ))
      (mem_prod.2 ⟨mem_singleton xStar, trivial⟩)).1, fun hx p hp ↦ ?_⟩
    exact ⟨(mem_singleton_iff.1 hp.1) ▸ hx, trivial⟩
  tfae_have 3 ↔ 4 := by
    have hS_conv : Convex ℝ S :=
      ((convex_setOf_ne_top (convex_epigraph_fenchelConjugate (weakDualPairing ℝ X).flip f)).add
        (PointedCone.convex _)).add (convex_barrierCone _ C)
    change xStar ∉ closure S ↔ _
    rw [← hS_conv.convexHull_eq, closure_convexHull_weakDual_eq_setOf_le, mem_ofPred_eq]
    push Not
    refine exists_congr fun d ↦ ?_
    have hconj : fenchelConjugate (weakDualPairing ℝ X) (erealIndicator S) d =
        recessionFun f d +
          erealIndicator (⋂ i : I, {x : X | recessionFun (f_ i) x ≤ 0}) d +
          erealIndicator (Set.recessionCone ℝ C : Set X) d := by
      dsimp only [S]
      rw [fenchelConjugate_erealIndicator_add, fenchelConjugate_erealIndicator_add,
        recessionFun_eq_fenchelConjugate_erealIndicator_dom hf.isProper hf.convex_epigraph
          hf.lowerSemicontinuous d,
        fenchelConjugate_erealIndicator_pointedCone_hull,
        negPolar_domUnion_eq_iInter hf_,
        ← barrierCone_pointedCone_eq C,
        fenchelConjugate_erealIndicator_pointedCone_hull,
        negPolar_barrierCone_eq_recessionCone hCne hCcl hCc]
    rw [hconj]
    constructor
    · intro hd
      have h1_ntop : erealIndicator (⋂ i : I, {x : X | recessionFun (f_ i) x ≤ 0}) d ≠ ⊤ := by
        intro htop
        rw [htop, EReal.add_top_of_ne_bot (hf.isProper.recessionFun_ne_bot d),
          EReal.top_add_of_ne_bot (erealIndicator_ne_bot _ _)] at hd
        exact not_top_lt hd
      have h2_ntop : erealIndicator (Set.recessionCone ℝ C : Set X) d ≠ ⊤ := by
        intro htop
        rw [htop, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2
          ⟨hf.isProper.recessionFun_ne_bot d, erealIndicator_ne_bot _ _⟩)] at hd
        exact not_top_lt hd
      have hd1 : d ∈ ⋂ i : I, {x : X | recessionFun (f_ i) x ≤ 0} := by
        by_contra hnot
        exact h1_ntop (erealIndicator_of_notMem hnot)
      have hd2 : d ∈ (Set.recessionCone ℝ C : Set X) := by
        by_contra hnot
        exact h2_ntop (erealIndicator_of_notMem hnot)
      rw [erealIndicator_of_mem hd1, erealIndicator_of_mem hd2, add_zero, add_zero] at hd
      exact ⟨⟨hd1, hd2⟩, hd⟩
    · rintro ⟨⟨hd1, hd2⟩, hd⟩
      rwa [erealIndicator_of_mem hd1, erealIndicator_of_mem hd2, add_zero, add_zero]
  tfae_finish

/-- Recession cone of the constrained solution set `A = solutionSet C f_` when `A` is nonempty. -/
theorem recessionCone_solutionSet_eq {I X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {C : Set X} {f_ : I → X → EReal}
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hf_ : ∀ i, IsLscConvexProper (f_ i))
    (hAne : (solutionSet C f_).Nonempty) :
    (Set.recessionCone ℝ (solutionSet C f_) : Set X) =
      (⋂ i : I, {x : X | recessionFun (f_ i) x ≤ 0}) ∩ (Set.recessionCone ℝ C : Set X) := by
  obtain ⟨x₀, hx₀A⟩ := hAne
  rw [mem_solutionSet_iff] at hx₀A
  have hB_conv : Convex ℝ (inequalitySolutionSet f_) :=
    convex_inequalitySolutionSet fun i ↦ (hf_ i).convex_epigraph
  have hB_cl : IsClosed (inequalitySolutionSet f_) :=
    isClosed_inequalitySolutionSet fun i ↦ (hf_ i).lowerSemicontinuous
  have hBC : (Set.recessionCone ℝ (solutionSet C f_) : Set X) =
      (Set.recessionCone ℝ (inequalitySolutionSet f_) : Set X) ∩
        (Set.recessionCone ℝ C : Set X) := by
    rw [solutionSet_eq_inter]
    ext v
    simp only [SetLike.mem_coe, mem_inter_iff]
    rw [mem_recessionCone_iff_mem_ray_of_isClosed (hB_conv.inter hCc) (hB_cl.inter hCcl)
      ⟨mem_inequalitySolutionSet_iff.2 hx₀A.2, hx₀A.1⟩,
      mem_recessionCone_iff_mem_ray_of_isClosed hB_conv hB_cl
        (mem_inequalitySolutionSet_iff.2 hx₀A.2),
      mem_recessionCone_iff_mem_ray_of_isClosed hCc hCcl hx₀A.1]
    exact ⟨fun h ↦ ⟨fun t ht ↦ (h t ht).1, fun t ht ↦ (h t ht).2⟩,
      fun h t ht ↦ ⟨h.1 t ht, h.2 t ht⟩⟩
  have hB_eq : (Set.recessionCone ℝ (inequalitySolutionSet f_) : Set X) =
      ⋂ i : I, {x : X | recessionFun (f_ i) x ≤ 0} := by
    rw [inequalitySolutionSet_eq_iInter]
    have hne : (⋂ i : I, {x : X | f_ i x ≤ 0}).Nonempty :=
      ⟨x₀, mem_iInter.2 hx₀A.2⟩
    have hconv_i : ∀ i : I, Convex ℝ {x : X | f_ i x ≤ 0} := fun i x hx y hy a b ha hb hab ↦ by
      simp only [mem_ofPred_eq] at hx hy ⊢
      have hcomb := (hf_ i).convex_epigraph (x := (x, (0 : ℝ))) (y := (y, (0 : ℝ))) hx hy ha hb hab
      simpa only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul, mul_zero, add_zero, EReal.coe_zero] using hcomb
    have hclosed_i : ∀ i : I, IsClosed {x : X | f_ i x ≤ 0} := fun i ↦ by
      change IsClosed (f_ i ⁻¹' Iic 0)
      exact (hf_ i).lowerSemicontinuous.isClosed_preimage 0
    rw [recessionCone_iInter hne hconv_i hclosed_i]
    ext v
    simp only [SetLike.mem_coe, Submodule.mem_iInf, mem_iInter, mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    have hne_i : {x : X | f_ i x ≤ ((0 : ℝ) : EReal)}.Nonempty := ⟨x₀, hx₀A.2 i⟩
    have hsub := recessionCone_sublevel_eq (hf_ i).isProper (hf_ i).convex_epigraph
      (hf_ i).lowerSemicontinuous hne_i
    rw [EReal.coe_zero] at hsub
    have hmem_iff := congrArg (v ∈ ·) hsub
    exact iff_of_eq (by simpa only [SetLike.mem_coe, mem_ofPred_eq] using hmem_iff)
  rw [hBC, hB_eq]

/-- Moreover part of Theorem `\ref{thm3}`: when `A = solutionSet C f_` is nonempty, condition
`(iv)` of `thm3` is equivalent to `(v)`
(`∃ d ∈ A^\infty, f^\infty(d) < \langle x^\ast, d\rangle`). -/
theorem thm3_iv_iff_v {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {C : Set X} {f_ : I → X → EReal} (f : X → EReal)
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hf_ : ∀ i, IsLscConvexProper (f_ i))
    (hAne : (solutionSet C f_).Nonempty) (xStar : WeakDual ℝ X) :
    (∃ d ∈ (⋂ i : I, {x : X | recessionFun (f_ i) x ≤ 0}) ∩ (Set.recessionCone ℝ C : Set X),
        recessionFun f d < (xStar d : EReal)) ↔
      (∃ d ∈ (Set.recessionCone ℝ (solutionSet C f_) : Set X),
        recessionFun f d < (xStar d : EReal)) := by
  rw [recessionCone_solutionSet_eq hCcl hCc hf_ hAne]

/-- Full five-way equivalence of Theorem `\ref{thm3}` when `A = solutionSet C f_` is nonempty:
conditions `(i)`, `(ii)`, `(iii)`, `(iv)`, and `(v)` are mutually equivalent. -/
theorem thm3_of_nonempty {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCcl : IsClosed C) (hCc : Convex ℝ C)
    (hf_ : ∀ i, IsLscConvexProper (f_ i)) (hf : IsLscConvexProper f)
    (hAne : (solutionSet C f_).Nonempty)
    (hdisj : solutionSet C f_ ∩ {x : X | f x ≠ ⊤} = ∅) (xStar : WeakDual ℝ X) :
    List.TFAE
      [ ({p : WeakDual ℝ X × ℝ |
            fenchelConjugate (weakDualPairing ℝ X).flip
              (f + erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} ∩
            ({xStar} ×ˢ (univ : Set ℝ))) ≠
          (closure ({p : WeakDual ℝ X × ℝ |
              fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} +
            charCone C f_) ∩ ({xStar} ×ˢ (univ : Set ℝ))),
        ¬ (({xStar} ×ˢ (univ : Set ℝ)) ⊆
          closure ({p : WeakDual ℝ X × ℝ |
              fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} +
            charCone C f_)),
        xStar ∉ closure ({φ : WeakDual ℝ X |
            fenchelConjugate (weakDualPairing ℝ X).flip f φ ≠ ⊤} +
          (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) +
            barrierCone (weakDualPairing ℝ X).flip C),
        ∃ d ∈ (⋂ i : I, {x : X | recessionFun (f_ i) x ≤ 0}) ∩
            (Set.recessionCone ℝ C : Set X),
          recessionFun f d < (xStar d : EReal),
        ∃ d ∈ (Set.recessionCone ℝ (solutionSet C f_) : Set X),
          recessionFun f d < (xStar d : EReal) ] := by
  have hCne : C.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hAne
    exact ⟨x₀, (mem_solutionSet_iff.1 hx₀).1⟩
  have h1234 := thm3 hCne hCcl hCc hf_ hf hdisj xStar
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h1234
  tfae_have 1 ↔ 2 := h1234.1.2.1
  tfae_have 1 ↔ 3 := h1234.1.2.2.1
  tfae_have 1 ↔ 4 := h1234.1.2.2.2
  tfae_have 4 ↔ 5 := thm3_iv_iff_v f hCcl hCc hf_ hAne xStar
  tfae_finish

end Theorem3

end Papers.arxiv_2305_18749

end
end
