/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Shafiee, Fatma Kılınç-Karzan,
   "Constrained Optimization of Rank-One Functions with Indicator Variables", arXiv:2303.18158
   (v2), https://arxiv.org/abs/2303.18158. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18158.BinaryPolyhedra
public import Papers.arxiv_2303_18158.ProblemSets

import PaperLib.Combinatorics.Optimization.IncidenceMatrix

/-!
# Closed Convex Hulls of Separable Mixed-Binary Epigraph Sets (`arxiv-2303.18158`)

This module formalizes Section 3.1 (separable mixed-binary epigraph sets with sign-constrained
continuous variables and totally unimodular binary sets) and the cardinality-one rank-one
specialization from Soroosh Shafiee and Fatma Kılınç-Karzan
(`sections/application.tex`):
1. **Main separable theorem**: `Papers.arxiv_2303_18158.closure_convexHull_separableSet`
   characterizes `closure (convexHull ℝ (separableSet (signConstrainedSpace I) Z h))` via the sum
   of closed perspectives `∑ i, closedPerspective (h i) (x i, z i) ≤ τ` over
   `x ∈ signConstrainedSpace I` and `z ∈ convexHull ℝ Z`. Note that the source proof of Theorem 2
   (`sections/application.tex:73`) implicitly assumed `0 ∈ Z` when applying Lemma 4(ii); our proof
   avoids that assumption via `recession_separableSlice_eq_zero`, which anchors the recession check
   at an arbitrary `z₀ ∈ Z` supplied by the coordinate-activation hypothesis.
2. **Sharpness of coordinate activation**:
   `Papers.arxiv_2303_18158.exists_separableSet_zero_singleton_ne_closedPerspective` witnesses on
   `Fin 2` with `Z = {0}` and `h_i(x) = ‖x‖` that omitting the hypothesis
   `∀ i, ∃ z ∈ Z, z i = 1` breaks the closed-perspective characterization.
3. **Totally unimodular binary sets and missing-closure erratum**:
   `Papers.arxiv_2303_18158.erratum_remark2_not_closed` witnesses that `convexHull ℝ H` is not
   closed in general even when `Z` is totally unimodular,
   `Papers.arxiv_2303_18158.closure_convexHull_separableSet_of_isTotallyUnimodular` proves the
   sharp repaired characterization for `closure (convexHull ℝ H)`, and
   `Papers.arxiv_2303_18158.exists_separable_and_tu_witness` verifies joint satisfiability of
   both theorems on a non-degenerate totally unimodular instance.
4. **Cardinality-one rank-one specialization**:
   `Papers.arxiv_2303_18158.closedPerspective_comp_mul`,
   `Papers.arxiv_2303_18158.rankOneSet_cardinality_one_eq_separableSet`,
   `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_cardinality_one`, and
   `Papers.arxiv_2303_18158.erratum_cardinality_one_not_closed` reduce the `κ = 1` rank-one set
   `T` to the separable totally unimodular theorem and witness the same missing-closure erratum.

## Main declarations

* `Papers.arxiv_2303_18158.closure_convexHull_separableSet`: closed convex hull of
  `separableSet (signConstrainedSpace I) Z h`.
* `Papers.arxiv_2303_18158.exists_separableSet_zero_singleton_ne_closedPerspective`: sharpness
  witness showing coordinate activation `∀ i, ∃ z ∈ Z, z i = 1` is necessary.
* `Papers.arxiv_2303_18158.erratum_remark2_not_closed`,
  `Papers.arxiv_2303_18158.closure_convexHull_separableSet_of_isTotallyUnimodular`,
  `Papers.arxiv_2303_18158.exists_separable_and_tu_witness`: counterexample to the unclosed
  claim, sharp repaired theorem for totally unimodular binary sets, and non-degenerate joint
  witness.
* `Papers.arxiv_2303_18158.closedPerspective_comp_mul`,
  `Papers.arxiv_2303_18158.rankOneSet_cardinality_one_eq_separableSet`,
  `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_cardinality_one`,
  `Papers.arxiv_2303_18158.erratum_cardinality_one_not_closed`: scaling identity for
  `closedPerspective`, reduction of the `κ = 1` rank-one set to `separableSet`, repaired closed
  convex hull, and unclosedness counterexample.

## Source correspondence

Read against `sections/application.tex`:
* `\label{asmp:separable}`, `\label{thm:separable}` (lines 22–76):
  `Papers.arxiv_2303_18158.closure_convexHull_separableSet`.
* Sharpness example for `\label{asmp:separable}` (lines 40–41):
  `Papers.arxiv_2303_18158.exists_separableSet_zero_singleton_ne_closedPerspective`.
* `\label{rem:disjoint:TU}` (lines 78–86): `Papers.arxiv_2303_18158.erratum_remark2_not_closed`,
  `Papers.arxiv_2303_18158.closure_convexHull_separableSet_of_isTotallyUnimodular`,
  `Papers.arxiv_2303_18158.exists_separable_and_tu_witness`.
* Cardinality-one rank-one specialization (lines 422–427):
  `Papers.arxiv_2303_18158.closedPerspective_comp_mul`,
  `Papers.arxiv_2303_18158.rankOneSet_cardinality_one_eq_separableSet`,
  `Papers.arxiv_2303_18158.closure_convexHull_rankOneSet_cardinality_one`,
  `Papers.arxiv_2303_18158.erratum_cardinality_one_not_closed`.

## Formalization Notes

1. `sections/application.tex` Remark 2 (`\label{rem:disjoint:TU}`, line 84): the displayed equality
   writes `\conv(\cH)` instead of `\cl\conv(\cH)`. Even for the totally unimodular set
   `Z = {0, 1}` on `d = 1` (`F = 0`, `f = 0`), `I = ∅`, and `h(x) = |x|`, the recession boundary
   point `(1, 1, 0)` belongs to the closed-perspective right-hand side yet lies outside
   `convexHull ℝ H` (`erratum_remark2_not_closed`; repaired in
   `closure_convexHull_separableSet_of_isTotallyUnimodular`).
2. `sections/application.tex` Section 3.3 (`κ = 1` cardinality specialization, line 425): the
   displayed equality similarly writes `\conv(\cT)` instead of `\cl\conv(\cT)`. On `d = 1` with
   `I = ∅`, `a = 1`, and `h(x) = |x|`, the point `(1, 1, 0)` belongs to the closed-perspective
   right-hand side yet lies outside `convexHull ℝ T` (`erratum_cardinality_one_not_closed`;
   repaired in `closure_convexHull_rankOneSet_cardinality_one`).
-/

public section
noncomputable section

namespace Papers.arxiv_2303_18158

open Set
open scoped BigOperators Matrix

section PrivateHelpers

private lemma convex_realEpigraph_norm_real :
    Convex ℝ (realEpigraph fun x : ℝ ↦ (‖x‖ : EReal)) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb _
  simp only [mem_realEpigraph_iff, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
    Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hq₁ hq₂ ⊢
  exact (norm_add_le _ _).trans (by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; nlinarith)

private lemma isProper_comp_mul {h : ℝ → EReal} (hh : TauCeti.IsProper h) (hh0 : h 0 = 0)
    (a : ℝ) : TauCeti.IsProper (fun x ↦ h (a * x)) := by
  rw [TauCeti.isProper_iff]
  exact ⟨fun x ↦ hh.ne_bot (a * x), 0, by rw [mul_zero, hh0]; exact EReal.zero_ne_top⟩

private lemma convex_realEpigraph_comp_mul {h : ℝ → EReal} (hconv : Convex ℝ (realEpigraph h))
    (a : ℝ) : Convex ℝ (realEpigraph fun x ↦ h (a * x)) := by
  intro q₁ hq₁ q₂ hq₂ c₁ c₂ hc₁ hc₂ hsum
  have h1 : (q₁.1, a * q₁.2) ∈ realEpigraph h := by
    rw [mem_realEpigraph_iff] at hq₁ ⊢; exact hq₁
  have h2 : (q₂.1, a * q₂.2) ∈ realEpigraph h := by
    rw [mem_realEpigraph_iff] at hq₂ ⊢; exact hq₂
  have hcomb := hconv h1 h2 hc₁ hc₂ hsum
  simp only [mem_realEpigraph_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hcomb ⊢
  simpa [mul_add, mul_left_comm] using hcomb

private lemma recessionFun_const_zero (x : ℝ) :
    TauCeti.recessionFun (fun _ : ℝ ↦ (0 : EReal)) x = 0 := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.recessionFun_le_iff]
    intro _ _ _ _ _
    simp
  · have hmem := TauCeti.mul_sub_toReal_le_recessionFun (f := fun _ : ℝ ↦ (0 : EReal))
      (x := 0) (d := x) (t := 1) EReal.zero_ne_top EReal.zero_ne_bot zero_lt_one
    simpa using hmem

private lemma recessionFun_comp_mul {h : ℝ → EReal} (hh : TauCeti.IsProper h) (hh0 : h 0 = 0)
    (a x : ℝ) : TauCeti.recessionFun (fun u ↦ h (a * u)) x = TauCeti.recessionFun h (a * x) := by
  by_cases ha : a = 0
  · subst ha
    have hconst : (fun u : ℝ ↦ h (0 * u)) = fun _ ↦ 0 := by ext u; rw [zero_mul, hh0]
    rw [hconst, zero_mul, recessionFun_const_zero, TauCeti.recessionFun_zero hh]
  · refine le_antisymm ?_ ?_
    · rw [TauCeti.recessionFun_le_iff]
      intro u hu_top hu_bot t ht
      have hmul : a * (u + t • x) = a * u + t • (a * x) := by simp only [smul_eq_mul]; ring
      rw [hmul]
      exact TauCeti.mul_sub_toReal_le_recessionFun (f := h) hu_top hu_bot ht
    · rw [TauCeti.recessionFun_le_iff]
      intro y hy_top hy_bot t ht
      let u : ℝ := a⁻¹ * y
      have hau : a * u = y := by simp only [u]; field_simp [ha]
      have hu_top : h (a * u) ≠ ⊤ := by rwa [hau]
      have hu_bot : h (a * u) ≠ ⊥ := by rwa [hau]
      have hmem := TauCeti.mul_sub_toReal_le_recessionFun (f := fun v ↦ h (a * v))
        (x := u) (d := x) hu_top hu_bot ht
      have harg : a * (u + t • x) = y + t • (a * x) := by
        simp only [smul_eq_mul, mul_add, hau]; ring
      simpa only [harg, hau] using hmem

end PrivateHelpers

private noncomputable def separableSignCone {ι : Type*} (I : Set ι) [DecidablePred (· ∈ I)] :
    ι → PointedCone ℝ ℝ :=
  fun i ↦ if i ∈ I then PointedCone.positive ℝ ℝ else ⊤

private lemma isClosed_separableSignCone {ι : Type*} (I : Set ι) [DecidablePred (· ∈ I)] (i : ι) :
    IsClosed (separableSignCone I i : Set ℝ) := by
  dsimp only [separableSignCone]
  split_ifs
  · exact isClosed_le continuous_const continuous_id
  · exact isClosed_univ

private lemma mem_separableSignCone_iff {ι : Type*} (I : Set ι) [DecidablePred (· ∈ I)]
    (x : ι → ℝ) :
    (∀ i, x i ∈ separableSignCone I i) ↔ x ∈ signConstrainedSpace I := by
  rw [mem_signConstrainedSpace_iff]
  refine ⟨fun hx i hi ↦ ?_, fun hx i ↦ ?_⟩
  · simpa [separableSignCone, hi] using hx i
  · dsimp only [separableSignCone]
    split_ifs with hi
    · exact hx i hi
    · exact Submodule.mem_top

private lemma convexHull_separableSet_eq_auxSetW {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : Set ι) [DecidablePred (· ∈ I)] (Z : Set (ι → ℝ)) (h : ι → ℝ → EReal)
    (hh : ∀ i, TauCeti.IsProper (h i)) :
    convexHull ℝ (separableSet (signConstrainedSpace I) Z h) =
      {p : ℝ × (ι → ℝ) × (ι → ℝ) | ∃ t : ι → ℝ,
        (p.2.1, t, p.2.2) ∈ convexHull ℝ (auxSetW id (fun _ ↦ LinearMap.id)
          (fun _ ↦ LinearMap.id) (separableSignCone I) h Z) ∧
        ∑ i, t i = p.1} := by
  let Hbar := auxSetW id (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id) (separableSignCone I) h Z
  let swapE : ((ι → ℝ) × (ι → ℝ) × (ι → ℝ)) ≃ₗ[ℝ] ((ι → ℝ) × (ι → ℝ)) × (ι → ℝ) :=
    { toFun := fun q ↦ ((q.1, q.2.2), q.2.1)
      invFun := fun r ↦ (r.1.1, r.2, r.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsep_eq : separableSet (signConstrainedSpace I) Z h =
      {p : ℝ × (ι → ℝ) × (ι → ℝ) | ∃ t : ι → ℝ, (p.2, t) ∈ swapE '' Hbar ∧ ∑ i, t i = p.1} := by
    ext ⟨τ, x, z⟩
    simp only [mem_separableSet_iff, mem_ofPred_eq, mem_image, Hbar, mem_auxSetW_iff,
      LinearMap.id_coe, id_eq]
    constructor
    · rintro ⟨hx, hz, hsum, hcomp⟩
      obtain ⟨t, ht_le, ht_sum⟩ :=
        (exists_sum_eq_of_ereal_le_iff (fun i ↦ (hh i).ne_bot (x i)) τ).2 hsum
      exact ⟨t, ⟨(x, t, z), ⟨hz, ht_le, hcomp, (mem_separableSignCone_iff I x).2 hx⟩, rfl⟩,
        ht_sum⟩
    · rintro ⟨t, ⟨⟨x', t', z'⟩, ⟨hz', hle', hcomp', hC'⟩, heq⟩, hsum⟩
      have hx' : x' = x := congrArg (fun r ↦ r.1.1) heq
      have hz_eq : z' = z := congrArg (fun r ↦ r.1.2) heq
      have ht' : t' = t := congrArg Prod.snd heq
      subst hx'; subst hz_eq; subst ht'
      refine ⟨(mem_separableSignCone_iff I x').1 hC', hz', ?_, hcomp'⟩
      exact (exists_sum_eq_of_ereal_le_iff (fun i ↦ (hh i).ne_bot (x' i)) τ).1 ⟨t', hle', hsum⟩
  rw [hsep_eq, convexHull_sum_eq_link (swapE '' Hbar),
    show swapE '' Hbar = swapE.toLinearMap '' Hbar from rfl, ← LinearMap.image_convexHull]
  ext ⟨τ, x, z⟩
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨t, ⟨q, hq, heq⟩, hsum⟩
    have hq_eq : q = (x, t, z) := Prod.ext (congrArg (fun r ↦ r.1.1) heq)
      (Prod.ext (congrArg Prod.snd heq) (congrArg (fun r ↦ r.1.2) heq))
    exact ⟨t, hq_eq ▸ hq, hsum⟩
  · rintro ⟨t, hq, hsum⟩
    exact ⟨t, ⟨(x, t, z), hq, rfl⟩, hsum⟩

private lemma closure_convexHull_separableAuxSetW {ι : Type*} [Finite ι]
    (I : Set ι) [DecidablePred (· ∈ I)] {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    (hZ_one : ∀ i : ι, ∃ z ∈ Z, z i = 1)
    {h : ι → ℝ → EReal} (hh : ∀ i, TauCeti.IsProper (h i))
    (hlsc : ∀ i, LowerSemicontinuous (h i)) (hconv : ∀ i, Convex ℝ (realEpigraph (h i)))
    (hh0 : ∀ i, h i 0 = 0) :
    closure (convexHull ℝ (auxSetW id (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id)
        (separableSignCone I) h Z)) =
      {q : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) | q.2.2 ∈ convexHull ℝ Z ∧
        (∀ i, closedPerspective (h i) (q.1 i, q.2.2 i) ≤ (q.2.1 i : EReal)) ∧
        q.1 ∈ signConstrainedSpace I} := by
  rw [closure_convexHull_auxSetW id (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id)
    (separableSignCone I) (isClosed_separableSignCone I) hh hlsc hconv hh0 hZ_sub hZ_one]
  ext q
  simp only [mem_ofPred_eq, LinearMap.id_coe, id_eq, mem_separableSignCone_iff]

private lemma recession_separableSlice_eq_zero {ι : Type*} [Fintype ι]
    (I : Set ι) [DecidablePred (· ∈ I)] {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    (hZ_one : ∀ i : ι, ∃ z ∈ Z, z i = 1)
    {h : ι → ℝ → EReal} (hh : ∀ i, TauCeti.IsProper (h i))
    (hlsc : ∀ i, LowerSemicontinuous (h i)) (hconv : ∀ i, Convex ℝ (realEpigraph (h i)))
    (hh0 : ∀ i, h i 0 = 0)
    (A : (ℝ × ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))) →ₗ[ℝ] ℝ × (ι → ℝ) × (ι → ℝ))
    (hA_eq : ∀ η, A η = (η.1, η.2.1, η.2.2.2))
    (B : (ℝ × ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))) →ₗ[ℝ] ℝ)
    (hB_eq : ∀ η, B η = (∑ i, η.2.2.1 i) - η.1)
    {z₀ : ι → ℝ} (hz₀_mem : z₀ ∈ Z) :
    ∀ η ∈ Set.recessionCone ℝ {η : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) |
        η ∈ closure ((Set.univ : Set ℝ) ×ˢ convexHull ℝ (auxSetW id (fun _ ↦ LinearMap.id)
          (fun _ ↦ LinearMap.id) (separableSignCone I) h Z)) ∧
        B η = 0}, A η = 0 → η = 0 := by
  let Hbar := auxSetW id (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id) (separableSignCone I) h Z
  have hbase_Hbar : ((0 : ι → ℝ), (0 : ι → ℝ), z₀) ∈ Hbar := by
    rw [mem_auxSetW_iff]
    refine ⟨hz₀_mem, fun i ↦ ?_, fun i ↦ by simp, fun i ↦ (separableSignCone I i).zero_mem⟩
    simp [hh0 i]
  have hclU : closure ((Set.univ : Set ℝ) ×ˢ convexHull ℝ Hbar) =
      (Set.univ : Set ℝ) ×ˢ closure (convexHull ℝ Hbar) := by
    simp only [closure_prod_eq, closure_univ]
  rintro ⟨dτ, dx, dt, dz⟩ hη hAη
  have hAη' := hA_eq (dτ, dx, dt, dz)
  rw [hAη] at hAη'
  have hdτ : dτ = 0 := (congrArg Prod.fst hAη').symm
  have hdx : dx = 0 := (congrArg (fun p ↦ p.2.1) hAη').symm
  have hdz : dz = 0 := (congrArg (fun p ↦ p.2.2) hAη').symm
  subst hdτ; subst hdx; subst hdz
  have hbase_mem : ((0 : ℝ), (0 : ι → ℝ), (0 : ι → ℝ), z₀) ∈
      {η : ℝ × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) |
        η ∈ closure ((Set.univ : Set ℝ) ×ˢ convexHull ℝ Hbar) ∧ B η = 0} := by
    refine ⟨?_, by simp [hB_eq]⟩
    rw [hclU]
    exact ⟨trivial, subset_closure (subset_convexHull ℝ Hbar hbase_Hbar)⟩
  have hstep := Set.mem_recessionCone.mp hη _ hbase_mem 1 zero_le_one
  rw [mem_ofPred_eq, hclU] at hstep
  obtain ⟨⟨-, hstep_cl⟩, hstep_B⟩ := hstep
  have hsum_dt : ∑ i, dt i = 0 := by simpa [hB_eq] using hstep_B
  rw [closure_convexHull_separableAuxSetW I hZ_sub hZ_one hh hlsc hconv hh0] at hstep_cl
  have hdt_nonneg : ∀ i, 0 ≤ dt i := fun i ↦ by
    have hi := hstep_cl.2.1 i
    simp only [Prod.snd_add, Prod.fst_add, one_smul, zero_add, add_zero, Pi.zero_apply] at hi
    have hcp0 : closedPerspective (h i) (0, z₀ i) = 0 := by
      rcases (mem_binaryCube_iff.1 (hZ_sub hz₀_mem)) i with h0 | h1
      · rw [h0]; exact closedPerspective_zero (hh i)
      · rw [h1, closedPerspective_one, hh0 i]
    rw [hcp0] at hi
    exact EReal.coe_nonneg.1 hi
  have hdt0 : dt = 0 := by
    ext i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hdt_nonneg j).1
      hsum_dt i (Finset.mem_univ i)
  subst hdt0
  rfl

section SeparableMain

/-- **Closed convex hull of a separable mixed-binary epigraph set.** Over a nonempty finite index
type `ι`, for a sign-constrained continuous domain `signConstrainedSpace I`, a binary set
`Z ⊆ binaryCube ι` in which every coordinate can be activated (`∀ i, ∃ z ∈ Z, z i = 1`), and
proper lower semicontinuous convex functions `h i : ℝ → EReal` vanishing at `0`, the closed convex
hull of `separableSet (signConstrainedSpace I) Z h` is cut out by `x ∈ signConstrainedSpace I`,
`z ∈ convexHull ℝ Z`, and `∑ i, closedPerspective (h i) (x i, z i) ≤ τ`. -/
theorem closure_convexHull_separableSet {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : Set ι) {Z : Set (ι → ℝ)} (hZ_sub : Z ⊆ binaryCube ι)
    (hZ_one : ∀ i : ι, ∃ z ∈ Z, z i = 1)
    {h : ι → ℝ → EReal} (hh : ∀ i, TauCeti.IsProper (h i))
    (hlsc : ∀ i, LowerSemicontinuous (h i)) (hconv : ∀ i, Convex ℝ (realEpigraph (h i)))
    (hh0 : ∀ i, h i 0 = 0) :
    closure (convexHull ℝ (separableSet (signConstrainedSpace I) Z h)) =
      {p : ℝ × (ι → ℝ) × (ι → ℝ) | p.2.1 ∈ signConstrainedSpace I ∧ p.2.2 ∈ convexHull ℝ Z ∧
        ∑ i, closedPerspective (h i) (p.2.1 i, p.2.2 i) ≤ (p.1 : EReal)} := by
  classical
  let Hbar := auxSetW id (fun _ ↦ LinearMap.id) (fun _ ↦ LinearMap.id) (separableSignCone I) h Z
  let U : Set (ℝ × ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))) := Set.univ ×ˢ convexHull ℝ Hbar
  let A : (ℝ × ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))) →ₗ[ℝ] ℝ × (ι → ℝ) × (ι → ℝ) :=
    { toFun := fun η ↦ (η.1, η.2.1, η.2.2.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let B : (ℝ × ((ι → ℝ) × (ι → ℝ) × (ι → ℝ))) →ₗ[ℝ] ℝ :=
    { toFun := fun η ↦ (∑ i, η.2.2.1 i) - η.1
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun c _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← Finset.mul_sum]
        ring }
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨z₀, hz₀_mem, _⟩ := hZ_one i₀
  have hbase_Hbar : ((0 : ι → ℝ), (0 : ι → ℝ), z₀) ∈ Hbar := by
    rw [mem_auxSetW_iff]
    refine ⟨hz₀_mem, fun i ↦ ?_, fun i ↦ by simp, fun i ↦ (separableSignCone I i).zero_mem⟩
    simp [hh0 i]
  have hHbar_ne : (convexHull ℝ Hbar).Nonempty := ⟨_, subset_convexHull ℝ Hbar hbase_Hbar⟩
  have hU_conv : Convex ℝ U := convex_univ.prod (convex_convexHull ℝ Hbar)
  have hri : ∃ η ∈ intrinsicInterior ℝ U, B η = 0 := by
    obtain ⟨q₀, hq₀⟩ := hHbar_ne.intrinsicInterior (convex_convexHull ℝ Hbar)
    refine ⟨(∑ i, q₀.2.1 i, q₀), ?_, sub_self _⟩
    rw [intrinsicInterior_prod_eq]
    exact ⟨interior_subset_intrinsicInterior (by simp), hq₀⟩
  have hrec := recession_separableSlice_eq_zero I hZ_sub hZ_one hh hlsc hconv hh0 A
    (fun _ ↦ rfl) B (fun _ ↦ rfl) hz₀_mem
  have hproj_eq : convexHull ℝ (separableSet (signConstrainedSpace I) Z h) =
      {μ : ℝ × (ι → ℝ) × (ι → ℝ) | ∃ η ∈ U, A η = μ ∧ B η = 0} := by
    rw [convexHull_separableSet_eq_auxSetW I Z h hh]
    ext ⟨τ, x, z⟩
    simp only [mem_ofPred_eq, U, mem_prod, mem_univ, true_and, A, B, LinearMap.coe_mk,
      AddHom.coe_mk, sub_eq_zero]
    constructor
    · rintro ⟨t, ht, hsum⟩
      exact ⟨(τ, x, t, z), ht, rfl, hsum⟩
    · rintro ⟨⟨τ', x', t', z'⟩, hq, hA, hB⟩
      have h1 : τ' = τ := congrArg Prod.fst hA
      have h2 : x' = x := congrArg (fun p ↦ p.2.1) hA
      have h3 : z' = z := congrArg (fun p ↦ p.2.2) hA
      subst h1; subst h2; subst h3
      exact ⟨t', hq, hB⟩
  have hclU : closure U = Set.univ ×ˢ closure (convexHull ℝ Hbar) := by
    simp only [U, closure_prod_eq, closure_univ]
  rw [hproj_eq, closure_proj_affine_slice_eq hU_conv A B 0 hri hrec, hclU]
  have hHbar_cl := closure_convexHull_separableAuxSetW I hZ_sub hZ_one hh hlsc hconv hh0
  ext ⟨τ, x, z⟩
  simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, A, B, LinearMap.coe_mk, AddHom.coe_mk,
    sub_eq_zero]
  constructor
  · rintro ⟨⟨τ', x', t', z'⟩, hcl, hA, hB⟩
    have h1 : τ' = τ := congrArg Prod.fst hA
    have h2 : x' = x := congrArg (fun p ↦ p.2.1) hA
    have h3 : z' = z := congrArg (fun p ↦ p.2.2) hA
    subst h1; subst h2; subst h3
    rw [hHbar_cl] at hcl
    refine ⟨hcl.2.2, hcl.1, ?_⟩
    exact (exists_sum_eq_of_ereal_le_iff
      (fun i ↦ (isProper_closedPerspective (hh i)).ne_bot (x' i, z' i)) τ').1 ⟨t', hcl.2.1, hB⟩
  · rintro ⟨hx, hz, hsum⟩
    obtain ⟨t, ht_le, ht_sum⟩ := (exists_sum_eq_of_ereal_le_iff
      (fun i ↦ (isProper_closedPerspective (hh i)).ne_bot (x i, z i)) τ).2 hsum
    refine ⟨(τ, x, t, z), ?_, rfl, ht_sum⟩
    rw [hHbar_cl]
    exact ⟨hz, ht_le, hx⟩

/-- **Sharpness witness for coordinate activation in `closure_convexHull_separableSet`.**
On `Fin 2` with `Z = {0}`, `X = Set.univ`, and `h_i(x) = ‖x‖`, the closed convex hull of
`separableSet Set.univ {0} h` is strictly smaller than the closed-perspective relaxation. -/
theorem exists_separableSet_zero_singleton_ne_closedPerspective :
    ∃ (h : Fin 2 → ℝ → EReal),
      (∀ i, TauCeti.IsProper (h i)) ∧ (∀ i, LowerSemicontinuous (h i)) ∧
      (∀ i, Convex ℝ (realEpigraph (h i))) ∧ (∀ i, h i 0 = 0) ∧
      closure (convexHull ℝ (separableSet Set.univ {(0 : Fin 2 → ℝ)} h)) ≠
        {p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) | p.2.2 ∈ convexHull ℝ {(0 : Fin 2 → ℝ)} ∧
          ∑ i, closedPerspective (h i) (p.2.1 i, p.2.2 i) ≤ (p.1 : EReal)} := by
  let h : Fin 2 → ℝ → EReal := fun _ x ↦ (‖x‖ : EReal)
  refine ⟨h, fun _ ↦ TauCeti.isProper_coe _,
    fun _ ↦ (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous,
    fun _ ↦ convex_realEpigraph_norm_real, fun _ ↦ by simp [h], fun heq ↦ ?_⟩
  let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let p₀ : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (1, x₀, 0)
  have hp₀_rhs : p₀ ∈ {p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      p.2.2 ∈ convexHull ℝ {(0 : Fin 2 → ℝ)} ∧
        ∑ i, closedPerspective (h i) (p.2.1 i, p.2.2 i) ≤ (p.1 : EReal)} := by
    refine ⟨subset_convexHull ℝ _ (mem_singleton 0), ?_⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [p₀, x₀, h, Pi.zero_apply, closedPerspective_zero_right, TauCeti.recessionFun_norm,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, h10, norm_one, norm_zero, EReal.coe_one,
      EReal.coe_zero, add_zero, le_rfl]
  have hsub_zero : closure (convexHull ℝ (separableSet Set.univ {(0 : Fin 2 → ℝ)} h)) ⊆
      {p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) | p.2.1 = 0} := by
    refine closure_minimal (convexHull_min ?_ ?_)
      (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
    · intro p hp
      rw [mem_separableSet_iff] at hp
      obtain ⟨-, hz, -, hcomp⟩ := hp
      rw [mem_singleton_iff.1 hz] at hcomp
      ext i
      simpa using hcomp i
    · intro p₁ hp₁ p₂ hp₂ a b _ _ _
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
        at hp₁ hp₂ ⊢
      rw [hp₁, hp₂, smul_zero, smul_zero, add_zero]
  have hp₀_zero : p₀.2.1 = 0 := hsub_zero (heq.symm ▸ hp₀_rhs)
  exact (one_ne_zero (α := ℝ)) (by simpa [p₀, x₀] using congrFun hp₀_zero 0)

end SeparableMain

section TotallyUnimodular

/-- **Counterexample showing `convexHull ℝ H` is not closed for totally unimodular `Z`.**
On `Fin 1` with `A = 0` (totally unimodular), `b = 0`, `I = ∅`, and `h(x) = ‖x‖`, all
separable hypotheses hold, yet `(1, fun _ ↦ 1, 0)` belongs to the closed-perspective relaxation
while lying outside `convexHull ℝ (separableSet (signConstrainedSpace ∅) Z h)`. -/
theorem erratum_remark2_not_closed :
    let A : Matrix (Fin 1) (Fin 1) ℤ := 0
    let b : Fin 1 → ℤ := 0
    let Z : Set (Fin 1 → ℝ) :=
      {z | (∀ i, z i = 0 ∨ z i = 1) ∧ A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ fun r ↦ (b r : ℝ)}
    let h : Fin 1 → ℝ → EReal := fun _ x ↦ (‖x‖ : EReal)
    let p₀ : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (1, fun _ ↦ 1, 0)
    A.IsTotallyUnimodular ∧ Z ⊆ binaryCube (Fin 1) ∧ (∀ i : Fin 1, ∃ z ∈ Z, z i = 1) ∧
      (∀ i, TauCeti.IsProper (h i)) ∧ (∀ i, LowerSemicontinuous (h i)) ∧
      (∀ i, Convex ℝ (realEpigraph (h i))) ∧ (∀ i, h i 0 = 0) ∧
      p₀ ∈ {p : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) | p.2.1 ∈ signConstrainedSpace (∅ : Set (Fin 1)) ∧
        (∀ i, 0 ≤ p.2.2 i ∧ p.2.2 i ≤ 1) ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ p.2.2 ≤ (fun r ↦ (b r : ℝ)) ∧
        ∑ i, closedPerspective (h i) (p.2.1 i, p.2.2 i) ≤ (p.1 : EReal)} ∧
      p₀ ∉ convexHull ℝ (separableSet (signConstrainedSpace (∅ : Set (Fin 1))) Z h) := by
  intro A b Z h p₀
  have hA : A.IsTotallyUnimodular :=
    isTotallyUnimodular_of_row_signed (fun _ _ ↦ ⟨0, rfl⟩)
      (fun _ _ _ h1 _ ↦ by simp [A] at h1) (fun _ _ _ h1 _ ↦ by simp [A] at h1)
  have hAb0 : ∀ z : Fin 1 → ℝ, A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ fun r ↦ (b r : ℝ) := fun z r ↦ by
    simp [A, b]
  refine ⟨hA, fun z hz ↦ mem_binaryCube_iff.2 hz.1,
    fun _ ↦ ⟨fun _ ↦ 1, ⟨fun _ ↦ .inr rfl, hAb0 _⟩, rfl⟩,
    fun _ ↦ TauCeti.isProper_coe _,
    fun _ ↦ (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous,
    fun _ ↦ convex_realEpigraph_norm_real, fun _ ↦ by simp [h], ?_, ?_⟩
  · refine ⟨by simp, fun _ ↦ ⟨le_rfl, zero_le_one⟩, hAb0 _, ?_⟩
    simp only [p₀, h, Fin.sum_univ_one, Pi.zero_apply, closedPerspective_zero_right,
      TauCeti.recessionFun_norm, norm_one, EReal.coe_one, le_rfl]
  · intro hp₀
    let S_good : Set (ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
      {q | 0 ≤ q.2.2 0 ∧ (q.2.2 0 = 0 → q.2.1 0 = 0)}
    have hsub : convexHull ℝ (separableSet (signConstrainedSpace (∅ : Set (Fin 1))) Z h) ⊆
        S_good := by
      refine convexHull_min ?_ ?_
      · intro q hq
        rw [mem_separableSet_iff] at hq
        obtain ⟨-, hz, -, hcomp⟩ := hq
        refine ⟨?_, fun hz0 ↦ by simpa [hz0] using hcomp 0⟩
        rcases hz.1 0 with h0 | h0 <;> simp [h0]
      · rintro q₁ ⟨hq1_nn, hq1_imp⟩ q₂ ⟨hq2_nn, hq2_imp⟩ c₁ c₂ hc₁ hc₂ _
        simp only [S_good, mem_ofPred_eq, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨add_nonneg (mul_nonneg hc₁ hq1_nn) (mul_nonneg hc₂ hq2_nn), fun hsum0 ↦ ?_⟩
        have ht1 : c₁ * q₁.2.2 0 = 0 := by nlinarith [mul_nonneg hc₁ hq1_nn, mul_nonneg hc₂ hq2_nn]
        have ht2 : c₂ * q₂.2.2 0 = 0 := by nlinarith [mul_nonneg hc₁ hq1_nn, mul_nonneg hc₂ hq2_nn]
        have hx1 : c₁ * q₁.2.1 0 = 0 := by
          rcases mul_eq_zero.1 ht1 with h0 | h0
          · rw [h0, zero_mul]
          · rw [hq1_imp h0, mul_zero]
        have hx2 : c₂ * q₂.2.1 0 = 0 := by
          rcases mul_eq_zero.1 ht2 with h0 | h0
          · rw [h0, zero_mul]
          · rw [hq2_imp h0, mul_zero]
        linarith
    have h10 : (1 : ℝ) = 0 := (hsub hp₀).2 rfl
    exact one_ne_zero h10

/-- **Closed convex hull of a separable mixed-binary epigraph set with totally unimodular `Z`.**
When `Z = {z ∈ {0, 1}^ι | A z ≤ b}` for a totally unimodular integer matrix `A` and integer
right-hand side `b`, and every coordinate can be activated, `closure (convexHull ℝ H)` replaces
`z ∈ Z` by its continuous linear relaxation `z ∈ [0, 1]^ι ∧ A z ≤ b`. -/
theorem closure_convexHull_separableSet_of_isTotallyUnimodular
    {m ι : Type*} [Finite m] [Fintype ι] [Nonempty ι]
    (I : Set ι) {A : Matrix m ι ℤ} (hA : A.IsTotallyUnimodular) (b : m → ℤ)
    (hZ_one : ∀ i : ι, ∃ z : ι → ℝ, (∀ j, z j = 0 ∨ z j = 1) ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun r ↦ (b r : ℝ)) ∧ z i = 1)
    {h : ι → ℝ → EReal} (hh : ∀ i, TauCeti.IsProper (h i))
    (hlsc : ∀ i, LowerSemicontinuous (h i)) (hconv : ∀ i, Convex ℝ (realEpigraph (h i)))
    (hh0 : ∀ i, h i 0 = 0) :
    closure (convexHull ℝ (separableSet (signConstrainedSpace I)
      {z : ι → ℝ | (∀ j, z j = 0 ∨ z j = 1) ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ fun r ↦ (b r : ℝ)} h)) =
      {p : ℝ × (ι → ℝ) × (ι → ℝ) | p.2.1 ∈ signConstrainedSpace I ∧
        (∀ j, 0 ≤ p.2.2 j ∧ p.2.2 j ≤ 1) ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ p.2.2 ≤ (fun r ↦ (b r : ℝ)) ∧
        ∑ i, closedPerspective (h i) (p.2.1 i, p.2.2 i) ≤ (p.1 : EReal)} := by
  have hmain := closure_convexHull_separableSet I
    (Z := {z : ι → ℝ | (∀ j, z j = 0 ∨ z j = 1) ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ fun r ↦ (b r : ℝ)})
    (fun _ hz ↦ mem_binaryCube_iff.2 hz.1)
    (fun i ↦ let ⟨z, hz1, hz2, hzi⟩ := hZ_one i; ⟨z, ⟨hz1, hz2⟩, hzi⟩)
    hh hlsc hconv hh0
  rw [hmain, convexHull_binary_le_eq_of_isTotallyUnimodular hA b]
  ext p
  simp only [mem_ofPred_eq, and_assoc]

/-- **Non-degenerate joint-hypothesis witness for `closure_convexHull_separableSet` and
`closure_convexHull_separableSet_of_isTotallyUnimodular`.** On `Fin 2` with nontrivial
sign-constrained index set `I = {0}`, cardinality-one totally unimodular binary set
`Z = cardinalityBinarySet (Fin 2) 1` cut out by `A = ![![1, 1]]` and `b = ![1]`, and nonlinear
proper convex lower semicontinuous functions `h 0 x = x ^ 2` and `h 1 x = |x|`, all hypotheses of
both theorems hold jointly and yield their exact closed convex hull identities. -/
theorem exists_separable_and_tu_witness :
    ∃ (I : Set (Fin 2)) (A : Matrix (Fin 1) (Fin 2) ℤ) (b : Fin 1 → ℤ)
      (Z : Set (Fin 2 → ℝ)) (h : Fin 2 → ℝ → EReal),
      (0 : Fin 2) ∈ I ∧ (1 : Fin 2) ∉ I ∧
      A.IsTotallyUnimodular ∧
      Z = cardinalityBinarySet (Fin 2) 1 ∧
      Z = {z : Fin 2 → ℝ | (∀ j, z j = 0 ∨ z j = 1) ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ fun r ↦ (b r : ℝ)} ∧
      (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ Z ∧
      Z ⊆ binaryCube (Fin 2) ∧
      (∀ i : Fin 2, ∃ z ∈ Z, z i = 1) ∧
      (∀ i : Fin 2, ∃ z : Fin 2 → ℝ, (∀ j, z j = 0 ∨ z j = 1) ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun r ↦ (b r : ℝ)) ∧ z i = 1) ∧
      (∀ i, TauCeti.IsProper (h i)) ∧
      (∀ i, LowerSemicontinuous (h i)) ∧
      (∀ i, Convex ℝ (realEpigraph (h i))) ∧
      (∀ i, h i 0 = 0) ∧
      (∀ i, ¬ IsLinearEReal (h i)) ∧
      closure (convexHull ℝ (separableSet (signConstrainedSpace I) Z h)) =
        {p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) | p.2.1 ∈ signConstrainedSpace I ∧
          p.2.2 ∈ convexHull ℝ Z ∧
          ∑ i, closedPerspective (h i) (p.2.1 i, p.2.2 i) ≤ (p.1 : EReal)} ∧
      closure (convexHull ℝ (separableSet (signConstrainedSpace I)
        {z : Fin 2 → ℝ | (∀ j, z j = 0 ∨ z j = 1) ∧
          A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ fun r ↦ (b r : ℝ)} h)) =
        {p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) | p.2.1 ∈ signConstrainedSpace I ∧
          (∀ j, 0 ≤ p.2.2 j ∧ p.2.2 j ≤ 1) ∧
          A.map (Int.cast : ℤ → ℝ) *ᵥ p.2.2 ≤ (fun r ↦ (b r : ℝ)) ∧
          ∑ i, closedPerspective (h i) (p.2.1 i, p.2.2 i) ≤ (p.1 : EReal)} := by
  let I : Set (Fin 2) := {0}
  let A : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of ![![1, 1]]
  let b : Fin 1 → ℤ := ![1]
  let Z : Set (Fin 2 → ℝ) := cardinalityBinarySet (Fin 2) 1
  let h : Fin 2 → ℝ → EReal :=
    fun i x ↦ if i = 0 then ((x ^ 2 : ℝ) : EReal) else ((|x| : ℝ) : EReal)
  have hA : A.IsTotallyUnimodular :=
    Matrix.isTotallyUnimodular_of_col_signed
      (fun r j ↦ by fin_cases r; fin_cases j <;> exact ⟨1, rfl⟩)
      (fun _ r₁ r₂ _ _ ↦ Subsingleton.elim r₁ r₂)
      (fun _ r₁ r₂ _ _ ↦ Subsingleton.elim r₁ r₂)
  have hmul : ∀ z : Fin 2 → ℝ,
      A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun r ↦ (b r : ℝ)) ↔ ∑ i, z i ≤ 1 := fun z ↦ by
    simp [A, b, Pi.le_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hZ_eq : Z = {z : Fin 2 → ℝ | (∀ j, z j = 0 ∨ z j = 1) ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ fun r ↦ (b r : ℝ)} := by
    ext z
    rw [mem_cardinalityBinarySet_iff, mem_ofPred_eq, hmul z]
  have hZ_not_all_one : (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ Z := by
    rw [mem_cardinalityBinarySet_iff]
    rintro ⟨-, hsum⟩
    simp at hsum
  have hZ_sub : Z ⊆ binaryCube (Fin 2) := fun z hz ↦
    mem_binaryCube_iff.2 (mem_cardinalityBinarySet_iff.1 hz).1
  have hZ_one_tu : ∀ i : Fin 2, ∃ z : Fin 2 → ℝ, (∀ j, z j = 0 ∨ z j = 1) ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun r ↦ (b r : ℝ)) ∧ z i = 1 := fun i ↦ by
    refine ⟨Pi.single i 1, fun j ↦ ?_, (hmul _).2 ?_, Pi.single_eq_same i 1⟩
    · by_cases hji : j = i
      · subst hji; exact .inr (Pi.single_eq_same j 1)
      · exact .inl (Pi.single_eq_of_ne hji 1)
    · simp [Finset.sum_pi_single']
  have hZ_one : ∀ i : Fin 2, ∃ z ∈ Z, z i = 1 := fun i ↦ by
    obtain ⟨z, hz1, hz2, hzi⟩ := hZ_one_tu i
    exact ⟨z, hZ_eq ▸ ⟨hz1, hz2⟩, hzi⟩
  have hh : ∀ i, TauCeti.IsProper (h i) := fun i ↦ by
    fin_cases i
    · exact TauCeti.isProper_coe (fun x : ℝ ↦ x ^ 2)
    · exact TauCeti.isProper_coe (fun x : ℝ ↦ |x|)
  have hlsc : ∀ i, LowerSemicontinuous (h i) := fun i ↦ by
    fin_cases i
    · exact (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous
    · exact (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  have hconv : ∀ i, Convex ℝ (realEpigraph (h i)) := fun i ↦ by
    fin_cases i
    · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      have hq₁' : q₁.2 ^ 2 ≤ q₁.1 :=
        EReal.coe_le_coe_iff.1 (by simpa [h] using mem_realEpigraph_iff.1 hq₁)
      have hq₂' : q₂.2 ^ 2 ≤ q₂.1 :=
        EReal.coe_le_coe_iff.1 (by simpa [h] using mem_realEpigraph_iff.1 hq₂)
      suffices (a * q₁.2 + b * q₂.2) ^ 2 ≤ a * q₁.1 + b * q₂.1 by
        simpa [h, mem_realEpigraph_iff] using EReal.coe_le_coe_iff.2 this
      have hdiff : 0 ≤ a * b * (q₁.2 - q₂.2) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have hid : (a * q₁.2 + b * q₂.2) ^ 2 + a * b * (q₁.2 - q₂.2) ^ 2 =
          (a + b) * (a * q₁.2 ^ 2 + b * q₂.2 ^ 2) := by ring
      rw [hab, one_mul] at hid
      linarith [mul_le_mul_of_nonneg_left hq₁' ha, mul_le_mul_of_nonneg_left hq₂' hb]
    · simpa [h, Real.norm_eq_abs] using convex_realEpigraph_norm_real
  have hh0 : ∀ i, h i 0 = 0 := fun i ↦ by fin_cases i <;> simp [h]
  have hnonlin : ∀ i, ¬ IsLinearEReal (h i) := fun i hlin ↦ by
    obtain ⟨c, hc⟩ := isLinearEReal_iff.1 hlin
    have h1 := hc 1
    have hm1 := hc (-1)
    fin_cases i <;> simp [h] at h1 hm1 <;> norm_cast at h1 hm1 <;> linarith
  exact ⟨I, A, b, Z, h, rfl, by decide, hA, rfl, hZ_eq, hZ_not_all_one, hZ_sub, hZ_one,
    hZ_one_tu, hh, hlsc, hconv, hh0, hnonlin,
    closure_convexHull_separableSet I hZ_sub hZ_one hh hlsc hconv hh0,
    closure_convexHull_separableSet_of_isTotallyUnimodular I hA b hZ_one_tu hh hlsc hconv hh0⟩

end TotallyUnimodular

section RankOneCardinalityOne

/-- **Domain scaling of `closedPerspective` on `ℝ`.** For any proper `h : ℝ → EReal` with `h 0 = 0`
and every scalar `a : ℝ`, the closed perspective of `u ↦ h (a * u)` at `(x, w)` equals
`closedPerspective h (a * x, w)`. -/
theorem closedPerspective_comp_mul {h : ℝ → EReal} (hh : TauCeti.IsProper h) (hh0 : h 0 = 0)
    (a x w : ℝ) :
    closedPerspective (fun u ↦ h (a * u)) (x, w) = closedPerspective h (a * x, w) := by
  rcases lt_trichotomy 0 w with hw | rfl | hw
  · rw [closedPerspective_of_pos _ hw, closedPerspective_of_pos _ hw]
    simp only [smul_eq_mul]
    rw [show a * (w⁻¹ * x) = w⁻¹ * (a * x) by ring]
  · rw [closedPerspective_zero_right, closedPerspective_zero_right]
    exact recessionFun_comp_mul hh hh0 a x
  · rw [closedPerspective_of_neg _ hw, closedPerspective_of_neg _ hw]

/-- **Reduction of the cardinality-one rank-one set to a separable set.** Under the cardinality
constraint `∑ i, z i ≤ 1` on `{0, 1}^ι` and complementarity `x i * (1 - z i) = 0`, at most one
coordinate `x i` is nonzero; whenever `h 0 = 0`, `rankOneSet` coincides with `separableSet` for
the coordinate-scaled functions `x ↦ h (a i * x)`. -/
theorem rankOneSet_cardinality_one_eq_separableSet {ι : Type*} [Fintype ι]
    (X : Set (ι → ℝ)) (a : ι → ℝ) {h : ℝ → EReal} (hh0 : h 0 = 0) :
    rankOneSet X (cardinalityBinarySet ι 1) a h =
      separableSet X (cardinalityBinarySet ι 1) (fun i x ↦ h (a i * x)) := by
  classical
  ext ⟨τ, x, z⟩
  simp only [mem_rankOneSet_iff, mem_separableSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hz ↦ ?_
  rw [mem_cardinalityBinarySet_iff] at hz
  obtain ⟨hz01, hz_sum⟩ := hz
  have hz_nn : ∀ i, 0 ≤ z i := fun i ↦ by rcases hz01 i with h0 | h1 <;> linarith
  have hsum_eq : (∀ i, x i * (1 - z i) = 0) → h (∑ i, a i * x i) = ∑ i, h (a i * x i) := by
    intro hcomp
    by_cases hex : ∃ j, z j = 1
    · obtain ⟨j, hj⟩ := hex
      have hzero : ∀ i, i ≠ j → x i = 0 := fun i hij ↦ by
        have hzi0 : z i = 0 := by
          rcases hz01 i with h0 | h1
          · exact h0
          · exfalso
            have hle2 : z i + z j ≤ ∑ k, z k := by
              have hpair : ∑ k ∈ ({i, j} : Finset ι), z k ≤ ∑ k ∈ Finset.univ, z k :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun k _ _ ↦ hz_nn k
              simpa [Finset.sum_pair hij] using hpair
            linarith
        simpa [hzi0] using hcomp i
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [hzero i hij, mul_zero])
          (fun hj' ↦ (hj' (Finset.mem_univ j)).elim),
        Finset.sum_eq_single j (fun i _ hij ↦ by rw [hzero i hij, mul_zero, hh0])
          (fun hj' ↦ (hj' (Finset.mem_univ j)).elim)]
    · push Not at hex
      have hx0 : ∀ i, x i = 0 := fun i ↦ by
        have hzi0 : z i = 0 := (hz01 i).resolve_right (hex i)
        simpa [hzi0] using hcomp i
      simp [hx0, hh0]
  exact ⟨fun ⟨hle, hcomp⟩ ↦ ⟨hsum_eq hcomp ▸ hle, hcomp⟩,
    fun ⟨hle, hcomp⟩ ↦ ⟨(hsum_eq hcomp).symm ▸ hle, hcomp⟩⟩

/-- **Closed convex hull of the cardinality-one rank-one mixed-binary epigraph set.** Over a
nonempty finite index type `ι`, for any sign-constrained space `signConstrainedSpace I`, weights
`a : ι → ℝ`, and proper lower semicontinuous convex `h : ℝ → EReal` with `h 0 = 0`, the closed
convex hull of `rankOneSet (signConstrainedSpace I) (cardinalityBinarySet ι 1) a h` is cut out by
`x ∈ signConstrainedSpace I`, `z ∈ [0, 1]^ι`, `∑ i, z i ≤ 1`, and
`∑ i, closedPerspective h (a i * x i, z i) ≤ τ`. -/
theorem closure_convexHull_rankOneSet_cardinality_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (I : Set ι) (a : ι → ℝ) {h : ℝ → EReal}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ (realEpigraph h)) (hh0 : h 0 = 0) :
    closure (convexHull ℝ (rankOneSet (signConstrainedSpace I) (cardinalityBinarySet ι 1) a h)) =
      {p : ℝ × (ι → ℝ) × (ι → ℝ) | p.2.1 ∈ signConstrainedSpace I ∧
        (∀ i, 0 ≤ p.2.2 i ∧ p.2.2 i ≤ 1) ∧ ∑ i, p.2.2 i ≤ 1 ∧
        ∑ i, closedPerspective h (a i * p.2.1 i, p.2.2 i) ≤ (p.1 : EReal)} := by
  classical
  rw [rankOneSet_cardinality_one_eq_separableSet (signConstrainedSpace I) a hh0]
  let A : Matrix Unit ι ℤ := Matrix.of fun _ _ ↦ 1
  have hA : A.IsTotallyUnimodular :=
    Matrix.isTotallyUnimodular_of_col_signed (fun _ _ ↦ ⟨1, rfl⟩)
      (fun _ r₁ r₂ _ _ ↦ Subsingleton.elim r₁ r₂)
      (fun _ r₁ r₂ _ _ ↦ Subsingleton.elim r₁ r₂)
  have hmul : ∀ z : ι → ℝ,
      A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun _ : Unit ↦ ((1 : ℤ) : ℝ)) ↔ ∑ i, z i ≤ 1 := fun z ↦ by
    simp [A, Pi.le_def, Matrix.mulVec, dotProduct]
  have hZ_eq : cardinalityBinarySet ι 1 =
      {z : ι → ℝ | (∀ j, z j = 0 ∨ z j = 1) ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ fun _ : Unit ↦ ((1 : ℤ) : ℝ)} := by
    ext z
    rw [mem_cardinalityBinarySet_iff, mem_ofPred_eq, hmul z]
  have hZ_one : ∀ i : ι, ∃ z : ι → ℝ, (∀ j, z j = 0 ∨ z j = 1) ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun _ : Unit ↦ ((1 : ℤ) : ℝ)) ∧ z i = 1 := fun i ↦ by
    refine ⟨Pi.single i 1, fun j ↦ ?_, ?_, Pi.single_eq_same i 1⟩
    · by_cases hji : j = i
      · subst hji; exact .inr (Pi.single_eq_same j 1)
      · exact .inl (Pi.single_eq_of_ne hji 1)
    · rw [hmul]
      simp [Finset.sum_pi_single']
  rw [hZ_eq, closure_convexHull_separableSet_of_isTotallyUnimodular I hA (fun _ ↦ 1) hZ_one
    (fun i ↦ isProper_comp_mul hh hh0 (a i))
    (fun i ↦ hlsc.comp (continuous_const.mul continuous_id))
    (fun i ↦ convex_realEpigraph_comp_mul hconv (a i))
    (fun i ↦ by rw [mul_zero, hh0])]
  ext p
  simp only [mem_ofPred_eq, hmul, closedPerspective_comp_mul hh hh0]

/-- **Counterexample showing the cardinality-one rank-one convex hull is not closed.**
On `Fin 1` with `I = ∅`, nonzero weights `a = fun _ ↦ 1`, and nonlinear `h(x) = ‖x‖`, all standing
and local hypotheses of Section 3.3 hold, yet the point `(1, fun _ ↦ 1, 0)` belongs to the
closed-perspective relaxation while lying outside
`convexHull ℝ (rankOneSet (signConstrainedSpace ∅) (cardinalityBinarySet (Fin 1) 1) a h)`. -/
theorem erratum_cardinality_one_not_closed :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let h : ℝ → EReal := fun x ↦ (‖x‖ : EReal)
    let p₀ : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (1, fun _ ↦ 1, 0)
    (∀ i, a i ≠ 0) ∧ TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
      Convex ℝ (realEpigraph h) ∧ h 0 = 0 ∧ ¬ IsLinearEReal h ∧
      p₀ ∈ {p : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) | p.2.1 ∈ signConstrainedSpace (∅ : Set (Fin 1)) ∧
        (∀ i, 0 ≤ p.2.2 i ∧ p.2.2 i ≤ 1) ∧ ∑ i, p.2.2 i ≤ 1 ∧
        ∑ i, closedPerspective h (a i * p.2.1 i, p.2.2 i) ≤ (p.1 : EReal)} ∧
      p₀ ∉ convexHull ℝ (rankOneSet (signConstrainedSpace (∅ : Set (Fin 1)))
        (cardinalityBinarySet (Fin 1) 1) a h) := by
  intro a h p₀
  have hrem := erratum_remark2_not_closed
  have hnonlin : ¬ IsLinearEReal h := by
    intro hlin
    obtain ⟨c, hc⟩ := isLinearEReal_iff.1 hlin
    have h1 := hc 1
    have hm1 := hc (-1)
    simp [h] at h1 hm1
    norm_cast at h1 hm1
    linarith
  have hcard_eq : cardinalityBinarySet (Fin 1) 1 =
      {z : Fin 1 → ℝ | (∀ i, z i = 0 ∨ z i = 1) ∧
        (0 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ z ≤
          fun r : Fin 1 ↦ (((0 : Fin 1 → ℤ) r : ℤ) : ℝ)} := by
    ext z
    simp only [mem_cardinalityBinarySet_iff, mem_ofPred_eq, Fin.sum_univ_one, Fin.isValue,
      Matrix.map_zero, Matrix.zero_mulVec, Pi.zero_apply, Int.cast_zero]
    exact ⟨fun ⟨hz, _⟩ ↦ ⟨hz, fun _ ↦ le_rfl⟩,
      fun ⟨hz, _⟩ ↦ ⟨hz, by rcases hz 0 with h0 | h1 <;> linarith⟩⟩
  have hrank_eq : rankOneSet (signConstrainedSpace (∅ : Set (Fin 1)))
      (cardinalityBinarySet (Fin 1) 1) a h =
      separableSet (signConstrainedSpace (∅ : Set (Fin 1)))
        {z : Fin 1 → ℝ | (∀ i, z i = 0 ∨ z i = 1) ∧
          (0 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) *ᵥ z ≤
            fun r : Fin 1 ↦ (((0 : Fin 1 → ℤ) r : ℤ) : ℝ)} (fun _ x ↦ (‖x‖ : EReal)) := by
    rw [rankOneSet_cardinality_one_eq_separableSet (signConstrainedSpace ∅) a (by simp [h]),
      hcard_eq]
    simp [a, h]
  refine ⟨fun _ ↦ one_ne_zero, TauCeti.isProper_coe _,
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous,
    convex_realEpigraph_norm_real, by simp [h], hnonlin, ?_, ?_⟩
  · refine ⟨by simp, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp [p₀], ?_⟩
    simp only [p₀, a, h, Fin.sum_univ_one, Pi.zero_apply, one_mul,
      closedPerspective_zero_right, TauCeti.recessionFun_norm, norm_one, EReal.coe_one, le_rfl]
  · rw [hrank_eq]
    exact hrem.2.2.2.2.2.2.2.2

end RankOneCardinalityOne

end Papers.arxiv_2303_18158

end
end
