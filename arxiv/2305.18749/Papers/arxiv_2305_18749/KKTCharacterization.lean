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
public import Papers.arxiv_2305_18749.ReverseFarkas

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# KKT Characterization and Counterexample Witnesses (arXiv:2305.18749v1)

Formalization of Proposition 5.4 (`main.tex`, Section 5,
lines 2189–2276), together with counterexamples and universal negations for the literal
formulation of Proposition 5.4(ii) and for the empty-index case `I = \emptyset`, from N. Dinh,
M. A. Goberna, and M. Volle, *Around a Farkas type Lemma* (`arXiv:2305.18749v1`).

## Main declarations

* `Papers.arxiv_2305_18749.prop4_literal_ii_counterexample`: witness on `ℝ` using
  `TauCeti.negSqrtRay` showing literal Proposition 5.4(ii) (`J ∈ \mathcal{J}`,
  `\lambda_j \ge 0`) fails when `\partial f_j(\overline{x}) = \emptyset` at `\lambda_j = 0`.
* `Papers.arxiv_2305_18749.prop4_literal_ii_false`: universal negation of literal
  Proposition 5.4 `(i) ↔ (ii)` under all standing and local hypotheses.
* `Papers.arxiv_2305_18749.prop4`: repaired KKT characterization with
  strictly positive multipliers on `J : Finset I`.
* `Papers.arxiv_2305_18749.prop4_nonempty_finset`: `[Nonempty I]` variant matching
  `J ∈ \mathcal{J}` via `J.filter (fun j ↦ 0 < lam j)`.
* `Papers.arxiv_2305_18749.prop4_nonempty_finset_empty_false`: counterexample showing the
  `J ∈ \mathcal{J}` (`J.Nonempty`) formulation fails when `I = \emptyset`.

## Formalization Notes

* In `main.tex` (lines 2189–2247, Proposition 5.4),
  published `(ii)` quantifies over `J ∈ \mathcal{J}` and `\lambda_j \ge 0` with
  `\sum_{j \in J} \lambda_j \partial f_j(\overline{x})`, whereas the proof (lines 2235–2244)
  restricts the sum to `J_0 := \{j \in J : \lambda_j > 0\}` and invokes the empty-sum convention
  when `J_0 = \emptyset`. When `\partial f_j(\overline{x}) = \emptyset` at `\lambda_j = 0`,
  `0 \cdot \emptyset = \emptyset` collapses the full sum to `\emptyset`. Formalized in
  `prop4_literal_ii_counterexample` and `prop4_literal_ii_false`, with repaired equivalences in
  `prop4` and `prop4_nonempty_finset`.
* Because `\mathcal{J}` is the family of nonempty finite subsets of `I`, Proposition 5.4 with
  `J ∈ \mathcal{J}` also fails when `I = \emptyset` (`prop4_nonempty_finset_empty_false`).
  `prop4` omits `[Nonempty I]` by allowing `J = \emptyset`, while `prop4_nonempty_finset`
  makes `[Nonempty I]` explicit.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_18749

open Filter Set Topology TauCeti
open scoped BigOperators Pointwise

/-! ### Private helper lemmas -/

section Helpers

private lemma finset_sum_coe_ereal {ι : Type*} (J : Finset ι) (g : ι → ℝ) :
    (∑ j ∈ J, (g j : EReal)) = ((∑ j ∈ J, g j : ℝ) : EReal) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma finset_sum_ereal_ne_bot {ι : Type*} (J : Finset ι) (g : ι → EReal)
    (hg : ∀ j ∈ J, g j ≠ ⊥) : ∑ j ∈ J, g j ≠ ⊥ := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2
      ⟨hg a (Finset.mem_insert_self a s), ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)⟩

private lemma finset_sum_ereal_eq_top_of_mem {ι : Type*} (J : Finset ι) (g : ι → EReal)
    (hg : ∀ j ∈ J, g j ≠ ⊥) {j₀ : ι} (hj₀ : j₀ ∈ J) (htop : g j₀ = ⊤) :
    ∑ j ∈ J, g j = ⊤ := by
  classical
  induction J using Finset.induction_on with
  | empty => exact (Finset.notMem_empty j₀ hj₀).elim
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases Finset.mem_insert.1 hj₀ with rfl | hj₀s
    · rw [htop]
      exact EReal.top_add_of_ne_bot
        (finset_sum_ereal_ne_bot s g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    · rw [ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)) hj₀s]
      exact EReal.add_top_of_ne_bot (hg a (Finset.mem_insert_self a s))

private lemma finset_sum_mem_sum_set {ι M : Type*} [AddCommMonoid M]
    (J : Finset ι) (u : ι → M) (S : ι → Set M) (hu : ∀ j ∈ J, u j ∈ S j) :
    (∑ j ∈ J, u j) ∈ ∑ j ∈ J, S j := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Set.add_mem_add (hu a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

private lemma mem_finset_sum_set {ι M : Type*} [AddCommMonoid M]
    (J : Finset ι) (S : ι → Set M) {x : M} (hx : x ∈ ∑ j ∈ J, S j) :
    ∃ u : ι → M, (∀ j ∈ J, u j ∈ S j) ∧ x = ∑ j ∈ J, u j := by
  classical
  induction J using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sum_empty] at hx
    obtain rfl : x = 0 := hx
    exact ⟨fun _ ↦ 0, fun _ hj ↦ (Finset.notMem_empty _ hj).elim, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Set.mem_add] at hx
    rcases hx with ⟨ya, hya, ys, hys, rfl⟩
    obtain ⟨u, hu, rfl⟩ := ih hys
    refine ⟨fun j ↦ if j = a then ya else u j, fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hjs
      · simpa using hya
      · have hne : j ≠ a := fun heq ↦ ha (heq ▸ hjs)
        simpa [hne] using hu j hjs
    · rw [Finset.sum_insert ha, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      congr 1
      refine Finset.sum_congr rfl fun j hjs ↦ ?_
      have hne : j ≠ a := fun heq ↦ ha (heq ▸ hjs)
      simp [hne]

private lemma kkt_from_epigraph_sum {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hf_ : ∀ i, IsLscConvexProper (f_ i)) (hf : IsLscConvexProper f)
    {xBar : X} (hxBar : xBar ∈ solutionSet C f_) (hxBar_dom : f xBar ≠ ⊤)
    {xStar u v : WeakDual ℝ X} {r p : ℝ}
    (hur : fenchelConjugate (weakDualPairing ℝ X).flip f u ≤ (r : EReal))
    (hvp : fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) v ≤ (p : EReal))
    (J : Finset I) (lam : I → ℝ) (q : I → WeakDual ℝ X × ℝ)
    (hq : ∀ j ∈ J, 0 ≤ lam j ∧
      fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (q j).1 ≤ ((q j).2 : EReal))
    (hxStar : xStar = u + v + ∑ j ∈ J, lam j • (q j).1)
    (hle : r + p + ∑ j ∈ J, lam j * (q j).2 ≤ xStar xBar - (f xBar).toReal) :
    xStar ∈ subdifferential (weakDualPairing ℝ X).flip f xBar + normalCone C xBar +
      ∑ j ∈ J.filter (fun j ↦ 0 < lam j),
        lam j • subdifferential (weakDualPairing ℝ X).flip (f_ j) xBar ∧
      (∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0) := by
  have hxBarC : xBar ∈ C := (mem_solutionSet_iff.1 hxBar).1
  have hxBarB : ∀ i : I, f_ i xBar ≤ 0 := (mem_solutionSet_iff.1 hxBar).2
  have hf_bot : f xBar ≠ ⊥ := hf.isProper.ne_bot xBar
  have hu_top : fenchelConjugate (weakDualPairing ℝ X).flip f u ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top r) hur
  have hu_bot : fenchelConjugate (weakDualPairing ℝ X).flip f u ≠ ⊥ :=
    hf.isProper.fenchelConjugate_ne_bot _ u
  have hv_top : fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) v ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top p) hvp
  have hv_bot : fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) v ≠ ⊥ :=
    (isProper_erealIndicator_iff.2 ⟨xBar, hxBarC⟩).fenchelConjugate_ne_bot _ v
  have hr_real : (fenchelConjugate (weakDualPairing ℝ X).flip f u).toReal ≤ r := by
    rwa [← EReal.coe_toReal hu_top hu_bot, EReal.coe_le_coe_iff] at hur
  have hp_real : (fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) v).toReal ≤ p := by
    rwa [← EReal.coe_toReal hv_top hv_bot, EReal.coe_le_coe_iff] at hvp
  have hfy_f : u xBar ≤ (f xBar).toReal +
      (fenchelConjugate (weakDualPairing ℝ X).flip f u).toReal := by
    have h := le_toReal_add_toReal_fenchelConjugate (weakDualPairing ℝ X).flip hxBar_dom hu_top
    simpa only [weakDualPairing_flip_apply] using h
  have hfy_C : v xBar ≤
      (fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) v).toReal := by
    have h := le_toReal_add_toReal_fenchelConjugate (weakDualPairing ℝ X).flip
      (f := erealIndicator C) (x := xBar) (y := v) (by simp [erealIndicator_of_mem hxBarC]) hv_top
    simpa only [weakDualPairing_flip_apply, erealIndicator_of_mem hxBarC, EReal.toReal_zero,
      zero_add] using h
  have hfj_top : ∀ j : I, f_ j xBar ≠ ⊤ := fun j ↦
    ne_top_of_le_ne_top EReal.zero_ne_top (hxBarB j)
  have hfj_bot : ∀ j : I, f_ j xBar ≠ ⊥ := fun j ↦ (hf_ j).isProper.ne_bot xBar
  have hfj_nonpos : ∀ j : I, (f_ j xBar).toReal ≤ 0 := fun j ↦ by
    have h := hxBarB j
    rwa [← EReal.coe_toReal (hfj_top j) (hfj_bot j), EReal.coe_nonpos] at h
  have hq_top : ∀ j ∈ J, fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (q j).1 ≠ ⊤ :=
    fun j hj ↦ ne_top_of_le_ne_top (EReal.coe_ne_top (q j).2) (hq j hj).2
  have hq_bot : ∀ j ∈ J, fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (q j).1 ≠ ⊥ :=
    fun j _ ↦ (hf_ j).isProper.fenchelConjugate_ne_bot _ (q j).1
  have hq_real : ∀ j ∈ J,
      (fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (q j).1).toReal ≤ (q j).2 := by
    intro j hj
    have h := (hq j hj).2
    rwa [← EReal.coe_toReal (hq_top j hj) (hq_bot j hj), EReal.coe_le_coe_iff] at h
  have hfy_j : ∀ j ∈ J, (q j).1 xBar ≤ (f_ j xBar).toReal +
      (fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (q j).1).toReal := by
    intro j hj
    have h := le_toReal_add_toReal_fenchelConjugate (weakDualPairing ℝ X).flip
      (hfj_top j) (hq_top j hj)
    simpa only [weakDualPairing_flip_apply] using h
  let bf : ℝ := r + (f xBar).toReal - u xBar
  let bC : ℝ := p - v xBar
  let bj : I → ℝ := fun j ↦ lam j * ((q j).2 + (f_ j xBar).toReal - (q j).1 xBar)
  let cj : I → ℝ := fun j ↦ -(lam j * (f_ j xBar).toReal)
  have hbf_nn : 0 ≤ bf := by dsimp only [bf]; linarith
  have hbC_nn : 0 ≤ bC := by dsimp only [bC]; linarith
  have hbj_nn : ∀ j ∈ J, 0 ≤ bj j := fun j hj ↦
    mul_nonneg (hq j hj).1 (by linarith [hq_real j hj, hfy_j j hj])
  have hcj_nn : ∀ j ∈ J, 0 ≤ cj j := fun j hj ↦
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hq j hj).1 (hfj_nonpos j))
  have hxStar_eval : xStar xBar = u xBar + v xBar + ∑ j ∈ J, lam j * (q j).1 xBar := by
    have hev := congrArg (fun φ : WeakDual ℝ X ↦ weakDualPairing ℝ X φ xBar) hxStar
    simpa only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, weakDualPairing_apply] using hev
  have hsum_id : bf + bC + ∑ j ∈ J, bj j + ∑ j ∈ J, cj j =
      (r + p + ∑ j ∈ J, lam j * (q j).2) - (xStar xBar - (f xBar).toReal) := by
    have hJ : ∑ j ∈ J, bj j + ∑ j ∈ J, cj j =
        ∑ j ∈ J, (lam j * (q j).2 - lam j * (q j).1 xBar) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [bj, cj]
      ring
    rw [add_assoc (bf + bC), hJ, Finset.sum_sub_distrib, hxStar_eval]
    dsimp only [bf, bC]
    ring
  have htotal_le : bf + bC + ∑ j ∈ J, bj j + ∑ j ∈ J, cj j ≤ 0 := by linarith
  have hsum_bj_nn : 0 ≤ ∑ j ∈ J, bj j := Finset.sum_nonneg hbj_nn
  have hsum_cj_nn : 0 ≤ ∑ j ∈ J, cj j := Finset.sum_nonneg hcj_nn
  have hbf_zero : bf = 0 := by linarith
  have hbC_zero : bC = 0 := by linarith
  have hsum_bj_zero : ∑ j ∈ J, bj j = 0 := by linarith
  have hsum_cj_zero : ∑ j ∈ J, cj j = 0 := by linarith
  have hbj_zero : ∀ j ∈ J, bj j = 0 := (Finset.sum_eq_zero_iff_of_nonneg hbj_nn).1 hsum_bj_zero
  have hcj_zero : ∀ j ∈ J, cj j = 0 := (Finset.sum_eq_zero_iff_of_nonneg hcj_nn).1 hsum_cj_zero
  have hu_mem : u ∈ subdifferential (weakDualPairing ℝ X).flip f xBar := by
    rw [mem_subdifferential_iff_add_fenchelConjugate_eq, weakDualPairing_flip_apply,
      ← EReal.coe_toReal hxBar_dom hf_bot, ← EReal.coe_toReal hu_top hu_bot, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    dsimp only [bf] at hbf_zero
    linarith
  have hv_mem : v ∈ normalCone C xBar := by
    rw [mem_normalCone_iff_fenchelConjugate_eq]
    refine ⟨hxBarC, ?_⟩
    rw [← EReal.coe_toReal hv_top hv_bot, EReal.coe_eq_coe_iff]
    dsimp only [bC] at hbC_zero
    linarith
  have hcomp : ∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0 := by
    intro j hj
    have hcj' : lam j * (f_ j xBar).toReal = 0 := by
      dsimp only [cj] at hcj_zero
      linarith [hcj_zero j hj]
    rw [← EReal.coe_toReal (hfj_top j) (hfj_bot j), ← EReal.coe_mul, hcj', EReal.coe_zero]
  have hfilter_eq : (∑ j ∈ J, lam j • (q j).1) =
      ∑ j ∈ J.filter (fun j ↦ 0 < lam j), lam j • (q j).1 := by
    symm
    refine Finset.sum_filter_of_ne fun j hj hne ↦ ?_
    have hlam_ne : lam j ≠ 0 := fun h0 ↦ hne (by simp [h0])
    exact lt_of_le_of_ne (hq j hj).1 (Ne.symm hlam_ne)
  have hq_mem : ∀ j ∈ J.filter (fun j ↦ 0 < lam j),
      lam j • (q j).1 ∈ lam j • subdifferential (weakDualPairing ℝ X).flip (f_ j) xBar := by
    intro j hj
    rw [Finset.mem_filter] at hj
    refine Set.smul_mem_smul_set ?_
    rw [mem_subdifferential_iff_add_fenchelConjugate_eq, weakDualPairing_flip_apply,
      ← EReal.coe_toReal (hfj_top j) (hfj_bot j),
      ← EReal.coe_toReal (hq_top j hj.1) (hq_bot j hj.1), ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    have hbj' : lam j * ((q j).2 + (f_ j xBar).toReal - (q j).1 xBar) = 0 := hbj_zero j hj.1
    rcases mul_eq_zero.1 hbj' with h0 | h0
    · exact absurd h0 hj.2.ne'
    · linarith [hq_real j hj.1, hfy_j j hj.1]
  refine ⟨?_, hcomp⟩
  rw [hxStar, hfilter_eq]
  exact Set.add_mem_add (Set.add_mem_add hu_mem hv_mem)
    (finset_sum_mem_sum_set _ _ _ hq_mem)

private lemma kkt_subdifferential_add_mem {I X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hf_ : ∀ i, IsLscConvexProper (f_ i)) (hf : IsLscConvexProper f)
    {xBar : X} (hxBar : xBar ∈ solutionSet C f_) (hxBar_dom : f xBar ≠ ⊤)
    {xStar : WeakDual ℝ X} {J J' : Finset I} (hJ' : J' ⊆ J) {lam : I → ℝ}
    (hlam : ∀ j ∈ J, 0 ≤ lam j) (hzero : ∀ j ∈ J, j ∉ J' → lam j = 0)
    (hxStar : xStar ∈ subdifferential (weakDualPairing ℝ X).flip f xBar + normalCone C xBar +
      ∑ j ∈ J', lam j • subdifferential (weakDualPairing ℝ X).flip (f_ j) xBar)
    (hcomp : ∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0) :
    xStar ∈ subdifferential (weakDualPairing ℝ X).flip
      (f + erealIndicator C + fun x ↦ ∑ j ∈ J, (lam j : EReal) * f_ j x) xBar := by
  classical
  rcases Set.mem_add.1 hxStar with ⟨uv, huv, wsum, hwsum, rfl⟩
  rcases Set.mem_add.1 huv with ⟨u, hu, v, hv, rfl⟩
  obtain ⟨w_, hw_, rfl⟩ := mem_finset_sum_set J' _ hwsum
  have hu_pick : ∀ j : I, j ∈ J' →
      ∃ u_j ∈ subdifferential (weakDualPairing ℝ X).flip (f_ j) xBar, lam j • u_j = w_ j :=
    fun j hj ↦ Set.mem_smul_set.1 (hw_ j hj)
  choose u_ hu_sub hu_eq using fun j (hj : j ∈ J') ↦ hu_pick j hj
  have hxBarC : xBar ∈ C := (mem_solutionSet_iff.1 hxBar).1
  have hsum_xBar : (∑ j ∈ J, (lam j : EReal) * f_ j xBar) = 0 := by
    rw [Finset.sum_congr rfl hcomp, Finset.sum_const_zero]
  have hval_xBar : (f + erealIndicator C + fun x ↦ ∑ j ∈ J, (lam j : EReal) * f_ j x) xBar =
      f xBar := by
    rw [Pi.add_apply, Pi.add_apply, erealIndicator_of_mem hxBarC, hsum_xBar, add_zero, add_zero]
  rw [mem_subdifferential_iff, hval_xBar]
  refine ⟨hf.isProper.ne_bot xBar, hxBar_dom, fun x' ↦ ?_⟩
  have hmul_ne_bot : ∀ j ∈ J, (lam j : EReal) * f_ j x' ≠ ⊥ := fun j hj ↦
    (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr ((hf_ j).isProper.ne_bot x'),
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 (hlam j hj))⟩
  have hsum_ne_bot : (∑ j ∈ J, (lam j : EReal) * f_ j x') ≠ ⊥ :=
    finset_sum_ereal_ne_bot J _ hmul_ne_bot
  rw [Pi.add_apply, Pi.add_apply]
  by_cases hx'C : x' ∈ C
  · rcases eq_or_ne (f x') ⊤ with hfx' | hfx'
    · rw [hfx', EReal.top_add_of_ne_bot (erealIndicator_ne_bot C x'),
        EReal.top_add_of_ne_bot hsum_ne_bot]
      exact le_top
    by_cases htop_j : ∃ j ∈ J', 0 < lam j ∧ f_ j x' = ⊤
    · obtain ⟨j₀, hj₀, hpos, hfj_top⟩ := htop_j
      have hsum_top : (∑ j ∈ J, (lam j : EReal) * f_ j x') = ⊤ :=
        finset_sum_ereal_eq_top_of_mem J _ hmul_ne_bot (hJ' hj₀)
          (by rw [hfj_top, EReal.coe_mul_top_of_pos hpos])
      rw [hsum_top, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2
        ⟨hf.isProper.ne_bot x', erealIndicator_ne_bot C x'⟩)]
      exact le_top
    push Not at htop_j
    have hfj_xBar_top : ∀ j ∈ J', f_ j xBar ≠ ⊤ := fun j _ ↦
      ne_top_of_le_ne_top EReal.zero_ne_top ((mem_solutionSet_iff.1 hxBar).2 j)
    have hfj_x'_top : ∀ j ∈ J', 0 < lam j → f_ j x' ≠ ⊤ := fun j hj hpos ↦ htop_j j hj hpos
    have hu_real : (f xBar).toReal + u (x' - xBar) ≤ (f x').toReal := by
      have h := toReal_add_le_toReal_of_mem_subdifferential (weakDualPairing ℝ X).flip hu hfx'
      simpa only [weakDualPairing_flip_apply] using h
    have hv_real : v (x' - xBar) ≤ 0 := (mem_normalCone_iff.1 hv).2 x' hx'C
    let a : I → ℝ := fun j ↦ if h : j ∈ J' then lam j * (u_ j h) (x' - xBar) else 0
    let b : I → ℝ := fun j ↦ if lam j = 0 then 0 else lam j * (f_ j x').toReal
    have hw_eval : (∑ j ∈ J', w_ j) (x' - xBar) = ∑ j ∈ J', a j := by
      rw [← weakDualPairing_apply ℝ X (∑ j ∈ J', w_ j) (x' - xBar), map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [weakDualPairing_apply, ← hu_eq j hj, WeakDual.real_smul_apply]
      simp [a, hj]
    have hlam_fj_bar : ∀ j ∈ J', lam j * (f_ j xBar).toReal = 0 := fun j hj ↦ by
      have hc := hcomp j (hJ' hj)
      rwa [← EReal.coe_toReal (hfj_xBar_top j hj) ((hf_ j).isProper.ne_bot xBar),
        ← EReal.coe_mul, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hc
    have hj_ineq : ∀ j ∈ J', a j ≤ b j := fun j hj ↦ by
      rcases eq_or_lt_of_le (hlam j (hJ' hj)) with h0 | hpos
      · simp [a, b, ← h0]
      · have hle := toReal_add_le_toReal_of_mem_subdifferential (weakDualPairing ℝ X).flip
          (hu_sub j hj) (hfj_x'_top j hj hpos)
        rw [weakDualPairing_flip_apply] at hle
        have hmul := mul_le_mul_of_nonneg_left hle hpos.le
        have hbar0 : lam j * (f_ j xBar).toReal = 0 := hlam_fj_bar j hj
        have ha_eq : a j = lam j * (u_ j hj) (x' - xBar) := by simp [a, hj]
        have hb_eq : b j = lam j * (f_ j x').toReal := by simp [b, hpos.ne']
        rw [ha_eq, hb_eq]; linarith
    have hsum_j_le : ∑ j ∈ J', a j ≤ ∑ j ∈ J', b j := Finset.sum_le_sum hj_ineq
    have hsum_J_eq : (∑ j ∈ J, (lam j : EReal) * f_ j x') = ((∑ j ∈ J', b j : ℝ) : EReal) := by
      have hzero_term : ∀ j ∈ J, j ∉ J' → (lam j : EReal) * f_ j x' = 0 := fun j hj hnot ↦ by
        rw [hzero j hj hnot, EReal.coe_zero, zero_mul]
      rw [← Finset.sum_subset hJ' hzero_term]
      have hterm : ∀ j ∈ J', (lam j : EReal) * f_ j x' = (b j : EReal) := fun j hj ↦ by
        rcases eq_or_lt_of_le (hlam j (hJ' hj)) with h0 | hpos
        · simp [b, ← h0]
        · simp only [b, hpos.ne', ↓reduceIte, EReal.coe_mul,
            EReal.coe_toReal (hfj_x'_top j hj hpos) ((hf_ j).isProper.ne_bot x')]
      rw [Finset.sum_congr rfl hterm, finset_sum_coe_ereal]
    have hxStar_eval : (u + v + ∑ j ∈ J', w_ j) (x' - xBar) =
        u (x' - xBar) + v (x' - xBar) + ∑ j ∈ J', a j := by
      rw [← weakDualPairing_apply ℝ X (u + v + ∑ j ∈ J', w_ j) (x' - xBar),
        map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        weakDualPairing_apply, weakDualPairing_apply, weakDualPairing_apply, hw_eval]
    rw [weakDualPairing_flip_apply, hxStar_eval, erealIndicator_of_mem hx'C, add_zero, hsum_J_eq,
      ← EReal.coe_toReal hxBar_dom (hf.isProper.ne_bot xBar),
      ← EReal.coe_toReal hfx' (hf.isProper.ne_bot x'), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith
  · rw [erealIndicator_of_notMem hx'C, EReal.add_top_of_ne_bot (hf.isProper.ne_bot x'),
      EReal.top_add_of_ne_bot hsum_ne_bot]
    exact le_top

private lemma isOptimalPerturbed_of_lagrangian_subdifferential {I X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hf : IsLscConvexProper f) {xBar : X} (hxBar : xBar ∈ solutionSet C f_)
    (hxBar_dom : f xBar ≠ ⊤) {xStar : WeakDual ℝ X} {J : Finset I} {lam : I → ℝ}
    (hlam : ∀ j ∈ J, 0 ≤ lam j)
    (hsub : xStar ∈ subdifferential (weakDualPairing ℝ X).flip
      (f + erealIndicator C + fun x ↦ ∑ j ∈ J, (lam j : EReal) * f_ j x) xBar)
    (hcomp : ∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0) :
    IsOptimalPerturbed C f_ f xStar xBar := by
  refine isOptimalPerturbed_iff.2 ⟨hxBar, isMinOn_iff.2 fun x hxA ↦ ?_⟩
  have hxC : x ∈ C := (mem_solutionSet_iff.1 hxA).1
  have hxBarC : xBar ∈ C := (mem_solutionSet_iff.1 hxBar).1
  have hsum_bar : (∑ j ∈ J, (lam j : EReal) * f_ j xBar) = 0 := by
    rw [Finset.sum_congr rfl hcomp, Finset.sum_const_zero]
  have hsum_x : (∑ j ∈ J, (lam j : EReal) * f_ j x) ≤ 0 := by
    calc
      ∑ j ∈ J, (lam j : EReal) * f_ j x ≤ ∑ _j ∈ J, (0 : EReal) :=
        Finset.sum_le_sum fun j hj ↦
          EReal.mul_nonpos_iff.2 (.inl ⟨EReal.coe_nonneg.2 (hlam j hj),
            (mem_solutionSet_iff.1 hxA).2 j⟩)
      _ = 0 := Finset.sum_const_zero
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [hfx, EReal.top_sub_coe]; exact le_top
  have hineq := ((mem_subdifferential_iff (weakDualPairing ℝ X).flip).1 hsub).2.2 x
  simp only [Pi.add_apply, erealIndicator_of_mem hxBarC, erealIndicator_of_mem hxC, add_zero,
    hsum_bar, weakDualPairing_flip_apply] at hineq
  have hineq' : f xBar + (xStar (x - xBar) : EReal) ≤ f x := by
    calc
      f xBar + (xStar (x - xBar) : EReal) ≤ f x + ∑ j ∈ J, (lam j : EReal) * f_ j x := hineq
      _ ≤ f x + 0 := add_le_add le_rfl hsum_x
      _ = f x := add_zero _
  rw [← EReal.coe_toReal hxBar_dom (hf.isProper.ne_bot xBar),
    ← EReal.coe_toReal hfx (hf.isProper.ne_bot x), ← EReal.coe_add, EReal.coe_le_coe_iff]
    at hineq'
  rw [← EReal.coe_toReal hxBar_dom (hf.isProper.ne_bot xBar),
    ← EReal.coe_toReal hfx (hf.isProper.ne_bot x), ← EReal.coe_sub, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  rw [map_sub] at hineq'; linarith

end Helpers

/-! ### Proposition 5.4: KKT characterization and literal `(ii)` counterexample witness -/

section OptimalityAndKKT

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

/-- Counterexample to the literal formulation of Proposition 5.4(ii) with
`J ∈ \mathcal{J}` and `\lambda_j \ge 0`: taking `C = [0, 1]`, `f_ () = negSqrtRay`, `f x = x`,
`x^* = 0`, and `\overline{x} = 0`, all hypotheses of Proposition 5.4 and literal
`(iii)` hold, yet `\partial f_{()}(0) = \emptyset` forces the Minkowski sum in literal `(ii)` to
be empty for every nonempty `J : Finset Unit`. -/
theorem prop4_literal_ii_counterexample :
    let C : Set ℝ := Icc (0 : ℝ) 1
    let f_ : Unit → ℝ → EReal := fun _ ↦ negSqrtRay
    let f : ℝ → EReal := fun x ↦ (x : EReal)
    let xStar : WeakDual ℝ ℝ := 0
    let xBar : ℝ := 0
    (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ (∀ i : Unit, IsLscConvexProper (f_ i)) ∧
        IsLscConvexProper f ∧
        IsClosed ({p : WeakDual ℝ ℝ × ℝ |
          fenchelConjugate (weakDualPairing ℝ ℝ).flip f p.1 ≤ (p.2 : EReal)} +
          charCone C f_) ∧
        xBar ∈ solutionSet C f_ ∧ f xBar ≠ ⊤ ∧ IsOptimalPerturbed C f_ f xStar xBar) ∧
      (let J : Finset Unit := {()}
       let lam : Unit → ℝ := fun _ ↦ 0
       (∀ j ∈ J, 0 ≤ lam j) ∧
       xStar ∈ subdifferential (weakDualPairing ℝ ℝ).flip
         (f + erealIndicator C + fun x ↦ ∑ j ∈ J, (lam j : EReal) * f_ j x) xBar ∧
       (∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0)) ∧
      ¬ ∃ J : Finset Unit, J.Nonempty ∧ ∃ lam : Unit → ℝ,
        (∀ j ∈ J, 0 ≤ lam j) ∧
        xStar ∈ subdifferential (weakDualPairing ℝ ℝ).flip f xBar + normalCone C xBar +
          ∑ j ∈ J, lam j • subdifferential (weakDualPairing ℝ ℝ).flip (f_ j) xBar ∧
        (∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0) := by
  dsimp only
  let C : Set ℝ := Icc (0 : ℝ) 1
  let f_ : Unit → ℝ → EReal := fun _ ↦ negSqrtRay
  let f : ℝ → EReal := fun x ↦ (x : EReal)
  let xStar : WeakDual ℝ ℝ := 0
  let xBar : ℝ := 0
  have hCne : C.Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hCcl : IsClosed C := isClosed_Icc
  have hCc : Convex ℝ C := convex_Icc 0 1
  have hf_ : ∀ i : Unit, IsLscConvexProper (f_ i) := fun _ ↦ isLscConvexProper_iff.2
    ⟨isProper_negSqrtRay, convex_epigraph_negSqrtRay, lowerSemicontinuous_negSqrtRay⟩
  have hf : IsLscConvexProper f := by
    refine isLscConvexProper_iff.2 ⟨isProper_coe _, ?_,
      (continuous_coe_real_ereal.comp continuous_id).lowerSemicontinuous⟩
    have heq : {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} =
        {p : ℝ × ℝ | (if p.1 ∈ (univ : Set ℝ) then (p.1 : EReal) else ⊤) ≤ (p.2 : EReal)} := by
      ext p; simp [f]
    rw [heq]; exact convexOn_iff_convex_epigraph_ite.1 (convexOn_id convex_univ)
  have hA_eq : solutionSet C f_ = C := by
    ext x; rw [mem_solutionSet_iff]
    refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun _ ↦ ?_⟩⟩
    change negSqrtRay x ≤ 0
    rw [negSqrtRay_of_nonneg hx.1, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith [Real.sqrt_nonneg x]
  have hxBar_mem : xBar ∈ solutionSet C f_ := by rw [hA_eq]; exact ⟨le_rfl, zero_le_one⟩
  have hK_eq : charCone C f_ = {p : WeakDual ℝ ℝ × ℝ |
      fenchelConjugate (weakDualPairing ℝ ℝ).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)} := by
    refine Subset.antisymm ?_ fun p hp ↦ ?_
    · have hsub : charCone C f_ ⊆ closure (charCone C f_) := subset_closure
      rwa [lemma2 hCcl hCc hf_ ⟨xBar, hxBar_mem⟩, hA_eq] at hsub
    · rw [charCone_def]; exact PointedCone.subset_hull (subset_union_left hp)
  have hFM : IsFarkasMinkowski C f_ := by
    rw [isFarkasMinkowski_iff, hA_eq, hK_eq]
    exact ⟨hCne, isClosed_epigraph_fenchelConjugate_weakDual _⟩
  have hcl : IsClosed ({p : WeakDual ℝ ℝ × ℝ |
      fenchelConjugate (weakDualPairing ℝ ℝ).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_) :=
    (lemma4 hFM hCcl hCc hf_ hf ⟨xBar, hxBar_mem, by simp [f],
      (continuous_coe_real_ereal.comp continuous_id).continuousAt⟩).2
  have hopt : IsOptimalPerturbed C f_ f xStar xBar := by
    refine isOptimalPerturbed_iff.2 ⟨hxBar_mem, fun x hx ↦ ?_⟩
    rw [hA_eq] at hx
    have hx0 : ((0 : WeakDual ℝ ℝ) x : ℝ) = 0 := rfl
    have hbar0 : ((0 : WeakDual ℝ ℝ) xBar : ℝ) = 0 := rfl
    change (xBar : EReal) - (xStar xBar : EReal) ≤ (x : EReal) - (xStar x : EReal)
    simp only [xStar, hx0, hbar0, xBar, EReal.coe_zero, sub_zero, EReal.coe_nonneg]
    exact hx.1
  have hlit_iii :
      (let J : Finset Unit := {()}
       let lam : Unit → ℝ := fun _ ↦ 0
       (∀ j ∈ J, 0 ≤ lam j) ∧
       xStar ∈ subdifferential (weakDualPairing ℝ ℝ).flip
         (f + erealIndicator C + fun x ↦ ∑ j ∈ J, (lam j : EReal) * f_ j x) xBar ∧
       (∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0)) := by
    dsimp only; refine ⟨fun _ _ ↦ le_rfl, ?_, fun _ _ ↦ by simp⟩
    rw [mem_subdifferential_iff]
    have hval0 : (f + erealIndicator C + fun x ↦ ∑ _j ∈ ({()} : Finset Unit),
        ((0 : ℝ) : EReal) * f_ () x) xBar = 0 := by
      simp [f, xBar, erealIndicator_of_mem (show xBar ∈ C from ⟨le_rfl, zero_le_one⟩)]
    rw [hval0]; refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun x ↦ ?_⟩
    rw [Pi.add_apply, Pi.add_apply, Finset.sum_singleton, EReal.coe_zero, zero_mul, add_zero,
      weakDualPairing_flip_apply]
    have h0x : (xStar (x - xBar) : ℝ) = 0 := rfl
    rw [h0x, EReal.coe_zero, add_zero]
    by_cases hx : x ∈ C
    · rw [erealIndicator_of_mem hx, add_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact hx.1
    · rw [erealIndicator_of_notMem hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot x)]; exact le_top
  have hno_ii : ¬ ∃ J : Finset Unit, J.Nonempty ∧ ∃ lam : Unit → ℝ,
      (∀ j ∈ J, 0 ≤ lam j) ∧
      xStar ∈ subdifferential (weakDualPairing ℝ ℝ).flip f xBar + normalCone C xBar +
        ∑ j ∈ J, lam j • subdifferential (weakDualPairing ℝ ℝ).flip (f_ j) xBar ∧
      (∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0) := by
    rintro ⟨J, hJ, lam, -, hmem, -⟩
    have hsub_empty : subdifferential (weakDualPairing ℝ ℝ).flip negSqrtRay 0 = ∅ := by
      ext φ; simp only [mem_empty_iff_false, iff_false]; intro hφ
      rw [mem_subdifferential_weakDualPairing_flip_iff, subdifferential_negSqrtRay_zero] at hφ
      exact hφ
    have hunit : () ∈ J := by obtain ⟨j, hj⟩ := hJ; simpa using hj
    have hsum_empty : (∑ j ∈ J, lam j • subdifferential (weakDualPairing ℝ ℝ).flip (f_ j) xBar) =
        ∅ := by
      rw [← Finset.add_sum_erase J _ hunit]
      change lam () • subdifferential (weakDualPairing ℝ ℝ).flip negSqrtRay 0 + _ = ∅
      rw [hsub_empty, Set.smul_set_empty, Set.empty_add]
    rw [hsum_empty, Set.add_empty] at hmem; exact hmem
  exact ⟨⟨hCne, hCcl, hCc, hf_, hf, hcl, hxBar_mem, by simp, hopt⟩, hlit_iii, hno_ii⟩

/-- Explicit universal negation of the literal Proposition 5.4 `(i) ↔ (ii)` equivalence
over nonempty `J : Finset Unit` and `0 ≤ lam j`, proved from `prop4_literal_ii_counterexample`. -/
theorem prop4_literal_ii_false :
    ¬ ∀ (C : Set ℝ) (f_ : Unit → ℝ → EReal) (f : ℝ → EReal)
        (xBar : ℝ) (xStar : WeakDual ℝ ℝ),
      C.Nonempty → IsClosed C → Convex ℝ C → (∀ i : Unit, IsLscConvexProper (f_ i)) →
      IsLscConvexProper f →
      IsClosed ({p : WeakDual ℝ ℝ × ℝ |
        fenchelConjugate (weakDualPairing ℝ ℝ).flip f p.1 ≤ (p.2 : EReal)} +
        charCone C f_) →
      xBar ∈ solutionSet C f_ → f xBar ≠ ⊤ →
      (IsOptimalPerturbed C f_ f xStar xBar ↔
        ∃ J : Finset Unit, J.Nonempty ∧ ∃ lam : Unit → ℝ,
          (∀ j ∈ J, 0 ≤ lam j) ∧
          xStar ∈ subdifferential (weakDualPairing ℝ ℝ).flip f xBar + normalCone C xBar +
            ∑ j ∈ J, lam j • subdifferential (weakDualPairing ℝ ℝ).flip (f_ j) xBar ∧
          (∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0)) := by
  intro hall
  have hw := prop4_literal_ii_counterexample
  dsimp only at hw
  rcases hw with ⟨⟨hCne, hCcl, hCc, hf_, hf, hcl, hxBar, hxBar_dom, hopt⟩, _, hno_ii⟩
  exact hno_ii ((hall _ _ _ _ _ hCne hCcl hCc hf_ hf hcl hxBar hxBar_dom).1 hopt)

/-- **Proposition 5.4** (`prop4`, Repaired KKT characterization): assuming
`epi f^\star + charCone C f_` is weak-$*$ × `ℝ` closed, `\overline{x} ∈ A ∩ dom f`, and
`x^* ∈ X^*`, optimality of `\overline{x}` for `(P_{x^*})` is equivalent to the KKT condition with
strictly positive multipliers on `J : Finset I` and to the Lagrangian subdifferential condition. -/
theorem prop4 {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hf_ : ∀ i, IsLscConvexProper (f_ i))
    (hf : IsLscConvexProper f)
    (hcl : IsClosed ({p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_))
    {xBar : X} (hxBar : xBar ∈ solutionSet C f_) (hxBar_dom : f xBar ≠ ⊤)
    (xStar : WeakDual ℝ X) :
    List.TFAE [
      IsOptimalPerturbed C f_ f xStar xBar,
      ∃ (J : Finset I) (lam : I → ℝ),
        (∀ j ∈ J, 0 < lam j) ∧
        xStar ∈ subdifferential (weakDualPairing ℝ X).flip f xBar + normalCone C xBar +
          ∑ j ∈ J, lam j • subdifferential (weakDualPairing ℝ X).flip (f_ j) xBar ∧
        (∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0),
      ∃ (J : Finset I) (lam : I → ℝ),
        (∀ j ∈ J, 0 ≤ lam j) ∧
        xStar ∈ subdifferential (weakDualPairing ℝ X).flip
          (f + erealIndicator C + fun x ↦ ∑ j ∈ J, (lam j : EReal) * f_ j x) xBar ∧
        (∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0)
    ] := by
  tfae_have 1 → 2 := by
    intro hopt
    have hmin : ∀ x ∈ solutionSet C f_,
        (((f xBar).toReal - xStar xBar : ℝ) : EReal) ≤ f x - (xStar x : EReal) := by
      intro x hx
      rw [EReal.coe_sub, EReal.coe_toReal hxBar_dom (hf.isProper.ne_bot xBar)]
      exact (isOptimalPerturbed_iff.1 hopt).2 hx
    have hmem_cl := (thm1 hCcl hCc hf_ hf ⟨xBar, hxBar, hxBar_dom⟩ xStar
      ((f xBar).toReal - xStar xBar)).1 hmin
    rw [hcl.closure_eq] at hmem_cl
    by_cases hI : Nonempty I
    · rw [charCone_eq_add, Set.mem_add] at hmem_cl
      rcases hmem_cl with ⟨⟨u, r⟩, hur, w, hw, hsum⟩
      rw [Set.mem_add] at hw
      rcases hw with ⟨⟨v, p⟩, hvp, qsum, hqsum, rfl⟩
      rw [pointedCone_hull_epiUnion_eq hf_, mem_ofPred_eq] at hqsum
      rcases hqsum with ⟨J, -, lam, q, hq, rfl⟩
      have hxStar : xStar = u + v + ∑ j ∈ J, lam j • (q j).1 := by
        have h1 := congrArg Prod.fst hsum
        dsimp only [Prod.fst_add] at h1; rw [Prod.fst_sum] at h1
        simpa only [Prod.smul_fst, add_assoc] using h1.symm
      have hle : r + p + ∑ j ∈ J, lam j * (q j).2 ≤ xStar xBar - (f xBar).toReal := by
        have h2 := congrArg Prod.snd hsum
        dsimp only [Prod.snd_add] at h2; rw [Prod.snd_sum] at h2
        simp only [Prod.smul_snd, smul_eq_mul] at h2; linarith
      obtain ⟨hkkt, hcomp⟩ := kkt_from_epigraph_sum hf_ hf hxBar hxBar_dom hur hvp J lam q hq
        hxStar hle
      refine ⟨J.filter (fun j ↦ 0 < lam j), lam, fun j hj ↦ (Finset.mem_filter.1 hj).2, hkkt,
        fun j hj ↦ hcomp j (Finset.mem_filter.1 hj).1⟩
    · have hEmpty : IsEmpty I := not_nonempty_iff.1 hI
      have hepi_empty : epiUnion f_ = ∅ := by
        ext p; simp only [mem_epiUnion_iff, mem_empty_iff_false, iff_false]
        rintro ⟨i, -⟩; exact hEmpty.elim i
      have hhull_bot : PointedCone.hull ℝ (epiUnion f_) = ⊥ := by
        rw [hepi_empty]; exact eq_bot_iff.2 (Submodule.span_le.2 (empty_subset _))
      have hK_eq : charCone C f_ = {p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)} := by
        rw [charCone_eq_add, hhull_bot, Submodule.bot_coe, Set.add_singleton]
        simp only [add_zero, image_id']
      rw [hK_eq, Set.mem_add] at hmem_cl
      rcases hmem_cl with ⟨⟨u, r⟩, hur, ⟨v, p⟩, hvp, hsum⟩
      have hxStar : xStar = u + v + ∑ j ∈ (∅ : Finset I), (0 : ℝ) •
          ((IsEmpty.elim hEmpty j : WeakDual ℝ X × ℝ).1) := by
        simpa only [Prod.fst_add, Finset.sum_empty, add_zero] using (congrArg Prod.fst hsum).symm
      have hle : r + p + ∑ j ∈ (∅ : Finset I), (0 : ℝ) *
          ((IsEmpty.elim hEmpty j : WeakDual ℝ X × ℝ).2) ≤ xStar xBar - (f xBar).toReal := by
        have h2 := congrArg Prod.snd hsum
        simp only [Prod.snd_add, Finset.sum_empty, add_zero] at h2 ⊢; linarith
      obtain ⟨hkkt, -⟩ := kkt_from_epigraph_sum hf_ hf hxBar hxBar_dom hur hvp ∅
        (fun _ ↦ 0) (fun j ↦ IsEmpty.elim hEmpty j)
        (fun j hj ↦ (Finset.notMem_empty j hj).elim) hxStar hle
      simp only [Finset.filter_empty] at hkkt
      exact ⟨∅, fun _ ↦ 0, fun j hj ↦ (Finset.notMem_empty j hj).elim, hkkt,
        fun j hj ↦ (Finset.notMem_empty j hj).elim⟩
  tfae_have 2 → 3 := by
    rintro ⟨J, lam, hlam, hxStar, hcomp⟩
    exact ⟨J, lam, fun j hj ↦ (hlam j hj).le,
      kkt_subdifferential_add_mem hf_ hf hxBar hxBar_dom Subset.rfl
        (fun j hj ↦ (hlam j hj).le) (fun _ _ hnot ↦ False.elim (hnot (by assumption)))
        hxStar hcomp, hcomp⟩
  tfae_have 3 → 1 := by
    rintro ⟨J, lam, hlam, hsub, hcomp⟩
    exact isOptimalPerturbed_of_lagrangian_subdifferential hf hxBar hxBar_dom hlam hsub hcomp
  tfae_finish

/-- `[Nonempty I]` variant of `prop4` matching `J ∈ \mathcal{J}` (nonempty finite subsets of `I`):
condition `(ii')` restricts the subdifferential sum to the active positive-multiplier indices
`J.filter (fun j ↦ 0 < lam j)`. -/
theorem prop4_nonempty_finset [Nonempty I] {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hf_ : ∀ i, IsLscConvexProper (f_ i))
    (hf : IsLscConvexProper f)
    (hcl : IsClosed ({p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_))
    {xBar : X} (hxBar : xBar ∈ solutionSet C f_) (hxBar_dom : f xBar ≠ ⊤)
    (xStar : WeakDual ℝ X) :
    List.TFAE [
      IsOptimalPerturbed C f_ f xStar xBar,
      ∃ J : Finset I, J.Nonempty ∧ ∃ lam : I → ℝ,
        (∀ j ∈ J, 0 ≤ lam j) ∧
        xStar ∈ subdifferential (weakDualPairing ℝ X).flip f xBar + normalCone C xBar +
          ∑ j ∈ J.filter (fun j ↦ 0 < lam j),
            lam j • subdifferential (weakDualPairing ℝ X).flip (f_ j) xBar ∧
        (∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0),
      ∃ J : Finset I, J.Nonempty ∧ ∃ lam : I → ℝ,
        (∀ j ∈ J, 0 ≤ lam j) ∧
        xStar ∈ subdifferential (weakDualPairing ℝ X).flip
          (f + erealIndicator C + fun x ↦ ∑ j ∈ J, (lam j : EReal) * f_ j x) xBar ∧
        (∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0)
    ] := by
  have hp4 := prop4 hCcl hCc hf_ hf hcl hxBar hxBar_dom xStar
  tfae_have 1 → 2 := by
    intro hopt
    obtain ⟨J₀, lam₀, hlam₀, hxStar, hcomp⟩ := (hp4.out 1 2).1 hopt
    rcases J₀.eq_empty_or_nonempty with rfl | hJ₀
    · obtain ⟨i₀⟩ := ‹Nonempty I›
      refine ⟨{i₀}, Finset.singleton_nonempty i₀, fun _ ↦ 0, fun _ _ ↦ le_rfl, ?_,
        fun _ _ ↦ by simp⟩
      have hfilt : ({i₀} : Finset I).filter (fun j ↦ (0 : ℝ) < 0) = ∅ := by ext j; simp
      rw [hfilt]; simpa using hxStar
    · have hfilt : J₀.filter (fun j ↦ 0 < lam₀ j) = J₀ := Finset.filter_true_of_mem hlam₀
      refine ⟨J₀, hJ₀, lam₀, fun j hj ↦ (hlam₀ j hj).le, ?_, hcomp⟩; rwa [hfilt]
  tfae_have 2 → 3 := by
    rintro ⟨J, hJ, lam, hlam, hxStar, hcomp⟩
    refine ⟨J, hJ, lam, hlam, kkt_subdifferential_add_mem hf_ hf hxBar hxBar_dom
      (Finset.filter_subset _ J) hlam (fun j hj hnot ↦ ?_) hxStar hcomp, hcomp⟩
    rw [Finset.mem_filter, not_and, not_lt] at hnot
    exact le_antisymm (hnot hj) (hlam j hj)
  tfae_have 3 → 1 := by
    rintro ⟨J, -, lam, hlam, hsub, hcomp⟩
    exact isOptimalPerturbed_of_lagrangian_subdifferential hf hxBar hxBar_dom hlam hsub hcomp
  tfae_finish

/-- Counterexample to Proposition 5.4 (`prop4_nonempty_finset`) when `I` is empty: for
`C = \{0\}`, `f = 0`, `\overline{x} = 0`, and `x^\ast = 0`, `(i)` holds, yet `(ii')` and `(iii')`
with `J.Nonempty` fail because `I = \emptyset` admits no nonempty finite subset `J`. -/
theorem prop4_nonempty_finset_empty_false :
    ¬ ∀ (I : Type) (C : Set ℝ) (f_ : I → ℝ → EReal) (f : ℝ → EReal)
        (xBar : ℝ) (xStar : WeakDual ℝ ℝ),
      C.Nonempty → IsClosed C → Convex ℝ C → (∀ i : I, IsLscConvexProper (f_ i)) →
      IsLscConvexProper f →
      IsClosed ({p : WeakDual ℝ ℝ × ℝ |
        fenchelConjugate (weakDualPairing ℝ ℝ).flip f p.1 ≤ (p.2 : EReal)} +
        charCone C f_) →
      xBar ∈ solutionSet C f_ → f xBar ≠ ⊤ →
      (IsOptimalPerturbed C f_ f xStar xBar →
        ∃ J : Finset I, J.Nonempty ∧ ∃ lam : I → ℝ,
          (∀ j ∈ J, 0 ≤ lam j) ∧
          xStar ∈ subdifferential (weakDualPairing ℝ ℝ).flip f xBar + normalCone C xBar +
            ∑ j ∈ J.filter (fun j ↦ 0 < lam j),
              lam j • subdifferential (weakDualPairing ℝ ℝ).flip (f_ j) xBar ∧
          (∀ j ∈ J, (lam j : EReal) * f_ j xBar = 0)) := by
  intro hall
  let f_ : Empty → ℝ → EReal := Empty.elim
  have hchar : charCone ({(0 : ℝ)} : Set ℝ) f_ = (univ : Set (WeakDual ℝ ℝ)) ×ˢ Ici (0 : ℝ) := by
    have hepi_empty : epiUnion f_ = ∅ := by
      ext p; simp only [mem_epiUnion_iff, mem_empty_iff_false, iff_false]
      rintro ⟨i, -⟩; exact i.elim
    have hhull_bot : PointedCone.hull ℝ (epiUnion f_) = ⊥ := by
      rw [hepi_empty]; exact eq_bot_iff.2 (Submodule.span_le.2 (empty_subset _))
    rw [charCone_eq_add, hhull_bot, Submodule.bot_coe, Set.add_singleton]
    simp only [add_zero, image_id']
    ext ⟨φ, r⟩
    simp only [mem_ofPred_eq, mem_prod, mem_univ, mem_Ici, true_and]
    have hconj : fenchelConjugate (weakDualPairing ℝ ℝ).flip (erealIndicator {(0 : ℝ)}) φ = 0 := by
      refine le_antisymm (fenchelConjugate_le _ fun x ↦ ?_) ?_
      · by_cases hx : x = 0
        · subst hx; simp
        · rw [erealIndicator_of_notMem (by simpa using hx)]
          simp
      · have h0 := sub_le_fenchelConjugate (weakDualPairing ℝ ℝ).flip (erealIndicator {(0 : ℝ)}) 0 φ
        rw [weakDualPairing_flip_apply, map_zero, EReal.coe_zero,
          erealIndicator_of_mem (mem_singleton (0 : ℝ)), sub_zero] at h0
        exact h0
    rw [hconj, EReal.coe_nonneg]
  have hcl : IsClosed ({p : WeakDual ℝ ℝ × ℝ |
      fenchelConjugate (weakDualPairing ℝ ℝ).flip (0 : ℝ → EReal) p.1 ≤ (p.2 : EReal)} +
      charCone ({(0 : ℝ)} : Set ℝ) f_) := by
    rw [epigraph_fenchelConjugate_zero_weakDualPairing, hchar]
    have heq : ({(0 : WeakDual ℝ ℝ)} ×ˢ Ici (0 : ℝ)) +
        ((univ : Set (WeakDual ℝ ℝ)) ×ˢ Ici (0 : ℝ)) =
        (univ : Set (WeakDual ℝ ℝ)) ×ˢ Ici (0 : ℝ) := by
      ext ⟨φ, r⟩
      simp only [Set.mem_add, mem_prod, mem_singleton_iff, mem_Ici, mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨_, r₁, ⟨rfl, hr₁⟩, φ₂, r₂, hr₂, hsum⟩
        have h2 := congrArg Prod.snd hsum
        dsimp only [Prod.snd_add] at h2
        linarith
      · intro hr
        exact ⟨0, 0, ⟨rfl, le_rfl⟩, φ, r, hr, by ext <;> simp⟩
    rw [heq]
    exact isClosed_univ.prod isClosed_Ici
  have hmem0 : (0 : ℝ) ∈ solutionSet ({(0 : ℝ)} : Set ℝ) f_ :=
    mem_solutionSet_iff.2 ⟨rfl, fun i ↦ i.elim⟩
  have hopt : IsOptimalPerturbed ({(0 : ℝ)} : Set ℝ) f_ (0 : ℝ → EReal) 0 0 :=
    isOptimalPerturbed_iff.2 ⟨hmem0, fun x _ ↦ by
      change (0 : EReal) - (((0 : WeakDual ℝ ℝ) 0 : ℝ) : EReal) ≤
        (0 : EReal) - (((0 : WeakDual ℝ ℝ) x : ℝ) : EReal)
      have hx0 : (0 : WeakDual ℝ ℝ) x = 0 := rfl
      have h00 : (0 : WeakDual ℝ ℝ) 0 = 0 := rfl
      rw [hx0, h00]⟩
  have h := hall Empty {(0 : ℝ)} f_ (0 : ℝ → EReal) 0 0 ⟨0, rfl⟩ isClosed_singleton
    (convex_singleton 0) (fun i ↦ i.elim) isLscConvexProper_zero hcl
    hmem0 EReal.zero_ne_top hopt
  rcases h with ⟨J, ⟨j, -⟩, -⟩
  exact j.elim

end OptimalityAndKKT

end Papers.arxiv_2305_18749

end
end
