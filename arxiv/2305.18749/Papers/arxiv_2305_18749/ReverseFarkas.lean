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

/-!
# The Reverse Farkas Lemma Revisited (arXiv:2305.18749v1, Section 4a)

Weak-$*$ epigraph closures, the asymptotic and non-asymptotic stable reverse Farkas lemmas, and
Farkas–Minkowski specializations for convex inequality systems `\sigma = \{f_i(x) \le 0, i \in I;
x \in C\}` on a real locally convex topological vector space `X`.

## Main declarations

* `Papers.arxiv_2305_18749.lemma1`: weak-$*$ closures of `\mathrm{cone}\,\Delta` and
  `\mathrm{barr}\, B` (`\overline{\mathrm{cone}}\,\Delta = \mathrm{epi}\,\delta_B^\star` and
  `\overline{\mathrm{barr}}\, B = \overline{\mathrm{cone}}\,\Omega`).
* `Papers.arxiv_2305_18749.lemma2`: `closure (charCone C f_) = \mathrm{epi}\,\delta_A^\star` when
  `A = solutionSet C f_` is nonempty (for arbitrary, possibly empty, index set `I`).
* `Papers.arxiv_2305_18749.lemma3`:
  `closure (\mathrm{epi}\, f^\star + K) = \mathrm{epi}\,(f + \delta_A)^\star` when
  `A \cap \mathrm{dom}\, f` is nonempty.
* `Papers.arxiv_2305_18749.thm1`: characterization of the asymptotic stable reverse Farkas
  lemma.
* `Papers.arxiv_2305_18749.lemma4`: exactness and weak-$*$ closedness of
  `\mathrm{epi}\, f^\star + K` when `\sigma` is Farkas–Minkowski and `f` is finite and continuous
  at a point of `A`.
* `Papers.arxiv_2305_18749.corol1`, `Papers.arxiv_2305_18749.corol1_of_farkasMinkowski`:
  rectified unperturbed reverse Farkas lemma (asymptotic and Farkas–Minkowski forms).
* `Papers.arxiv_2305_18749.thm1b`: non-asymptotic stable reverse Farkas lemma under closedness
  of `\mathrm{epi}\, f^\star + K`.
* `Papers.arxiv_2305_18749.corol0`: unperturbed non-asymptotic reverse Farkas lemma.
* `Papers.arxiv_2305_18749.rem3`: Farkas–Minkowski plus closedness of
  `\mathrm{epi}\, f^\star + \overline{K}` entails closedness of `\mathrm{epi}\, f^\star + K`.

## Source correspondence

`main.tex` (Section 4, lines 1551–1833):
* `\label{lemma1}`: `Papers.arxiv_2305_18749.lemma1`.
* `\label{lemma2}`: `Papers.arxiv_2305_18749.lemma2`.
* `\label{lemma3}`: `Papers.arxiv_2305_18749.lemma3`.
* `\label{thm1}`: `Papers.arxiv_2305_18749.thm1`.
* `\label{lemma4}`: `Papers.arxiv_2305_18749.lemma4`.
* `\label{corol1}`: `Papers.arxiv_2305_18749.corol1`,
  `Papers.arxiv_2305_18749.corol1_of_farkasMinkowski`.
* `\label{thm1b}`: `Papers.arxiv_2305_18749.thm1b`.
* `\label{corol0}`: `Papers.arxiv_2305_18749.corol0`.
* `\label{rem3}`: `Papers.arxiv_2305_18749.rem3`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_18749

open Filter Set Topology TauCeti
open scoped BigOperators Pointwise

/-! ### Private epigraph and EReal finite-sum helpers -/

section Helpers

private lemma inequalitySolutionSet_le_erealIndicator {I X : Type*}
    (f_ : I → X → EReal) (i : I) :
    f_ i ≤ erealIndicator (inequalitySolutionSet f_) := by
  intro x
  by_cases hx : x ∈ inequalitySolutionSet f_
  · rw [erealIndicator_of_mem hx]
    exact (mem_inequalitySolutionSet_iff.1 hx) i
  · rw [erealIndicator_of_notMem hx]
    exact le_top

private lemma erealIndicator_solutionSet_eq_add {I X : Type*}
    (C : Set X) (f_ : I → X → EReal) :
    erealIndicator (solutionSet C f_) =
      erealIndicator (inequalitySolutionSet f_) + erealIndicator C := by
  ext x
  rw [Pi.add_apply]
  by_cases hxB : x ∈ inequalitySolutionSet f_ <;> by_cases hxC : x ∈ C
  · have hxA : x ∈ solutionSet C f_ :=
      mem_solutionSet_iff.2 ⟨hxC, mem_inequalitySolutionSet_iff.1 hxB⟩
    rw [erealIndicator_of_mem hxA, erealIndicator_of_mem hxB, erealIndicator_of_mem hxC, add_zero]
  · have hxA : x ∉ solutionSet C f_ := fun h ↦ hxC (mem_solutionSet_iff.1 h).1
    rw [erealIndicator_of_notMem hxA, erealIndicator_of_notMem hxC,
      EReal.add_top_of_ne_bot (erealIndicator_ne_bot _ x)]
  · have hxA : x ∉ solutionSet C f_ :=
      fun h ↦ hxB (mem_inequalitySolutionSet_iff.2 (mem_solutionSet_iff.1 h).2)
    rw [erealIndicator_of_notMem hxA, erealIndicator_of_notMem hxB,
      EReal.top_add_of_ne_bot (erealIndicator_ne_bot _ x)]
  · have hxA : x ∉ solutionSet C f_ := fun h ↦ hxC (mem_solutionSet_iff.1 h).1
    rw [erealIndicator_of_notMem hxA, erealIndicator_of_notMem hxB,
      EReal.top_add_of_ne_bot (erealIndicator_ne_bot _ x)]

private lemma fst_image_epigraph_fenchelConjugate_eq {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] (g : X → EReal) :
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

end Helpers

/-! ### Lemma 1, Lemma 2, and Lemma 3 -/

section AsymptoticReverseFarkas

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

/-- Lemma 1: when `I` is nonempty, `f_i ∈ \Gamma(X)` for all `i ∈ I`, and
`B = inequalitySolutionSet f_` is nonempty:
`(i)` `closure (PointedCone.hull ℝ (epiUnion f_)) = epi \delta_B^\star`, and
`(ii)` `closure (barrierCone _ B) = closure (PointedCone.hull ℝ (domUnion f_))`. -/
theorem lemma1 [Nonempty I] {f_ : I → X → EReal}
    (hf_ : ∀ i, IsLscConvexProper (f_ i))
    (hBne : (inequalitySolutionSet f_).Nonempty) :
    closure (PointedCone.hull ℝ (epiUnion f_) : Set (WeakDual ℝ X × ℝ)) =
        {p : WeakDual ℝ X × ℝ |
          fenchelConjugate (weakDualPairing ℝ X).flip
            (erealIndicator (inequalitySolutionSet f_)) p.1 ≤ (p.2 : EReal)} ∧
      closure (barrierCone (weakDualPairing ℝ X).flip (inequalitySolutionSet f_)) =
        closure (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) := by
  let B : Set X := inequalitySolutionSet f_
  let epiB : Set (WeakDual ℝ X × ℝ) := {p : WeakDual ℝ X × ℝ |
    fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator B) p.1 ≤ (p.2 : EReal)}
  have hepiB_cone : (PointedCone.hull ℝ (epiUnion f_) : Set (WeakDual ℝ X × ℝ)) ⊆ epiB := by
    let KB : PointedCone ℝ (WeakDual ℝ X × ℝ) :=
      { carrier := epiB
        zero_mem' := zero_mem_epigraph_fenchelConjugate_erealIndicator _ B
        add_mem' := fun hp hq ↦ add_mem_epigraph_fenchelConjugate_erealIndicator hp hq
        smul_mem' := fun ⟨r, hr⟩ _ hp ↦
          smul_mem_epigraph_fenchelConjugate_erealIndicator hr hp }
    have hsub : epiUnion f_ ⊆ (KB : Set (WeakDual ℝ X × ℝ)) := by
      intro p hp
      rw [mem_epiUnion_iff] at hp
      obtain ⟨i, hi⟩ := hp
      exact (fenchelConjugate_antitone _
        (inequalitySolutionSet_le_erealIndicator f_ i) p.1).trans hi
    exact Submodule.span_le.mpr hsub
  have hpart1 : closure (PointedCone.hull ℝ (epiUnion f_) : Set (WeakDual ℝ X × ℝ)) = epiB := by
    refine Subset.antisymm
      (closure_minimal hepiB_cone (isClosed_epigraph_fenchelConjugate_weakDual _)) ?_
    let hfam : I × {t : ℝ // 0 < t} → X → EReal :=
      fun q x ↦ (q.2.1 : EReal) * f_ q.1 x
    have hsup : (fun x : X ↦ ⨆ q : I × {t : ℝ // 0 < t}, hfam q x) = erealIndicator B := by
      ext x
      exact iSup_pos_smul_eq_erealIndicator_inequalitySolutionSet
        (fun i ↦ (hf_ i).isProper.ne_bot x)
    have hepi_eq := epigraph_fenchelConjugate_iSup_eq_closure_convexHull
      (h := hfam)
      (fun q ↦ (isLscConvexProper_coe_smul q.2.2 (hf_ q.1)).isProper)
      (fun q ↦ (isLscConvexProper_coe_smul q.2.2 (hf_ q.1)).convex_epigraph)
      (fun q ↦ (isLscConvexProper_coe_smul q.2.2 (hf_ q.1)).lowerSemicontinuous)
      (by rw [hsup]; exact isProper_erealIndicator_iff.2 hBne)
    rw [hsup] at hepi_eq
    change epiB = _ at hepi_eq
    rw [hepi_eq]
    refine closure_mono (convexHull_min (iUnion_subset fun q p hp ↦ ?_) (PointedCone.convex _))
    rw [epigraph_fenchelConjugate_coe_mul_of_pos _ q.2.2 (f_ q.1)] at hp
    rcases Set.mem_smul_set.1 hp with ⟨d, hd, rfl⟩
    exact PointedCone.smul_mem _ q.2.2.le
      (PointedCone.subset_hull (mem_epiUnion_iff.2 ⟨q.1, hd⟩))
  refine ⟨hpart1, ?_⟩
  refine Subset.antisymm ?_ ?_
  · have hbarr_eq : barrierCone (weakDualPairing ℝ X).flip B = Prod.fst '' epiB := by
      rw [barrierCone_def, fst_image_epigraph_fenchelConjugate_eq]
    refine closure_minimal ?_ isClosed_closure
    rw [hbarr_eq, ← hpart1]
    have himg := image_closure_subset_closure_image (continuous_fst (X := WeakDual ℝ X) (Y := ℝ))
      (s := (PointedCone.hull ℝ (epiUnion f_) : Set (WeakDual ℝ X × ℝ)))
    rwa [fst_image_pointedCone_hull, ← domUnion_eq_fst_image_epiUnion] at himg
  · have hdom_sub : (PointedCone.hull ℝ (domUnion f_) : Set (WeakDual ℝ X)) ⊆
        barrierCone (weakDualPairing ℝ X).flip B := by
      let KBarr : PointedCone ℝ (WeakDual ℝ X) :=
        { carrier := barrierCone (weakDualPairing ℝ X).flip B
          zero_mem' := zero_mem_barrierCone _ B
          add_mem' := fun hp hq ↦ add_mem_barrierCone hp hq
          smul_mem' := fun ⟨r, hr⟩ _ hp ↦ smul_mem_barrierCone hr hp }
      have hsub : domUnion f_ ⊆ (KBarr : Set (WeakDual ℝ X)) := by
        intro φ hφ
        rw [mem_domUnion_iff] at hφ
        obtain ⟨i, hi⟩ := hφ
        have hmem : φ ∈ barrierCone (weakDualPairing ℝ X).flip B := by
          rw [mem_barrierCone_iff]
          exact ne_top_of_le_ne_top hi
            (fenchelConjugate_antitone _ (inequalitySolutionSet_le_erealIndicator f_ i) φ)
        exact hmem
      exact Submodule.span_le.mpr hsub
    exact closure_mono hdom_sub

/-- Lemma 2: when `C` is closed and convex, `f_i ∈ \Gamma(X)` for all `i ∈ I`,
and `A = solutionSet C f_` is nonempty, `closure (charCone C f_) = epi \delta_A^\star` (for
arbitrary, possibly empty, index set `I`). -/
theorem lemma2 {C : Set X} {f_ : I → X → EReal}
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hf_ : ∀ i, IsLscConvexProper (f_ i))
    (hAne : (solutionSet C f_).Nonempty) :
    closure (charCone C f_) =
      {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip
          (erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} := by
  by_cases hI : Nonempty I
  · obtain ⟨x₀, hx₀A⟩ := hAne
    have hx₀C : x₀ ∈ C := (mem_solutionSet_iff.1 hx₀A).1
    have hx₀B : x₀ ∈ inequalitySolutionSet f_ :=
      mem_inequalitySolutionSet_iff.2 (mem_solutionSet_iff.1 hx₀A).2
    have hBne : (inequalitySolutionSet f_).Nonempty := ⟨x₀, hx₀B⟩
    have hCne : C.Nonempty := ⟨x₀, hx₀C⟩
    have hB_lsc : IsLscConvexProper (erealIndicator (inequalitySolutionSet f_)) :=
      isLscConvexProper_erealIndicator_iff.2
        ⟨hBne, convex_inequalitySolutionSet fun i ↦ (hf_ i).convex_epigraph,
          isClosed_inequalitySolutionSet fun i ↦ (hf_ i).lowerSemicontinuous⟩
    have hC_lsc : IsLscConvexProper (erealIndicator C) :=
      isLscConvexProper_erealIndicator_iff.2 ⟨hCne, hCc, hCcl⟩
    have hdom_BC : ∃ x : X,
        erealIndicator (inequalitySolutionSet f_) x ≠ ⊤ ∧ erealIndicator C x ≠ ⊤ :=
      ⟨x₀, by simp [erealIndicator_of_mem hx₀B], by simp [erealIndicator_of_mem hx₀C]⟩
    have hepi_sum := epigraph_fenchelConjugate_add_eq_closure
      hB_lsc.isProper hB_lsc.convex_epigraph hB_lsc.lowerSemicontinuous
      hC_lsc.isProper hC_lsc.convex_epigraph hC_lsc.lowerSemicontinuous hdom_BC
    rw [← erealIndicator_solutionSet_eq_add C f_, ← (lemma1 hf_ hBne).1,
      closure_closure_add, add_comm] at hepi_sum
    rw [hepi_sum, charCone_eq_add]
  · have hEmpty : IsEmpty I := not_nonempty_iff.1 hI
    have hAC : solutionSet C f_ = C := by
      ext x
      simp only [mem_solutionSet_iff, and_iff_left_iff_imp]
      intro _ i
      exact hEmpty.elim i
    have hepi_empty : epiUnion f_ = ∅ := by
      ext p
      simp only [mem_epiUnion_iff, mem_empty_iff_false, iff_false]
      rintro ⟨i, -⟩
      exact hEmpty.elim i
    have hhull_bot : PointedCone.hull ℝ (epiUnion f_) = ⊥ := by
      rw [hepi_empty]
      exact eq_bot_iff.2 (Submodule.span_le.2 (empty_subset _))
    have hK_eq : charCone C f_ = {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) p.1 ≤ (p.2 : EReal)} := by
      rw [charCone_eq_add, hhull_bot, Submodule.bot_coe, Set.add_singleton]
      simp only [add_zero, image_id']
    rw [hK_eq, hAC, (isClosed_epigraph_fenchelConjugate_weakDual (erealIndicator C)).closure_eq]

/-- Lemma 3: when `C` is closed and convex, `f_i, f ∈ \Gamma(X)`, and
`A ∩ dom f` is nonempty, `closure (epi f^\star + charCone C f_) = epi (f + \delta_A)^\star`. -/
theorem lemma3 {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hf_ : ∀ i, IsLscConvexProper (f_ i))
    (hf : IsLscConvexProper f) (hdom : ∃ x₀ ∈ solutionSet C f_, f x₀ ≠ ⊤) :
    closure ({p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_) =
      {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip
          (f + erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} := by
  obtain ⟨x₀, hx₀A, hfx₀⟩ := hdom
  have hAne : (solutionSet C f_).Nonempty := ⟨x₀, hx₀A⟩
  have hA_lsc : IsLscConvexProper (erealIndicator (solutionSet C f_)) :=
    isLscConvexProper_erealIndicator_iff.2
      ⟨hAne, convex_solutionSet hCc fun i ↦ (hf_ i).convex_epigraph,
        isClosed_solutionSet hCcl fun i ↦ (hf_ i).lowerSemicontinuous⟩
  have hepi_sum := epigraph_fenchelConjugate_add_eq_closure
    hf.isProper hf.convex_epigraph hf.lowerSemicontinuous
    hA_lsc.isProper hA_lsc.convex_epigraph hA_lsc.lowerSemicontinuous
    ⟨x₀, hfx₀, by simp [erealIndicator_of_mem hx₀A]⟩
  rw [← lemma2 hCcl hCc hf_ hAne, closure_add_closure] at hepi_sum
  exact hepi_sum.symm

/-- Theorem 1 (`\label{thm1}`, Characterization of the stable reverse Farkas Lemma): under
`A ∩ dom f ≠ ∅`, `f x - x^* x ≥ s` on `A` if and only if
`(x^*, -s) ∈ closure (epi f^\star + charCone C f_)`. -/
theorem thm1 {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hf_ : ∀ i, IsLscConvexProper (f_ i))
    (hf : IsLscConvexProper f) (hdom : ∃ x₀ ∈ solutionSet C f_, f x₀ ≠ ⊤)
    (xStar : WeakDual ℝ X) (s : ℝ) :
    (∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x - (xStar x : EReal)) ↔
      (xStar, -s) ∈ closure ({p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_) := by
  rw [ineq_iff_mem_epigraph_fenchelConjugate_add_erealIndicator hf.isProper.ne_bot,
    lemma3 hCcl hCc hf_ hf hdom]

end AsymptoticReverseFarkas

/-! ### Lemma 4, Corollary 1, Non-asymptotic Theorems, and Remark 3 -/

section NonasymptoticReverseFarkas

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]

/-- Lemma 4: if `\sigma` is Farkas–Minkowski and `f` is finite and continuous at
some point of `A`, then `epi f^\star + charCone C f_ = epi (f + \delta_A)^\star` and
`epi f^\star + charCone C f_` is weak-$*$ × `ℝ` closed. -/
theorem lemma4 {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hFM : IsFarkasMinkowski C f_) (hCcl : IsClosed C) (hCc : Convex ℝ C)
    (hf_ : ∀ i, IsLscConvexProper (f_ i)) (hf : IsLscConvexProper f)
    (hcont : ∃ x₀ ∈ solutionSet C f_, f x₀ ≠ ⊤ ∧ ContinuousAt f x₀) :
    {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_ =
      {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip
          (f + erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} ∧
      IsClosed ({p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_) := by
  obtain ⟨x₀, hx₀A, hfx₀, hfcont⟩ := hcont
  have hFM_pair := isFarkasMinkowski_iff.1 hFM
  have hK_eq : {p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip
        (erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)} = charCone C f_ := by
    rw [← lemma2 hCcl hCc hf_ hFM_pair.1, hFM_pair.2.closure_eq]
  have hAc : Convex ℝ (solutionSet C f_) :=
    convex_solutionSet hCc fun i ↦ (hf_ i).convex_epigraph
  have hsum_eq := epigraph_fenchelConjugate_add_eq_add_of_continuousAt
    (convex_epigraph_erealIndicator_iff.2 hAc) hf.convex_epigraph
    (erealIndicator_ne_bot (solutionSet C f_)) hf.isProper.ne_bot
    (x₀ := x₀) (by simp [erealIndicator_of_mem hx₀A]) hfx₀ hfcont
  rw [add_comm (erealIndicator (solutionSet C f_)) f, add_comm {p : WeakDual ℝ X × ℝ |
    fenchelConjugate (weakDualPairing ℝ X).flip
      (erealIndicator (solutionSet C f_)) p.1 ≤ (p.2 : EReal)}, hK_eq] at hsum_eq
  refine ⟨hsum_eq.symm, ?_⟩
  rw [← hsum_eq]
  exact isClosed_epigraph_fenchelConjugate_weakDual _

/-- Corollary 1 (`\label{corol1}`, part 1): under `A ∩ dom f ≠ ∅`, `f x ≥ s` on `A` if and only if
`(0, -s) ∈ closure (epi f^\star + charCone C f_)`. -/
theorem corol1 {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hf_ : ∀ i, IsLscConvexProper (f_ i))
    (hf : IsLscConvexProper f) (hdom : ∃ x₀ ∈ solutionSet C f_, f x₀ ≠ ⊤) (s : ℝ) :
    (∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x) ↔
      ((0 : WeakDual ℝ X), -s) ∈ closure ({p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_) := by
  have h0 := thm1 hCcl hCc hf_ hf hdom 0 s
  have hLHS : (∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x - (((0 : WeakDual ℝ X) x : ℝ) : EReal)) ↔
      (∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x) := by
    refine forall₂_congr fun x _ ↦ ?_
    rw [show (0 : WeakDual ℝ X) x = 0 from rfl, EReal.coe_zero, sub_zero]
  exact hLHS.symm.trans h0

/-- Corollary 1 (`\label{corol1}`, part 2): when `\sigma` is Farkas–Minkowski and `f` is finite and
continuous at some point of `A`, `f x ≥ s` on `A` if and only if
`(0, -s) ∈ epi f^\star + charCone C f_`. -/
theorem corol1_of_farkasMinkowski {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hFM : IsFarkasMinkowski C f_) (hCcl : IsClosed C) (hCc : Convex ℝ C)
    (hf_ : ∀ i, IsLscConvexProper (f_ i)) (hf : IsLscConvexProper f)
    (hcont : ∃ x₀ ∈ solutionSet C f_, f x₀ ≠ ⊤ ∧ ContinuousAt f x₀) (s : ℝ) :
    (∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x) ↔
      ((0 : WeakDual ℝ X), -s) ∈ {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_ := by
  obtain ⟨x₀, hx₀A, hfx₀, hfcont⟩ := hcont
  have h := corol1 hCcl hCc hf_ hf ⟨x₀, hx₀A, hfx₀⟩ s
  rwa [(lemma4 hFM hCcl hCc hf_ hf ⟨x₀, hx₀A, hfx₀, hfcont⟩).2.closure_eq] at h

/-- Theorem 2 / Non-asymptotic stable reverse Farkas Lemma: assuming `I` is
nonempty, `A ∩ dom f ≠ ∅`, and `epi f^\star + charCone C f_` is weak-$*$ × `ℝ` closed, the
linearly perturbed reverse convex inequality, dual KKT decomposition, and finite-multiplier
Lagrangian bound are equivalent. -/
theorem thm1b [Nonempty I] {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hf_ : ∀ i, IsLscConvexProper (f_ i))
    (hf : IsLscConvexProper f) (hdom : ∃ x₀ ∈ solutionSet C f_, f x₀ ≠ ⊤)
    (hcl : IsClosed ({p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_))
    (xStar : WeakDual ℝ X) (s : ℝ) :
    List.TFAE [
      ∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x - (xStar x : EReal),
      ∃ J : Finset I, J.Nonempty ∧ ∃ (lam : I → ℝ) (u_ : I → WeakDual ℝ X)
        (u v : WeakDual ℝ X),
        (∀ j ∈ J, 0 ≤ lam j ∧
          fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (u_ j) ≠ ⊤) ∧
        fenchelConjugate (weakDualPairing ℝ X).flip f u ≠ ⊤ ∧
        v ∈ barrierCone (weakDualPairing ℝ X).flip C ∧
        xStar = u + v + ∑ j ∈ J, lam j • u_ j ∧
        fenchelConjugate (weakDualPairing ℝ X).flip f u +
          fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) v +
          ∑ j ∈ J, (lam j : EReal) *
            fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (u_ j) ≤ ((-s : ℝ) : EReal),
      ∃ J : Finset I, J.Nonempty ∧ ∃ (lam : I → ℝ),
        (∀ j ∈ J, 0 ≤ lam j) ∧
        ∀ x ∈ C, (s : EReal) ≤ f x - (xStar x : EReal) + ∑ j ∈ J, (lam j : EReal) * f_ j x
    ] := by
  tfae_have 1 → 2 := by
    intro h1
    have hmem : (xStar, -s) ∈ {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_ := by
      rw [← hcl.closure_eq]
      exact (thm1 hCcl hCc hf_ hf hdom xStar s).1 h1
    rw [charCone_eq_add, Set.mem_add] at hmem
    rcases hmem with ⟨⟨u, r⟩, hur, w, hw, hsum_pt⟩
    rw [Set.mem_add] at hw
    rcases hw with ⟨⟨v, p⟩, hvp, qsum, hqsum, rfl⟩
    rw [pointedCone_hull_epiUnion_eq hf_, mem_ofPred_eq] at hqsum
    rcases hqsum with ⟨J, hJ, lam, q, hq, rfl⟩
    let u_ : I → WeakDual ℝ X := fun j ↦ (q j).1
    have hu_top : fenchelConjugate (weakDualPairing ℝ X).flip f u ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top r) hur
    have hv_barr : v ∈ barrierCone (weakDualPairing ℝ X).flip C := by
      rw [mem_barrierCone_iff]
      exact ne_top_of_le_ne_top (EReal.coe_ne_top p) hvp
    have hfst : xStar = u + v + ∑ j ∈ J, lam j • u_ j := by
      have h1 := congrArg Prod.fst hsum_pt
      dsimp only [Prod.fst_add] at h1
      rw [Prod.fst_sum] at h1
      simpa only [u_, Prod.smul_fst, add_assoc] using h1.symm
    have hsnd : -s = r + p + ∑ j ∈ J, lam j * (q j).2 := by
      have h2 := congrArg Prod.snd hsum_pt
      dsimp only [Prod.snd_add] at h2
      rw [Prod.snd_sum] at h2
      simpa only [Prod.smul_snd, smul_eq_mul, add_assoc] using h2.symm
    have hsum_le : fenchelConjugate (weakDualPairing ℝ X).flip f u +
        fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) v +
        ∑ j ∈ J, (lam j : EReal) * fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (u_ j) ≤
          ((-s : ℝ) : EReal) := by
      have hterm : ∑ j ∈ J, (lam j : EReal) *
          fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (u_ j) ≤
          ∑ j ∈ J, ((lam j * (q j).2 : ℝ) : EReal) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [EReal.coe_mul]
        exact mul_le_mul_of_nonneg_left (hq j hj).2 (EReal.coe_nonneg.2 (hq j hj).1)
      rw [finset_sum_coe_ereal] at hterm
      calc
        fenchelConjugate (weakDualPairing ℝ X).flip f u +
            fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) v +
            ∑ j ∈ J, (lam j : EReal) *
              fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (u_ j)
            ≤ ((r : EReal) + (p : EReal)) + ((∑ j ∈ J, lam j * (q j).2 : ℝ) : EReal) :=
              add_le_add (add_le_add hur hvp) hterm
        _ = ((-s : ℝ) : EReal) := by
              rw [← EReal.coe_add, ← EReal.coe_add, ← hsnd]
    exact ⟨J, hJ, lam, u_, u, v,
      fun j hj ↦ ⟨(hq j hj).1, ne_top_of_le_ne_top (EReal.coe_ne_top (q j).2) (hq j hj).2⟩,
      hu_top, hv_barr, hfst, hsum_le⟩
  tfae_have 2 → 3 := by
    rintro ⟨J, hJ, lam, u_, u, v, hlam, hu, hv, hxStar, hineq⟩
    refine ⟨J, hJ, lam, fun j hj ↦ (hlam j hj).1, fun x hxC ↦ ?_⟩
    have hmul_ne_bot : ∀ j ∈ J, (lam j : EReal) * f_ j x ≠ ⊥ := fun j hj ↦
      (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr ((hf_ j).isProper.ne_bot x),
        .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 (hlam j hj).1)⟩
    rcases eq_or_ne (f x) ⊤ with hfx_top | hfx_top
    · rw [hfx_top, EReal.top_sub_coe,
        EReal.top_add_of_ne_bot (finset_sum_ereal_ne_bot J _ hmul_ne_bot)]
      exact le_top
    by_cases hJtop : ∃ j ∈ J, 0 < lam j ∧ f_ j x = ⊤
    · obtain ⟨j₀, hj₀, hlam_pos, hfj_top⟩ := hJtop
      have hsum_top : ∑ j ∈ J, (lam j : EReal) * f_ j x = ⊤ :=
        finset_sum_ereal_eq_top_of_mem J _ hmul_ne_bot hj₀
          (by rw [hfj_top, EReal.coe_mul_top_of_pos hlam_pos])
      have hfx_sub_bot : f x - (xStar x : EReal) ≠ ⊥ := by
        rw [← EReal.coe_toReal hfx_top (hf.isProper.ne_bot x), ← EReal.coe_sub]
        exact EReal.coe_ne_bot _
      rw [hsum_top, EReal.add_top_of_ne_bot hfx_sub_bot]
      exact le_top
    push Not at hJtop
    let a : I → ℝ := fun j ↦ if lam j = 0 then 0 else lam j * (f_ j x).toReal
    let b : I → ℝ := fun j ↦
      lam j * (fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (u_ j)).toReal
    have ha_eq : ∀ j ∈ J, (lam j : EReal) * f_ j x = (a j : EReal) := by
      intro j hj
      rcases eq_or_lt_of_le (hlam j hj).1 with hj0 | hjpos
      · simp [a, ← hj0]
      · have hfj_top : f_ j x ≠ ⊤ := hJtop j hj hjpos
        simp only [a, hjpos.ne', ↓reduceIte, EReal.coe_mul,
          EReal.coe_toReal hfj_top ((hf_ j).isProper.ne_bot x)]
    have hb_eq : ∀ j ∈ J,
        (lam j : EReal) * fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (u_ j) =
          (b j : EReal) := by
      intro j hj
      have hj_bot : fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (u_ j) ≠ ⊥ :=
        (hf_ j).isProper.fenchelConjugate_ne_bot _ (u_ j)
      simp only [b, EReal.coe_mul, EReal.coe_toReal (hlam j hj).2 hj_bot]
    have hlam_bound : ∀ j ∈ J, lam j * u_ j x ≤ a j + b j := by
      intro j hj
      rcases eq_or_lt_of_le (hlam j hj).1 with hj0 | hjpos
      · simp [a, b, ← hj0]
      · have hfj_top : f_ j x ≠ ⊤ := hJtop j hj hjpos
        have hfy := le_toReal_add_toReal_fenchelConjugate (weakDualPairing ℝ X).flip hfj_top
          (hlam j hj).2 (x := x) (y := u_ j)
        rw [weakDualPairing_flip_apply] at hfy
        have hmul := mul_le_mul_of_nonneg_left hfy hjpos.le
        simpa only [a, b, hjpos.ne', ↓reduceIte, mul_add] using hmul
    have hu_bound : u x ≤ (f x).toReal +
        (fenchelConjugate (weakDualPairing ℝ X).flip f u).toReal := by
      have hfy := le_toReal_add_toReal_fenchelConjugate (weakDualPairing ℝ X).flip hfx_top hu
        (x := x) (y := u)
      simpa only [weakDualPairing_flip_apply] using hfy
    have hv_bound :
        v x ≤ (fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) v).toReal := by
      rw [mem_barrierCone_iff] at hv
      have hfy := le_toReal_add_toReal_fenchelConjugate (weakDualPairing ℝ X).flip
        (f := erealIndicator C) (x := x) (y := v)
        (by simp [erealIndicator_of_mem hxC]) hv
      simpa only [weakDualPairing_flip_apply, erealIndicator_of_mem hxC, EReal.toReal_zero,
        zero_add] using hfy
    have hineq_real : (fenchelConjugate (weakDualPairing ℝ X).flip f u).toReal +
        (fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) v).toReal +
        ∑ j ∈ J, b j ≤ -s := by
      have hu_bot := hf.isProper.fenchelConjugate_ne_bot (weakDualPairing ℝ X).flip u
      have hv_bot := (isProper_erealIndicator_iff.2 ⟨x, hxC⟩).fenchelConjugate_ne_bot
        (weakDualPairing ℝ X).flip v
      have hv_top : fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) v ≠ ⊤ :=
        mem_barrierCone_iff.1 hv
      have hsum_b : (∑ j ∈ J, (lam j : EReal) *
          fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (u_ j)) =
          ((∑ j ∈ J, b j : ℝ) : EReal) := by
        rw [Finset.sum_congr rfl hb_eq, finset_sum_coe_ereal]
      rw [← EReal.coe_toReal hu hu_bot, ← EReal.coe_toReal hv_top hv_bot, hsum_b,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
      exact hineq
    have hxStar_eval : xStar x = u x + v x + ∑ j ∈ J, lam j * u_ j x := by
      have hx_eq := congrArg (fun φ : WeakDual ℝ X ↦ weakDualPairing ℝ X φ x) hxStar
      simpa only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, weakDualPairing_apply] using hx_eq
    have hsum_lam : ∑ j ∈ J, lam j * u_ j x ≤ ∑ j ∈ J, a j + ∑ j ∈ J, b j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hlam_bound
    have hreal : s ≤ (f x).toReal - xStar x + ∑ j ∈ J, a j := by linarith
    rw [Finset.sum_congr rfl ha_eq, finset_sum_coe_ereal,
      ← EReal.coe_toReal hfx_top (hf.isProper.ne_bot x), ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact hreal
  tfae_have 3 → 1 := by
    rintro ⟨J, -, lam, hlam, hineq⟩ x hxA
    have hxC : x ∈ C := (mem_solutionSet_iff.1 hxA).1
    have hxB : ∀ i : I, f_ i x ≤ 0 := (mem_solutionSet_iff.1 hxA).2
    have hsum_nonpos : ∑ j ∈ J, (lam j : EReal) * f_ j x ≤ 0 := by
      calc
        ∑ j ∈ J, (lam j : EReal) * f_ j x ≤ ∑ _j ∈ J, (0 : EReal) :=
          Finset.sum_le_sum fun j hj ↦
            EReal.mul_nonpos_iff.2 (.inl ⟨EReal.coe_nonneg.2 (hlam j hj), hxB j⟩)
        _ = 0 := Finset.sum_const_zero
    calc
      (s : EReal) ≤ f x - (xStar x : EReal) + ∑ j ∈ J, (lam j : EReal) * f_ j x := hineq x hxC
      _ ≤ f x - (xStar x : EReal) + 0 := add_le_add le_rfl hsum_nonpos
      _ = f x - (xStar x : EReal) := add_zero _
  tfae_finish

/-- Corollary 2: unperturbed non-asymptotic reverse Farkas lemma when `I` is
nonempty, `A ∩ dom f ≠ ∅`, and `epi f^\star + charCone C f_` is weak-$*$ × `ℝ` closed. -/
theorem corol0 [Nonempty I] {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hCcl : IsClosed C) (hCc : Convex ℝ C) (hf_ : ∀ i, IsLscConvexProper (f_ i))
    (hf : IsLscConvexProper f) (hdom : ∃ x₀ ∈ solutionSet C f_, f x₀ ≠ ⊤)
    (hcl : IsClosed ({p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_))
    (s : ℝ) :
    List.TFAE [
      ∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x,
      ((0 : WeakDual ℝ X), -s) ∈ {p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_,
      ∃ J : Finset I, J.Nonempty ∧ ∃ (lam : I → ℝ) (u_ : I → WeakDual ℝ X)
        (u v : WeakDual ℝ X),
        (∀ j ∈ J, 0 ≤ lam j ∧
          fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (u_ j) ≠ ⊤) ∧
        fenchelConjugate (weakDualPairing ℝ X).flip f u ≠ ⊤ ∧
        v ∈ barrierCone (weakDualPairing ℝ X).flip C ∧
        u + v + ∑ j ∈ J, lam j • u_ j = 0 ∧
        fenchelConjugate (weakDualPairing ℝ X).flip f u +
          fenchelConjugate (weakDualPairing ℝ X).flip (erealIndicator C) v +
          ∑ j ∈ J, (lam j : EReal) *
            fenchelConjugate (weakDualPairing ℝ X).flip (f_ j) (u_ j) ≤ ((-s : ℝ) : EReal),
      ∃ J : Finset I, J.Nonempty ∧ ∃ (lam : I → ℝ),
        (∀ j ∈ J, 0 ≤ lam j) ∧
        ∀ x ∈ C, (s : EReal) ≤ f x + ∑ j ∈ J, (lam j : EReal) * f_ j x
    ] := by
  have htfae := thm1b hCcl hCc hf_ hf hdom hcl 0 s
  have h10 : (∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x) ↔
      ∀ x ∈ solutionSet C f_, (s : EReal) ≤ f x - (((0 : WeakDual ℝ X) x : ℝ) : EReal) := by
    refine forall₂_congr fun x _ ↦ ?_
    rw [show (0 : WeakDual ℝ X) x = 0 from rfl, EReal.coe_zero, sub_zero]
  tfae_have 1 ↔ 2 := by
    rw [← hcl.closure_eq]
    exact corol1 hCcl hCc hf_ hf hdom s
  tfae_have 1 ↔ 3 := by
    refine h10.trans ((htfae.out 1 2).trans ?_)
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ exists₄_congr fun _ _ _ _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_left fun _ ↦ eq_comm
  tfae_have 1 ↔ 4 := by
    refine h10.trans ((htfae.out 1 3).trans ?_)
    refine exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
    rw [show (0 : WeakDual ℝ X) x = 0 from rfl, EReal.coe_zero, sub_zero]
  tfae_finish

end NonasymptoticReverseFarkas

section Remark3

/-- Remark 3: if `\sigma` is Farkas–Minkowski and `epi f^\star + closure K` is
weak-$*$ × `ℝ` closed, then `epi f^\star + K` is weak-$*$ × `ℝ` closed. -/
theorem rem3 {I X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {C : Set X} {f_ : I → X → EReal} {f : X → EReal}
    (hFM : IsFarkasMinkowski C f_)
    (hcl : IsClosed ({p : WeakDual ℝ X × ℝ |
        fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} +
      closure (charCone C f_))) :
    IsClosed ({p : WeakDual ℝ X × ℝ |
      fenchelConjugate (weakDualPairing ℝ X).flip f p.1 ≤ (p.2 : EReal)} + charCone C f_) := by
  rwa [(isFarkasMinkowski_iff.1 hFM).2.closure_eq] at hcl

end Remark3

end Papers.arxiv_2305_18749

end
end
