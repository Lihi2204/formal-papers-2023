module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00246.DifferenceInterior

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate-Disjoint Pair Matchings and Conditional Cramér Step

Develops the deterministic greedy degree-filtered pair matchings and the conditional Cramér
exponential tail bound on coordinate-disjoint pair trees for Theorem `\label{y48}` in the
subcritical regime `1 / 2 < H.simDim < 1` (`arXiv:2305.00246`).

## Main declarations

- `Papers.arxiv_2305_00246.HasDisjointPairMatching`, `hasDisjointPairMatching_def`,
  `hasDisjointPairMatching_mono_set`, `hasDisjointPairMatching_shift`,
  `hasDisjointPairMatching_prefix_invariant`, `measurableSet_hasDisjointPairMatching_comp`,
  `measurableSet_forall_Icc_disjointPairMatching`: existence, stability, prefix invariance, and
  interval measurability of coordinate-disjoint subsets of `landingPairBranchSet`.
- `Papers.arxiv_2305_00246.exists_pairMatching_cramer_params`: yields step parameters
  `(ε, η, r)` with `0 < ε`, `0 < η`, `ε + η < epsMain D a`, `1 ≤ r` satisfying the conditional
  Cramér doubling inequality for `HasDisjointPairMatching`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2305_00246

/-! ### Part 1: Deterministic bipartite matchings, degree-filtered edges, and expectation -/

section GreedyPairMatching

private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (hnn : ∀ x, 0 ≤ f x) {B : ℝ}
    (hB : ∀ x, f x ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hnn x)]; exact hB x)

private lemma measurable_degCount_comp {L : ℕ} (H : RandomIFS L) (a diam : ℝ) (m : ℕ)
    {α : Type*} [MeasurableSpace α] {g : α → SampleSpace L} (hg : Measurable g)
    {f : α → ℝ} (hf : Measurable f) :
    Measurable fun u ↦ (degCount H a diam (g u) m (f u) : ℝ) := by
  classical
  rw [show (fun u ↦ (degCount H a diam (g u) m (f u) : ℝ)) = fun u ↦
      ∑ w : Fin m → Fin L,
        if f u ≤ H.TWord (g u) (List.ofFn w) ∧
          H.TWord (g u) (List.ofFn w) ≤ f u + a ^ m * diam then (1 : ℝ) else 0 by
    ext u; rw [degCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h1 : f u ≤ H.TWord (g u) (List.ofFn w) ∧
        H.TWord (g u) (List.ofFn w) ≤ f u + a ^ m * diam
    · have h1' : H.TWord (g u) (List.ofFn w) ∈ Icc (f u) (f u + a ^ m * diam) := h1
      simp only [h1, h1', ↓reduceIte, Nat.cast_one, and_self]
    · have h1' : H.TWord (g u) (List.ofFn w) ∉ Icc (f u) (f u + a ^ m * diam) := h1
      simp only [h1, h1', ↓reduceIte, Nat.cast_zero]]
  exact Finset.measurable_sum _ fun w _ ↦ Measurable.ite
    ((measurableSet_le hf ((H.measurable_TWord _).comp hg)).inter
      (measurableSet_le ((H.measurable_TWord _).comp hg) (hf.add measurable_const)))
    measurable_const measurable_const

private lemma measurable_finsetFun {α ι : Type*} [MeasurableSpace α] [Finite ι]
    (S : α → Finset ι) (hS : ∀ e : ι, MeasurableSet {a : α | e ∈ S a}) (g : Finset ι → ℝ) :
    Measurable fun a ↦ g (S a) := by
  have _ := Fintype.ofFinite ι
  classical
  rw [show (fun a ↦ g (S a)) = fun a ↦
      ∑ F ∈ (Finset.univ : Finset ι).powerset, if S a = F then g F else 0 by
    ext a
    rw [Finset.sum_eq_single (S a)
      (fun F _ hne ↦ by split_ifs with h <;> first | exact absurd h.symm hne | rfl)
      (fun hnot ↦ False.elim (hnot (Finset.mem_powerset.2 (Finset.subset_univ _))))]
    split_ifs <;> first | rfl | contradiction]
  refine Finset.measurable_sum _ fun F _ ↦ Measurable.ite ?_ measurable_const measurable_const
  rw [show {a : α | S a = F} =
      (⋂ e ∈ F, {a | e ∈ S a}) ∩ (⋂ e ∈ (Finset.univ \ F), {a | e ∈ S a}ᶜ) by
    ext a; simp only [mem_inter_iff, mem_iInter, mem_compl_iff, Finset.mem_sdiff, Finset.mem_univ,
      true_and, mem_ofPred_eq, Finset.ext_iff]
    exact ⟨fun h ↦ ⟨fun e he ↦ (h e).2 he, fun e he hmem ↦ he ((h e).1 hmem)⟩,
      fun ⟨h1, h2⟩ e ↦ ⟨fun hmem ↦ by_contra fun hnot ↦ h2 e hnot hmem, h1 e⟩⟩]
  exact (MeasurableSet.biInter (Finset.countable_toSet F) fun e _ ↦ hS e).inter
    (MeasurableSet.biInter (Finset.countable_toSet _) fun e _ ↦ (hS e).compl)

private noncomputable def leftFiber {α β : Type*} (E : Finset (α × β)) (a : α) : Finset (α × β) :=
  @Finset.filter _ (fun e ↦ e.1 = a) (fun _ ↦ Classical.propDecidable _) E

private noncomputable def rightFiber {α β : Type*} (E : Finset (α × β)) (b : β) : Finset (α × β) :=
  @Finset.filter _ (fun e ↦ e.2 = b) (fun _ ↦ Classical.propDecidable _) E

private lemma mem_leftFiber {α β : Type*} {E : Finset (α × β)} {a : α} {e : α × β} :
    e ∈ leftFiber E a ↔ e ∈ E ∧ e.1 = a :=
  @Finset.mem_filter (α × β) (fun e ↦ e.1 = a) (fun _ ↦ Classical.propDecidable _) E e

private lemma mem_rightFiber {α β : Type*} {E : Finset (α × β)} {b : β} {e : α × β} :
    e ∈ rightFiber E b ↔ e ∈ E ∧ e.2 = b :=
  @Finset.mem_filter (α × β) (fun e ↦ e.2 = b) (fun _ ↦ Classical.propDecidable _) E e

private noncomputable def greedyDisjointMatching {α β : Type*} (E : Finset (α × β)) (K : ℕ) :
    Finset (α × β) :=
  @dite _ (1 ≤ K ∧ (∀ a : α, (leftFiber E a).card ≤ K) ∧
      (∀ b : β, (rightFiber E b).card ≤ K)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (@exists_greedy_bipartite_matching α β
      (Classical.decEq α) (Classical.decEq β) E K h.1
      (fun a ↦ by
        have hsub : @Finset.filter (α × β) (fun e ↦ e.1 = a)
            (fun e ↦ Classical.decEq α e.1 a) E = leftFiber E a := by
          unfold leftFiber; congr 1
        simpa only [hsub] using h.2.1 a)
      (fun b ↦ by
        have hsub : @Finset.filter (α × β) (fun e ↦ e.2 = b)
            (fun e ↦ Classical.decEq β e.2 b) E = rightFiber E b := by
          unfold rightFiber; congr 1
        simpa only [hsub] using h.2.2 b)))
    (fun _ ↦ ∅)

private lemma greedyDisjointMatching_spec {α β : Type*} (E : Finset (α × β)) {K : ℕ} (hK : 1 ≤ K)
    (hleft : ∀ a : α, (leftFiber E a).card ≤ K) (hright : ∀ b : β, (rightFiber E b).card ≤ K) :
    greedyDisjointMatching E K ⊆ E ∧
      (∀ e₁ ∈ greedyDisjointMatching E K, ∀ e₂ ∈ greedyDisjointMatching E K,
        e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      E.card ≤ 2 * K * (greedyDisjointMatching E K).card := by
  dsimp only [greedyDisjointMatching]
  rw [dite_eq_left ⟨hK, hleft, hright⟩]
  exact Classical.choose_spec (@exists_greedy_bipartite_matching α β
    (Classical.decEq α) (Classical.decEq β) E K hK
    (fun a ↦ by
      have hsub : @Finset.filter (α × β) (fun e ↦ e.1 = a)
          (fun e ↦ Classical.decEq α e.1 a) E = leftFiber E a := by
        unfold leftFiber; congr 1
      simpa only [hsub] using hleft a)
    (fun b ↦ by
      have hsub : @Finset.filter (α × β) (fun e ↦ e.2 = b)
          (fun e ↦ Classical.decEq β e.2 b) E = rightFiber E b := by
        unfold rightFiber; congr 1
      simpa only [hsub] using hright b))

private lemma card_disjoint_pair_le {α β : Type*} [Fintype α] {M : Finset (α × β)}
    (hdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) :
    M.card ≤ Fintype.card α := by
  rw [← Finset.card_univ]
  exact Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _)
    fun e₁ he₁ e₂ he₂ heq ↦ by_contra fun hne ↦ (hdisj e₁ he₁ e₂ he₂ hne).1 heq

private lemma pairBranch_fiber_left_card_le {L M : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (t : Fin M → ℝ) {θ : Fin M → ℝ} (hθ : ∀ i, 0 < θ i) (hM : 0 < M)
    {δ : ℝ} (p : SampleSpace L × SampleSpace L) (m : ℕ) (x : ℝ)
    (E : Finset ((Fin m → Fin L) × (Fin m → Fin L)))
    (hE : ∀ e ∈ E, pairIterInvMap H a p (List.ofFn e.1) (List.ofFn e.2) x ∈ typeSpace a t θ δ)
    (w₁ : Fin m → Fin L) :
    (leftFiber E w₁).card ≤ degCount H a (tildeBeta a t θ - tildeAlpha a t θ) p.2 m
      (H.TWord p.1 (List.ofFn w₁) - x + a ^ m * tildeAlpha a t θ) := by
  classical
  have ham_pos : 0 < a ^ m := pow_pos ha0 m
  rw [degCount_def]
  refine Finset.card_le_card_of_injOn Prod.snd (fun e he ↦ ?_) fun e₁ he₁ e₂ he₂ heq ↦ ?_
  · obtain ⟨heE, he1⟩ := mem_leftFiber.1 he; subst he1
    have hmem := preTypeSpace_subset_Ioo_tilde hM ha0 ha1 t hθ
      (typeSpace_subset_preTypeSpace a t θ δ (hE e heE))
    rw [pairIterInvMap_def, pairTWord_def, List.length_ofFn, mem_Ioo, lt_div_iff₀ ham_pos,
      div_lt_iff₀ ham_pos] at hmem
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc]
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · exact Prod.ext ((mem_leftFiber.1 he₁).2.trans (mem_leftFiber.1 he₂).2.symm) heq

private lemma pairBranch_fiber_right_card_le {L M : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (t : Fin M → ℝ) {θ : Fin M → ℝ} (hθ : ∀ i, 0 < θ i) (hM : 0 < M)
    {δ : ℝ} (p : SampleSpace L × SampleSpace L) (m : ℕ) (x : ℝ)
    (E : Finset ((Fin m → Fin L) × (Fin m → Fin L)))
    (hE : ∀ e ∈ E, pairIterInvMap H a p (List.ofFn e.1) (List.ofFn e.2) x ∈ typeSpace a t θ δ)
    (w₂ : Fin m → Fin L) :
    (rightFiber E w₂).card ≤ degCount H a (tildeBeta a t θ - tildeAlpha a t θ) p.1 m
      (H.TWord p.2 (List.ofFn w₂) + x - a ^ m * tildeBeta a t θ) := by
  classical
  have ham_pos : 0 < a ^ m := pow_pos ha0 m
  rw [degCount_def]
  refine Finset.card_le_card_of_injOn Prod.fst (fun e he ↦ ?_) fun e₁ he₁ e₂ he₂ heq ↦ ?_
  · obtain ⟨heE, he2⟩ := mem_rightFiber.1 he; subst he2
    have hmem := preTypeSpace_subset_Ioo_tilde hM ha0 ha1 t hθ
      (typeSpace_subset_preTypeSpace a t θ δ (hE e heE))
    rw [pairIterInvMap_def, pairTWord_def, List.length_ofFn, mem_Ioo, lt_div_iff₀ ham_pos,
      div_lt_iff₀ ham_pos] at hmem
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc]
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · exact Prod.ext heq ((mem_rightFiber.1 he₁).2.trans (mem_rightFiber.1 he₂).2.symm)

private noncomputable def filteredPairEdges {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (T : Set ℝ) (m : ℕ) (x : ℝ) (W : Set ℝ)
    (α0 β0 : ℝ) (K : ℕ) : Finset ((Fin m → Fin L) × (Fin m → Fin L)) :=
  (survivingPairBranchSet H a p T m x W).filter fun e ↦
    degCount H a (β0 - α0) p.2 m (H.TWord p.1 (List.ofFn e.1) - x + a ^ m * α0) ≤ K ∧
    degCount H a (β0 - α0) p.1 m (H.TWord p.2 (List.ofFn e.2) + x - a ^ m * β0) ≤ K

private noncomputable def pairGreedyEdges {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (T : Set ℝ) (m : ℕ) (x : ℝ) (W : Set ℝ)
    (α0 β0 : ℝ) (K : ℕ) : Finset ((Fin m → Fin L) × (Fin m → Fin L)) :=
  greedyDisjointMatching (filteredPairEdges H a p T m x W α0 β0 K) K

private lemma filteredPairEdges_fiber_card_le {L M : ℕ} (H : RandomIFS L) (hM : 0 < M) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (t θ : Fin M → ℝ) (hθ : ∀ i, 0 < θ i) {δ : ℝ} (T : Set ℝ)
    (m : ℕ) (x : ℝ) (p : SampleSpace L × SampleSpace L) (K : ℕ) :
    (∀ w₁ : Fin m → Fin L, (leftFiber (filteredPairEdges H a p T m x (typeSpace a t θ δ)
      (tildeAlpha a t θ) (tildeBeta a t θ) K) w₁).card ≤ K) ∧
    (∀ w₂ : Fin m → Fin L, (rightFiber (filteredPairEdges H a p T m x (typeSpace a t θ δ)
      (tildeAlpha a t θ) (tildeBeta a t θ) K) w₂).card ≤ K) := by
  classical
  let E_K := filteredPairEdges H a p T m x (typeSpace a t θ δ)
    (tildeAlpha a t θ) (tildeBeta a t θ) K
  refine ⟨fun w₁ ↦ ?_, fun w₂ ↦ ?_⟩
  · by_cases hne : (leftFiber E_K w₁).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne; obtain ⟨he₀_K, he₀_1⟩ := mem_leftFiber.1 he₀
      have hdeg := (Finset.mem_filter.1 he₀_K).2.1; rw [he₀_1] at hdeg
      exact (pairBranch_fiber_left_card_le H ha0 ha1 t hθ hM p m x E_K
        (fun e he ↦ (mem_survivingPairBranchSet.1 (Finset.filter_subset _ _ he)).2) w₁).trans
        hdeg
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _
  · by_cases hne : (rightFiber E_K w₂).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne; obtain ⟨he₀_K, he₀_2⟩ := mem_rightFiber.1 he₀
      have hdeg := (Finset.mem_filter.1 he₀_K).2.2; rw [he₀_2] at hdeg
      exact (pairBranch_fiber_right_card_le H ha0 ha1 t hθ hM p m x E_K
        (fun e he ↦ (mem_survivingPairBranchSet.1 (Finset.filter_subset _ _ he)).2) w₂).trans
        hdeg
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _

private lemma measurableSet_mem_filteredPairEdges {L : ℕ} (H : RandomIFS L) (a : ℝ)
    {T : Set ℝ} (hT : MeasurableSet T) (m : ℕ) {W : Set ℝ} (hW : MeasurableSet W)
    (α0 β0 : ℝ) (K : ℕ) (e : (Fin m → Fin L) × (Fin m → Fin L)) :
    MeasurableSet {q : (SampleSpace L × SampleSpace L) × ℝ |
      e ∈ filteredPairEdges H a q.1 T m q.2 W α0 β0 K} := by
  have h1 : MeasurableSet {q : (SampleSpace L × SampleSpace L) × ℝ |
      e ∈ survivingPairBranchSet H a q.1 T m q.2 W} := by
    rw [show {q : (SampleSpace L × SampleSpace L) × ℝ |
        e ∈ survivingPairBranchSet H a q.1 T m q.2 W} =
        (⋂ k : Fin m, ⋂ _ : 1 ≤ k.1, (fun q : (SampleSpace L × SampleSpace L) × ℝ ↦
          pairIterInvMap H a q.1 (wordPrefix e.1 k.1 k.2.le)
            (wordPrefix e.2 k.1 k.2.le) q.2) ⁻¹' T) ∩
        ((fun q : (SampleSpace L × SampleSpace L) × ℝ ↦
          pairIterInvMap H a q.1 (List.ofFn e.1) (List.ofFn e.2) q.2) ⁻¹' W) by
      ext q; simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_survivingPairBranchSet]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k hk ↦ h1 k.1 hk k.2, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun k hk1 hk2 ↦ h1 ⟨k, hk2⟩ hk1, h2⟩⟩]
    exact (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      hT.preimage (measurable_pairIterInvMap_prod H a _ _)).inter
      (hW.preimage (measurable_pairIterInvMap_prod H a _ _))
  have hm2 : Measurable fun q : (SampleSpace L × SampleSpace L) × ℝ ↦
      (degCount H a (β0 - α0) q.1.2 m
        (H.TWord q.1.1 (List.ofFn e.1) - q.2 + a ^ m * α0) : ℝ) :=
    measurable_degCount_comp H a (β0 - α0) m (measurable_snd.comp measurable_fst)
      ((((H.measurable_TWord (List.ofFn e.1)).comp (measurable_fst.comp measurable_fst)).sub
        measurable_snd).add measurable_const)
  have hm3 : Measurable fun q : (SampleSpace L × SampleSpace L) × ℝ ↦
      (degCount H a (β0 - α0) q.1.1 m
        (H.TWord q.1.2 (List.ofFn e.2) + q.2 - a ^ m * β0) : ℝ) :=
    measurable_degCount_comp H a (β0 - α0) m (measurable_fst.comp measurable_fst)
      ((((H.measurable_TWord (List.ofFn e.2)).comp (measurable_snd.comp measurable_fst)).add
        measurable_snd).sub measurable_const)
  rw [show {q : (SampleSpace L × SampleSpace L) × ℝ |
      e ∈ filteredPairEdges H a q.1 T m q.2 W α0 β0 K} =
      {q | e ∈ survivingPairBranchSet H a q.1 T m q.2 W} ∩
      ({q | (degCount H a (β0 - α0) q.1.2 m
        (H.TWord q.1.1 (List.ofFn e.1) - q.2 + a ^ m * α0) : ℝ) ≤ (K : ℝ)} ∩
      {q | (degCount H a (β0 - α0) q.1.1 m
        (H.TWord q.1.2 (List.ofFn e.2) + q.2 - a ^ m * β0) : ℝ) ≤ (K : ℝ)}) by
    ext q; simp only [filteredPairEdges, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq,
      Nat.cast_le]]
  exact h1.inter ((measurableSet_le hm2 measurable_const).inter
    (measurableSet_le hm3 measurable_const))

private lemma typeSpace_subset_of_le {M : ℕ} (hM : 0 < M) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin M → ℝ) {θ : Fin M → ℝ} (hθ : ∀ i, 0 < θ i) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hle : δ₁ ≤ δ₂) : typeSpace a t θ δ₂ ⊆ typeSpace a t θ δ₁ := fun _ hx ↦
  mem_typeSpace_of_abs_sub_le hM ha0 ha1 t hθ (δ := 0) hδ₁ (lt_of_lt_of_le hδ₁ hle)
    (by linarith) hx (by simp)

private lemma filteredPairEdges_sdiff_card_le {L M : ℕ} (H : RandomIFS L) (hM : 0 < M)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t θ : Fin M → ℝ) (hθ : ∀ i, 0 < θ i)
    (T : Set ℝ) {δ : ℝ} (r K_step q : ℕ) (hq : 2 ≤ q) (hK1 : 1 ≤ K_step)
    (p : SampleSpace L × SampleSpace L) (x : ℝ) :
    ((survivingPairBranchSet H a p T r x (typeSpace a t θ δ) \
        filteredPairEdges H a p T r x (typeSpace a t θ δ)
          (tildeAlpha a t θ) (tildeBeta a t θ) K_step).card : ℝ) ≤
      ∑ w₁ : Fin r → Fin L, (degCount H a (tildeBeta a t θ - tildeAlpha a t θ) p.2 r
        (H.TWord p.1 (List.ofFn w₁) - x + a ^ r * tildeAlpha a t θ) : ℝ) ^ q /
          (K_step : ℝ) ^ (q - 1) +
      ∑ w₂ : Fin r → Fin L, (degCount H a (tildeBeta a t θ - tildeAlpha a t θ) p.1 r
        (H.TWord p.2 (List.ofFn w₂) + x - a ^ r * tildeBeta a t θ) : ℝ) ^ q /
          (K_step : ℝ) ^ (q - 1) := by
  classical
  let α0 := tildeAlpha a t θ; let β0 := tildeBeta a t θ; let diam := β0 - α0
  let W := typeSpace a t θ δ
  let E := survivingPairBranchSet H a p T r x W
  let E_K := filteredPairEdges H a p T r x W α0 β0 K_step
  let d₁ (w₁ : Fin r → Fin L) : ℕ :=
    degCount H a diam p.2 r (H.TWord p.1 (List.ofFn w₁) - x + a ^ r * α0)
  let d₂ (w₂ : Fin r → Fin L) : ℕ :=
    degCount H a diam p.1 r (H.TWord p.2 (List.ofFn w₂) + x - a ^ r * β0)
  have hKpos : (0 : ℝ) < (K_step : ℝ) ^ (q - 1) := pow_pos (by exact_mod_cast hK1) _
  let S₁ := E.filter fun e ↦ K_step < d₁ e.1
  let S₂ := E.filter fun e ↦ K_step < d₂ e.2
  have hsub : E \ E_K ⊆ S₁ ∪ S₂ := fun e he ↦ by
    rw [Finset.mem_sdiff] at he
    have hnot : ¬ (d₁ e.1 ≤ K_step ∧ d₂ e.2 ≤ K_step) := fun h ↦
      he.2 (Finset.mem_filter.2 ⟨he.1, h⟩)
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he.1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he.1, h2⟩)
  have hS₁ : (S₁.card : ℝ) ≤ ∑ w₁, (d₁ w₁ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S₁) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _, Nat.cast_sum]
    refine Finset.sum_le_sum fun w₁ _ ↦ ?_
    by_cases hgt : K_step < d₁ w₁
    · have hc : (S₁.filter fun e ↦ e.1 = w₁).card ≤ d₁ w₁ := by
        have hsub1 : S₁.filter (fun e ↦ e.1 = w₁) ⊆ leftFiber E w₁ := by
          intro e he; obtain ⟨heS, rfl⟩ := Finset.mem_filter.1 he
          exact mem_leftFiber.2 ⟨(Finset.mem_filter.1 heS).1, rfl⟩
        exact (Finset.card_le_card hsub1).trans (pairBranch_fiber_left_card_le H ha0 ha1 t hθ hM
          p r x E (fun e he ↦ (mem_survivingPairBranchSet.1 he).2) w₁)
      have hKq : (K_step : ℝ) ^ (q - 1) ≤ (d₁ w₁ : ℝ) ^ (q - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg K_step) (by exact_mod_cast hgt.le) (q - 1)
      have hdpow : (d₁ w₁ : ℝ) ≤ (d₁ w₁ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) := by
        rw [le_div_iff₀ hKpos, show (d₁ w₁ : ℝ) ^ q = (d₁ w₁ : ℝ) * (d₁ w₁ : ℝ) ^ (q - 1)
          from by rw [← pow_succ', show q - 1 + 1 = q by omega]]
        exact mul_le_mul_of_nonneg_left hKq (Nat.cast_nonneg _)
      exact (Nat.cast_le (α := ℝ).2 hc).trans hdpow
    · have hempty : S₁.filter (fun e ↦ e.1 = w₁) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.2 fun e he ↦ hgt (by
          obtain ⟨heS, rfl⟩ := Finset.mem_filter.1 he; exact (Finset.mem_filter.1 heS).2)
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  have hS₂ : (S₂.card : ℝ) ≤ ∑ w₂, (d₂ w₂ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := S₂) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _, Nat.cast_sum]
    refine Finset.sum_le_sum fun w₂ _ ↦ ?_
    by_cases hgt : K_step < d₂ w₂
    · have hc : (S₂.filter fun e ↦ e.2 = w₂).card ≤ d₂ w₂ := by
        have hsub2 : S₂.filter (fun e ↦ e.2 = w₂) ⊆ rightFiber E w₂ := by
          intro e he; obtain ⟨heS, rfl⟩ := Finset.mem_filter.1 he
          exact mem_rightFiber.2 ⟨(Finset.mem_filter.1 heS).1, rfl⟩
        exact (Finset.card_le_card hsub2).trans (pairBranch_fiber_right_card_le H ha0 ha1 t hθ hM
          p r x E (fun e he ↦ (mem_survivingPairBranchSet.1 he).2) w₂)
      have hKq : (K_step : ℝ) ^ (q - 1) ≤ (d₂ w₂ : ℝ) ^ (q - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg K_step) (by exact_mod_cast hgt.le) (q - 1)
      have hdpow : (d₂ w₂ : ℝ) ≤ (d₂ w₂ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) := by
        rw [le_div_iff₀ hKpos, show (d₂ w₂ : ℝ) ^ q = (d₂ w₂ : ℝ) * (d₂ w₂ : ℝ) ^ (q - 1)
          from by rw [← pow_succ', show q - 1 + 1 = q by omega]]
        exact mul_le_mul_of_nonneg_left hKq (Nat.cast_nonneg _)
      exact (Nat.cast_le (α := ℝ).2 hc).trans hdpow
    · have hempty : S₂.filter (fun e ↦ e.2 = w₂) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.2 fun e he ↦ hgt (by
          obtain ⟨heS, rfl⟩ := Finset.mem_filter.1 he; exact (Finset.mem_filter.1 heS).2)
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  exact ((by exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)) :
    ((E \ E_K).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ)).trans (add_le_add hS₁ hS₂)

private lemma integrable_filteredPairEdges_sdiff {L : ℕ} (H : RandomIFS L)
    {a : ℝ} (T : Set ℝ) (hT : MeasurableSet T) {W : Set ℝ} (hW : MeasurableSet W)
    (α0 β0 : ℝ) (r K_step : ℕ) (x : ℝ) :
    Integrable (fun p : SampleSpace L × SampleSpace L ↦
      ((survivingPairBranchSet H a p T r x W \
        filteredPairEdges H a p T r x W α0 β0 K_step).card : ℝ))
      (H.probMeasure.prod H.probMeasure) := by
  refine integrable_of_nonneg_le (measurable_finsetFun
    (fun p ↦ survivingPairBranchSet H a p T r x W \ filteredPairEdges H a p T r x W α0 β0 K_step)
    (fun e ↦ ?_) fun S ↦ (S.card : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (B := (L ^ (2 * r) : ℝ))
    fun p ↦ by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans
        (survivingPairBranchCount_le_pow H a p T r x W)
  have hEp : MeasurableSet {p : SampleSpace L × SampleSpace L |
      e ∈ survivingPairBranchSet H a p T r x W} := by
    rw [show {p : SampleSpace L × SampleSpace L | e ∈ survivingPairBranchSet H a p T r x W} =
        (⋂ k : Fin r, ⋂ _ : 1 ≤ k.1, (fun q : SampleSpace L × SampleSpace L ↦
          pairIterInvMap H a q (wordPrefix e.1 k.1 k.2.le)
            (wordPrefix e.2 k.1 k.2.le) x) ⁻¹' T) ∩
        ((fun q : SampleSpace L × SampleSpace L ↦
          pairIterInvMap H a q (List.ofFn e.1) (List.ofFn e.2) x) ⁻¹' W) by
      ext p; simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_survivingPairBranchSet]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k hk ↦ h1 k.1 hk k.2, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun k hk1 hk2 ↦ h1 ⟨k, hk2⟩ hk1, h2⟩⟩]
    exact (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      hT.preimage ((measurable_pairIterInvMap_prod H a _ _).comp
        (measurable_id.prodMk (measurable_const (a := x))))).inter
      (hW.preimage ((measurable_pairIterInvMap_prod H a _ _).comp
        (measurable_id.prodMk (measurable_const (a := x)))))
  have hEKp := (measurableSet_mem_filteredPairEdges H a hT r hW α0 β0 K_step e).preimage
    (measurable_id.prodMk (measurable_const (a := x)))
  rw [show {p : SampleSpace L × SampleSpace L |
      e ∈ survivingPairBranchSet H a p T r x W \ filteredPairEdges H a p T r x W α0 β0 K_step} =
      {p : SampleSpace L × SampleSpace L | e ∈ survivingPairBranchSet H a p T r x W} \
      ((fun q : SampleSpace L × SampleSpace L ↦ (q, x)) ⁻¹'
        {q | e ∈ filteredPairEdges H a q.1 T r q.2 W α0 β0 K_step}) by
    ext p; simp only [Finset.mem_sdiff, Set.mem_sdiff, mem_preimage, mem_ofPred_eq]]
  exact hEp.diff hEKp

private lemma integral_filteredPairEdges_sdiff_le {L M : ℕ} (H : RandomIFS L) (hM : 0 < M)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t θ : Fin M → ℝ) (hθ : ∀ i, 0 < θ i)
    (T : Set ℝ) (hT : MeasurableSet T) {δ : ℝ} (hδ0 : 0 < δ)
    (r K_step q : ℕ) (hq : 2 ≤ q) (hK1 : 1 ≤ K_step)
    {Cq : ℝ} (hCq : ∀ (m : ℕ) (y : ℝ), ∫ ω, (degCount H a (tildeBeta a t θ - tildeAlpha a t θ) ω
      m y : ℝ) ^ q ∂H.probMeasure ≤ Cq) (x : ℝ) :
    ∫ p, (((survivingPairBranchSet H a p T r x (typeSpace a t θ δ) \
        filteredPairEdges H a p T r x (typeSpace a t θ δ)
          (tildeAlpha a t θ) (tildeBeta a t θ) K_step).card : ℝ))
        ∂(H.probMeasure.prod H.probMeasure) ≤
      2 * (L : ℝ) ^ r * Cq / (K_step : ℝ) ^ (q - 1) := by
  let α0 := tildeAlpha a t θ; let β0 := tildeBeta a t θ; let diam := β0 - α0
  let W := typeSpace a t θ δ
  have hW_meas := measurableSet_typeSpace hM ha0 ha1 t hθ hδ0
  let d₁ (p : SampleSpace L × SampleSpace L) (w₁ : Fin r → Fin L) : ℕ :=
    degCount H a diam p.2 r (H.TWord p.1 (List.ofFn w₁) - x + a ^ r * α0)
  let d₂ (p : SampleSpace L × SampleSpace L) (w₂ : Fin r → Fin L) : ℕ :=
    degCount H a diam p.1 r (H.TWord p.2 (List.ofFn w₂) + x - a ^ r * β0)
  have hKpos : (0 : ℝ) < (K_step : ℝ) ^ (q - 1) := pow_pos (by exact_mod_cast hK1) _
  have hsdiff_le : ∀ p, ((survivingPairBranchSet H a p T r x (typeSpace a t θ δ) \
      filteredPairEdges H a p T r x (typeSpace a t θ δ)
        (tildeAlpha a t θ) (tildeBeta a t θ) K_step).card : ℝ) ≤
      ∑ w₁ : Fin r → Fin L, (d₁ p w₁ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) +
      ∑ w₂ : Fin r → Fin L, (d₂ p w₂ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) := fun p ↦
    filteredPairEdges_sdiff_card_le H hM ha0 ha1 t θ hθ T r K_step q hq hK1 p x
  have hm_d1 : ∀ w₁, Measurable fun p : SampleSpace L × SampleSpace L ↦
      (d₁ p w₁ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) := fun w₁ ↦
    ((measurable_degCount_comp H a diam r measurable_snd
      (((H.measurable_TWord (List.ofFn w₁)).comp measurable_fst).sub measurable_const |>.add
        measurable_const)).pow_const q).div_const _
  have hm_d2 : ∀ w₂, Measurable fun p : SampleSpace L × SampleSpace L ↦
      (d₂ p w₂ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) := fun w₂ ↦
    ((measurable_degCount_comp H a diam r measurable_fst
      (((H.measurable_TWord (List.ofFn w₂)).comp measurable_snd).add measurable_const |>.sub
        measurable_const)).pow_const q).div_const _
  have hint_d1 : ∀ w₁, Integrable (fun p : SampleSpace L × SampleSpace L ↦
      (d₁ p w₁ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1)) (H.probMeasure.prod H.probMeasure) := fun w₁ ↦
    integrable_of_nonneg_le (hm_d1 w₁) (fun _ ↦ by positivity)
      (B := ((L : ℝ) ^ r) ^ q / (K_step : ℝ) ^ (q - 1)) fun p ↦
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast degCount_le_pow H a diam p.2 r _) q) (by positivity)
  have hint_d2 : ∀ w₂, Integrable (fun p : SampleSpace L × SampleSpace L ↦
      (d₂ p w₂ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1)) (H.probMeasure.prod H.probMeasure) := fun w₂ ↦
    integrable_of_nonneg_le (hm_d2 w₂) (fun _ ↦ by positivity)
      (B := ((L : ℝ) ^ r) ^ q / (K_step : ℝ) ^ (q - 1)) fun p ↦
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast degCount_le_pow H a diam p.1 r _) q) (by positivity)
  have hint_sdiff : Integrable (fun p ↦
      ((survivingPairBranchSet H a p T r x (typeSpace a t θ δ) \
        filteredPairEdges H a p T r x (typeSpace a t θ δ)
          (tildeAlpha a t θ) (tildeBeta a t θ) K_step).card : ℝ))
      (H.probMeasure.prod H.probMeasure) :=
    integrable_filteredPairEdges_sdiff H T hT hW_meas α0 β0 r K_step x
  have hint_d1_bound : ∀ w₁, ∫ p, (d₁ p w₁ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1)
      ∂(H.probMeasure.prod H.probMeasure) ≤ Cq / (K_step : ℝ) ^ (q - 1) := fun w₁ ↦ by
    have hint1 : Integrable (fun p : SampleSpace L × SampleSpace L ↦ (d₁ p w₁ : ℝ) ^ q)
        (H.probMeasure.prod H.probMeasure) :=
      integrable_of_nonneg_le ((measurable_degCount_comp H a diam r measurable_snd
        (((H.measurable_TWord (List.ofFn w₁)).comp measurable_fst).sub measurable_const |>.add
          measurable_const)).pow_const q) (fun _ ↦ by positivity)
        (B := ((L : ℝ) ^ r) ^ q) fun p ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast degCount_le_pow H a diam p.2 r _) q
    rw [integral_div, integral_prod (fun p ↦ (d₁ p w₁ : ℝ) ^ q) hint1]
    have h_inner : ∫ p₁, ∫ p₂, (d₁ (p₁, p₂) w₁ : ℝ) ^ q ∂H.probMeasure ∂H.probMeasure ≤ Cq :=
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦
        pow_nonneg (Nat.cast_nonneg _) _) (integrable_const Cq)
        (ae_of_all _ fun p₁ ↦ hCq r (H.TWord p₁ (List.ofFn w₁) - x + a ^ r * α0))).trans_eq
        (by simp)
    exact div_le_div_of_nonneg_right h_inner hKpos.le
  have hint_d2_bound : ∀ w₂, ∫ p, (d₂ p w₂ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1)
      ∂(H.probMeasure.prod H.probMeasure) ≤ Cq / (K_step : ℝ) ^ (q - 1) := fun w₂ ↦ by
    have hint2 : Integrable (fun p : SampleSpace L × SampleSpace L ↦ (d₂ p w₂ : ℝ) ^ q)
        (H.probMeasure.prod H.probMeasure) :=
      integrable_of_nonneg_le ((measurable_degCount_comp H a diam r measurable_fst
        (((H.measurable_TWord (List.ofFn w₂)).comp measurable_snd).add measurable_const |>.sub
          measurable_const)).pow_const q) (fun _ ↦ by positivity)
        (B := ((L : ℝ) ^ r) ^ q) fun p ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast degCount_le_pow H a diam p.1 r _) q
    rw [integral_div, integral_prod_symm (fun p ↦ (d₂ p w₂ : ℝ) ^ q) hint2]
    have h_inner : ∫ p₂, ∫ p₁, (d₂ (p₁, p₂) w₂ : ℝ) ^ q ∂H.probMeasure ∂H.probMeasure ≤ Cq :=
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦
        pow_nonneg (Nat.cast_nonneg _) _) (integrable_const Cq)
        (ae_of_all _ fun p₂ ↦ hCq r (H.TWord p₂ (List.ofFn w₂) + x - a ^ r * β0))).trans_eq
        (by simp)
    exact div_le_div_of_nonneg_right h_inner hKpos.le
  have hsum1 : Integrable (fun p ↦
      ∑ w₁ : Fin r → Fin L, (d₁ p w₁ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) +
      ∑ w₂ : Fin r → Fin L, (d₂ p w₂ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1))
      (H.probMeasure.prod H.probMeasure) :=
    (integrable_finsetSum _ fun w₁ _ ↦ hint_d1 w₁).add
      (integrable_finsetSum _ fun w₂ _ ↦ hint_d2 w₂)
  have h1 : ∫ p, (((survivingPairBranchSet H a p T r x (typeSpace a t θ δ) \
        filteredPairEdges H a p T r x (typeSpace a t θ δ)
          (tildeAlpha a t θ) (tildeBeta a t θ) K_step).card : ℝ))
      ∂(H.probMeasure.prod H.probMeasure) ≤
      ∫ p, (∑ w₁ : Fin r → Fin L, (d₁ p w₁ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) +
        ∑ w₂ : Fin r → Fin L, (d₂ p w₂ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1))
        ∂(H.probMeasure.prod H.probMeasure) :=
    integral_mono hint_sdiff hsum1 hsdiff_le
  have h2 : ∫ p, (∑ w₁ : Fin r → Fin L, (d₁ p w₁ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) +
        ∑ w₂ : Fin r → Fin L, (d₂ p w₂ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1))
        ∂(H.probMeasure.prod H.probMeasure) =
      ∑ w₁ : Fin r → Fin L,
        ∫ p, (d₁ p w₁ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) ∂(H.probMeasure.prod H.probMeasure) +
      ∑ w₂ : Fin r → Fin L,
        ∫ p, (d₂ p w₂ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) ∂(H.probMeasure.prod H.probMeasure) := by
    rw [integral_add (integrable_finsetSum _ fun w₁ _ ↦ hint_d1 w₁)
      (integrable_finsetSum _ fun w₂ _ ↦ hint_d2 w₂),
      integral_finsetSum _ fun w₁ _ ↦ hint_d1 w₁,
      integral_finsetSum _ fun w₂ _ ↦ hint_d2 w₂]
  have h3 : ∑ w₁ : Fin r → Fin L,
        ∫ p, (d₁ p w₁ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) ∂(H.probMeasure.prod H.probMeasure) +
      ∑ w₂ : Fin r → Fin L,
        ∫ p, (d₂ p w₂ : ℝ) ^ q / (K_step : ℝ) ^ (q - 1) ∂(H.probMeasure.prod H.probMeasure) ≤
      (L : ℝ) ^ r * (Cq / (K_step : ℝ) ^ (q - 1)) +
      (L : ℝ) ^ r * (Cq / (K_step : ℝ) ^ (q - 1)) :=
    add_le_add ((Finset.sum_le_sum fun w₁ _ ↦ hint_d1_bound w₁).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]))
      ((Finset.sum_le_sum fun w₂ _ ↦ hint_d2_bound w₂).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]))
  exact h1.trans (h2.trans_le (h3.trans_eq (by ring)))

private lemma integrable_filteredPairEdges_card {L : ℕ} (H : RandomIFS L)
    (a : ℝ) (T : Set ℝ) (hT : MeasurableSet T) {W : Set ℝ} (hW : MeasurableSet W)
    (α0 β0 : ℝ) (r K_step : ℕ) (z : ℝ) :
    Integrable (fun p : SampleSpace L × SampleSpace L ↦
      ((filteredPairEdges H a p T r z W α0 β0 K_step).card : ℝ))
      (H.probMeasure.prod H.probMeasure) := by
  refine integrable_of_nonneg_le
    (measurable_finsetFun (fun p ↦ filteredPairEdges H a p T r z W α0 β0 K_step)
      (fun e ↦ ?_) fun S ↦ (S.card : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) (B := (L ^ (2 * r) : ℝ)) fun p ↦ by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (survivingPairBranchCount_le_pow H a p T r z W)
  have hEKp := (measurableSet_mem_filteredPairEdges H a hT r hW α0 β0 K_step e).preimage
    (measurable_id.prodMk (measurable_const (a := z)))
  rw [show {p : SampleSpace L × SampleSpace L |
      e ∈ filteredPairEdges H a p T r z W α0 β0 K_step} =
      ((fun q : SampleSpace L × SampleSpace L ↦ (q, z)) ⁻¹'
        {q | e ∈ filteredPairEdges H a q.1 T r q.2 W α0 β0 K_step}) by
    ext p; simp only [mem_preimage, mem_ofPred_eq]]
  exact hEKp

private lemma integrable_pairGreedyEdges_card {L : ℕ} (H : RandomIFS L)
    (a : ℝ) (T : Set ℝ) (hT : MeasurableSet T) {W : Set ℝ} (hW : MeasurableSet W)
    (α0 β0 : ℝ) (r K_step : ℕ) (hK1 : 1 ≤ K_step)
    (hfib : ∀ p : SampleSpace L × SampleSpace L, ∀ z : ℝ,
      (∀ w₁ : Fin r → Fin L, (leftFiber (filteredPairEdges H a p T r z W α0 β0 K_step) w₁).card ≤
        K_step) ∧
      (∀ w₂ : Fin r → Fin L, (rightFiber (filteredPairEdges H a p T r z W α0 β0 K_step) w₂).card ≤
        K_step))
    (z : ℝ) :
    Integrable (fun p : SampleSpace L × SampleSpace L ↦
      ((pairGreedyEdges H a p T r z W α0 β0 K_step).card : ℝ))
      (H.probMeasure.prod H.probMeasure) := by
  refine integrable_of_nonneg_le
    (measurable_finsetFun (fun p ↦ filteredPairEdges H a p T r z W α0 β0 K_step)
      (fun e ↦ ?_) fun S ↦ ((greedyDisjointMatching S K_step).card : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) (B := (L ^ (2 * r) : ℝ)) fun p ↦ by
      exact_mod_cast ((Finset.card_le_card (greedyDisjointMatching_spec
        (filteredPairEdges H a p T r z W α0 β0 K_step) hK1 (hfib p z).1 (hfib p z).2).1).trans
        (Finset.card_le_card (Finset.filter_subset _ _))).trans
        (survivingPairBranchCount_le_pow H a p T r z W)
  have hEKp := (measurableSet_mem_filteredPairEdges H a hT r hW α0 β0 K_step e).preimage
    (measurable_id.prodMk (measurable_const (a := z)))
  rw [show {p : SampleSpace L × SampleSpace L |
      e ∈ filteredPairEdges H a p T r z W α0 β0 K_step} =
      ((fun q : SampleSpace L × SampleSpace L ↦ (q, z)) ⁻¹'
        {q | e ∈ filteredPairEdges H a q.1 T r q.2 W α0 β0 K_step}) by
    ext p; simp only [mem_preimage, mem_ofPred_eq]]
  exact hEKp

private lemma integral_filteredPairEdges_ge {L M : ℕ} (H : RandomIFS L) (hM : 0 < M)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t θ : Fin M → ℝ) (hθ : ∀ k, 0 < θ k)
    {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η)
    {r K_step q : ℕ} (hK1 : 1 ≤ K_step) (hq : 2 ≤ q)
    {ρ_m Cq c₁ ρ : ℝ} (hρm_pos : 0 < ρ_m) (hK_ge : ρ_m ^ r ≤ (K_step : ℝ))
    (hCq : ∀ (m : ℕ) (y : ℝ), ∫ ω, (degCount H a
      (tildeBeta a t θ - tildeAlpha a t θ) ω m y : ℝ) ^ q ∂H.probMeasure ≤ Cq)
    (z : ℝ)
    (hEz : c₁ * ρ ^ (r - 1) ≤ ∫ p, (survivingPairBranchCount H a p
      (typeSpace a t θ ε) r z (typeSpace a t θ (ε + η)) : ℝ)
      ∂(H.probMeasure.prod H.probMeasure)) :
    c₁ * ρ ^ (r - 1) - 2 * Cq * ((L : ℝ) / ρ_m ^ (q - 1)) ^ r ≤
      ∫ p, ((filteredPairEdges H a p (typeSpace a t θ ε) r z (typeSpace a t θ (ε + η))
        (tildeAlpha a t θ) (tildeBeta a t θ) K_step).card : ℝ)
        ∂(H.probMeasure.prod H.probMeasure) := by
  let Tε := typeSpace a t θ ε; let W := typeSpace a t θ (ε + η)
  let α0 := tildeAlpha a t θ; let β0 := tildeBeta a t θ
  have hTε_meas := measurableSet_typeSpace hM ha0 ha1 t hθ hε0
  have hW_meas := measurableSet_typeSpace hM ha0 ha1 t hθ (add_pos hε0 hη0)
  have hE_split : ∀ p, (survivingPairBranchSet H a p Tε r z W).card ≤
      (filteredPairEdges H a p Tε r z W α0 β0 K_step).card +
      (survivingPairBranchSet H a p Tε r z W \
        filteredPairEdges H a p Tε r z W α0 β0 K_step).card := fun p ↦
    (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).ge.trans_eq (add_comm _ _)
  have hint_E_K := integrable_filteredPairEdges_card H a Tε hTε_meas hW_meas α0 β0 r K_step z
  have hint_sdiff_int := integrable_filteredPairEdges_sdiff H (a := a) Tε hTε_meas hW_meas
    α0 β0 r K_step z
  have hint_sdiff_le : ∫ p, ((survivingPairBranchSet H a p Tε r z W \
        filteredPairEdges H a p Tε r z W α0 β0 K_step).card : ℝ)
      ∂(H.probMeasure.prod H.probMeasure) ≤ 2 * Cq * ((L : ℝ) / ρ_m ^ (q - 1)) ^ r := by
    have hCq_nn : 0 ≤ Cq :=
      (integral_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _).trans (hCq 0 0)
    have hs1 := integral_filteredPairEdges_sdiff_le H hM ha0 ha1 t θ hθ Tε hTε_meas
      (add_pos hε0 hη0) r K_step q hq hK1 hCq z
    have hKpow : (ρ_m ^ (q - 1)) ^ r ≤ (K_step : ℝ) ^ (q - 1) := by
      rw [← pow_mul, mul_comm (q - 1) r, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hρm_pos.le _) hK_ge (q - 1)
    have hdiv_le : 2 * (L : ℝ) ^ r * Cq / (K_step : ℝ) ^ (q - 1) ≤
        2 * (L : ℝ) ^ r * Cq / (ρ_m ^ (q - 1)) ^ r :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos (pow_pos hρm_pos _) _) hKpow
    exact hs1.trans (hdiv_le.trans_eq (by rw [div_pow]; ring))
  have hint_E_int : Integrable (fun p ↦ ((survivingPairBranchSet H a p Tε r z W).card : ℝ))
      (H.probMeasure.prod H.probMeasure) :=
    integrable_of_nonneg_le
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_survivingPairBranchCount H a hTε_meas r z hW_meas))
      (fun _ ↦ Nat.cast_nonneg _) (B := (L ^ (2 * r) : ℝ)) fun p ↦ by
        exact_mod_cast survivingPairBranchCount_le_pow H a p Tε r z W
  have h1 : ∫ p, (survivingPairBranchCount H a p (typeSpace a t θ ε) r z
        (typeSpace a t θ (ε + η)) : ℝ) ∂(H.probMeasure.prod H.probMeasure) ≤
      ∫ p, ((filteredPairEdges H a p Tε r z W α0 β0 K_step).card : ℝ)
        ∂(H.probMeasure.prod H.probMeasure) +
      ∫ p, ((survivingPairBranchSet H a p Tε r z W \
        filteredPairEdges H a p Tε r z W α0 β0 K_step).card : ℝ)
        ∂(H.probMeasure.prod H.probMeasure) := by
    have h0 := integral_mono hint_E_int (hint_E_K.add hint_sdiff_int)
      (fun p ↦ by dsimp only [Pi.add_apply]; exact_mod_cast hE_split p)
    exact h0.trans_eq (integral_add hint_E_K hint_sdiff_int)
  linarith [hEz, h1, hint_sdiff_le]

private lemma greedyDisjointMatching_mean_gt_of_step {L M : ℕ} (H : RandomIFS L)
    (hM : 0 < M) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t θ : Fin M → ℝ) (hθ : ∀ k, 0 < θ k)
    {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η)
    {r K_step q : ℕ} (hK1 : 1 ≤ K_step) (hq : 2 ≤ q)
    {ρ_m Cq c₁ ρ : ℝ} (hρm_pos : 0 < ρ_m) (hK_ge : ρ_m ^ r ≤ (K_step : ℝ))
    (hK_le : (K_step : ℝ) ≤ 2 * ρ_m ^ r)
    (hCq : ∀ (m : ℕ) (y : ℝ), ∫ ω, (degCount H a
      (tildeBeta a t θ - tildeAlpha a t θ) ω m y : ℝ) ^ q ∂H.probMeasure ≤ Cq)
    (hE_ge : ∀ x : typeSpace a t θ ε,
      c₁ * ρ ^ (r - 1) ≤ ∫ p, (survivingPairBranchCount H a p
        (typeSpace a t θ ε) r x.1 (typeSpace a t θ (ε + η)) : ℝ)
        ∂(H.probMeasure.prod H.probMeasure))
    (hgr_gt : 6 < (c₁ * ρ ^ (r - 1) - 2 * Cq * ((L : ℝ) / ρ_m ^ (q - 1)) ^ r) / (4 * ρ_m ^ r)) :
    ∀ x : typeSpace a t θ ε,
      6 < ∫ p, ((pairGreedyEdges H a p (typeSpace a t θ ε) r x.1 (typeSpace a t θ (ε + η))
        (tildeAlpha a t θ) (tildeBeta a t θ) K_step).card : ℝ)
        ∂(H.probMeasure.prod H.probMeasure) := by
  let Tε := typeSpace a t θ ε; let W := typeSpace a t θ (ε + η)
  let α0 := tildeAlpha a t θ; let β0 := tildeBeta a t θ
  have hTε_meas := measurableSet_typeSpace hM ha0 ha1 t hθ hε0
  have hW_meas := measurableSet_typeSpace hM ha0 ha1 t hθ (add_pos hε0 hη0)
  have hfib : ∀ p z,
      (∀ w₁ : Fin r → Fin L, (leftFiber (filteredPairEdges H a p Tε r z W α0 β0 K_step) w₁).card ≤
        K_step) ∧
      (∀ w₂ : Fin r → Fin L, (rightFiber (filteredPairEdges H a p Tε r z W α0 β0 K_step) w₂).card ≤
        K_step) := fun p z ↦
    filteredPairEdges_fiber_card_le H hM ha0 ha1 t θ hθ (δ := ε + η) Tε r z p K_step
  intro x
  have hmatch_card :
      ∀ p, (filteredPairEdges H a p Tε r x.1 W α0 β0 K_step).card ≤
        2 * K_step * (pairGreedyEdges H a p Tε r x.1 W α0 β0 K_step).card := fun p ↦
    (greedyDisjointMatching_spec (filteredPairEdges H a p Tε r x.1 W α0 β0 K_step)
      hK1 (hfib p x.1).1 (hfib p x.1).2).2.2
  have hint_E_K := integrable_filteredPairEdges_card H a Tε hTε_meas hW_meas α0 β0 r K_step x.1
  have hint_match := integrable_pairGreedyEdges_card H a Tε hTε_meas hW_meas α0 β0 r K_step hK1
    hfib x.1
  let g_r := c₁ * ρ ^ (r - 1) - 2 * Cq * ((L : ℝ) / ρ_m ^ (q - 1)) ^ r
  have hint_EK_ge := integral_filteredPairEdges_ge H hM ha0 ha1 t θ hθ hε0 hη0 hK1 hq
    hρm_pos hK_ge hCq x.1 (hE_ge x)
  have hint_match_ge : g_r ≤ (2 * (K_step : ℝ)) *
      ∫ p, ((pairGreedyEdges H a p Tε r x.1 W α0 β0 K_step).card : ℝ)
        ∂(H.probMeasure.prod H.probMeasure) := by
    have h2 : ∫ p, ((filteredPairEdges H a p Tε r x.1 W α0 β0 K_step).card : ℝ)
          ∂(H.probMeasure.prod H.probMeasure) ≤
        ∫ p, (2 * (K_step : ℝ)) *
          ((pairGreedyEdges H a p Tε r x.1 W α0 β0 K_step).card : ℝ)
          ∂(H.probMeasure.prod H.probMeasure) :=
      integral_mono hint_E_K (hint_match.const_mul _) fun p ↦ by exact_mod_cast hmatch_card p
    rw [integral_const_mul] at h2; exact hint_EK_ge.trans h2
  have h4pos : 0 < 4 * ρ_m ^ r := by positivity
  have h2K_pos : 0 < 2 * (K_step : ℝ) := by positivity
  have h_num_pos : 0 < g_r :=
    ((div_pos_iff.1 ((by norm_num : (0 : ℝ) < 6).trans hgr_gt)).resolve_right
      (fun h ↦ by linarith [h.2, h4pos])).1
  exact lt_of_lt_of_le hgr_gt
    ((div_le_div_of_nonneg_left h_num_pos.le h2K_pos (by linarith [hK_le])).trans
      ((div_le_iff₀' h2K_pos).2 hint_match_ge))

private lemma exists_r_K_disjointMatching_mean_gt {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a)
    (hlo : 1 / 2 < H.simDim) (hhi : H.simDim < 1) :
    let D := differenceRIFS H ha0 ha1 hr
    ∃ (ε η : ℝ) (r K_step : ℕ), 0 < ε ∧ 0 < η ∧ ε + η < epsMain D a ∧ 1 ≤ r ∧ 1 ≤ K_step ∧
      let Tε := typeSpace a D.t D.θ ε
      let W := typeSpace a D.t D.θ (ε + η)
      ∀ x : Tε, 6 < ∫ p, ((pairGreedyEdges H a p Tε r x.1 W
        (tildeAlpha a D.t D.θ) (tildeBeta a D.t D.θ) K_step).card : ℝ)
        ∂(H.probMeasure.prod H.probMeasure) := by
  let D := differenceRIFS H ha0 ha1 hr
  have hDL : 0 < L * L := mul_pos hL hL
  have hrD : ∀ k, D.r k = a := differenceRIFS_r H ha0 ha1 hr
  have hD_dim : 1 < D.simDim := by rw [differenceRIFS_simDim H hL ha0 ha1 hr]; linarith
  have hLa_D : 1 < ((L * L : ℕ) : ℝ) * a := by
    have hsum := (D.lt_simDim_iff hDL).1 hD_dim; simpa [hrD, abs_of_pos ha0] using hsum
  have hθD : ∀ k, 0 < D.θ k := fun k ↦ (D.isDensity k).θ_pos
  have hm_pos := epsMain_pos D hDL ha0 ha1 hLa_D
  let ε : ℝ := epsMain D a / 2; have hε0 : 0 < ε := half_pos hm_pos
  obtain ⟨η, C₀, fMin, fMax, _, hη0, hεη_main, hC₀, hfMin, hf_le, _, hpart1, _⟩ :=
    exists_r_iterate_indicator_gt D hDL ha0 ha1 hrD hD_dim hε0 (half_lt_self hm_pos)
  let Tε := typeSpace a D.t D.θ ε; let W := typeSpace a D.t D.θ (ε + η)
  have hεη_geom := lt_trans hεη_main (epsMain_lt_epsGeom D hDL ha0 ha1)
  have hε_geom := lt_trans (half_lt_self hm_pos) (epsMain_lt_epsGeom D hDL ha0 ha1)
  have hW_meas := measurableSet_typeSpace hDL ha0 ha1 D.t hθD (add_pos hε0 hη0)
  have hW_sub : W ⊆ Tε := typeSpace_subset_of_le hDL ha0 ha1 D.t hθD hε0 (by linarith)
  let _ : IsFiniteMeasure (typeMeasure a D.t D.θ ε) := isFiniteMeasure_typeMeasure D hDL ha0 ha1 hε0
  let hμ_pos := typeMeasure_univ_pos D hDL ha0 ha1 hε0 hε_geom
  let hm := isHarrisKernel_typeKernel D hDL ha0 ha1 hε0 hε_geom
  let ρ := harrisEigenvalue hμ_pos hm
  have hρ_gt : 1 < ρ := one_lt_harrisEigenvalue D hDL ha0 ha1 hrD hD_dim hε0 (half_lt_self hm_pos)
  have hfMax : 0 < fMax := lt_of_lt_of_le hfMin hf_le
  let c₁ : ℝ := C₀ * fMin / fMax; have hc₁_pos : 0 < c₁ := by positivity
  let α0 := tildeAlpha a D.t D.θ; let β0 := tildeBeta a D.t D.θ; let diam := β0 - α0
  have hdiam_pos : 0 < diam := by
    obtain ⟨x₀, hx₀⟩ := preTypeSpace_nonempty hDL ha0 ha1 D.t hθD
    have hIoo := preTypeSpace_subset_Ioo_tilde hDL ha0 ha1 D.t hθD hx₀
    dsimp [diam, α0, β0]; linarith [hIoo.1, hIoo.2]
  let ρ_m : ℝ := (1 + ρ) / 2
  have hρm_gt : 1 < ρ_m := by dsimp only [ρ_m]; linarith
  have hρm_lt : ρ_m < ρ := by dsimp only [ρ_m]; linarith
  obtain ⟨q0, hq0⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hρm_gt).eventually_gt_atTop
    (L : ℝ)).exists
  let q : ℕ := max q0 1 + 1; have hq2 : 2 ≤ q := by omega
  have hLq_lt : (L : ℝ) < ρ_m ^ (q - 1) :=
    lt_of_lt_of_le hq0 (pow_le_pow_right₀ hρm_gt.le (by omega))
  obtain ⟨Cq, _, hCq⟩ := exists_degCount_moment_bound H hL ha0 ha1 hr hhi hdiam_pos.le q
  let δ_q : ℝ := (L : ℝ) / ρ_m ^ (q - 1)
  have hδq_nn : 0 ≤ δ_q := by positivity
  have hδq_lt : δ_q < 1 := (div_lt_one (pow_pos (by linarith) _)).2 hLq_lt
  let g_m (m : ℕ) : ℝ := c₁ * ρ ^ (m - 1) - 2 * Cq * δ_q ^ m
  have hg_tend : Tendsto (fun m : ℕ ↦ (g_m m) / (4 * ρ_m ^ m)) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ ↦ (c₁ / (4 * ρ)) * (ρ / ρ_m) ^ m) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (by positivity)).2 hρm_lt)).const_mul_atTop
        (by positivity)
    have h2 : Tendsto (fun m : ℕ ↦ (2 * Cq / 4) * (δ_q / ρ_m) ^ m) atTop (𝓝 0) := by
      have hsub : δ_q / ρ_m < 1 := (div_lt_one (by positivity)).2 (lt_trans hδq_lt hρm_gt)
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hsub).const_mul
        (2 * Cq / 4))
    have hdiff : Tendsto (fun m : ℕ ↦
        (c₁ / (4 * ρ)) * (ρ / ρ_m) ^ m - (2 * Cq / 4) * (δ_q / ρ_m) ^ m) atTop atTop :=
      Filter.tendsto_atTop.2 fun B ↦ by
        have hb1 := Filter.tendsto_atTop.1 h1 (B + 1)
        have hb2 := h2.eventually_lt_const zero_lt_one
        filter_upwards [hb1, hb2] with m hm1 hm2
        linarith
    refine hdiff.congr' (Filter.eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hρ_ne : ρ ≠ 0 := by linarith
    have hρm_ne : ρ_m ≠ 0 := by linarith
    suffices h_alg : ∀ r_m : ℝ, r_m ≠ 0 →
        c₁ / (4 * ρ) * (ρ / r_m) ^ (m' + 1) - 2 * Cq / 4 * (δ_q / r_m) ^ (m' + 1) =
          (c₁ * ρ ^ m' - 2 * Cq * δ_q ^ (m' + 1)) / (4 * r_m ^ (m' + 1)) by
      simpa [g_m, Nat.add_sub_cancel] using h_alg ρ_m hρm_ne
    intro r_m hr_m
    rw [div_pow, div_pow, pow_succ ρ m']
    field_simp [hρ_ne, hr_m]
  obtain ⟨r1, hr1⟩ := Filter.eventually_atTop.1 (hg_tend.eventually_gt_atTop 6)
  let r := max r1 1; have hr_ge1 : 1 ≤ r := le_max_right _ _
  let K_step := Nat.ceil (ρ_m ^ r)
  have hK1 : 1 ≤ K_step := Nat.ceil_pos.2 (pow_pos (by positivity) r)
  have hK_le : (K_step : ℝ) ≤ 2 * ρ_m ^ r := by
    have h1 : (1 : ℝ) ≤ ρ_m ^ r := one_le_pow₀ hρm_gt.le
    linarith [Nat.ceil_lt_add_one (pow_nonneg (by positivity : 0 ≤ ρ_m) r)]
  have hE_ge : ∀ x : Tε, c₁ * ρ ^ (r - 1) ≤
      ∫ p, (survivingPairBranchCount H a p Tε r x.1 W : ℝ)
        ∂(H.probMeasure.prod H.probMeasure) := fun x ↦ by
    obtain ⟨r', hr'⟩ := Nat.exists_eq_add_of_le' hr_ge1
    have h1 := hpart1 r hr_ge1 x
    have hD_eq := integral_survivingBranchCount_eq D hDL ha0 ha1 hrD hε0 hε_geom hW_meas hW_sub x r'
    have h2 := integral_survivingPairBranchCount_eq H hL ha0 ha1 hr hε0 hε_geom hW_meas hW_sub x r'
    rw [← hr'] at hD_eq h2
    calc c₁ * ρ ^ (r - 1)
        ≤ (kernelOp (typeMeasure a D.t D.θ ε) (typeKernel D a ε))^[r]
            (fun y ↦ @ite ℝ (y.1 ∈ W) (Classical.propDecidable _) 1 0) x := h1.le
      _ = ∫ ω, (survivingBranchCount D ω Tε r x.1 W : ℝ) ∂D.probMeasure := hD_eq.symm
      _ = ∫ p, (survivingPairBranchCount H a p Tε r x.1 W : ℝ)
            ∂(H.probMeasure.prod H.probMeasure) := h2.symm
  exact ⟨ε, η, r, K_step, hε0, hη0, hεη_main, hr_ge1, hK1,
    greedyDisjointMatching_mean_gt_of_step H hDL ha0 ha1 D.t D.θ hθD hε0 hη0 hK1 hq2
      (by linarith) (Nat.le_ceil _) hK_le hCq hE_ge (hr1 r (le_max_left _ _))⟩

end GreedyPairMatching

/-! ### Part 2: Coordinate-disjoint pair matchings, prefix-invariance, and Cramér step -/

section DisjointPairMatching

/-- Existence of a coordinate-disjoint subset of `landingPairBranchSet` of size at least `N`. -/
def HasDisjointPairMatching {L : ℕ} (H : RandomIFS L) (a : ℝ) (p : SampleSpace L × SampleSpace L)
    (m : ℕ) (x : ℝ) (A : Set ℝ) (N : ℕ) : Prop :=
  ∃ M : Finset ((Fin m → Fin L) × (Fin m → Fin L)),
    M ⊆ landingPairBranchSet H a p m x A ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
    N ≤ M.card

lemma hasDisjointPairMatching_def {L : ℕ} (H : RandomIFS L) (a : ℝ)
    (p : SampleSpace L × SampleSpace L) (m : ℕ) (x : ℝ) (A : Set ℝ) (N : ℕ) :
    HasDisjointPairMatching H a p m x A N ↔
      ∃ M : Finset ((Fin m → Fin L) × (Fin m → Fin L)),
        M ⊆ landingPairBranchSet H a p m x A ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
        N ≤ M.card := Iff.rfl

private noncomputable def pickDisjointMatching {α β : Type*}
    (S : Finset (α × β)) (N : ℕ) : Finset (α × β) :=
  @dite _ (∃ M ⊆ S, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧ N ≤ M.card)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ ∅)

private lemma pickDisjointMatching_spec {α β : Type*}
    {S : Finset (α × β)} {N : ℕ}
    (h : ∃ M ⊆ S, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧ N ≤ M.card) :
    pickDisjointMatching S N ⊆ S ∧
      (∀ e₁ ∈ pickDisjointMatching S N, ∀ e₂ ∈ pickDisjointMatching S N,
        e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      N ≤ (pickDisjointMatching S N).card := by
  dsimp only [pickDisjointMatching]
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Monotonicity of `HasDisjointPairMatching` in the target set `A`. -/
lemma hasDisjointPairMatching_mono_set {L : ℕ} {H : RandomIFS L} {a : ℝ}
    {p : SampleSpace L × SampleSpace L} {m : ℕ} {x : ℝ} {A₁ A₂ : Set ℝ} (hA : A₁ ⊆ A₂) {N : ℕ}
    (h : HasDisjointPairMatching H a p m x A₁ N) :
    HasDisjointPairMatching H a p m x A₂ N := by
  obtain ⟨M, hM_sub, hM_disj, hM_card⟩ := h
  exact ⟨M, hM_sub.trans fun _ hw ↦ mem_landingPairBranchSet.2 (hA (mem_landingPairBranchSet.1 hw)),
    hM_disj, hM_card⟩

/-- Spatial-shift stability of `HasDisjointPairMatching` across nested type spaces. -/
lemma hasDisjointPairMatching_shift {L M : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (t : Fin M → ℝ) {θ : Fin M → ℝ} (hθ : ∀ i, 0 < θ i) (hM : 0 < M)
    {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : ε₁ + δ ≤ ε₂)
    (p : SampleSpace L × SampleSpace L) (m : ℕ) {x x' : ℝ} (hxx' : |x' - x| ≤ a ^ m * δ)
    {N : ℕ} (h : HasDisjointPairMatching H a p m x (typeSpace a t θ ε₂) N) :
    HasDisjointPairMatching H a p m x' (typeSpace a t θ ε₁) N := by
  obtain ⟨S, hS_sub, hS_disj, hS_card⟩ := h
  refine ⟨S, hS_sub.trans fun w hw ↦ mem_landingPairBranchSet.2 ?_, hS_disj, hS_card⟩
  refine mem_typeSpace_of_abs_sub_le hM ha0 ha1 t hθ hε₁ hε₂ hδ (mem_landingPairBranchSet.1 hw) ?_
  rw [pairIterInvMap_def, pairIterInvMap_def, List.length_ofFn, ← sub_div,
    sub_sub_sub_cancel_right, abs_div, abs_of_pos (pow_pos ha0 m)]
  exact (div_le_iff₀ (pow_pos ha0 m)).2 (by linarith)

private lemma landingPairBranchSet_eq_of_lt_length {L : ℕ} (H : RandomIFS L) (a : ℝ)
    {p₁ p₂ : SampleSpace L × SampleSpace L} {n m : ℕ} (hnm : n ≤ m)
    (h1 : ∀ u : List (Fin L), u.length < m → p₁.1 u = p₂.1 u)
    (h2 : ∀ u : List (Fin L), u.length < m → p₁.2 u = p₂.2 u) (x : ℝ) (A : Set ℝ) :
    landingPairBranchSet H a p₁ n x A = landingPairBranchSet H a p₂ n x A := by
  ext w; simp only [mem_landingPairBranchSet, pairIterInvMap_def, pairTWord_def]
  have hw1 : H.TWord p₁.1 (List.ofFn w.1) = H.TWord p₂.1 (List.ofFn w.1) :=
    tWord_eq_of_strictPrefixes H (List.ofFn w.1) fun u _ hu ↦
      h1 u (lt_of_lt_of_le (by simpa using hu) hnm)
  have hw2 : H.TWord p₁.2 (List.ofFn w.2) = H.TWord p₂.2 (List.ofFn w.2) :=
    tWord_eq_of_strictPrefixes H (List.ofFn w.2) fun u _ hu ↦
      h2 u (lt_of_lt_of_le (by simpa using hu) hnm)
  rw [hw1, hw2]

/-- Prefix invariance of `HasDisjointPairMatching` up to tree depth `m ≥ n`. -/
lemma hasDisjointPairMatching_prefix_invariant {L : ℕ} (H : RandomIFS L) (a : ℝ)
    {p₁ p₂ : SampleSpace L × SampleSpace L} {n m : ℕ} (hnm : n ≤ m)
    (h1 : ∀ u : List (Fin L), u.length < m → p₁.1 u = p₂.1 u)
    (h2 : ∀ u : List (Fin L), u.length < m → p₁.2 u = p₂.2 u) (x : ℝ) (A : Set ℝ) (N : ℕ) :
    HasDisjointPairMatching H a p₁ n x A N ↔ HasDisjointPairMatching H a p₂ n x A N := by
  simp only [hasDisjointPairMatching_def,
    landingPairBranchSet_eq_of_lt_length H a hnm h1 h2 x A]

private lemma measurableSet_hasDisjointPairMatching_comp {L : ℕ} (H : RandomIFS L) (a : ℝ) (m : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) (N : ℕ) {α : Type*} [MeasurableSpace α]
    {g : α → SampleSpace L × SampleSpace L} (hg : Measurable g) {f : α → ℝ} (hf : Measurable f) :
    MeasurableSet {q : α | HasDisjointPairMatching H a (g q) m (f q) A N} := by
  classical
  let P := ((Finset.univ : Finset ((Fin m → Fin L) × (Fin m → Fin L))).powerset).filter fun M ↦
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧ N ≤ M.card
  rw [show {q : α | HasDisjointPairMatching H a (g q) m (f q) A N} =
      ⋃ M ∈ P, ⋂ e ∈ M,
        (fun q ↦ pairIterInvMap H a (g q) (List.ofFn e.1) (List.ofFn e.2) (f q)) ⁻¹' A by
    ext q; simp only [hasDisjointPairMatching_def, mem_iUnion₂, mem_iInter₂, mem_preimage,
      Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, mem_ofPred_eq, P]
    constructor
    · rintro ⟨M, hsub, hdisj, hcard⟩
      exact ⟨M, ⟨hdisj, hcard⟩, fun e he ↦ mem_landingPairBranchSet.1 (hsub he)⟩
    · rintro ⟨M, ⟨hdisj, hcard⟩, hmem⟩
      exact ⟨M, fun e he ↦ mem_landingPairBranchSet.2 (hmem e he), hdisj, hcard⟩]
  exact MeasurableSet.biUnion (Finset.countable_toSet P) fun M _ ↦
    MeasurableSet.biInter (Finset.countable_toSet M) fun e _ ↦
      hA.preimage ((measurable_pairIterInvMap_prod H a (List.ofFn e.1) (List.ofFn e.2)).comp
        (hg.prodMk hf))

private abbrev PairEndpointIdx (L M : ℕ) (m : ℕ) :=
  Unit ⊕ Unit ⊕ (((Fin m → Fin L) × (Fin m → Fin L)) × Fin M × Bool)

private noncomputable def pairBranchEndpointFun {L M : ℕ} (H : RandomIFS L) (a δ : ℝ)
    (t θ : Fin M → ℝ) (m : ℕ) (u v : ℝ) :
    PairEndpointIdx L M m → (SampleSpace L × SampleSpace L) → ℝ
  | Sum.inl (), _ => u
  | Sum.inr (Sum.inl ()), _ => v
  | Sum.inr (Sum.inr (w, i, false)), p =>
      a ^ m * (t i + δ) + pairTWord H p (List.ofFn w.1) (List.ofFn w.2)
  | Sum.inr (Sum.inr (w, i, true)), p =>
      a ^ m * (θ i - δ) + pairTWord H p (List.ofFn w.1) (List.ofFn w.2)

private lemma measurable_pairBranchEndpointFun {L M : ℕ} (H : RandomIFS L) (a δ : ℝ)
    (t θ : Fin M → ℝ) (m : ℕ) (u v : ℝ) :
    ∀ k, Measurable (pairBranchEndpointFun H a δ t θ m u v k)
  | Sum.inl () | Sum.inr (Sum.inl ()) => measurable_const
  | Sum.inr (Sum.inr (w, _, b)) => by
      cases b <;> exact measurable_const.add
        (measurable_pairTWord H (List.ofFn w.1) (List.ofFn w.2))

private noncomputable def pairBranchSampleFun {L M : ℕ} (H : RandomIFS L) (a δ : ℝ)
    (t θ : Fin M → ℝ) (m : ℕ) (u v : ℝ) :
    PairEndpointIdx L M m ⊕ (PairEndpointIdx L M m × PairEndpointIdx L M m) →
      (SampleSpace L × SampleSpace L) → ℝ
  | Sum.inl k, p => pairBranchEndpointFun H a δ t θ m u v k p
  | Sum.inr (j, k), p =>
      (pairBranchEndpointFun H a δ t θ m u v j p +
        pairBranchEndpointFun H a δ t θ m u v k p) / 2

private lemma measurable_pairBranchSampleFun {L M : ℕ} (H : RandomIFS L) (a δ : ℝ)
    (t θ : Fin M → ℝ) (m : ℕ) (u v : ℝ) :
    ∀ s, Measurable (pairBranchSampleFun H a δ t θ m u v s)
  | Sum.inl k => measurable_pairBranchEndpointFun H a δ t θ m u v k
  | Sum.inr (j, k) => ((measurable_pairBranchEndpointFun H a δ t θ m u v j).add
      (measurable_pairBranchEndpointFun H a δ t θ m u v k)).div_const 2

private lemma forall_Icc_disjointPairMatching_iff {L M : ℕ} (H : RandomIFS L) (hM : 0 < M)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t : Fin M → ℝ) {θ : Fin M → ℝ} (hθ : ∀ i, 0 < θ i)
    {δ : ℝ} (hδ0 : 0 < δ) (m : ℕ) (u v : ℝ) (N : ℕ) (p : SampleSpace L × SampleSpace L) :
    (∀ x ∈ Icc u v, HasDisjointPairMatching H a p m x (typeSpace a t θ δ) N) ↔
      ∀ s, pairBranchSampleFun H a δ (compLeft a t θ) (compRight a t θ) m u v s p ∈ Icc u v →
        HasDisjointPairMatching H a p m
          (pairBranchSampleFun H a δ (compLeft a t θ) (compRight a t θ) m u v s p)
          (typeSpace a t θ δ) N := by
  classical
  have ham_pos : 0 < a ^ m := pow_pos ha0 m
  let e := pairBranchEndpointFun H a δ (compLeft a t θ) (compRight a t θ) m u v
  let s := pairBranchSampleFun H a δ (compLeft a t θ) (compRight a t θ) m u v
  have hmem_iff : ∀ (w : (Fin m → Fin L) × (Fin m → Fin L)) (x : ℝ),
      pairIterInvMap H a p (List.ofFn w.1) (List.ofFn w.2) x ∈ typeSpace a t θ δ ↔
        ∃ i : Fin (preTypeCompCount a t θ), e (Sum.inr (Sum.inr (w, i, false))) p ≤ x ∧
          x ≤ e (Sum.inr (Sum.inr (w, i, true))) p := fun w x ↦ by
    rw [typeSpace_eq_iUnion_Icc hM ha0 ha1 t hθ hδ0, mem_iUnion]; refine exists_congr fun i ↦ ?_
    rw [pairIterInvMap_def, List.length_ofFn, mem_Icc, le_div_iff₀ ham_pos, div_le_iff₀ ham_pos]
    dsimp only [e, pairBranchEndpointFun]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  refine ⟨fun h k hk ↦ h (s k p) hk, fun hs_imp x hx ↦ ?_⟩
  let E : Finset ℝ := Finset.univ.image fun k ↦ e k p
  by_cases hxE : x ∈ E
  · rcases Finset.mem_image.1 hxE with ⟨k, _, rfl⟩; exact hs_imp (Sum.inl k) hx
  · have huE : u ∈ E := Finset.mem_image.2 ⟨Sum.inl (), Finset.mem_univ _, rfl⟩
    have hvE : v ∈ E := Finset.mem_image.2 ⟨Sum.inr (Sum.inl ()), Finset.mem_univ _, rfl⟩
    let Elt := E.filter (· < x); let Egt := E.filter (x < ·)
    have hElt : u ∈ Elt := Finset.mem_filter.2 ⟨huE, lt_of_le_of_ne hx.1 fun h ↦ hxE (h ▸ huE)⟩
    have hEgt : v ∈ Egt := Finset.mem_filter.2 ⟨hvE, lt_of_le_of_ne hx.2 fun h ↦ hxE (h.symm ▸ hvE)⟩
    let a₀ := Elt.max' ⟨u, hElt⟩; let b₀ := Egt.min' ⟨v, hEgt⟩
    have ha₀_mem := Finset.mem_filter.1 (Finset.max'_mem Elt ⟨u, hElt⟩)
    have hb₀_mem := Finset.mem_filter.1 (Finset.min'_mem Egt ⟨v, hEgt⟩)
    have hno_mid : ∀ y ∈ E, ¬ (a₀ < y ∧ y < b₀) := fun y hy ⟨hya, hyb⟩ ↦ by
      rcases lt_trichotomy y x with hyx | rfl | hxy
      · exact not_lt_of_ge (Finset.le_max' Elt y (Finset.mem_filter.2 ⟨hy, hyx⟩)) hya
      · exact hxE hy
      · exact not_lt_of_ge (Finset.min'_le Egt y (Finset.mem_filter.2 ⟨hy, hxy⟩)) hyb
    rcases Finset.mem_image.1 ha₀_mem.1 with ⟨j, _, hj⟩
    rcases Finset.mem_image.1 hb₀_mem.1 with ⟨k, _, hk⟩
    have hz_Ioo : s (Sum.inr (j, k)) p ∈ Ioo a₀ b₀ := by
      have hs_eq : s (Sum.inr (j, k)) p = (a₀ + b₀) / 2 := by
        change (e j p + e k p) / 2 = _; rw [hj, hk]
      have := ha₀_mem.2; have := hb₀_mem.2; rw [hs_eq]; exact ⟨by linarith, by linarith⟩
    have hz_Icc : s (Sum.inr (j, k)) p ∈ Icc u v :=
      ⟨(Finset.le_max' Elt u hElt).trans hz_Ioo.1.le, hz_Ioo.2.le.trans (Finset.min'_le Egt v hEgt)⟩
    have hsub : landingPairBranchSet H a p m (s (Sum.inr (j, k)) p) (typeSpace a t θ δ) ⊆
        landingPairBranchSet H a p m x (typeSpace a t θ δ) := fun w hw ↦ by
      rw [mem_landingPairBranchSet, hmem_iff] at hw ⊢; rcases hw with ⟨i, hL1, hR1⟩
      have hLa₀ : e (Sum.inr (Sum.inr (w, i, false))) p ≤ a₀ := by_contra fun hlt ↦ hno_mid _
        (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) ⟨not_le.1 hlt, lt_of_le_of_lt hL1 hz_Ioo.2⟩
      have hb₀R : b₀ ≤ e (Sum.inr (Sum.inr (w, i, true))) p := by_contra fun hlt ↦ hno_mid _
        (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) ⟨lt_of_lt_of_le hz_Ioo.1 hR1, not_le.1 hlt⟩
      exact ⟨i, by linarith [ha₀_mem.2], by linarith [hb₀_mem.2]⟩
    obtain ⟨M₀, hM₀_sub, hM₀_disj, hM₀_card⟩ := hs_imp (Sum.inr (j, k)) hz_Icc
    exact ⟨M₀, hM₀_sub.trans hsub, hM₀_disj, hM₀_card⟩

/-- Measurability of the uniform interval-disjoint-matching event `{p | ∀ x ∈ Icc u v, ...}`. -/
lemma measurableSet_forall_Icc_disjointPairMatching {L M : ℕ} (H : RandomIFS L)
    (hM : 0 < M) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t : Fin M → ℝ) {θ : Fin M → ℝ}
    (hθ : ∀ i, 0 < θ i) {δ : ℝ} (hδ0 : 0 < δ) (m : ℕ) (u v : ℝ) (N : ℕ) :
    MeasurableSet {p : SampleSpace L × SampleSpace L |
      ∀ x ∈ Icc u v, HasDisjointPairMatching H a p m x (typeSpace a t θ δ) N} := by
  have hTδ := measurableSet_typeSpace hM ha0 ha1 t hθ hδ0
  let sf := pairBranchSampleFun H a δ (compLeft a t θ) (compRight a t θ) m u v
  rw [show {p : SampleSpace L × SampleSpace L |
        ∀ x ∈ Icc u v, HasDisjointPairMatching H a p m x (typeSpace a t θ δ) N} =
      ⋂ s, ({p | sf s p ∈ Icc u v}ᶜ ∪
        {p | HasDisjointPairMatching H a p m (sf s p) (typeSpace a t θ δ) N}) by
    ext p; simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq]
    rw [forall_Icc_disjointPairMatching_iff H hM ha0 ha1 t hθ hδ0 m u v N p]
    exact forall_congr' fun s ↦ imp_iff_not_or]
  exact MeasurableSet.iInter fun s ↦
    ((measurableSet_Icc.preimage (measurable_pairBranchSampleFun _ _ _ _ _ _ _ _ s)).compl).union
      (measurableSet_hasDisjointPairMatching_comp H a m hTδ N measurable_id
        (measurable_pairBranchSampleFun _ _ _ _ _ _ _ _ s))

private lemma hasDisjointPairMatching_concat {L : ℕ} (H : RandomIFS L) {a : ℝ} (ha0 : 0 < a)
    (hr : ∀ i, H.r i = a) {p : SampleSpace L × SampleSpace L} {T : Set ℝ} {m r : ℕ} {x : ℝ}
    {W : Set ℝ} {M : Finset ((Fin m → Fin L) × (Fin m → Fin L))}
    (N : ((Fin m → Fin L) × (Fin m → Fin L)) → Finset ((Fin r → Fin L) × (Fin r → Fin L)))
    (hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (hN_sub : ∀ e ∈ M, N e ⊆ survivingPairBranchSet H a
      (shiftSample p.1 (List.ofFn e.1), shiftSample p.2 (List.ofFn e.2)) T r
      (pairIterInvMap H a p (List.ofFn e.1) (List.ofFn e.2) x) W)
    (hN_disj : ∀ e ∈ M, ∀ j₁ ∈ N e, ∀ j₂ ∈ N e, j₁ ≠ j₂ → j₁.1 ≠ j₂.1 ∧ j₁.2 ≠ j₂.2) :
    HasDisjointPairMatching H a p (m + r) x W (∑ e ∈ M, (N e).card) := by
  classical
  let S := M.sigma N
  let f : ((e : (Fin m → Fin L) × (Fin m → Fin L)) × (Fin r → Fin L) × (Fin r → Fin L)) →
      (Fin (m + r) → Fin L) × (Fin (m + r) → Fin L) :=
    fun q ↦ (concatFinMap q.1.1 q.2.1, concatFinMap q.1.2 q.2.2)
  have hf_inj : Function.Injective f := fun q₁ q₂ heq ↦ by
    have h1 := Prod.ext_iff.1 (@concatFinMap_injective m r (Fin L)
      (q₁.1.1, q₁.2.1) (q₂.1.1, q₂.2.1) (congrArg Prod.fst heq))
    have h2 := Prod.ext_iff.1 (@concatFinMap_injective m r (Fin L)
      (q₁.1.2, q₁.2.2) (q₂.1.2, q₂.2.2) (congrArg Prod.snd heq))
    exact Sigma.ext (Prod.ext h1.1 h2.1) (heq_of_eq (Prod.ext h1.2 h2.2))
  refine ⟨S.image f, fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_, ?_⟩
  · rcases Finset.mem_image.1 hw with ⟨⟨e, j⟩, hmem, rfl⟩
    obtain ⟨heM, hjN⟩ := Finset.mem_sigma.1 hmem
    rw [mem_landingPairBranchSet, ofFn_concatFinMap, ofFn_concatFinMap,
      pairIterInvMap_append H ha0 hr p (by simp)]
    exact (mem_survivingPairBranchSet.1 (hN_sub e heM hjN)).2
  · rcases Finset.mem_image.1 hw₁ with ⟨⟨e₁, j₁⟩, hq₁, rfl⟩
    rcases Finset.mem_image.1 hw₂ with ⟨⟨e₂, j₂⟩, hq₂, rfl⟩
    obtain ⟨he₁, hj₁⟩ := Finset.mem_sigma.1 hq₁
    obtain ⟨he₂, hj₂⟩ := Finset.mem_sigma.1 hq₂
    by_cases he : e₁ = e₂
    · subst he
      have hjne : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
      obtain ⟨hd1, hd2⟩ := hN_disj e₁ he₁ j₁ hj₁ j₂ hj₂ hjne
      exact ⟨fun h ↦ hd1 (Prod.ext_iff.1 (@concatFinMap_injective m r (Fin L)
          (e₁.1, j₁.1) (e₁.1, j₂.1) h)).2,
        fun h ↦ hd2 (Prod.ext_iff.1 (@concatFinMap_injective m r (Fin L)
          (e₁.2, j₁.2) (e₁.2, j₂.2) h)).2⟩
    · obtain ⟨hd1, hd2⟩ := hM_disj e₁ he₁ e₂ he₂ he
      exact ⟨fun h ↦ hd1 (Prod.ext_iff.1 (@concatFinMap_injective m r (Fin L)
          (e₁.1, j₁.1) (e₂.1, j₂.1) h)).1,
        fun h ↦ hd2 (Prod.ext_iff.1 (@concatFinMap_injective m r (Fin L)
          (e₁.2, j₁.2) (e₂.2, j₂.2) h)).1⟩
  · rw [Finset.card_image_of_injective S hf_inj, Finset.card_sigma]

private lemma prod_prod_map_comm_mp {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    MeasurePreserving (fun ab : (α₁ × β₁) × (α₂ × β₂) ↦ ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2)))
      ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) := by
  let sw : (α₁ × β₁) × (α₂ × β₂) → (α₁ × α₂) × (β₁ × β₂) :=
    fun ab ↦ ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2))
  have hsw : Measurable sw :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  refine ⟨hsw, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [lintegral_map hf hsw,
    lintegral_prod (fun a ↦ f (sw a)) (hf.comp hsw).aemeasurable, lintegral_prod f hf.aemeasurable]
  have hinner : ∀ x : α₁ × β₁,
      ∫⁻ y : α₂ × β₂, f (sw (x, y)) ∂(μ₂.prod ν₂) =
      ∫⁻ x₂ : α₂, ∫⁻ y₂ : β₂, f ((x.1, x₂), (x.2, y₂)) ∂ν₂ ∂μ₂ := fun x ↦
    lintegral_prod (fun y ↦ f ((x.1, y.1), (x.2, y.2)))
      ((hf.comp hsw).comp measurable_prodMk_left).aemeasurable
  simp_rw [hinner]
  have hL : ∀ x₁ : α₁,
      ∫⁻ y₁ : β₁, ∫⁻ x₂ : α₂, ∫⁻ y₂ : β₂, f ((x₁, x₂), (y₁, y₂)) ∂ν₂ ∂μ₂ ∂ν₁ =
      ∫⁻ x₂ : α₂, ∫⁻ y₁ : β₁, ∫⁻ y₂ : β₂, f ((x₁, x₂), (y₁, y₂)) ∂ν₂ ∂ν₁ ∂μ₂ := fun x₁ ↦ by
    have hm : Measurable (Function.uncurry fun y₁ x₂ ↦
        ∫⁻ y₂ : β₂, f ((x₁, x₂), (y₁, y₂)) ∂ν₂) :=
      (hf.comp ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'
    exact lintegral_lintegral_swap hm.aemeasurable
  have h1 :
      ∫⁻ x : α₁ × β₁, ∫⁻ x₂ : α₂, ∫⁻ y₂ : β₂, f ((x.1, x₂), (x.2, y₂)) ∂ν₂ ∂μ₂ ∂(μ₁.prod ν₁) =
      ∫⁻ x₁ : α₁, ∫⁻ y₁ : β₁, ∫⁻ x₂ : α₂, ∫⁻ y₂ : β₂,
        f ((x₁, x₂), (y₁, y₂)) ∂ν₂ ∂μ₂ ∂ν₁ ∂μ₁ := by
    refine lintegral_prod _ ?_
    have hm₀ : Measurable (fun p : (α₁ × β₁) × α₂ ↦
        ∫⁻ y₂ : β₂, f ((p.1.1, p.2), (p.1.2, y₂)) ∂ν₂) :=
      (hf.comp (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd))).lintegral_prod_right'
    exact hm₀.lintegral_prod_right'.aemeasurable
  have h2 :
      ∫⁻ x₁ : α₁, ∫⁻ x₂ : α₂, ∫⁻ y₁ : β₁, ∫⁻ y₂ : β₂,
        f ((x₁, x₂), (y₁, y₂)) ∂ν₂ ∂ν₁ ∂μ₂ ∂μ₁ =
      ∫⁻ p : α₁ × α₂, ∫⁻ q : β₁ × β₂, f (p, q) ∂(ν₁.prod ν₂) ∂(μ₁.prod μ₂) := by
    have hm₁ : ∀ p : α₁ × α₂,
        ∫⁻ q : β₁ × β₂, f (p, q) ∂(ν₁.prod ν₂) =
        ∫⁻ y₁ : β₁, ∫⁻ y₂ : β₂, f (p, (y₁, y₂)) ∂ν₂ ∂ν₁ := fun p ↦
      lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable
    simp_rw [hm₁]
    have hm₂ : Measurable (fun p : α₁ × α₂ ↦
        ∫⁻ y₁ : β₁, ∫⁻ y₂ : β₂, f (p, (y₁, y₂)) ∂ν₂ ∂ν₁) :=
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk
          measurable_snd))).lintegral_prod_right'.lintegral_prod_right'
    exact (lintegral_prod _ hm₂.aemeasurable).symm
  rw [h1]; simp_rw [hL]; exact h2

private lemma iIndepFun_prod_of_iIndepFun {Ω₁ Ω₂ α β ι : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β] [Finite ι]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : ι → Ω₁ → α} {Y : ι → Ω₂ → β} (hXm : ∀ i, Measurable (X i))
    (hYm : ∀ i, Measurable (Y i)) (hX : iIndepFun X μ₁) (hY : iIndepFun Y μ₂) :
    iIndepFun (fun i (p : Ω₁ × Ω₂) ↦ (X i p.1, Y i p.2)) (μ₁.prod μ₂) := by
  have _ := Fintype.ofFinite ι
  have hmXY : ∀ i, Measurable fun p : Ω₁ × Ω₂ ↦ (X i p.1, Y i p.2) := fun i ↦
    (hXm i).comp measurable_fst |>.prodMk ((hYm i).comp measurable_snd)
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmXY i).aemeasurable]
  let zip : (ι → α) × (ι → β) → (ι → α × β) := fun q i ↦ (q.1 i, q.2 i)
  have hzip_mp : MeasurePreserving zip
      ((Measure.pi fun i ↦ μ₁.map (X i)).prod (Measure.pi fun i ↦ μ₂.map (Y i)))
      (Measure.pi fun i ↦ (μ₁.map (X i)).prod (μ₂.map (Y i))) :=
    (measurePreserving_arrowProdEquivProdArrow α β ι _ _).symm
  have hXmap := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hXm i).aemeasurable).1 hX
  have hYmap := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hYm i).aemeasurable).1 hY
  have hmX : Measurable fun ω₁ i ↦ X i ω₁ := measurable_pi_iff.2 hXm
  have hmY : Measurable fun ω₂ i ↦ Y i ω₂ := measurable_pi_iff.2 hYm
  calc (μ₁.prod μ₂).map (fun p i ↦ (X i p.1, Y i p.2))
      = (μ₁.prod μ₂).map (zip ∘ Prod.map (fun ω₁ i ↦ X i ω₁) (fun ω₂ i ↦ Y i ω₂)) := rfl
    _ = ((μ₁.map (fun ω₁ i ↦ X i ω₁)).prod (μ₂.map (fun ω₂ i ↦ Y i ω₂))).map zip := by
        rw [← Measure.map_map hzip_mp.measurable (hmX.prodMap hmY),
          ← Measure.map_prod_map _ _ hmX hmY]
    _ = ((Measure.pi fun i ↦ μ₁.map (X i)).prod (Measure.pi fun i ↦ μ₂.map (Y i))).map zip := by
        rw [hXmap, hYmap]
    _ = Measure.pi fun i ↦ (μ₁.map (X i)).prod (μ₂.map (Y i)) := hzip_mp.map_eq
    _ = Measure.pi fun i ↦ (μ₁.prod μ₂).map (fun p ↦ (X i p.1, Y i p.2)) := by
        congr 1; funext i; rw [Measure.map_prod_map _ _ (hXm i) (hYm i)]; rfl

private lemma measurable_pairGreedyEdges_comp {L : ℕ} (H : RandomIFS L) (a : ℝ)
    {T : Set ℝ} (hT : MeasurableSet T) (r : ℕ) {W : Set ℝ} (hW : MeasurableSet W)
    (α0 β0 : ℝ) (K_step : ℕ) {α : Type*} [MeasurableSpace α]
    {g : α → SampleSpace L × SampleSpace L} (hg : Measurable g) {f : α → ℝ} (hf : Measurable f) :
    Measurable fun q ↦ ((pairGreedyEdges H a (g q) T r (f q) W α0 β0 K_step).card : ℝ) := by
  change Measurable fun q ↦
    ((greedyDisjointMatching (filteredPairEdges H a (g q) T r (f q) W α0 β0 K_step)
      K_step).card : ℝ)
  refine measurable_finsetFun (fun q ↦ filteredPairEdges H a (g q) T r (f q) W α0 β0 K_step)
    (fun j ↦ ?_) (fun S ↦ ((greedyDisjointMatching S K_step).card : ℝ))
  simpa only [Set.preimage_ofPred_eq] using
    (measurableSet_mem_filteredPairEdges H a hT r hW α0 β0 K_step j).preimage (hg.prodMk hf)

private lemma measurable_sum_pairGreedyEdges {L : ℕ} (H : RandomIFS L) (a : ℝ)
    {T : Set ℝ} (hT : MeasurableSet T) {W : Set ℝ} (hW : MeasurableSet W)
    (α0 β0 : ℝ) (m r N_prev K_step : ℕ) (x : ℝ) :
    Measurable fun q : ((preWords L m → (Fin L → ℝ)) × (preWords L m → (Fin L → ℝ))) ×
        ((postWords L m → (Fin L → ℝ)) × (postWords L m → (Fin L → ℝ))) ↦
      ∑ e ∈ pickDisjointMatching
          (landingPairBranchSet H a (preExtSample m q.1.1, preExtSample m q.1.2) m x T) N_prev,
        ((pairGreedyEdges H a (postShiftSample m q.2.1 e.1, postShiftSample m q.2.2 e.2) T r
          (pairIterInvMap H a (preExtSample m q.1.1, preExtSample m q.1.2)
            (List.ofFn e.1) (List.ofFn e.2) x)
          W α0 β0 K_step).card : ℝ) := by
  classical
  let PrePair := (preWords L m → (Fin L → ℝ)) × (preWords L m → (Fin L → ℝ))
  let PostPair := (postWords L m → (Fin L → ℝ)) × (postWords L m → (Fin L → ℝ))
  let preExtPair : PrePair → SampleSpace L × SampleSpace L := fun q₁ ↦
    (preExtSample m q₁.1, preExtSample m q₁.2)
  have hpreExtPair_meas : Measurable preExtPair :=
    ((measurable_preExtSample m).comp measurable_fst).prodMk
      ((measurable_preExtSample m).comp measurable_snd)
  let I : PrePair → Finset ((Fin m → Fin L) × (Fin m → Fin L)) := fun q₁ ↦
    pickDisjointMatching (landingPairBranchSet H a (preExtPair q₁) m x T) N_prev
  have h_eq : (fun q : PrePair × PostPair ↦ ∑ e ∈ I q.1, ((pairGreedyEdges H a
      (postShiftSample m q.2.1 e.1, postShiftSample m q.2.2 e.2) T r
      (pairIterInvMap H a (preExtPair q.1) (List.ofFn e.1) (List.ofFn e.2) x)
      W α0 β0 K_step).card : ℝ)) = fun q ↦ ∑ e : (Fin m → Fin L) × (Fin m → Fin L),
        if e ∈ I q.1 then ((pairGreedyEdges H a
          (postShiftSample m q.2.1 e.1, postShiftSample m q.2.2 e.2) T r
          (pairIterInvMap H a (preExtPair q.1) (List.ofFn e.1) (List.ofFn e.2) x)
          W α0 β0 K_step).card : ℝ) else 0 := by
    ext ⟨q₁, q₂⟩; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e; simp
  rw [h_eq]
  refine Finset.measurable_sum _ fun e _ ↦ Measurable.ite ?_ ?_ measurable_const
  · have hmI : Measurable (fun q : PrePair × PostPair ↦
        if e ∈ I q.1 then (1 : ℝ) else 0) :=
      (measurable_finsetFun (fun q₁ ↦ landingPairBranchSet H a (preExtPair q₁) m x T)
        (fun w ↦ by
          have hset : {q₁ : PrePair | w ∈ landingPairBranchSet H a (preExtPair q₁) m x T} =
              (fun q₁ ↦ pairIterInvMap H a (preExtPair q₁) (List.ofFn w.1)
                (List.ofFn w.2) x) ⁻¹' T := by
            ext q₁; simp [mem_landingPairBranchSet]
          rw [hset]
          exact hT.preimage ((measurable_pairIterInvMap_prod H a _ _).comp
            (hpreExtPair_meas.prodMk measurable_const)))
        (fun S ↦ if e ∈ pickDisjointMatching S N_prev then (1 : ℝ) else 0)).comp measurable_fst
    rw [show {q : PrePair × PostPair | e ∈ I q.1} =
        (fun q : PrePair × PostPair ↦ if e ∈ I q.1 then (1 : ℝ) else 0) ⁻¹' {(1 : ℝ)} by
      ext q; simp]
    exact (measurableSet_singleton (1 : ℝ)).preimage hmI
  · exact measurable_pairGreedyEdges_comp H a hT r hW α0 β0 K_step
      ((((measurable_postShiftSample m e.1).comp measurable_fst).prodMk
        ((measurable_postShiftSample m e.2).comp measurable_snd)).comp measurable_snd)
      ((measurable_pairIterInvMap_prod H a (List.ofFn e.1) (List.ofFn e.2)).comp
        ((hpreExtPair_meas.comp measurable_fst).prodMk measurable_const))

private lemma cramer_step_cond_pair {L M : ℕ} (hL : 0 < L) (H : RandomIFS L) (hM : 0 < M)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a)
    (t θ : Fin M → ℝ) (hθ : ∀ i, 0 < θ i) {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η)
    {r K_step : ℕ} (hK1 : 1 ≤ K_step)
    (hmean_r : ∀ z ∈ typeSpace a t θ ε,
      6 < ∫ p, ((pairGreedyEdges H a p (typeSpace a t θ ε) r z
        (typeSpace a t θ (ε + η)) (tildeAlpha a t θ) (tildeBeta a t θ) K_step).card : ℝ)
        ∂(H.probMeasure.prod H.probMeasure))
    {m N_prev : ℕ} (hN : 0 < N_prev) {A : Set (SampleSpace L × SampleSpace L)}
    (hA_meas : MeasurableSet A)
    (hA_pref : ∀ p₁ p₂ : SampleSpace L × SampleSpace L,
      (∀ u : List (Fin L), u.length < m → p₁.1 u = p₂.1 u) →
      (∀ u : List (Fin L), u.length < m → p₁.2 u = p₂.2 u) → (p₁ ∈ A ↔ p₂ ∈ A))
    {x : ℝ} (hA_cnt : ∀ p ∈ A, HasDisjointPairMatching H a p m x (typeSpace a t θ ε) N_prev) :
    (H.probMeasure.prod H.probMeasure).real
        (A ∩ {p | ¬ HasDisjointPairMatching H a p (m + r) x (typeSpace a t θ (ε + η))
          (2 * N_prev)}) ≤
      (cramerTau L r) ^ N_prev * (H.probMeasure.prod H.probMeasure).real A := by
  classical
  have hTε_meas := measurableSet_typeSpace hM ha0 ha1 t hθ hε0
  have hW_meas := measurableSet_typeSpace hM ha0 ha1 t hθ (add_pos hε0 hη0)
  let PrePair := (preWords L m → (Fin L → ℝ)) × (preWords L m → (Fin L → ℝ))
  let PostPair := (postWords L m → (Fin L → ℝ)) × (postWords L m → (Fin L → ℝ))
  let μpre : Measure PrePair := (preProbMeasure H m).prod (preProbMeasure H m)
  let μpost : Measure PostPair := (postProbMeasure H m).prod (postProbMeasure H m)
  let joinPair : PrePair × PostPair → SampleSpace L × SampleSpace L := fun q ↦
    (joinSample m (q.1.1, q.2.1), joinSample m (q.1.2, q.2.2))
  have hjoinPair_mp : MeasurePreserving joinPair (μpre.prod μpost)
      (H.probMeasure.prod H.probMeasure) :=
    ((measurePreserving_joinSample H m).prod (measurePreserving_joinSample H m)).comp
      (prod_prod_map_comm_mp (preProbMeasure H m) (postProbMeasure H m)
        (preProbMeasure H m) (postProbMeasure H m))
  let preExtPair : PrePair → SampleSpace L × SampleSpace L := fun q₁ ↦
    (preExtSample m q₁.1, preExtSample m q₁.2)
  have hpreExtPair_meas : Measurable preExtPair :=
    ((measurable_preExtSample m).comp measurable_fst).prodMk
      ((measurable_preExtSample m).comp measurable_snd)
  let A₁ : Set PrePair := preExtPair ⁻¹' A
  let I : PrePair → Finset ((Fin m → Fin L) × (Fin m → Fin L)) := fun q₁ ↦
    pickDisjointMatching (landingPairBranchSet H a (preExtPair q₁) m x (typeSpace a t θ ε)) N_prev
  let xw : PrePair → ((Fin m → Fin L) × (Fin m → Fin L)) → ℝ := fun q₁ e ↦
    pairIterInvMap H a (preExtPair q₁) (List.ofFn e.1) (List.ofFn e.2) x
  let postShiftPair (q₂ : PostPair) (e : (Fin m → Fin L) × (Fin m → Fin L)) :
      SampleSpace L × SampleSpace L :=
    (postShiftSample m q₂.1 e.1, postShiftSample m q₂.2 e.2)
  let Z : PrePair → ((Fin m → Fin L) × (Fin m → Fin L)) → PostPair → ℝ := fun q₁ e q₂ ↦
    ((pairGreedyEdges H a (postShiftPair q₂ e) (typeSpace a t θ ε) r (xw q₁ e)
      (typeSpace a t θ (ε + η)) (tildeAlpha a t θ) (tildeBeta a t θ) K_step).card : ℝ)
  have hm_cnt : ∀ q₁ ∈ A₁,
      ∃ M ⊆ landingPairBranchSet H a (preExtPair q₁) m x (typeSpace a t θ ε),
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧ N_prev ≤ M.card :=
    fun q₁ hq₁ ↦ (hasDisjointPairMatching_def _ _ _ _ _ _ _).1 (hA_cnt (preExtPair q₁) hq₁)
  have hcard : ∀ q₁ ∈ A₁, N_prev ≤ (I q₁).card := fun q₁ hq₁ ↦
    (pickDisjointMatching_spec (hm_cnt q₁ hq₁)).2.2
  have hindep : ∀ q₁ ∈ A₁, iIndepFun (fun (e : I q₁) ↦ Z q₁ e.1) μpost := fun q₁ hq₁ ↦ by
    have hdisj := (pickDisjointMatching_spec (hm_cnt q₁ hq₁)).2.1
    have hinj1 : Function.Injective (fun e : I q₁ ↦ e.1.1) := fun e₁ e₂ heq ↦
      Subtype.ext (by_contra fun hne ↦ (hdisj e₁.1 e₁.2 e₂.1 e₂.2 hne).1 heq)
    have hinj2 : Function.Injective (fun e : I q₁ ↦ e.1.2) := fun e₁ e₂ heq ↦
      Subtype.ext (by_contra fun hne ↦ (hdisj e₁.1 e₁.2 e₂.1 e₂.2 hne).2 heq)
    have h_postInd := iIndepFun_prod_of_iIndepFun
      (fun (e : I q₁) ↦ measurable_postShiftSample m e.1.1)
      (fun (e : I q₁) ↦ measurable_postShiftSample m e.1.2)
      ((iIndepFun_postShiftSample H m).precomp hinj1)
      ((iIndepFun_postShiftSample H m).precomp hinj2)
    exact h_postInd.comp (fun (e : I q₁) (p : SampleSpace L × SampleSpace L) ↦
        ((pairGreedyEdges H a p (typeSpace a t θ ε) r (xw q₁ e.1)
          (typeSpace a t θ (ε + η)) (tildeAlpha a t θ) (tildeBeta a t θ) K_step).card : ℝ))
      fun e ↦ measurable_pairGreedyEdges_comp H a hTε_meas r hW_meas
        (tildeAlpha a t θ) (tildeBeta a t θ) K_step measurable_id measurable_const
  have hmeasZ : ∀ q₁ ∈ A₁, ∀ e ∈ I q₁, Measurable (Z q₁ e) := fun q₁ _ e _ ↦
    measurable_pairGreedyEdges_comp H a hTε_meas r hW_meas (tildeAlpha a t θ) (tildeBeta a t θ)
      K_step (((measurable_postShiftSample m e.1).comp measurable_fst).prodMk
        ((measurable_postShiftSample m e.2).comp measurable_snd)) measurable_const
  have hdeg := fun p z ↦
    filteredPairEdges_fiber_card_le H hM ha0 ha1 t θ hθ (δ := ε + η)
      (typeSpace a t θ ε) r z p K_step
  have hbdd : ∀ q₁ ∈ A₁, ∀ e ∈ I q₁, ∀ᵐ q₂ ∂μpost, Z q₁ e q₂ ∈ Icc 0 ((L : ℝ) ^ r) :=
    fun q₁ _ e _ ↦ ae_of_all _ fun q₂ ↦ ⟨Nat.cast_nonneg _, by
      have hdisj := (greedyDisjointMatching_spec (filteredPairEdges H a (postShiftPair q₂ e)
        (typeSpace a t θ ε) r (xw q₁ e) (typeSpace a t θ (ε + η)) (tildeAlpha a t θ)
        (tildeBeta a t θ) K_step) hK1 (hdeg _ _).1 (hdeg _ _).2).2.1
      dsimp only [Z, pairGreedyEdges]
      have hle : ((greedyDisjointMatching (filteredPairEdges H a (postShiftPair q₂ e)
          (typeSpace a t θ ε) r (xw q₁ e) (typeSpace a t θ (ε + η)) (tildeAlpha a t θ)
          (tildeBeta a t θ) K_step) K_step).card : ℝ) ≤ (Fintype.card (Fin r → Fin L) : ℝ) :=
        Nat.cast_le.2 (card_disjoint_pair_le hdisj)
      simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hle⟩
  have hmean : ∀ q₁ ∈ A₁, ∀ e ∈ I q₁, 6 < ∫ q₂, Z q₁ e q₂ ∂μpost := fun q₁ hq₁ e he ↦ by
    have hmp : MeasurePreserving (postShiftPair · e) μpost (H.probMeasure.prod H.probMeasure) :=
      (measurePreserving_postShiftSample H m e.1).prod (measurePreserving_postShiftSample H m e.2)
    have hf_meas : Measurable fun p : SampleSpace L × SampleSpace L ↦
        ((pairGreedyEdges H a p (typeSpace a t θ ε) r (xw q₁ e) (typeSpace a t θ (ε + η))
          (tildeAlpha a t θ) (tildeBeta a t θ) K_step).card : ℝ) :=
      measurable_pairGreedyEdges_comp H a hTε_meas r hW_meas (tildeAlpha a t θ) (tildeBeta a t θ)
        K_step measurable_id measurable_const
    have hint_eq : ∫ q₂, Z q₁ e q₂ ∂μpost =
        ∫ p, ((pairGreedyEdges H a p (typeSpace a t θ ε) r (xw q₁ e) (typeSpace a t θ (ε + η))
          (tildeAlpha a t θ) (tildeBeta a t θ) K_step).card : ℝ)
          ∂(H.probMeasure.prod H.probMeasure) := by
      dsimp only [Z]; conv_rhs => rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hf_meas.aestronglyMeasurable)).symm
    have hmem_Tε : xw q₁ e ∈ typeSpace a t θ ε :=
      mem_landingPairBranchSet.1 ((pickDisjointMatching_spec (hm_cnt q₁ hq₁)).1 he)
    rw [hint_eq]; exact hmean_r (xw q₁ e) hmem_Tε
  have hjoint := measurable_sum_pairGreedyEdges H a hTε_meas hW_meas
    (tildeAlpha a t θ) (tildeBeta a t θ) m r N_prev K_step x
  have hcramer := cramer_tail_bound_prod (μ₁ := μpre) (μ₂ := μpost) (r := r) hL hN
    (hA_meas.preimage hpreExtPair_meas) hcard hindep hmeasZ hbdd hmean hjoint
  have hjoin_eq_A : ∀ q₁ q₂, joinPair (q₁, q₂) ∈ A ↔ q₁ ∈ A₁ := fun q₁ q₂ ↦
    hA_pref _ _ (fun u hu ↦ by simp [joinPair, preExtPair, joinSample_def, preExtSample_def, hu])
      (fun u hu ↦ by simp [joinPair, preExtPair, joinSample_def, preExtSample_def, hu])
  have hsub : joinPair ⁻¹' (A ∩ {p | ¬ HasDisjointPairMatching H a p (m + r) x
        (typeSpace a t θ (ε + η)) (2 * N_prev)}) ⊆
      {q : PrePair × PostPair | q.1 ∈ A₁ ∧ ∑ e ∈ I q.1, Z q.1 e q.2 ≤ 2 * (N_prev : ℝ)} := by
    rintro ⟨q₁, q₂⟩ ⟨hA_mem, hnotM⟩
    have hq₁ : q₁ ∈ A₁ := (hjoin_eq_A q₁ q₂).1 hA_mem
    refine ⟨hq₁, ?_⟩
    by_contra hgt; push Not at hgt
    have hM_disj := (pickDisjointMatching_spec (hA_cnt (preExtPair q₁) hq₁)).2.1
    let Nsub (e : (Fin m → Fin L) × (Fin m → Fin L)) := pairGreedyEdges H a (postShiftPair q₂ e)
      (typeSpace a t θ ε) r (xw q₁ e) (typeSpace a t θ (ε + η)) (tildeAlpha a t θ)
      (tildeBeta a t θ) K_step
    have hN_sub : ∀ e ∈ I q₁, Nsub e ⊆ survivingPairBranchSet H a
        (shiftSample (joinPair (q₁, q₂)).1 (List.ofFn e.1),
         shiftSample (joinPair (q₁, q₂)).2 (List.ofFn e.2)) (typeSpace a t θ ε) r
        (pairIterInvMap H a (joinPair (q₁, q₂)) (List.ofFn e.1) (List.ofFn e.2) x)
        (typeSpace a t θ (ε + η)) := fun e _ ↦ by
      rw [show shiftSample (joinPair (q₁, q₂)).1 (List.ofFn e.1) = postShiftSample m q₂.1 e.1
          from shiftSample_joinSample m q₁.1 q₂.1 e.1,
        show shiftSample (joinPair (q₁, q₂)).2 (List.ofFn e.2) = postShiftSample m q₂.2 e.2
          from shiftSample_joinSample m q₁.2 q₂.2 e.2,
        show pairIterInvMap H a (joinPair (q₁, q₂)) (List.ofFn e.1) (List.ofFn e.2) x =
          xw q₁ e from by
          simp only [xw, pairIterInvMap_def, pairTWord_def, joinPair, preExtPair]
          rw [tWord_joinSample_eq H m q₁.1 q₂.1 (by simp),
            tWord_joinSample_eq H m q₁.2 q₂.2 (by simp)]]
      exact (greedyDisjointMatching_spec _ hK1 (hdeg _ _).1 (hdeg _ _).2).1.trans
        (Finset.filter_subset _ _)
    have hN_disj : ∀ e ∈ I q₁, ∀ j₁ ∈ Nsub e, ∀ j₂ ∈ Nsub e, j₁ ≠ j₂ →
        j₁.1 ≠ j₂.1 ∧ j₁.2 ≠ j₂.2 := fun e _ ↦
      (greedyDisjointMatching_spec _ hK1 (hdeg _ _).1 (hdeg _ _).2).2.1
    have hconcat := hasDisjointPairMatching_concat H ha0 hr Nsub hM_disj hN_sub hN_disj
    have hcard_le : 2 * N_prev ≤ ∑ e ∈ I q₁, (Nsub e).card := by
      have hcast : ((2 * N_prev : ℕ) : ℝ) < ((∑ e ∈ I q₁, (Nsub e).card : ℕ) : ℝ) := by
        push_cast; exact hgt
      exact (Nat.cast_lt (α := ℝ).1 hcast).le
    exact hnotM (by
      obtain ⟨Mc, hMc1, hMc2, hMc3⟩ := hconcat
      exact ⟨Mc, hMc1, hMc2, hcard_le.trans hMc3⟩)
  have hE_meas : MeasurableSet
      (A ∩ {p | ¬ HasDisjointPairMatching H a p (m + r) x (typeSpace a t θ (ε + η))
        (2 * N_prev)}) :=
    hA_meas.inter (measurableSet_hasDisjointPairMatching_comp H a (m + r) hW_meas
      (2 * N_prev) measurable_id measurable_const).compl
  have hA_real : μpre.real A₁ = (H.probMeasure.prod H.probMeasure).real A := by
    rw [← hjoinPair_mp.measureReal_preimage hA_meas.nullMeasurableSet,
      show joinPair ⁻¹' A = A₁ ×ˢ Set.univ from Set.ext fun ⟨q₁, q₂⟩ ↦ by
        simp only [mem_preimage, mem_prod, mem_univ, and_true]; exact hjoin_eq_A q₁ q₂]
    simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one]
  rw [← hjoinPair_mp.measureReal_preimage hE_meas.nullMeasurableSet, ← hA_real]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hcramer

/-- Provides `(ε, η, r)` with `0 < ε`, `0 < η`, `ε + η < epsMain D a`, `1 ≤ r` satisfying the
conditional Cramér doubling inequality for coordinate-disjoint pair matchings. -/
theorem exists_pairMatching_cramer_params {L : ℕ} (H : RandomIFS L) (hL : 0 < L)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr : ∀ i, H.r i = a)
    (hlo : 1 / 2 < H.simDim) (hhi : H.simDim < 1) :
    let D := differenceRIFS H ha0 ha1 hr
    ∃ (ε η : ℝ) (r : ℕ), 0 < ε ∧ 0 < η ∧ ε + η < epsMain D a ∧ 1 ≤ r ∧
      ∀ {m N_prev : ℕ} (_hN : 0 < N_prev) {A : Set (SampleSpace L × SampleSpace L)}
        (_hA_meas : MeasurableSet A)
        (_hA_pref : ∀ p₁ p₂ : SampleSpace L × SampleSpace L,
          (∀ u : List (Fin L), u.length < m → p₁.1 u = p₂.1 u) →
          (∀ u : List (Fin L), u.length < m → p₁.2 u = p₂.2 u) → (p₁ ∈ A ↔ p₂ ∈ A))
        {x : ℝ}
        (_hA_cnt : ∀ p ∈ A, HasDisjointPairMatching H a p m x (typeSpace a D.t D.θ ε) N_prev),
        (H.probMeasure.prod H.probMeasure).real
            (A ∩ {p | ¬ HasDisjointPairMatching H a p (m + r) x
              (typeSpace a D.t D.θ (ε + η)) (2 * N_prev)}) ≤
          (cramerTau L r) ^ N_prev * (H.probMeasure.prod H.probMeasure).real A := by
  let D := differenceRIFS H ha0 ha1 hr
  have hDL : 0 < L * L := mul_pos hL hL
  have hθD : ∀ k, 0 < D.θ k := fun k ↦ (D.isDensity k).θ_pos
  obtain ⟨ε, η, r, K_step, hε0, hη0, hεη_main, hr1, hK1, hmean_r⟩ :=
    exists_r_K_disjointMatching_mean_gt H hL ha0 ha1 hr hlo hhi
  exact ⟨ε, η, r, hε0, hη0, hεη_main, hr1, fun {_m N_prev} hN {_A} hA_meas hA_pref {_x} hA_cnt ↦
    cramer_step_cond_pair hL H hDL ha0 ha1 hr D.t D.θ hθD hε0 hη0 hK1
      (fun z hz ↦ hmean_r ⟨z, hz⟩) hN hA_meas hA_pref hA_cnt⟩

end DisjointPairMatching

end Papers.arxiv_2305_00246
