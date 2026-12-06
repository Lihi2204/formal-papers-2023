module

/- Source paper attribution (adapted work):
M. N. M. van Lieshout, "Optimal decision rules for marked point process models",
arXiv:2309.03752 (v1, 2023-09-07), https://arxiv.org/abs/2309.03752.
Copyright © 2023 M. N. M. van Lieshout.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Sec. 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Spatial Marked Point Patterns, Thinning Operators, and Simple State Space `𝒳`

This module formalizes the spatial marked point configuration state space `𝒳`
(`SimpleMarkedPattern W K`), its standard Borel measurability, canonical lexicographic finite-subset
enumeration, measurable finite-action argmax selection, German and French thinning operators, and
mark-sum rewards for `arXiv:2309.03752v1` (Sections 1 and 2.1).

## Main declarations

- `Papers.arxiv_2309_03752.Plane`,
  `Papers.arxiv_2309_03752.Mark`: two-dimensional Euclidean space `ℝ²` and compact
  mark interval `[0, K]`.
- `Papers.arxiv_2309_03752.IsSimpleMarkedSet`,
  `Papers.arxiv_2309_03752.SimpleMarkedPattern`: state space `𝒳` of finite simple
  marked point patterns on `W ⊆ ℝ²` with marks in `[0, K]`, its standard Borel structure
  (`standardBorelSpace_simpleMarkedPattern`), finite operations (`toFinset`, `card`, `empty`,
  `PartialOrder`, `actions`).
- `Papers.arxiv_2309_03752.markedPtLt`,
  `Papers.arxiv_2309_03752.IsSortedTuple`,
  `Papers.arxiv_2309_03752.SortedTuple`,
  `Papers.arxiv_2309_03752.SimpleMarkedPattern.toSortedTuple`,
  `Papers.arxiv_2309_03752.SimpleMarkedPattern.subOfMask`,
  `Papers.arxiv_2309_03752.SimpleMarkedPattern.exists_measurable_argmax_actions`,
  `Papers.arxiv_2309_03752.SimpleMarkedPattern.exists_measurable_argmax_actions_real`:
  strict lexicographic order, measurable sorted-tuple decoding via Lusin embeddings, measurable
  Boolean-mask subset selection, and measurable finite-action argmax selection.
- `Papers.arxiv_2309_03752.frenchThinRetained`,
  `Papers.arxiv_2309_03752.germanThinRemoved`,
  `Papers.arxiv_2309_03752.germanThinRetained`,
  `Papers.arxiv_2309_03752.markReward`,
  `Papers.arxiv_2309_03752.not_bddAbove_range_markReward`: mark-threshold thinning
  operators, stationary mark-sum reward, joint measurability, and
  unboundedness on infinite compact windows.

## Source correspondence

- `mdp-arxiv.tex` (`arXiv:2309.03752v1`):
  - Section 1 (lines 142–158): `frenchThinRetained`, `germanThinRemoved`,
    `germanThinRetained`.
  - Section 2.1 (lines 182–199, line 286):
    `IsSimpleMarkedSet`, `SimpleMarkedPattern`, `measurableSet_isSimpleMarkedSet`,
    `standardBorelSpace_simpleMarkedPattern`, `SimpleMarkedPattern.actions`, `markReward`,
    `not_bddAbove_range_markReward`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_03752

open Bornology Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology


/-! ### 1. Ambient Euclidean plane, mark interval, and measurability helpers -/

/-- Two-dimensional Euclidean space `ℝ²` serving as the spatial ground domain. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Mark interval `[0, K] ⊆ ℝ` for marked spatial point configurations. -/
abbrev Mark (K : ℝ) : Type := Set.Icc (0 : ℝ) K

lemma isBounded_windowProd {W : Set Plane} (hW : IsCompact W) (K : ℝ) :
    IsBounded (W ×ˢ (Set.univ : Set (Mark K))) :=
  hW.isBounded.prod isCompact_univ.isBounded

lemma measurableSet_windowProd {W : Set Plane} (hW : IsCompact W) (K : ℝ) :
    MeasurableSet (W ×ˢ (Set.univ : Set (Mark K))) :=
  hW.isClosed.measurableSet.prod MeasurableSet.univ

lemma measurableSet_pts_subset_and_pairwise {W : Set Plane} (hW : IsCompact W) (K : ℝ)
    {R : (Plane × Mark K) × (Plane × Mark K) → Prop} (hR : MeasurableSet {q | R q}) :
    MeasurableSet {ω : PointConfig (Plane × Mark K) |
      ω.pts ⊆ W ×ˢ Set.univ ∧
        ∀ ⦃p₁⦄, p₁ ∈ ω.pts → ∀ ⦃p₂⦄, p₂ ∈ ω.pts → p₁ ≠ p₂ → ¬ R (p₁, p₂)} := by
  let S := Plane × Mark K; let D : Set S := W ×ˢ Set.univ
  have hDb : IsBounded D := isBounded_windowProd hW K
  have hDm : MeasurableSet D := measurableSet_windowProd hW K
  have hsub_meas : MeasurableSet {ω : PointConfig S | ω.pts ⊆ D} := by
    convert measurableSet_pts_inter_eq_empty hDm.compl using 1
    ext ω; simp [subset_def, eq_empty_iff_forall_notMem]
  let g₁ : (PointConfig S × S) × S → ℝ≥0∞ :=
    fun r ↦ {q : S × S | R q}.indicator (1 : S × S → ℝ≥0∞) (r.1.2, r.2)
  have hg₁ : Measurable g₁ :=
    (measurable_one.indicator hR).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let g₂ : PointConfig S × S → ℝ≥0∞ := fun q ↦ ∑' y : ↑((q.1.erasePt q.2).pts ∩ D), g₁ (q, y.1)
  have hg₂ : Measurable g₂ := (measurable_tsum_window_prod hDb hDm hg₁).comp
    (measurable_id.prodMk (measurable_erasePt_pair.comp (measurable_snd.prodMk measurable_fst)))
  let Φ : PointConfig S → ℝ≥0∞ := fun ω ↦ ∑' x : ↑(ω.pts ∩ D), g₂ (ω, x.1)
  have hΦ : Measurable Φ :=
    (measurable_tsum_window_prod hDb hDm hg₂).comp (measurable_id.prodMk measurable_id)
  convert hsub_meas.inter (measurableSet_eq_fun hΦ (measurable_const (a := (0 : ℝ≥0∞)))) using 1
  ext ω; simp only [mem_ofPred_eq, mem_inter_iff]; apply and_congr_right; intro hsub
  refine ⟨fun h ↦ ?_, fun hΦ0 p₁ hp₁ p₂ hp₂ hne hRp ↦ ?_⟩
  · refine tsum_eq_zero_iff.mpr fun p₁ ↦ tsum_eq_zero_iff.mpr fun p₂ ↦ ?_
    have hp₁' : p₁.1 ∈ ω.pts := p₁.2.1
    have hp₂' : p₂.1 ∈ ω.pts ∧ p₂.1 ≠ p₁.1 := by simpa using p₂.2.1
    exact indicator_of_notMem (h hp₁' hp₂'.1 (Ne.symm hp₂'.2)) _
  · have hx0 : g₂ (ω, p₁) = 0 := tsum_eq_zero_iff.mp hΦ0 ⟨p₁, hp₁, hsub hp₁⟩
    have hy0 : g₁ ((ω, p₁), p₂) = 0 := by
      refine tsum_eq_zero_iff.mp hx0 ⟨p₂, ?_, hsub hp₂⟩
      rw [PointConfig.pts_erasePt]; exact ⟨hp₂, Ne.symm hne⟩
    have hmem : (p₁, p₂) ∈ {q : S × S | R q} := hRp
    simp [g₁, hmem] at hy0

lemma standardBorelSpace_of_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) : StandardBorelSpace β := by
  obtain ⟨τ, hB, hP⟩ := (inferInstance : StandardBorelSpace α).polish
  let τβ : TopologicalSpace β := TopologicalSpace.induced e.symm τ
  exact ⟨⟨τβ, @MeasurableEmbedding.borelSpace _ _ _ τβ _ τ hB e.symm e.symm.measurableEmbedding
    ⟨rfl⟩, @Equiv.polishSpace_induced _ _ τ hP e.symm.toEquiv⟩⟩

lemma countablySeparated_of_measurable_injective {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [hβ : MeasurableSpace.CountablySeparated β] {f : α → β}
    (hf : Measurable f) (hinj : Function.Injective f) :
    MeasurableSpace.CountablySeparated α := by
  obtain ⟨S, hSc, hSm, hS⟩ := hβ.countably_separated
  refine ⟨⟨preimage f '' S, hSc.image _, ?_, fun x _ y _ hxy ↦ hinj ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hf (hSm s hs)
  · exact hS _ (mem_univ _) _ (mem_univ _) fun s hs ↦ hxy _ ⟨s, hs, rfl⟩

lemma measurableSingletonClass_of_measurable_injective {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : α → β}
    (hf : Measurable f) (hinj : Function.Injective f) : MeasurableSingletonClass α :=
  ⟨fun x ↦ by
    rw [show ({x} : Set α) = f ⁻¹' {f x} by ext y; simp [hinj.eq_iff]]
    exact hf (measurableSet_singleton (f x))⟩

lemma measurable_dite_mem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {s : Set α} (hs : MeasurableSet s) {f : s → β} {g : α → β}
    (hf : Measurable f) (hg : Measurable g) [DecidablePred (· ∈ s)] :
    Measurable fun a ↦ if ha : a ∈ s then f ⟨a, ha⟩ else g a := by
  intro t ht
  have heq : (fun a ↦ if ha : a ∈ s then f ⟨a, ha⟩ else g a) ⁻¹' t =
      Subtype.val '' (f ⁻¹' t) ∪ (sᶜ ∩ g ⁻¹' t) := by
    ext a; by_cases ha : a ∈ s <;> simp [ha]
  rw [heq]
  exact ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr (hf ht)).union
    (hs.compl.inter (hg ht))

lemma measurable_of_countable_fibers {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    {c : α → γ} (hc : Measurable c) {F : γ → α → β} (hF : ∀ i, Measurable (F i)) :
    Measurable fun x ↦ F (c x) x := by
  intro t ht
  have heq : (fun x ↦ F (c x) x) ⁻¹' t = ⋃ i : γ, c ⁻¹' {i} ∩ F i ⁻¹' t := by
    ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨c x, rfl, hx⟩, fun ⟨i, hci, hxi⟩ ↦ hci.symm ▸ hxi⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ (hc (measurableSet_singleton i)).inter (hF i ht)

private lemma measurable_fin_argmax_aux {X L : Type*} [MeasurableSpace X] [LinearOrder L]
    [TopologicalSpace L] [OrderClosedTopology L] [SecondCountableTopology L]
    [MeasurableSpace L] [OpensMeasurableSpace L] [MeasurableSup₂ L] :
    ∀ {n : ℕ} (hn : 0 < n) {f : Fin n → X → L}, (∀ i, Measurable (f i)) →
      ∃ sel : X → Fin n, Measurable sel ∧
        ∀ x, f (sel x) x = Finset.univ.sup'
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ f i x)
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, f, _ => ⟨fun _ ↦ 0, measurable_const, fun x ↦ by simp⟩
  | m + 2, _, f, hf => by
    obtain ⟨sel', hsel'_meas, hsel'_max⟩ :=
      measurable_fin_argmax_aux (Nat.succ_pos m) (fun i ↦ hf i.castSucc)
    let sel : X → Fin (m + 2) := fun x ↦
      if f (Fin.last (m + 1)) x ≤ f (sel' x).castSucc x then (sel' x).castSucc
      else Fin.last (m + 1)
    have hsel_meas : Measurable sel :=
      Measurable.ite (measurableSet_le (hf (Fin.last (m + 1)))
        (measurable_of_countable_fibers hsel'_meas fun i ↦ hf i.castSucc))
        ((Measurable.of_discrete (f := Fin.castSucc)).comp hsel'_meas) measurable_const
    refine ⟨sel, hsel_meas, fun x ↦ ?_⟩
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 2) ↦ f i x) =
        max (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ f i.castSucc x))
          (f (Fin.last (m + 1)) x) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact le_max_of_le_left (Finset.le_sup' (fun k : Fin (m + 1) ↦ f k.castSucc x)
            (Finset.mem_univ j))
        · exact le_max_right _ _
      · refine max_le (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' (fun i ↦ f i x)
          (Finset.mem_univ j.castSucc)) (Finset.le_sup' (fun i ↦ f i x) (Finset.mem_univ _))
    rw [hsup, ← hsel'_max x]
    dsimp only [sel]; split_ifs with hle
    · exact (max_eq_left hle).symm
    · exact (max_eq_right (le_of_not_ge hle)).symm

private lemma measurable_fin_argmax_bool {X : Type*} [MeasurableSpace X] (m : ℕ)
    {L : Type*} [LinearOrder L] [TopologicalSpace L] [OrderClosedTopology L]
    [SecondCountableTopology L] [MeasurableSpace L] [OpensMeasurableSpace L] [MeasurableSup₂ L]
    {f : (Fin m → Bool) → X → L} (hf : ∀ i, Measurable (f i)) :
    ∃ sel : X → (Fin m → Bool), Measurable sel ∧
      ∀ x, f (sel x) x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin m → Bool)
  have hn : 0 < n :=
    Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ e (fun _ ↦ false))
  obtain ⟨sel, hsel_meas, hsel_max⟩ :=
    measurable_fin_argmax_aux hn (fun j ↦ hf (e.symm j))
  have hmeas : Measurable fun x ↦ e.symm (sel x) := by
    refine Measurable.of_eval fun k s _ ↦ ?_
    have hpre : (fun x ↦ e.symm (sel x) k) ⁻¹' s =
        sel ⁻¹' {j : Fin n | e.symm j k ∈ s} := by
      ext x; simp
    rw [hpre]
    exact hsel_meas (Set.to_countable _).measurableSet
  refine ⟨fun x ↦ e.symm (sel x), hmeas, fun x ↦ ?_⟩
  rw [hsel_max x]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' (fun i ↦ f i x) (Finset.mem_univ (e.symm j))
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    simpa using Finset.le_sup' (fun j ↦ f (e.symm j) x) (Finset.mem_univ (e i))

lemma exists_measurable_argmax_of_mask {S L : Type*} [MeasurableSpace S]
    [LinearOrder L] [TopologicalSpace L] [OrderClosedTopology L] [SecondCountableTopology L]
    [MeasurableSpace L] [OpensMeasurableSpace L] [MeasurableSup₂ L]
    {cardFn : S → ℕ} (hcard : Measurable cardFn)
    {actFn : S → Finset S} (hact_ne : ∀ x, (actFn x).Nonempty)
    {subFn : (m : ℕ) → (Fin m → Bool) → S → S}
    (hsub_meas : ∀ m mask, Measurable (subFn m mask))
    (hsub_mem : ∀ m mask x, subFn m mask x ∈ actFn x)
    (hrange : ∀ {m x}, cardFn x = m → range (fun mask ↦ subFn m mask x) = ↑(actFn x))
    {Q : S × S → L} (hQ : Measurable Q) :
    ∃ π : S → S, Measurable π ∧ (∀ x, π x ∈ actFn x) ∧
      ∀ x, Q (x, π x) = (actFn x).sup' (hact_ne x) (fun a ↦ Q (x, a)) := by
  have hstep (m : ℕ) : ∃ π_m : S → S, Measurable π_m ∧ (∀ x, π_m x ∈ actFn x) ∧
      ∀ x, cardFn x = m → Q (x, π_m x) = (actFn x).sup' (hact_ne x) (fun a ↦ Q (x, a)) := by
    obtain ⟨sel, hsel_meas, hsel_max⟩ := measurable_fin_argmax_bool m (X := S) (L := L)
      (f := fun mask x ↦ Q (x, subFn m mask x))
      (fun mask ↦ hQ.comp (measurable_id.prodMk (hsub_meas m mask)))
    refine ⟨fun x ↦ subFn m (sel x) x,
      measurable_of_countable_fibers hsel_meas (hsub_meas m),
      fun x ↦ hsub_mem m (sel x) x, fun x hx ↦ ?_⟩
    rw [hsel_max x]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun mask _ ↦ Finset.le_sup' (fun a ↦ Q (x, a)) (hsub_mem m mask x)
    · refine Finset.sup'_le _ _ fun a ha ↦ ?_
      obtain ⟨mask, rfl⟩ : a ∈ range (fun mask ↦ subFn m mask x) := (hrange hx).symm ▸ ha
      exact Finset.le_sup' (fun mask ↦ Q (x, subFn m mask x)) (Finset.mem_univ mask)
  choose π_m hπ_meas hπ_mem hπ_max using hstep
  exact ⟨fun x ↦ π_m (cardFn x) x, measurable_of_countable_fibers hcard hπ_meas,
    fun x ↦ hπ_mem (cardFn x) x, fun x ↦ hπ_max (cardFn x) x rfl⟩

/-! ### 2. Simple marked point patterns `𝒳` (`SimpleMarkedPattern W K`) -/

/-- A subset `s ⊆ Plane × Mark K` is a simple marked set on `W` if all spatial locations lie in `W`
and no two distinct marked points share the same spatial location. -/
@[expose]
def IsSimpleMarkedSet (W : Set Plane) (K : ℝ) (s : Set (Plane × Mark K)) : Prop :=
  s ⊆ W ×ˢ Set.univ ∧ ∀ ⦃p₁⦄, p₁ ∈ s → ∀ ⦃p₂⦄, p₂ ∈ s → p₁.1 = p₂.1 → p₁ = p₂

/-- Defining equation for `IsSimpleMarkedSet`. -/
theorem isSimpleMarkedSet_def (W : Set Plane) (K : ℝ) (s : Set (Plane × Mark K)) :
    IsSimpleMarkedSet W K s =
      (s ⊆ W ×ˢ Set.univ ∧ ∀ ⦃p₁⦄, p₁ ∈ s → ∀ ⦃p₂⦄, p₂ ∈ s → p₁.1 = p₂.1 → p₁ = p₂) := (rfl)

@[grind =]
theorem isSimpleMarkedSet_iff {W : Set Plane} {K : ℝ} {s : Set (Plane × Mark K)} :
    IsSimpleMarkedSet W K s ↔
      s ⊆ W ×ˢ Set.univ ∧ ∀ ⦃p₁⦄, p₁ ∈ s → ∀ ⦃p₂⦄, p₂ ∈ s → p₁.1 = p₂.1 → p₁ = p₂ :=
  Iff.rfl

/-- Subset heredity of `IsSimpleMarkedSet`. -/
theorem IsSimpleMarkedSet.subset {W : Set Plane} {K : ℝ} {s₁ s₂ : Set (Plane × Mark K)}
    (h : IsSimpleMarkedSet W K s₂) (hsub : s₁ ⊆ s₂) : IsSimpleMarkedSet W K s₁ :=
  ⟨hsub.trans h.1, fun _ hp₁ _ hp₂ heq ↦ h.2 (hsub hp₁) (hsub hp₂) heq⟩

/-- Monotonicity of `IsSimpleMarkedSet` in the spatial window `W`. -/
theorem IsSimpleMarkedSet.mono_window {W₁ W₂ : Set Plane} {K : ℝ} {s : Set (Plane × Mark K)}
    (hW : W₁ ⊆ W₂) (hs : IsSimpleMarkedSet W₁ K s) : IsSimpleMarkedSet W₂ K s :=
  ⟨hs.1.trans (prod_mono_left hW), hs.2⟩

/-- Every marked point of a simple marked set on `W` has spatial location in `W`. -/
theorem IsSimpleMarkedSet.fst_mem {W : Set Plane} {K : ℝ} {s : Set (Plane × Mark K)}
    (hs : IsSimpleMarkedSet W K s) {p : Plane × Mark K} (hp : p ∈ s) : p.1 ∈ W :=
  (hs.1 hp).1

/-- Ground-projection injectivity on a simple marked set. -/
theorem IsSimpleMarkedSet.injOn_fst {W : Set Plane} {K : ℝ} {s : Set (Plane × Mark K)}
    (hs : IsSimpleMarkedSet W K s) : Set.InjOn Prod.fst s :=
  fun _ hp₁ _ hp₂ heq ↦ hs.2 hp₁ hp₂ heq

/-- The empty set is a simple marked set on any window `W`. -/
theorem isSimpleMarkedSet_empty (W : Set Plane) (K : ℝ) : IsSimpleMarkedSet W K ∅ :=
  ⟨empty_subset _, fun _ hp ↦ False.elim hp⟩

/-- Characterization of singleton simple marked sets `{p}`. -/
@[grind =]
theorem isSimpleMarkedSet_singleton_iff {W : Set Plane} {K : ℝ} {p : Plane × Mark K} :
    IsSimpleMarkedSet W K {p} ↔ p.1 ∈ W := by
  simp [IsSimpleMarkedSet]

/-- A singleton `{p}` with `p.1 ∈ W` is a simple marked set. -/
theorem isSimpleMarkedSet_singleton {W : Set Plane} {K : ℝ} {p : Plane × Mark K} (hp : p.1 ∈ W) :
    IsSimpleMarkedSet W K {p} :=
  isSimpleMarkedSet_singleton_iff.mpr hp

/-- The union of two simple marked sets with disjoint spatial projections is simple marked. -/
theorem IsSimpleMarkedSet.disjoint_union {W : Set Plane} {K : ℝ} {s₁ s₂ : Set (Plane × Mark K)}
    (h₁ : IsSimpleMarkedSet W K s₁) (h₂ : IsSimpleMarkedSet W K s₂)
    (hdisj : Disjoint (Prod.fst '' s₁) (Prod.fst '' s₂)) :
    IsSimpleMarkedSet W K (s₁ ∪ s₂) := by
  refine ⟨union_subset h₁.1 h₂.1, fun p₁ hp₁ p₂ hp₂ heq ↦ ?_⟩
  rcases hp₁ with hp₁ | hp₁ <;> rcases hp₂ with hp₂ | hp₂
  · exact h₁.2 hp₁ hp₂ heq
  · exact False.elim (Set.disjoint_left.mp hdisj ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq.symm⟩)
  · exact False.elim (Set.disjoint_left.mp hdisj ⟨p₂, hp₂, rfl⟩ ⟨p₁, hp₁, heq⟩)
  · exact h₂.2 hp₁ hp₂ heq

/-- Measurability of `{ω | IsSimpleMarkedSet W K ω.pts}` in `PointConfig (Plane × Mark K)` for
compact spatial windows `W`. -/
theorem measurableSet_isSimpleMarkedSet {W : Set Plane} (hW : IsCompact W) (K : ℝ) :
    MeasurableSet {ω : PointConfig (Plane × Mark K) | IsSimpleMarkedSet W K ω.pts} := by
  convert measurableSet_pts_subset_and_pairwise hW K
    (R := fun q ↦ q.1.1 = q.2.1)
    (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)) using 1
  ext ω; simp only [mem_ofPred_eq, IsSimpleMarkedSet]; refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h p₁ hp₁ p₂ hp₂ hne heq ↦ hne (h hp₁ hp₂ heq),
    fun h p₁ hp₁ p₂ hp₂ heq ↦ by_contra fun hne ↦ h hp₁ hp₂ hne heq⟩

/-- State space `𝒳` of finite simple marked point configurations on `W ⊆ ℝ²` with marks in
`[0, K]`. -/
@[ext]
structure SimpleMarkedPattern (W : Set Plane) (K : ℝ) where
  /-- Underlying point configuration in `Plane × Mark K`. -/
  cfg : PointConfig (Plane × Mark K)
  /-- Window containment and ground-location simplicity of `cfg.pts`. -/
  isSimpleMarked : IsSimpleMarkedSet W K cfg.pts

/-- Induced `σ`-algebra on `SimpleMarkedPattern W K` pulled back from `PointConfig`. -/
instance instMeasurableSpaceSimpleMarkedPattern (W : Set Plane) (K : ℝ) :
    MeasurableSpace (SimpleMarkedPattern W K) :=
  MeasurableSpace.comap SimpleMarkedPattern.cfg inferInstance

namespace SimpleMarkedPattern

@[simp]
theorem cfg_mk {W : Set Plane} {K : ℝ} (ω : PointConfig (Plane × Mark K))
    (hω : IsSimpleMarkedSet W K ω.pts) : (mk ω hω).cfg = ω := (rfl)

/-- Injectivity of `SimpleMarkedPattern.cfg`. -/
theorem cfg_injective {W : Set Plane} {K : ℝ} :
    Function.Injective (cfg (W := W) (K := K)) :=
  fun _ _ h ↦ SimpleMarkedPattern.ext h

/-- Set-level extensionality for `SimpleMarkedPattern`. -/
theorem ext_pts {W : Set Plane} {K : ℝ} {x y : SimpleMarkedPattern W K}
    (h : x.cfg.pts = y.cfg.pts) : x = y :=
  SimpleMarkedPattern.ext (PointConfig.ext h)

/-- Measurability of `SimpleMarkedPattern.cfg`. -/
@[fun_prop]
theorem measurable_cfg {W : Set Plane} {K : ℝ} :
    Measurable (cfg (W := W) (K := K)) :=
  Measurable.of_comap_le le_rfl

/-- Characterization of measurable maps into `SimpleMarkedPattern W K`. -/
theorem measurable_to_iff {α : Type*} [MeasurableSpace α] {W : Set Plane} {K : ℝ}
    {f : α → SimpleMarkedPattern W K} :
    Measurable f ↔ Measurable fun a ↦ (f a).cfg := by
  rw [instMeasurableSpaceSimpleMarkedPattern, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  exact ⟨Measurable.of_comap_le, fun h ↦ h.comap_le⟩

/-- Canonical measurable equivalence with `{ω : PointConfig _ // IsSimpleMarkedSet W K ω.pts}`. -/
def measurableEquivSubtype (W : Set Plane) (K : ℝ) :
    SimpleMarkedPattern W K ≃ᵐ
      {ω : PointConfig (Plane × Mark K) // IsSimpleMarkedSet W K ω.pts} where
  toFun x := ⟨x.cfg, x.isSimpleMarked⟩
  invFun ω := ⟨ω.1, ω.2⟩
  left_inv _ := (rfl)
  right_inv _ := (rfl)
  measurable_toFun := Measurable.subtype_mk measurable_cfg
  measurable_invFun := measurable_to_iff.mpr measurable_subtype_coe

/-- Measurable embedding of `SimpleMarkedPattern W K` into `PointConfig (Plane × Mark K)` for
compact `W`. -/
theorem measurableEmbedding_cfg {W : Set Plane} (hW : IsCompact W) (K : ℝ) :
    MeasurableEmbedding (cfg (W := W) (K := K)) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_isSimpleMarkedSet hW K)).comp
    (measurableEquivSubtype W K).measurableEmbedding

end SimpleMarkedPattern

/-- `SimpleMarkedPattern W K` is countably separated. -/
instance instCountablySeparatedSimpleMarkedPattern (W : Set Plane) (K : ℝ) :
    MeasurableSpace.CountablySeparated (SimpleMarkedPattern W K) :=
  countablySeparated_of_measurable_injective SimpleMarkedPattern.measurable_cfg
    SimpleMarkedPattern.cfg_injective

/-- Singletons in `SimpleMarkedPattern W K` are measurable. -/
instance instMeasurableSingletonClassSimpleMarkedPattern (W : Set Plane) (K : ℝ) :
    MeasurableSingletonClass (SimpleMarkedPattern W K) :=
  measurableSingletonClass_of_measurable_injective SimpleMarkedPattern.measurable_cfg
    SimpleMarkedPattern.cfg_injective

/-- For any compact window `W ⊆ ℝ²`, `SimpleMarkedPattern W K` is a standard Borel space. -/
theorem standardBorelSpace_simpleMarkedPattern {W : Set Plane} (hW : IsCompact W) (K : ℝ) :
    StandardBorelSpace (SimpleMarkedPattern W K) := by
  have : StandardBorelSpace {ω : PointConfig (Plane × Mark K) // IsSimpleMarkedSet W K ω.pts} :=
    (measurableSet_isSimpleMarkedSet hW K).standardBorel
  exact standardBorelSpace_of_measurableEquiv (SimpleMarkedPattern.measurableEquivSubtype W K).symm

/-- Typeclass wrapper equipping `SimpleMarkedPattern W K` with `StandardBorelSpace` under
`[Fact (IsCompact W)]`. -/
instance instStandardBorelSpaceSimpleMarkedPattern (W : Set Plane) [Fact (IsCompact W)] (K : ℝ) :
    StandardBorelSpace (SimpleMarkedPattern W K) :=
  standardBorelSpace_simpleMarkedPattern Fact.out K

namespace SimpleMarkedPattern

/-- Finiteness of `x.cfg.pts` for `x : SimpleMarkedPattern W K` when `W` is compact. -/
theorem finite_pts {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : SimpleMarkedPattern W K) :
    x.cfg.pts.Finite :=
  (x.cfg.finite_inter (isBounded_windowProd hW K)).subset
    (subset_inter Subset.rfl x.isSimpleMarked.1)

/-- Conversion of a simple marked pattern on compact `W` to a `Finset (Plane × Mark K)`. -/
@[expose]
def toFinset {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : SimpleMarkedPattern W K) :
    Finset (Plane × Mark K) :=
  (x.finite_pts hW).toFinset

/-- Defining equation for `SimpleMarkedPattern.toFinset`. -/
theorem toFinset_def {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : SimpleMarkedPattern W K) :
    x.toFinset hW = (x.finite_pts hW).toFinset := rfl

@[simp, grind =]
theorem mem_toFinset {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : SimpleMarkedPattern W K)
    {p : Plane × Mark K} : p ∈ x.toFinset hW ↔ p ∈ x.cfg.pts :=
  (x.finite_pts hW).mem_toFinset

@[simp, grind =]
theorem coe_toFinset {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : SimpleMarkedPattern W K) :
    (x.toFinset hW : Set (Plane × Mark K)) = x.cfg.pts :=
  (x.finite_pts hW).coe_toFinset

/-- Construction of a `SimpleMarkedPattern W K` from a finite set satisfying `IsSimpleMarkedSet`. -/
@[expose]
def ofFinset {W : Set Plane} {K : ℝ} (s : Finset (Plane × Mark K))
    (hs : IsSimpleMarkedSet W K (s : Set (Plane × Mark K))) : SimpleMarkedPattern W K :=
  ⟨⟨(s : Set (Plane × Mark K)), IsLocallyFiniteSet.of_finite s.finite_toSet⟩, hs⟩

/-- Defining equation for `SimpleMarkedPattern.ofFinset`. -/
theorem ofFinset_def {W : Set Plane} {K : ℝ} (s : Finset (Plane × Mark K))
    (hs : IsSimpleMarkedSet W K (s : Set (Plane × Mark K))) :
    ofFinset s hs =
      ⟨⟨(s : Set (Plane × Mark K)), IsLocallyFiniteSet.of_finite s.finite_toSet⟩, hs⟩ := rfl

@[simp, grind =]
theorem pts_ofFinset {W : Set Plane} {K : ℝ} (s : Finset (Plane × Mark K))
    (hs : IsSimpleMarkedSet W K (s : Set (Plane × Mark K))) :
    (ofFinset s hs).cfg.pts = (s : Set (Plane × Mark K)) := rfl

@[simp, grind =]
theorem toFinset_ofFinset {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    (s : Finset (Plane × Mark K)) (hs : IsSimpleMarkedSet W K (s : Set (Plane × Mark K))) :
    (ofFinset s hs).toFinset hW = s := by
  ext p; simp

/-- Point count `n(x) = x.cfg.pts.ncard` of a simple marked pattern. -/
@[expose]
def card {W : Set Plane} {K : ℝ} (x : SimpleMarkedPattern W K) : ℕ :=
  x.cfg.pts.ncard

/-- Defining equation for `SimpleMarkedPattern.card`. -/
theorem card_def {W : Set Plane} {K : ℝ} (x : SimpleMarkedPattern W K) :
    x.card = x.cfg.pts.ncard := rfl

@[simp, grind =]
theorem card_toFinset {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : SimpleMarkedPattern W K) :
    (x.toFinset hW).card = x.card := by
  rw [← Set.ncard_coe_finset, coe_toFinset hW x, card_def x]

@[simp, grind =]
theorem card_ofFinset {W : Set Plane} {K : ℝ} (s : Finset (Plane × Mark K))
    (hs : IsSimpleMarkedSet W K (s : Set (Plane × Mark K))) :
    (ofFinset s hs).card = s.card := by
  rw [card_def, pts_ofFinset, Set.ncard_coe_finset]

/-- Measurability of `SimpleMarkedPattern.card`. -/
@[fun_prop]
theorem measurable_card {W : Set Plane} {K : ℝ} :
    Measurable (card (W := W) (K := K)) := by
  have heq : (card : SimpleMarkedPattern W K → ℕ) = fun x ↦ (x.cfg.pts ∩ Set.univ).ncard := by
    ext x; simp [card_def]
  rw [heq]
  exact (measurable_ncard_inter_pointConfig MeasurableSet.univ).comp measurable_cfg

/-- Empty simple marked pattern `∅ ∈ 𝒳`. -/
@[expose]
def empty {W : Set Plane} {K : ℝ} : SimpleMarkedPattern W K :=
  ⟨PointConfig.empty, by simp [isSimpleMarkedSet_iff]⟩

/-- Defining equation for `SimpleMarkedPattern.empty`. -/
theorem empty_def {W : Set Plane} {K : ℝ} :
    (SimpleMarkedPattern.empty : SimpleMarkedPattern W K) =
      ⟨PointConfig.empty, by simp [isSimpleMarkedSet_iff]⟩ := rfl

@[simp, grind =]
theorem cfg_empty {W : Set Plane} {K : ℝ} :
    (SimpleMarkedPattern.empty : SimpleMarkedPattern W K).cfg = PointConfig.empty := rfl

@[simp, grind =]
theorem toFinset_empty {W : Set Plane} {K : ℝ} (hW : IsCompact W) :
    (SimpleMarkedPattern.empty : SimpleMarkedPattern W K).toFinset hW = ∅ := by
  ext p; simp

@[simp, grind =]
theorem card_empty {W : Set Plane} {K : ℝ} :
    (SimpleMarkedPattern.empty : SimpleMarkedPattern W K).card = 0 := by
  simp [card_def]

/-- `SimpleMarkedPattern W K` is inhabited by `empty`. -/
instance instInhabited (W : Set Plane) (K : ℝ) : Inhabited (SimpleMarkedPattern W K) := ⟨empty⟩

/-- Subset partial order `x ≤ y ↔ x.cfg.pts ⊆ y.cfg.pts` on `SimpleMarkedPattern W K`. -/
instance instPartialOrder (W : Set Plane) (K : ℝ) : PartialOrder (SimpleMarkedPattern W K) where
  le x y := x.cfg.pts ⊆ y.cfg.pts
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  le_antisymm _ _ h₁ h₂ := ext_pts (Subset.antisymm h₁ h₂)

@[simp, grind =]
theorem le_iff_subset {W : Set Plane} {K : ℝ} {x y : SimpleMarkedPattern W K} :
    x ≤ y ↔ x.cfg.pts ⊆ y.cfg.pts :=
  Iff.rfl

theorem toFinset_subset_iff_le {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    {x y : SimpleMarkedPattern W K} :
    x.toFinset hW ⊆ y.toFinset hW ↔ x ≤ y := by
  rw [← Finset.coe_subset, coe_toFinset, coe_toFinset, le_iff_subset]

theorem empty_le {W : Set Plane} {K : ℝ} (x : SimpleMarkedPattern W K) : empty ≤ x := by
  rw [le_iff_subset (y := x)]; simp

@[grind =]
theorem le_empty_iff {W : Set Plane} {K : ℝ} {x : SimpleMarkedPattern W K} :
    x ≤ empty ↔ x = empty :=
  ⟨fun h ↦ le_antisymm h (empty_le x), fun h ↦ h ▸ le_rfl⟩

/-- Finite action space `A(x) = {a ∈ 𝒳 | a ⊆ x}` of all sub-patterns of `x`. -/
@[expose]
def actions {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : SimpleMarkedPattern W K) :
    Finset (SimpleMarkedPattern W K) :=
  (x.toFinset hW).powerset.attach.map
    ⟨fun t ↦ ofFinset t.1 (x.isSimpleMarked.subset
      ((Finset.coe_subset.mpr (Finset.mem_powerset.mp t.2)).trans (coe_toFinset hW x).le)),
     fun _ _ h ↦ Subtype.ext (Finset.coe_injective (congrArg (fun z ↦ z.cfg.pts) h))⟩

/-- Defining equation for `SimpleMarkedPattern.actions`. -/
theorem actions_def {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : SimpleMarkedPattern W K) :
    x.actions hW = (x.toFinset hW).powerset.attach.map
      ⟨fun t ↦ ofFinset t.1 (x.isSimpleMarked.subset
        ((Finset.coe_subset.mpr (Finset.mem_powerset.mp t.2)).trans (coe_toFinset hW x).le)),
       fun _ _ h ↦ Subtype.ext (Finset.coe_injective (congrArg (fun z ↦ z.cfg.pts) h))⟩ := rfl

@[simp, grind =]
theorem mem_actions_iff {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    {x a : SimpleMarkedPattern W K} :
    a ∈ x.actions hW ↔ a ≤ x := by
  rw [actions_def, Finset.mem_map]
  refine ⟨fun ⟨t, _, hta⟩ ↦ ?_,
    fun ha ↦ ⟨⟨a.toFinset hW, Finset.mem_powerset.mpr ((toFinset_subset_iff_le hW).mpr ha)⟩,
      Finset.mem_attach _ _, ext_pts (coe_toFinset hW a)⟩⟩
  rw [← hta]; change (t.1 : Set (Plane × Mark K)) ⊆ x.cfg.pts; rw [← coe_toFinset hW x]
  exact Finset.coe_subset.mpr (Finset.mem_powerset.mp t.2)

theorem empty_mem_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    (x : SimpleMarkedPattern W K) : empty ∈ x.actions hW :=
  (mem_actions_iff hW).mpr (empty_le x)

theorem self_mem_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    (x : SimpleMarkedPattern W K) : x ∈ x.actions hW :=
  (mem_actions_iff hW (x := x) (a := x)).mpr le_rfl

/-- Nonemptiness of the finite action set `A(x)`. -/
theorem actions_nonempty {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    (x : SimpleMarkedPattern W K) : (x.actions hW).Nonempty :=
  ⟨x, self_mem_actions hW x⟩

@[simp, grind =]
theorem card_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W) (x : SimpleMarkedPattern W K) :
    (x.actions hW).card = 2 ^ x.card := by
  rw [actions_def hW x, Finset.card_map, Finset.card_attach, Finset.card_powerset, card_toFinset]

end SimpleMarkedPattern

/-! ### 3. Canonical lexicographic enumeration and measurable finite-subset selection -/

/-- Strict lexicographic order on `Plane × Mark K` comparing the first spatial coordinate, then the
second spatial coordinate, and finally the real mark value. -/
@[expose]
def markedPtLt {K : ℝ} (p q : Plane × Mark K) : Prop :=
  p.1 0 < q.1 0 ∨ (p.1 0 = q.1 0 ∧ (p.1 1 < q.1 1 ∨ (p.1 1 = q.1 1 ∧ (p.2 : ℝ) < (q.2 : ℝ))))

/-- Defining equation for `markedPtLt`. -/
theorem markedPtLt_def {K : ℝ} (p q : Plane × Mark K) :
    markedPtLt p q =
      (p.1 0 < q.1 0 ∨
        (p.1 0 = q.1 0 ∧ (p.1 1 < q.1 1 ∨ (p.1 1 = q.1 1 ∧ (p.2 : ℝ) < (q.2 : ℝ))))) := (rfl)

@[simp, grind =]
theorem markedPtLt_iff {K : ℝ} {p q : Plane × Mark K} :
    markedPtLt p q ↔
      p.1 0 < q.1 0 ∨
        (p.1 0 = q.1 0 ∧ (p.1 1 < q.1 1 ∨ (p.1 1 = q.1 1 ∧ (p.2 : ℝ) < (q.2 : ℝ)))) :=
  Iff.rfl

private lemma markedPt_ext {K : ℝ} {p q : Plane × Mark K}
    (h0 : p.1 0 = q.1 0) (h1 : p.1 1 = q.1 1) (hm : (p.2 : ℝ) = (q.2 : ℝ)) : p = q := by
  refine Prod.ext ?_ (Subtype.ext hm)
  ext i; fin_cases i <;> assumption

/-- Irreflexivity of `markedPtLt`. -/
theorem markedPtLt_irrefl {K : ℝ} (p : Plane × Mark K) : ¬ markedPtLt p p := by
  simp [markedPtLt]

/-- Transitivity of `markedPtLt`. -/
theorem markedPtLt_trans {K : ℝ} {p q r : Plane × Mark K}
    (hpq : markedPtLt p q) (hqr : markedPtLt q r) : markedPtLt p r := by
  rcases hpq with h0 | ⟨he0, h1 | ⟨he1, hm⟩⟩ <;> rcases hqr with h0' | ⟨he0', h1' | ⟨he1', hm'⟩⟩
  · exact Or.inl (h0.trans h0')
  · exact Or.inl (he0' ▸ h0)
  · exact Or.inl (he0' ▸ h0)
  · exact Or.inl (he0.symm ▸ h0')
  · exact Or.inr ⟨he0.trans he0', Or.inl (h1.trans h1')⟩
  · exact Or.inr ⟨he0.trans he0', Or.inl (he1' ▸ h1)⟩
  · exact Or.inl (he0.symm ▸ h0')
  · exact Or.inr ⟨he0.trans he0', Or.inl (he1.symm ▸ h1')⟩
  · exact Or.inr ⟨he0.trans he0', Or.inr ⟨he1.trans he1', hm.trans hm'⟩⟩

/-- Trichotomy of `markedPtLt`. -/
theorem markedPtLt_trichotomy {K : ℝ} (p q : Plane × Mark K) :
    markedPtLt p q ∨ p = q ∨ markedPtLt q p := by
  rcases lt_trichotomy (p.1 0) (q.1 0) with h0 | h0 | h0
  · exact Or.inl (Or.inl h0)
  · rcases lt_trichotomy (p.1 1) (q.1 1) with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h0, Or.inl h1⟩)
    · rcases lt_trichotomy (p.2 : ℝ) (q.2 : ℝ) with hm | hm | hm
      · exact Or.inl (Or.inr ⟨h0, Or.inr ⟨h1, hm⟩⟩)
      · exact Or.inr (Or.inl (markedPt_ext h0 h1 hm))
      · exact Or.inr (Or.inr (Or.inr ⟨h0.symm, Or.inr ⟨h1.symm, hm⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h0.symm, Or.inl h1⟩))
  · exact Or.inr (Or.inr (Or.inl h0))

/-- `markedPtLt` is a strict total order on `Plane × Mark K`. -/
instance instIsStrictTotalOrderMarkedPt (K : ℝ) :
    IsStrictTotalOrder (Plane × Mark K) markedPtLt where
  irrefl := markedPtLt_irrefl
  trans _ _ _ := markedPtLt_trans
  trichotomous _ _ hpq hqp := by
    rcases markedPtLt_trichotomy _ _ with h | h | h
    · exact absurd h hpq
    · exact h
    · exact absurd h hqp

/-- Joint Borel measurability of `markedPtLt`. -/
theorem measurableSet_markedPtLt (K : ℝ) :
    MeasurableSet {q : (Plane × Mark K) × (Plane × Mark K) | markedPtLt q.1 q.2} := by
  have hp0 : Measurable fun q : (Plane × Mark K) × (Plane × Mark K) ↦ q.1.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp
      (measurable_fst.comp measurable_fst)
  have hq0 : Measurable fun q : (Plane × Mark K) × (Plane × Mark K) ↦ q.2.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp
      (measurable_fst.comp measurable_snd)
  have hp1 : Measurable fun q : (Plane × Mark K) × (Plane × Mark K) ↦ q.1.1 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp
      (measurable_fst.comp measurable_fst)
  have hq1 : Measurable fun q : (Plane × Mark K) × (Plane × Mark K) ↦ q.2.1 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp
      (measurable_fst.comp measurable_snd)
  have hpm : Measurable fun q : (Plane × Mark K) × (Plane × Mark K) ↦ (q.1.2 : ℝ) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
  have hqm : Measurable fun q : (Plane × Mark K) × (Plane × Mark K) ↦ (q.2.2 : ℝ) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  exact (measurableSet_lt hp0 hq0).union ((measurableSet_eq_fun hp0 hq0).inter
    ((measurableSet_lt hp1 hq1).union
      ((measurableSet_eq_fun hp1 hq1).inter (measurableSet_lt hpm hqm))))

/-- Strictly sorted `m`-tuples in `Plane × Mark K` with respect to `markedPtLt`. -/
@[expose]
def IsSortedTuple (K : ℝ) (m : ℕ) (u : Fin m → Plane × Mark K) : Prop :=
  ∀ ⦃i j : Fin m⦄, i < j → markedPtLt (u i) (u j)

/-- Defining equation for `IsSortedTuple`. -/
theorem isSortedTuple_def (K : ℝ) (m : ℕ) (u : Fin m → Plane × Mark K) :
    IsSortedTuple K m u = ∀ ⦃i j : Fin m⦄, i < j → markedPtLt (u i) (u j) := (rfl)

@[grind =]
theorem isSortedTuple_iff {K : ℝ} {m : ℕ} {u : Fin m → Plane × Mark K} :
    IsSortedTuple K m u ↔ ∀ ⦃i j : Fin m⦄, i < j → markedPtLt (u i) (u j) :=
  Iff.rfl

/-- Subtype of strictly sorted `m`-tuples in `Plane × Mark K`. -/
abbrev SortedTuple (K : ℝ) (m : ℕ) : Type :=
  {u : Fin m → Plane × Mark K // IsSortedTuple K m u}

/-- Measurability of `IsSortedTuple K m` in the product Borel space `Fin m → Plane × Mark K`. -/
theorem measurableSet_isSortedTuple (K : ℝ) (m : ℕ) :
    MeasurableSet {u : Fin m → Plane × Mark K | IsSortedTuple K m u} := by
  have heq : {u : Fin m → Plane × Mark K | IsSortedTuple K m u} =
      ⋂ (i : Fin m) (j : Fin m) (_ : i < j),
        ((fun u : Fin m → Plane × Mark K ↦ (u i, u j)) ⁻¹'
          {q : (Plane × Mark K) × (Plane × Mark K) | markedPtLt q.1 q.2}) := by
    ext u; simp [IsSortedTuple]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_markedPtLt K).preimage ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

/-- `SortedTuple K m` is a standard Borel space. -/
instance instStandardBorelSpaceSortedTuple (K : ℝ) (m : ℕ) :
    StandardBorelSpace (SortedTuple K m) :=
  (measurableSet_isSortedTuple K m).standardBorel

/-- Injectivity of any strictly sorted tuple. -/
theorem IsSortedTuple.injective {K : ℝ} {m : ℕ} {u : Fin m → Plane × Mark K}
    (hu : IsSortedTuple K m u) : Function.Injective u := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (markedPtLt_irrefl (u j) (by have h := hu hlt; rwa [hij] at h))
  · rfl
  · exact False.elim (markedPtLt_irrefl (u i) (by have h := hu hgt; rwa [← hij] at h))

/-- Uniqueness of strictly sorted tuples having equal range. -/
theorem IsSortedTuple.eq_of_range_eq {K : ℝ} {m : ℕ} {u v : Fin m → Plane × Mark K}
    (hu : IsSortedTuple K m u) (hv : IsSortedTuple K m v) (hr : range u = range v) : u = v := by
  have hlt_iff (w : Fin m → Plane × Mark K) (hw : IsSortedTuple K m w) {a b : Fin m} :
      markedPtLt (w a) (w b) ↔ a < b :=
    ⟨fun h ↦ by
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact hab
      · exact absurd h (markedPtLt_irrefl _)
      · exact absurd (markedPtLt_trans h (hw hba)) (markedPtLt_irrefl _),
     fun h ↦ hw h⟩
  have hstep : ∀ k (hk : k < m), u ⟨k, hk⟩ = v ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      obtain ⟨⟨j, hj⟩, hj_eq⟩ : u ⟨k, hk⟩ ∈ range v := hr ▸ ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨⟨i, hi⟩, hi_eq⟩ : v ⟨k, hk⟩ ∈ range u := hr.symm ▸ ⟨⟨k, hk⟩, rfl⟩
      have hjk : ¬ j < k := fun hlt ↦ by
        have huv : u ⟨j, hlt.trans hk⟩ = v ⟨j, hj⟩ := ih j hlt (hlt.trans hk)
        exact hlt.ne (congrArg Fin.val (hu.injective (huv.trans hj_eq)))
      have hik : ¬ i < k := fun hlt ↦ by
        have huv : u ⟨i, hi⟩ = v ⟨i, hlt.trans hk⟩ := ih i hlt (hlt.trans hk)
        exact hlt.ne (congrArg Fin.val (hv.injective (huv.symm.trans hi_eq)))
      rcases eq_or_lt_of_le (not_lt.mp hjk) with rfl | hkj
      · exact hj_eq.symm
      · rcases eq_or_lt_of_le (not_lt.mp hik) with rfl | hki
        · exact hi_eq
        · have h1 : markedPtLt (v ⟨k, hk⟩) (v ⟨j, hj⟩) := (hlt_iff v hv).mpr hkj
          have h2 : markedPtLt (u ⟨k, hk⟩) (u ⟨i, hi⟩) := (hlt_iff u hu).mpr hki
          rw [hj_eq, ← hi_eq] at h1
          exact absurd (markedPtLt_trans h1 h2) (markedPtLt_irrefl _)
  exact funext fun k ↦ hstep k.1 k.2

private lemma measurable_ofRangeTuple (K : ℝ) (m : ℕ) :
    Measurable fun u : Fin m → Plane × Mark K ↦
      (⟨range u, IsLocallyFiniteSet.of_finite (finite_range u)⟩ :
        PointConfig (Plane × Mark K)) := by
  induction m with
  | zero =>
    convert (measurable_const (a := (PointConfig.empty : PointConfig (Plane × Mark K)))) using 1
    ext u p; simp [range_eq_empty]
  | succ m ih =>
    have hinit : Measurable (Fin.init : (Fin (m + 1) → Plane × Mark K) → Fin m → _) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    convert measurable_insertPt_pair.comp
      ((measurable_pi_apply (Fin.last m)).prodMk (ih.comp hinit)) using 1
    ext u p
    simp only [Function.comp_apply, PointConfig.pts_insertPt]
    conv_lhs => rw [← Fin.snoc_init_self u]
    rw [Fin.range_snoc]

/-- Canonical point configuration built from a sorted `m`-tuple. -/
@[expose]
def SortedTuple.toPointConfig {K : ℝ} {m : ℕ} (u : SortedTuple K m) :
    PointConfig (Plane × Mark K) :=
  ⟨range u.1, IsLocallyFiniteSet.of_finite (finite_range u.1)⟩

/-- Defining equation for `SortedTuple.toPointConfig`. -/
theorem SortedTuple.toPointConfig_def {K : ℝ} {m : ℕ} (u : SortedTuple K m) :
    u.toPointConfig = ⟨range u.1, IsLocallyFiniteSet.of_finite (finite_range u.1)⟩ := (rfl)

@[simp, grind =]
theorem SortedTuple.pts_toPointConfig {K : ℝ} {m : ℕ} (u : SortedTuple K m) :
    u.toPointConfig.pts = range u.1 := (rfl)

/-- Injectivity of `SortedTuple.toPointConfig`. -/
theorem SortedTuple.toPointConfig_injective (K : ℝ) (m : ℕ) :
    Function.Injective (SortedTuple.toPointConfig (K := K) (m := m)) :=
  fun u v h ↦ Subtype.ext (u.2.eq_of_range_eq v.2 (congrArg PointConfig.pts h))

/-- Measurability of `SortedTuple.toPointConfig`. -/
@[fun_prop]
theorem SortedTuple.measurable_toPointConfig (K : ℝ) (m : ℕ) :
    Measurable (SortedTuple.toPointConfig (K := K) (m := m)) :=
  (measurable_ofRangeTuple K m).comp measurable_subtype_coe

/-- Standard-Borel Lusin measurable embedding of `SortedTuple K m` into `PointConfig`. -/
theorem SortedTuple.measurableEmbedding_toPointConfig (K : ℝ) (m : ℕ) :
    MeasurableEmbedding (SortedTuple.toPointConfig (K := K) (m := m)) :=
  (SortedTuple.measurable_toPointConfig K m).measurableEmbedding
    (SortedTuple.toPointConfig_injective K m)

/-- Existence of a unique strictly sorted `m`-tuple enumerating any finite `m`-point subset. -/
theorem SortedTuple.exists_of_finite_ncard {K : ℝ} {s : Set (Plane × Mark K)}
    (hs : s.Finite) {m : ℕ} (hm : s.ncard = m) :
    ∃ u : SortedTuple K m, range u.1 = s := by
  classical
  have htrans : ∀ a b c : Plane × Mark K,
      (markedPtLt a b ∨ a = b) → (markedPtLt b c ∨ b = c) → (markedPtLt a c ∨ a = c) := by
    rintro a b c (hab | rfl) (hbc | rfl)
    · exact Or.inl (markedPtLt_trans hab hbc)
    · exact Or.inl hab
    · exact Or.inl hbc
    · exact Or.inr rfl
  let _ : IsTrans (Plane × Mark K) (fun a b ↦ markedPtLt a b ∨ a = b) := ⟨htrans⟩
  let _ : Std.Antisymm (fun a b : Plane × Mark K ↦ markedPtLt a b ∨ a = b) :=
    ⟨fun a b hab hba ↦ by
      rcases hab with hab | rfl
      · rcases hba with hba | rfl
        · exact absurd (markedPtLt_trans hab hba) (markedPtLt_irrefl a)
        · rfl
      · rfl⟩
  let _ : Std.Total (fun a b : Plane × Mark K ↦ markedPtLt a b ∨ a = b) :=
    ⟨fun a b ↦ by
      rcases markedPtLt_trichotomy a b with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl h)⟩
  let l : List (Plane × Mark K) := hs.toFinset.sort (fun a b ↦ markedPtLt a b ∨ a = b)
  have hl_perm : l.Perm hs.toFinset.toList := Finset.sort_perm_toList _ _
  have hl_len : l.length = m := by
    rw [hl_perm.length_eq, Finset.length_toList, ← Set.ncard_coe_finset, hs.coe_toFinset, hm]
  have hl_pair : l.Pairwise (fun a b ↦ markedPtLt a b ∨ a = b) := Finset.pairwise_sort _ _
  have hl_nodup : l.Nodup := Finset.sort_nodup _ _
  let u : Fin m → Plane × Mark K := fun i ↦ l[i.1]'(hl_len ▸ i.2)
  refine ⟨⟨u, fun i j hij ↦ ?_⟩, ?_⟩
  · have hrel := List.pairwise_iff_getElem.mp hl_pair i.1 j.1 (hl_len ▸ i.2) (hl_len ▸ j.2) hij
    rcases hrel with hlt | heq
    · exact hlt
    · exact absurd ((List.Nodup.getElem_inj_iff hl_nodup).mp heq) (Fin.ne_of_lt hij ∘ Fin.ext)
  · ext p; simp only [mem_range, u]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hp ↦ ?_⟩
    · rw [← hi]
      exact hs.mem_toFinset.mp
        ((Finset.mem_sort (r := fun a b ↦ markedPtLt a b ∨ a = b)).mp (List.getElem_mem _))
    · obtain ⟨idx, hidx, hp_eq⟩ := List.mem_iff_getElem.mp
        ((Finset.mem_sort (r := fun a b ↦ markedPtLt a b ∨ a = b)).mpr (hs.mem_toFinset.mpr hp))
      exact ⟨⟨idx, hl_len ▸ hidx⟩, hp_eq⟩

/-- Range of `SortedTuple.toPointConfig` equals all finite `m`-point configurations. -/
theorem SortedTuple.range_toPointConfig (K : ℝ) (m : ℕ) :
    range (SortedTuple.toPointConfig (K := K) (m := m)) =
      {ω : PointConfig (Plane × Mark K) | ω.pts.Finite ∧ ω.pts.ncard = m} := by
  ext ω; simp only [mem_range, mem_ofPred_eq]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hfin, hcard⟩ ↦ ?_⟩
  · rw [← hu, SortedTuple.pts_toPointConfig]
    exact ⟨finite_range u.1, by rw [Set.ncard_range_of_injective u.2.injective, Nat.card_fin]⟩
  · obtain ⟨u, hu⟩ := SortedTuple.exists_of_finite_ncard hfin hcard
    exact ⟨u, PointConfig.ext hu⟩

/-- Canonical measurable inverse decoding on the range of `SortedTuple.toPointConfig`. -/
@[expose]
def decodeSortedRange {K : ℝ} (m : ℕ) :
    range (SortedTuple.toPointConfig (K := K) (m := m)) → Fin m → Plane × Mark K :=
  fun ω ↦ ((Equiv.ofInjective SortedTuple.toPointConfig
    (SortedTuple.measurableEmbedding_toPointConfig K m).injective).symm ω).1

lemma measurable_decodeSortedRange (K : ℝ) (m : ℕ) :
    Measurable (decodeSortedRange (K := K) m) := by
  let emb := SortedTuple.measurableEmbedding_toPointConfig K m
  refine measurable_subtype_coe.comp fun s hs ↦ ?_
  have himg := emb.measurableSet_image.mpr hs
  convert MeasurableSet.preimage himg measurable_subtype_coe using 1
  ext ⟨ω, hω⟩; simp only [mem_preimage, mem_image]
  refine ⟨fun h ↦ ⟨_, h, ?_⟩, fun ⟨z, hz, hzy⟩ ↦ ?_⟩
  · exact Equiv.apply_ofInjective_symm emb.injective ⟨ω, hω⟩
  · have hz' : Equiv.ofInjective SortedTuple.toPointConfig emb.injective z = ⟨ω, hω⟩ :=
      Subtype.ext hzy
    rwa [← hz', Equiv.symm_apply_apply]

lemma isSortedTuple_decodeSortedRange {K : ℝ} (m : ℕ)
    (ω : range (SortedTuple.toPointConfig (K := K) (m := m))) :
    IsSortedTuple K m (decodeSortedRange m ω) :=
  ((Equiv.ofInjective SortedTuple.toPointConfig
    (SortedTuple.measurableEmbedding_toPointConfig K m).injective).symm ω).2

lemma range_decodeSortedRange {K : ℝ} (m : ℕ)
    (ω : range (SortedTuple.toPointConfig (K := K) (m := m))) :
    range (decodeSortedRange m ω) = ω.1.pts :=
  congrArg (fun x : PointConfig (Plane × Mark K) ↦ x.pts)
    (Equiv.apply_ofInjective_symm
      (SortedTuple.measurableEmbedding_toPointConfig K m).injective ω)

lemma measurable_buildMaskCfg (K : ℝ) (m : ℕ) (mask : Fin m → Bool) :
    Measurable fun u : Fin m → Plane × Mark K ↦
      (⟨{p | ∃ i : Fin m, mask i = true ∧ u i = p},
        IsLocallyFiniteSet.of_finite ((finite_range u).subset fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)⟩ :
        PointConfig (Plane × Mark K)) := by
  have hind : ∀ s : Finset (Fin m), Measurable fun u : Fin m → Plane × Mark K ↦
      (⟨{p | ∃ i ∈ s, u i = p},
        IsLocallyFiniteSet.of_finite ((finite_range u).subset fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)⟩ :
        PointConfig (Plane × Mark K)) := by
    intro s; refine Finset.induction_on s ?_ ?_
    · convert (measurable_const (a := (PointConfig.empty : PointConfig (Plane × Mark K)))) using 1
      ext u p; simp
    · intro a s _ ih
      convert measurable_insertPt_pair.comp ((measurable_pi_apply a).prodMk ih) using 1
      ext u p; simp [eq_comm]
  convert hind (Finset.univ.filter fun i ↦ mask i = true) using 1
  ext u p; simp

lemma measurable_subOfMask_aux {S : Type*} [MeasurableSpace S]
    (K : ℝ) (m : ℕ) (mask : Fin m → Bool)
    (cfgFn : S → PointConfig (Plane × Mark K)) (hcfg : Measurable cfgFn) :
    Measurable fun x : S ↦
      let _ := Classical.propDecidable
      if hx : cfgFn x ∈ range (SortedTuple.toPointConfig (K := K) (m := m)) then
        (⟨{p | ∃ i : Fin m, mask i = true ∧ decodeSortedRange m ⟨cfgFn x, hx⟩ i = p},
          IsLocallyFiniteSet.of_finite ((finite_range (decodeSortedRange m ⟨cfgFn x, hx⟩)).subset
            fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)⟩ : PointConfig (Plane × Mark K))
      else PointConfig.empty := by
  classical
  let R := range (SortedTuple.toPointConfig (K := K) (m := m))
  have hRm : MeasurableSet R :=
    (SortedTuple.measurableEmbedding_toPointConfig K m).measurableSet_range
  let f : (cfgFn ⁻¹' R : Set S) → PointConfig (Plane × Mark K) := fun x ↦
    ⟨{p | ∃ i : Fin m, mask i = true ∧ decodeSortedRange m ⟨cfgFn x.1, x.2⟩ i = p},
     IsLocallyFiniteSet.of_finite ((finite_range (decodeSortedRange m ⟨cfgFn x.1, x.2⟩)).subset
       fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)⟩
  have hf : Measurable f := (measurable_buildMaskCfg K m mask).comp
    ((measurable_decodeSortedRange K m).comp
      ((hcfg.comp measurable_subtype_coe).subtype_mk (h := fun x ↦ x.2)))
  exact measurable_dite_mem (hcfg hRm) hf measurable_const

namespace SimpleMarkedPattern

/-- Canonical strictly sorted `m`-tuple decoding of an `m`-point simple marked pattern on `W`
when `0 ≤ K` (returning a constant fallback when `x.cfg` is not an `m`-point configuration). -/
@[expose]
def toSortedTuple {W : Set Plane} {K : ℝ} (hK : 0 ≤ K) (m : ℕ)
    (x : SimpleMarkedPattern W K) : Fin m → Plane × Mark K :=
  let _ := Classical.propDecidable
  if hx : x.cfg ∈ range (SortedTuple.toPointConfig (K := K) (m := m)) then
    decodeSortedRange m ⟨x.cfg, hx⟩
  else
    fun _ ↦ (0, ⟨0, le_rfl, hK⟩)

/-- When `x.card = m`, `x.toSortedTuple hK m` is strictly sorted. -/
theorem isSortedTuple_toSortedTuple {W : Set Plane} {K : ℝ} (hW : IsCompact W) (hK : 0 ≤ K)
    {m : ℕ} {x : SimpleMarkedPattern W K} (hx : x.card = m) :
    IsSortedTuple K m (x.toSortedTuple hK m) := by
  have hmem : x.cfg ∈ range (SortedTuple.toPointConfig (K := K) (m := m)) := by
    rw [SortedTuple.range_toPointConfig]; exact ⟨x.finite_pts hW, hx⟩
  dsimp only [toSortedTuple]; rw [dite_eq_left hmem]
  exact isSortedTuple_decodeSortedRange m ⟨x.cfg, hmem⟩

/-- When `x.card = m`, the range of `x.toSortedTuple hK m` recovers `x.cfg.pts`. -/
theorem range_toSortedTuple {W : Set Plane} {K : ℝ} (hW : IsCompact W) (hK : 0 ≤ K)
    {m : ℕ} {x : SimpleMarkedPattern W K} (hx : x.card = m) :
    range (x.toSortedTuple hK m) = x.cfg.pts := by
  have hmem : x.cfg ∈ range (SortedTuple.toPointConfig (K := K) (m := m)) := by
    rw [SortedTuple.range_toPointConfig]; exact ⟨x.finite_pts hW, hx⟩
  dsimp only [toSortedTuple]; rw [dite_eq_left hmem]
  exact range_decodeSortedRange m ⟨x.cfg, hmem⟩

/-- Measurability of `SimpleMarkedPattern.toSortedTuple`. -/
@[fun_prop]
theorem measurable_toSortedTuple {W : Set Plane} {K : ℝ} (hK : 0 ≤ K)
    (m : ℕ) : Measurable (toSortedTuple (W := W) (K := K) hK m) := by
  classical
  let R := range (SortedTuple.toPointConfig (K := K) (m := m))
  have hRm : MeasurableSet R :=
    (SortedTuple.measurableEmbedding_toPointConfig K m).measurableSet_range
  let f : (cfg ⁻¹' R : Set (SimpleMarkedPattern W K)) → Fin m → Plane × Mark K :=
    fun x ↦ decodeSortedRange m ⟨x.1.cfg, x.2⟩
  have hf : Measurable f := (measurable_decodeSortedRange K m).comp
    ((measurable_cfg.comp measurable_subtype_coe).subtype_mk (h := fun x ↦ x.2))
  have heq : toSortedTuple (W := W) (K := K) hK m =
      fun x ↦ if hx : x ∈ cfg ⁻¹' R then f ⟨x, hx⟩ else fun _ ↦ (0, ⟨0, le_rfl, hK⟩) := by
    funext x
    by_cases hx : x.cfg ∈ R
    · have hx' : x ∈ cfg ⁻¹' R := hx
      rw [toSortedTuple, dite_eq_left hx, dite_eq_left hx']
    · have hx' : x ∉ cfg ⁻¹' R := hx
      rw [toSortedTuple, dite_eq_right hx, dite_eq_right hx']
  rw [heq]; exact measurable_dite_mem (measurable_cfg hRm) hf measurable_const

/-- Sub-pattern of `x : SimpleMarkedPattern W K` selected by `mask : Fin m → Bool` along the
strictly sorted enumeration of `x` when `x.cfg` has `m` points (returning `empty` otherwise). -/
@[expose]
def subOfMask {W : Set Plane} {K : ℝ} (m : ℕ) (mask : Fin m → Bool)
    (x : SimpleMarkedPattern W K) : SimpleMarkedPattern W K :=
  let _ := Classical.propDecidable
  if hx : x.cfg ∈ range (SortedTuple.toPointConfig (K := K) (m := m)) then
    ⟨⟨{p | ∃ i : Fin m, mask i = true ∧ decodeSortedRange m ⟨x.cfg, hx⟩ i = p},
      IsLocallyFiniteSet.of_finite ((finite_range (decodeSortedRange m ⟨x.cfg, hx⟩)).subset
        fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)⟩,
     x.isSimpleMarked.subset (by
      rintro _ ⟨i, _, rfl⟩
      rw [← range_decodeSortedRange m ⟨x.cfg, hx⟩]; exact ⟨i, rfl⟩)⟩
  else
    empty

/-- Defining equation for `SimpleMarkedPattern.subOfMask`. -/
theorem subOfMask_def {W : Set Plane} {K : ℝ} (m : ℕ) (mask : Fin m → Bool)
    (x : SimpleMarkedPattern W K) :
    x.subOfMask m mask =
      let _ := Classical.propDecidable
      if hx : x.cfg ∈ range (SortedTuple.toPointConfig (K := K) (m := m)) then
        ⟨⟨{p | ∃ i : Fin m, mask i = true ∧ decodeSortedRange m ⟨x.cfg, hx⟩ i = p},
          IsLocallyFiniteSet.of_finite ((finite_range (decodeSortedRange m ⟨x.cfg, hx⟩)).subset
            fun _ ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)⟩,
         x.isSimpleMarked.subset (by
          rintro _ ⟨i, _, rfl⟩
          rw [← range_decodeSortedRange m ⟨x.cfg, hx⟩]; exact ⟨i, rfl⟩)⟩
      else
        empty := (rfl)

/-- Measurability of `SimpleMarkedPattern.subOfMask`. -/
@[fun_prop]
theorem measurable_subOfMask {W : Set Plane} {K : ℝ} (m : ℕ)
    (mask : Fin m → Bool) :
    Measurable (subOfMask (W := W) (K := K) m mask) := by
  rw [measurable_to_iff]
  convert measurable_subOfMask_aux K m mask cfg measurable_cfg using 1
  ext x; dsimp only [subOfMask]; split_ifs <;> rfl

/-- `x.subOfMask m mask` is always a sub-pattern of `x`. -/
theorem subOfMask_le {W : Set Plane} {K : ℝ} (m : ℕ) (mask : Fin m → Bool)
    (x : SimpleMarkedPattern W K) : x.subOfMask m mask ≤ x := by
  rw [le_iff_subset]; dsimp only [subOfMask]; split_ifs with hx
  · rintro _ ⟨i, _, rfl⟩; rw [← range_decodeSortedRange m ⟨x.cfg, hx⟩]; exact ⟨i, rfl⟩
  · simp

/-- `x.subOfMask m mask` always belongs to `x.actions hW`. -/
theorem subOfMask_mem_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W) (m : ℕ)
    (mask : Fin m → Bool) (x : SimpleMarkedPattern W K) :
    x.subOfMask m mask ∈ x.actions hW :=
  (mem_actions_iff hW).mpr (subOfMask_le m mask x)

/-- Injectivity of `mask ↦ x.subOfMask m mask` when `x.card = m` on compact `W`. -/
theorem subOfMask_injective_of_card_eq {W : Set Plane} {K : ℝ} (hW : IsCompact W) {m : ℕ}
    {x : SimpleMarkedPattern W K} (hx : x.card = m) :
    Function.Injective (fun mask : Fin m → Bool ↦ x.subOfMask m mask) := by
  have hmem : x.cfg ∈ range (SortedTuple.toPointConfig (K := K) (m := m)) := by
    rw [SortedTuple.range_toPointConfig]; exact ⟨x.finite_pts hW, hx⟩
  have hinj := (isSortedTuple_decodeSortedRange m ⟨x.cfg, hmem⟩).injective
  intro mask₁ mask₂ heq; ext i
  have hpts := congrArg (fun z : SimpleMarkedPattern W K ↦
    decodeSortedRange m ⟨x.cfg, hmem⟩ i ∈ z.cfg.pts) heq
  dsimp only [subOfMask] at hpts
  rw [dite_eq_left hmem, dite_eq_left hmem] at hpts
  simp only [mem_ofPred_eq] at hpts
  have hiff (mask : Fin m → Bool) : (∃ j : Fin m, mask j = true ∧
      decodeSortedRange m ⟨x.cfg, hmem⟩ j = decodeSortedRange m ⟨x.cfg, hmem⟩ i) ↔
      mask i = true := ⟨fun ⟨j, hj, hij⟩ ↦ hinj hij ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  exact Bool.eq_iff_iff.mpr ((hiff mask₁).symm.trans (hpts.to_iff.trans (hiff mask₂)))

/-- When `x.card = m`, `mask ↦ x.subOfMask m mask` enumerates `(x.actions hW : Set _)`
bijectively. -/
theorem range_subOfMask_eq_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W) {m : ℕ}
    {x : SimpleMarkedPattern W K} (hx : x.card = m) :
    range (fun mask : Fin m → Bool ↦ x.subOfMask m mask) =
      (x.actions hW : Set (SimpleMarkedPattern W K)) := by
  classical
  have hmem : x.cfg ∈ range (SortedTuple.toPointConfig (K := K) (m := m)) := by
    rw [SortedTuple.range_toPointConfig]; exact ⟨x.finite_pts hW, hx⟩
  refine Subset.antisymm (by rintro _ ⟨mask, rfl⟩; exact subOfMask_mem_actions hW m mask x) ?_
  intro a ha
  have hsub : a.cfg.pts ⊆ x.cfg.pts := (mem_actions_iff hW).mp ha
  let u := decodeSortedRange m ⟨x.cfg, hmem⟩
  have hrange : range u = x.cfg.pts := range_decodeSortedRange m ⟨x.cfg, hmem⟩
  refine ⟨fun i ↦ decide (u i ∈ a.cfg.pts), ext_pts ?_⟩
  dsimp only [subOfMask]; rw [dite_eq_left hmem]
  ext p; simp only [mem_ofPred_eq, decide_eq_true_eq]
  refine ⟨fun ⟨i, hi, hip⟩ ↦ hip ▸ hi, fun hp ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hrange.symm ▸ hsub hp
  exact ⟨i, hp, rfl⟩

/-- **Measurable finite-action argmax selection** on `SimpleMarkedPattern W K` (`ℝ≥0∞`-valued):
for compact `W` and jointly measurable
`Q : SimpleMarkedPattern W K × SimpleMarkedPattern W K → ℝ≥0∞`,
there exists a measurable selector `π` choosing an `actions hW x`-maximizer at every state `x`. -/
theorem exists_measurable_argmax_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    {Q : SimpleMarkedPattern W K × SimpleMarkedPattern W K → ℝ≥0∞} (hQ : Measurable Q) :
    ∃ π : SimpleMarkedPattern W K → SimpleMarkedPattern W K,
      Measurable π ∧ (∀ x, π x ∈ x.actions hW) ∧
        ∀ x, Q (x, π x) = (x.actions hW).sup' (x.actions_nonempty hW) (fun a ↦ Q (x, a)) :=
  exists_measurable_argmax_of_mask measurable_card (actions_nonempty hW) measurable_subOfMask
    (subOfMask_mem_actions hW) (range_subOfMask_eq_actions hW) hQ

/-- **Measurable finite-action argmax selection** on `SimpleMarkedPattern W K` (`ℝ`-valued):
for compact `W` and jointly measurable `Q : SimpleMarkedPattern W K × SimpleMarkedPattern W K → ℝ`,
there exists a measurable selector `π` choosing an `actions hW x`-maximizer at every state `x`. -/
theorem exists_measurable_argmax_actions_real {W : Set Plane} {K : ℝ} (hW : IsCompact W)
    {Q : SimpleMarkedPattern W K × SimpleMarkedPattern W K → ℝ} (hQ : Measurable Q) :
    ∃ π : SimpleMarkedPattern W K → SimpleMarkedPattern W K,
      Measurable π ∧ (∀ x, π x ∈ x.actions hW) ∧
        ∀ x, Q (x, π x) = (x.actions hW).sup' (x.actions_nonempty hW) (fun a ↦ Q (x, a)) :=
  exists_measurable_argmax_of_mask measurable_card (actions_nonempty hW) measurable_subOfMask
    (subOfMask_mem_actions hW) (range_subOfMask_eq_actions hW) hQ

end SimpleMarkedPattern

/-! ### 4. German and French thinning operators and mark-sum reward -/

/-- French thinning operator retaining all points with mark strictly below threshold `d`
and removing all points with mark `≥ d`. -/
@[expose]
def frenchThinRetained {W : Set Plane} {K : ℝ} (d : ℝ) (x : SimpleMarkedPattern W K) :
    SimpleMarkedPattern W K :=
  ⟨x.cfg.window {p : Plane × Mark K | (p.2 : ℝ) < d},
   x.isSimpleMarked.subset ((PointConfig.pts_window _ x.cfg).trans_subset inter_subset_left)⟩

/-- Defining equation for `frenchThinRetained`. -/
theorem frenchThinRetained_def {W : Set Plane} {K : ℝ} (d : ℝ) (x : SimpleMarkedPattern W K) :
    frenchThinRetained d x =
      ⟨x.cfg.window {p : Plane × Mark K | (p.2 : ℝ) < d},
       x.isSimpleMarked.subset ((PointConfig.pts_window _ x.cfg).trans_subset inter_subset_left)⟩ :=
  rfl

@[simp, grind =]
theorem pts_frenchThinRetained {W : Set Plane} {K : ℝ} (d : ℝ) (x : SimpleMarkedPattern W K) :
    (frenchThinRetained d x).cfg.pts = {p ∈ x.cfg.pts | (p.2 : ℝ) < d} := by
  ext p; simp [frenchThinRetained_def d x]

@[simp, grind =]
theorem toFinset_frenchThinRetained {W : Set Plane} {K : ℝ} (hW : IsCompact W) (d : ℝ)
    (x : SimpleMarkedPattern W K) :
    (frenchThinRetained d x).toFinset hW = (x.toFinset hW).filter fun p ↦ (p.2 : ℝ) < d := by
  ext p
  rw [SimpleMarkedPattern.mem_toFinset, Finset.mem_filter,
    SimpleMarkedPattern.mem_toFinset (x := x)]
  simp

/-- Measurability of `frenchThinRetained d`. -/
@[fun_prop]
theorem measurable_frenchThinRetained {W : Set Plane} {K : ℝ} (d : ℝ) :
    Measurable (frenchThinRetained (W := W) (K := K) d) := by
  rw [SimpleMarkedPattern.measurable_to_iff]
  exact (measurable_window_of_measurableSet (S := Plane × Mark K)
    (measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const)).comp
    SimpleMarkedPattern.measurable_cfg

/-- `frenchThinRetained d x` is a sub-pattern of `x`. -/
theorem frenchThinRetained_le {W : Set Plane} {K : ℝ} (d : ℝ) (x : SimpleMarkedPattern W K) :
    frenchThinRetained d x ≤ x :=
  SimpleMarkedPattern.le_iff_subset.mpr
    ((PointConfig.pts_window _ x.cfg).trans_subset inter_subset_left)

/-- `frenchThinRetained d x` belongs to `x.actions hW`. -/
theorem frenchThinRetained_mem_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W) (d : ℝ)
    (x : SimpleMarkedPattern W K) : frenchThinRetained d x ∈ x.actions hW :=
  (SimpleMarkedPattern.mem_actions_iff hW).mpr (frenchThinRetained_le d x)

/-- German thinning operator extracting the felled sub-pattern `{(x, m) ∈ X | m ≤ d}` of points
with mark at most `d`. -/
@[expose]
def germanThinRemoved {W : Set Plane} {K : ℝ} (d : ℝ) (x : SimpleMarkedPattern W K) :
    SimpleMarkedPattern W K :=
  ⟨x.cfg.window {p : Plane × Mark K | (p.2 : ℝ) ≤ d},
   x.isSimpleMarked.subset ((PointConfig.pts_window _ x.cfg).trans_subset inter_subset_left)⟩

/-- Defining equation for `germanThinRemoved`. -/
theorem germanThinRemoved_def {W : Set Plane} {K : ℝ} (d : ℝ) (x : SimpleMarkedPattern W K) :
    germanThinRemoved d x =
      ⟨x.cfg.window {p : Plane × Mark K | (p.2 : ℝ) ≤ d},
       x.isSimpleMarked.subset ((PointConfig.pts_window _ x.cfg).trans_subset inter_subset_left)⟩ :=
  rfl

@[simp, grind =]
theorem pts_germanThinRemoved {W : Set Plane} {K : ℝ} (d : ℝ) (x : SimpleMarkedPattern W K) :
    (germanThinRemoved d x).cfg.pts = {p ∈ x.cfg.pts | (p.2 : ℝ) ≤ d} := by
  ext p; simp [germanThinRemoved_def d x]

/-- Measurability of `germanThinRemoved d`. -/
@[fun_prop]
theorem measurable_germanThinRemoved {W : Set Plane} {K : ℝ} (d : ℝ) :
    Measurable (germanThinRemoved (W := W) (K := K) d) := by
  rw [SimpleMarkedPattern.measurable_to_iff]
  exact (measurable_window_of_measurableSet (S := Plane × Mark K)
    (measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_const)).comp
    SimpleMarkedPattern.measurable_cfg

/-- `germanThinRemoved d x` belongs to `x.actions hW`. -/
theorem germanThinRemoved_mem_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W) (d : ℝ)
    (x : SimpleMarkedPattern W K) : germanThinRemoved d x ∈ x.actions hW :=
  (SimpleMarkedPattern.mem_actions_iff hW).mpr
    (SimpleMarkedPattern.le_iff_subset.mpr
      ((PointConfig.pts_window _ x.cfg).trans_subset inter_subset_left))

/-- German thinning operator retaining all points with mark strictly above `d`
(removing all points with mark `m ≤ d`). -/
@[expose]
def germanThinRetained {W : Set Plane} {K : ℝ} (d : ℝ) (x : SimpleMarkedPattern W K) :
    SimpleMarkedPattern W K :=
  ⟨x.cfg.window {p : Plane × Mark K | d < (p.2 : ℝ)},
   x.isSimpleMarked.subset ((PointConfig.pts_window _ x.cfg).trans_subset inter_subset_left)⟩

/-- Defining equation for `germanThinRetained`. -/
theorem germanThinRetained_def {W : Set Plane} {K : ℝ} (d : ℝ) (x : SimpleMarkedPattern W K) :
    germanThinRetained d x =
      ⟨x.cfg.window {p : Plane × Mark K | d < (p.2 : ℝ)},
       x.isSimpleMarked.subset ((PointConfig.pts_window _ x.cfg).trans_subset inter_subset_left)⟩ :=
  rfl

@[simp, grind =]
theorem pts_germanThinRetained {W : Set Plane} {K : ℝ} (d : ℝ) (x : SimpleMarkedPattern W K) :
    (germanThinRetained d x).cfg.pts = {p ∈ x.cfg.pts | d < (p.2 : ℝ)} := by
  ext p; simp [germanThinRetained_def d x]

@[simp, grind =]
theorem toFinset_germanThinRetained {W : Set Plane} {K : ℝ} (hW : IsCompact W) (d : ℝ)
    (x : SimpleMarkedPattern W K) :
    (germanThinRetained d x).toFinset hW = (x.toFinset hW).filter fun p ↦ d < (p.2 : ℝ) := by
  ext p
  rw [SimpleMarkedPattern.mem_toFinset, Finset.mem_filter,
    SimpleMarkedPattern.mem_toFinset (x := x)]
  simp

/-- Measurability of `germanThinRetained d`. -/
@[fun_prop]
theorem measurable_germanThinRetained {W : Set Plane} {K : ℝ} (d : ℝ) :
    Measurable (germanThinRetained (W := W) (K := K) d) := by
  rw [SimpleMarkedPattern.measurable_to_iff]
  exact (measurable_window_of_measurableSet (S := Plane × Mark K)
    (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_snd))).comp
    SimpleMarkedPattern.measurable_cfg

/-- `germanThinRetained d x` is a sub-pattern of `x`. -/
theorem germanThinRetained_le {W : Set Plane} {K : ℝ} (d : ℝ) (x : SimpleMarkedPattern W K) :
    germanThinRetained d x ≤ x :=
  SimpleMarkedPattern.le_iff_subset.mpr
    ((PointConfig.pts_window _ x.cfg).trans_subset inter_subset_left)

/-- `germanThinRetained d x` belongs to `x.actions hW`. -/
theorem germanThinRetained_mem_actions {W : Set Plane} {K : ℝ} (hW : IsCompact W) (d : ℝ)
    (x : SimpleMarkedPattern W K) : germanThinRetained d x ∈ x.actions hW :=
  (SimpleMarkedPattern.mem_actions_iff hW).mpr (germanThinRetained_le d x)

/-- Stationary mark-sum reward `r(x, a) = R * ∑_{(u, m) ∈ x \ a} m` proportional to the total mark
of all removed points. -/
@[expose]
def markReward {W : Set Plane} {K : ℝ} (hW : IsCompact W) (R : ℝ)
    (x a : SimpleMarkedPattern W K) : ℝ := by
  classical
  exact R * ∑ p ∈ x.toFinset hW \ a.toFinset hW, (p.2 : ℝ)

/-- Defining equation for `markReward`. -/
theorem markReward_def {W : Set Plane} {K : ℝ} (hW : IsCompact W) (R : ℝ)
    (x a : SimpleMarkedPattern W K) :
    markReward hW R x a = by
      classical
      exact R * ∑ p ∈ x.toFinset hW \ a.toFinset hW, (p.2 : ℝ) := rfl

@[simp, grind =]
theorem markReward_self {W : Set Plane} {K : ℝ} (hW : IsCompact W) (R : ℝ)
    (x : SimpleMarkedPattern W K) : markReward hW R x x = 0 := by
  rw [markReward_def hW R x x]; simp

@[simp, grind =]
theorem markReward_empty_right {W : Set Plane} {K : ℝ} (hW : IsCompact W) (R : ℝ)
    (x : SimpleMarkedPattern W K) :
    markReward hW R x SimpleMarkedPattern.empty = R * ∑ p ∈ x.toFinset hW, (p.2 : ℝ) := by
  rw [markReward_def hW R x]; simp

@[simp, grind =]
theorem markReward_empty_left {W : Set Plane} {K : ℝ} (hW : IsCompact W) (R : ℝ)
    (a : SimpleMarkedPattern W K) : markReward hW R SimpleMarkedPattern.empty a = 0 := by
  rw [markReward_def hW R _ a]; simp

/-- Nonnegativity of `markReward hW R x a` when `0 ≤ R`. -/
theorem markReward_nonneg {W : Set Plane} {K : ℝ} (hW : IsCompact W) {R : ℝ} (hR : 0 ≤ R)
    (x a : SimpleMarkedPattern W K) : 0 ≤ markReward hW R x a := by
  rw [markReward_def]
  exact mul_nonneg hR (Finset.sum_nonneg fun p _ ↦ p.2.2.1)

/-- Cardinality upper bound `markReward hW R x a ≤ R * K * x.card` when `0 ≤ R`. -/
theorem markReward_le_mul_card {W : Set Plane} {K : ℝ} (hW : IsCompact W) {R : ℝ} (hR : 0 ≤ R)
    (x a : SimpleMarkedPattern W K) :
    markReward hW R x a ≤ R * K * x.card := by
  classical
  rw [markReward_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hR
  calc ∑ p ∈ x.toFinset hW \ a.toFinset hW, (p.2 : ℝ)
      ≤ ∑ p ∈ x.toFinset hW, (p.2 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ ↦ p.2.2.1
    _ ≤ ∑ _ ∈ x.toFinset hW, K := Finset.sum_le_sum fun p _ ↦ p.2.2.2
    _ = K * x.card := by
        rw [Finset.sum_const, SimpleMarkedPattern.card_toFinset, nsmul_eq_mul, mul_comm]

/-- Explicit formula for `markReward` under `frenchThinRetained d x`: sum of marks `m ≥ d`. -/
theorem markReward_frenchThinRetained {W : Set Plane} {K : ℝ} (hW : IsCompact W) (R d : ℝ)
    (x : SimpleMarkedPattern W K) :
    markReward hW R x (frenchThinRetained d x) =
      R * ∑ p ∈ (x.toFinset hW).filter (fun p ↦ d ≤ (p.2 : ℝ)), (p.2 : ℝ) := by
  classical
  rw [markReward_def]; congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p; simp only [Finset.mem_sdiff, SimpleMarkedPattern.mem_toFinset, pts_frenchThinRetained,
    mem_ofPred_eq, not_and, not_lt, Finset.mem_filter]
  exact ⟨fun ⟨hp, hnot⟩ ↦ ⟨hp, hnot hp⟩, fun ⟨hp, hge⟩ ↦ ⟨hp, fun _ ↦ hge⟩⟩

/-- Joint Borel measurability of `(x, a) ↦ markReward hW R x a`. -/
@[fun_prop]
theorem measurable_markReward {W : Set Plane} {K : ℝ} (hW : IsCompact W) (R : ℝ) :
    Measurable (Function.uncurry (markReward (W := W) (K := K) hW R)) := by
  let S := Plane × Mark K; let D : Set S := W ×ˢ Set.univ
  have hDb : IsBounded D := isBounded_windowProd hW K
  have hDm : MeasurableSet D := measurableSet_windowProd hW K
  let g : PointConfig S × S → ℝ≥0∞ := fun q ↦
    {r : S × PointConfig S | r.1 ∈ r.2.pts}ᶜ.indicator
      (fun r ↦ ENNReal.ofReal (r.1.2 : ℝ)) (q.2, q.1)
  have hg : Measurable g :=
    ((ENNReal.measurable_ofReal.comp
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))).indicator
      measurableSet_mem_pts.compl).comp (measurable_snd.prodMk measurable_fst)
  let Ψ : SimpleMarkedPattern W K × SimpleMarkedPattern W K → ℝ≥0∞ :=
    fun q ↦ ∑' p : ↑(q.1.cfg.pts ∩ D), g (q.2.cfg, p.1)
  have hΨ : Measurable Ψ :=
    (measurable_tsum_window_prod hDb hDm hg).comp
      ((SimpleMarkedPattern.measurable_cfg.comp measurable_snd).prodMk
        (SimpleMarkedPattern.measurable_cfg.comp measurable_fst))
  have heq : Function.uncurry (markReward (W := W) (K := K) hW R) =
      fun q ↦ R * (Ψ q).toReal := by
    ext ⟨x, a⟩; classical
    dsimp only [Function.uncurry, Ψ]
    have hD_eq : x.cfg.pts ∩ D = (x.toFinset hW : Set S) := by
      rw [inter_eq_left.mpr x.isSimpleMarked.1, SimpleMarkedPattern.coe_toFinset]
    let e : ↑(x.cfg.pts ∩ D) ≃ ↑(x.toFinset hW) :=
      Equiv.subtypeEquivRight fun p ↦ by rw [hD_eq]; rfl
    have htsum : (∑' p : ↑(x.cfg.pts ∩ D), g (a.cfg, p.1)) =
        ∑ p ∈ (x.toFinset hW).attach, g (a.cfg, p.1) := by
      have he : (∑' p : ↑(x.cfg.pts ∩ D), g (a.cfg, p.1)) =
          ∑' p : ↑(x.toFinset hW), g (a.cfg, p.1) :=
        (e.symm.tsum_eq (fun p : ↑(x.cfg.pts ∩ D) ↦ g (a.cfg, p.1))).symm
      rw [he, tsum_fintype, Finset.univ_eq_attach]
    rw [markReward_def, htsum]
    have hterm (p : {p // p ∈ x.toFinset hW}) :
        g (a.cfg, p.1) = if p.1 ∈ a.toFinset hW then 0 else ENNReal.ofReal (p.1.2 : ℝ) := by
      dsimp only [g]
      by_cases hp : p.1 ∈ a.cfg.pts
      · have hmem : (p.1, a.cfg) ∈ {r : S × PointConfig S | r.1 ∈ r.2.pts} := hp
        simp [hp, hmem]
      · have hmem : (p.1, a.cfg) ∉ {r : S × PointConfig S | r.1 ∈ r.2.pts} := hp
        simp [hp, hmem]
    simp_rw [hterm]
    rw [Finset.sum_attach (x.toFinset hW)
      (fun p ↦ if p ∈ a.toFinset hW then (0 : ℝ≥0∞) else ENNReal.ofReal (p.2 : ℝ)),
      ENNReal.toReal_sum (fun p _ ↦ by split_ifs <;> simp)]
    congr 1
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ a.toFinset hW <;> simp [hp, ENNReal.toReal_ofReal p.2.2.1]
  rw [heq]; exact measurable_const.mul (ENNReal.measurable_toReal.comp hΨ)

/-- On any infinite compact window `W ⊆ ℝ²` with `0 < R` and `0 < K`, `markReward hW R` is
unbounded above. -/
theorem not_bddAbove_range_markReward {W : Set Plane} (hW : IsCompact W) (hW_inf : W.Infinite)
    {R K : ℝ} (hR : 0 < R) (hK : 0 < K) :
    ¬ BddAbove (range (Function.uncurry (markReward (W := W) (K := K) hW R))) := by
  rw [not_bddAbove_iff]; intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 / (R * K))
  obtain ⟨t, htW, ht_card⟩ := hW_inf.exists_subset_card_eq N
  let mkPt : Plane ↪ Plane × Mark K :=
    ⟨fun w ↦ (w, ⟨K, hK.le, le_rfl⟩), fun _ _ h ↦ congrArg Prod.fst h⟩
  let s : Finset (Plane × Mark K) := t.map mkPt
  have hs_simple : IsSimpleMarkedSet W K (s : Set (Plane × Mark K)) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
      exact ⟨htW (Finset.mem_coe.mp hw), trivial⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨w₁, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨w₂, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp₂)
      exact congrArg mkPt heq
  let x : SimpleMarkedPattern W K := SimpleMarkedPattern.ofFinset s hs_simple
  refine ⟨markReward hW R x SimpleMarkedPattern.empty, ⟨(x, SimpleMarkedPattern.empty), rfl⟩, ?_⟩
  rw [markReward_empty_right, SimpleMarkedPattern.toFinset_ofFinset]
  have hsum : (∑ p ∈ s, (p.2 : ℝ)) = (N : ℝ) * K := by
    rw [Finset.sum_map]
    have hconst : (∑ x ∈ t, ((mkPt x).2 : ℝ)) = ∑ _ ∈ t, K :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hconst, Finset.sum_const, ht_card, nsmul_eq_mul]
  rw [hsum]
  have hRK : 0 < R * K := mul_pos hR hK
  calc M ≤ max M 0 := le_max_left M 0
    _ < (N : ℝ) * (R * K) := (div_lt_iff₀ hRK).mp hN
    _ = R * ((N : ℝ) * K) := by ring

end Papers.arxiv_2309_03752
