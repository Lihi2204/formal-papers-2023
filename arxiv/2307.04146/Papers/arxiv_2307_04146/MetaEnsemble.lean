module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Houska, "Intrinsic Separation
   Principles", arXiv:2307.04146 (v1), https://arxiv.org/abs/2307.04146. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04146.InfoSpace

/-!
# Information Ensembles, Extreme Sets, and Meta-Information Spaces

This module formalizes Section 3 (`\label{sec::MetaLearning}`, subsections 3.1--3.4) of
Boris Houska, *Intrinsic Separation Principles* (`arXiv:2307.04146v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2307_04146.IsInformationEnsemble`: downward-closed collections
  `𝔛 : Set (Compacts α)` containing `⊥` and closed under intersection with arbitrary
  `Y : Compacts α`.
- `IsInformationEnsemble.closure`: Proposition 1, closure of an information ensemble in
  `(Compacts α, d_H)`
  is an information ensemble.
- `IsInformationEnsemble.isInformationSpace`: Proposition 2, `(𝔛, d_H, ∩)` is an information space.
- `Papers.arxiv_2307_04146.extremeSets`: boundary `∂𝔛` of inclusion-maximal elements of
  `closure 𝔛`, together with Zorn-existence and representation
  theorems for compact ensembles.
- `Papers.arxiv_2307_04146.ClosedEnsemble`, `Papers.arxiv_2307_04146.CompactEnsemble`:
  the meta-information spaces `𝕀^n` and `𝕀_c^n`, with Proposition 3, Corollary 1, continuous
  ensemble images (`ensembleImage`,
  `CompactEnsemble.image`), and the Section 3.4 sensor meta-learning example.

## Source correspondence

- `paper.tex` lines 208--266: `IsInformationEnsemble`, `IsInformationEnsemble.closure`,
  `IsInformationEnsemble.isInformationSpace`.
- `paper.tex` lines 270--282: `extremeSets`,
  `exists_mem_extremeSets_ge_of_isCompact`, `closure_eq_of_isCompact_closure`.
- `paper.tex` lines 283--375 (`\label{prop::meta}`, Corollary 1): `ClosedEnsemble`,
  `CompactEnsemble`,
  `metaLearn`, `ClosedEnsemble.coe_learn_eq_metaLearn`, `isInformationSpace_closedEnsemble`,
  `isInformationSpace_compactEnsemble`, `ensembleImage`, `CompactEnsemble.image`,
  `sensorEnsemble1D`, `priorEnsemble1D`, `posteriorEnsemble1D_eq`.

## Formalization Notes

See `README.md#formalization-notes` (§§2, 2b) for formalization notes on compactness (or
closed-boundedness) needed for extreme-set existence (`∂𝔛`) in Section 3.2 and non-closedness of
continuous images of `ClosedEnsemble` in Section 3.3.
-/

public section

namespace Papers.arxiv_2307_04146

open Set Filter Topology TopologicalSpace Metric Pointwise ENNReal

/-! ### Section 3.1: Information ensembles -/

section InformationEnsembles

/-- An information ensemble `𝔛 ⊆ Compacts α` (Section 3.1): a nonempty
collection of compact subsets of `α` (equivalently containing `⊥`) that is closed under
intersection with arbitrary compact subsets `Y : Compacts α`. -/
structure IsInformationEnsemble {α : Type*} [TopologicalSpace α] [T2Space α]
    (𝔛 : Set (Compacts α)) : Prop where
  /-- Every information ensemble contains the empty set `⊥`. -/
  bot_mem : ⊥ ∈ 𝔛
  /-- Downward closure under intersection with arbitrary compact sets. -/
  inf_mem : ∀ X ∈ 𝔛, ∀ Y : Compacts α, X ⊓ Y ∈ 𝔛

/-- Monotonicity / downward-closure characterization of `IsInformationEnsemble`. -/
theorem isInformationEnsemble_iff_forall_le {α : Type*} [TopologicalSpace α] [T2Space α]
    {𝔛 : Set (Compacts α)} :
    IsInformationEnsemble 𝔛 ↔ ⊥ ∈ 𝔛 ∧ ∀ X ∈ 𝔛, ∀ Y : Compacts α, Y ≤ X → Y ∈ 𝔛 := by
  constructor
  · rintro ⟨hbot, hinf⟩
    refine ⟨hbot, fun X hX Y hYX ↦ ?_⟩
    have heq : X ⊓ Y = Y := inf_of_le_right hYX
    rw [← heq]
    exact hinf X hX Y
  · rintro ⟨hbot, hle⟩
    exact ⟨hbot, fun X hX Y ↦ hle X hX (X ⊓ Y) inf_le_left⟩

/-- Intersection of an arbitrary family of information ensembles is an information ensemble. -/
theorem isInformationEnsemble_iInter {α : Type*} [TopologicalSpace α] [T2Space α] {ι : Sort*}
    {𝔛 : ι → Set (Compacts α)} (h𝔛 : ∀ i, IsInformationEnsemble (𝔛 i)) :
    IsInformationEnsemble (⋂ i, 𝔛 i) where
  bot_mem := mem_iInter.mpr fun i ↦ (h𝔛 i).bot_mem
  inf_mem X hX Y := mem_iInter.mpr fun i ↦ (h𝔛 i).inf_mem X (mem_iInter.mp hX i) Y

/-- Intersection of two information ensembles is an information ensemble. -/
theorem IsInformationEnsemble.inter {α : Type*} [TopologicalSpace α] [T2Space α]
    {𝔛 𝔜 : Set (Compacts α)} (h𝔛 : IsInformationEnsemble 𝔛) (h𝔜 : IsInformationEnsemble 𝔜) :
    IsInformationEnsemble (𝔛 ∩ 𝔜) where
  bot_mem := ⟨h𝔛.bot_mem, h𝔜.bot_mem⟩
  inf_mem X hX Y := ⟨h𝔛.inf_mem X hX.1 Y, h𝔜.inf_mem X hX.2 Y⟩

/-- **Proposition 1**: if `𝔛` is an information ensemble in
`(Compacts α, d_H)`, then its topological closure `closure 𝔛` is also an information ensemble. -/
theorem IsInformationEnsemble.closure {α : Type*} [EMetricSpace α] [T2Space α]
    {𝔛 : Set (Compacts α)} (h𝔛 : IsInformationEnsemble 𝔛) :
    IsInformationEnsemble (closure 𝔛) where
  bot_mem := subset_closure h𝔛.bot_mem
  inf_mem Xinf hXinf Y := by
    by_cases hbot : Xinf ⊓ Y = ⊥
    · rw [hbot]
      exact subset_closure h𝔛.bot_mem
    · rw [mem_closure_iff_seq_limit] at hXinf
      obtain ⟨X, hX_mem, hX_tendsto⟩ := hXinf
      have hne : ((Xinf ⊓ Y : Compacts α) : Set α).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro hemp
        exact hbot (Compacts.ext hemp)
      have hedist_tendsto : Tendsto (fun k ↦ edist (X k) Xinf) atTop (𝓝 0) :=
        tendsto_iff_edist_tendsto_0.mp hX_tendsto
      have hev_lt : ∀ᶠ k in atTop, edist (X k) Xinf < ⊤ :=
        hedist_tendsto.eventually (gt_mem_nhds ENNReal.zero_lt_top)
      have hpoint : ∀ k : ℕ, edist (X k) Xinf < ⊤ → ∀ ξ ∈ ((Xinf ⊓ Y : Compacts α) : Set α),
          ∃ z ∈ (X k : Set α),
            edist z ξ ≤ edist (X k) Xinf + ENNReal.ofReal ((1 : ℝ) / ((k : ℝ) + 1)) := by
        intro k hk ξ hξ
        have hξX : ξ ∈ (Xinf : Set α) := hξ.1
        have hinf_lt : infEDist ξ (X k : Set α) <
            edist (X k) Xinf + ENNReal.ofReal ((1 : ℝ) / ((k : ℝ) + 1)) := by
          have h1 : infEDist ξ (X k : Set α) ≤ edist (X k) Xinf := by
            rw [Compacts.edist_eq, hausdorffEDist_comm]
            exact infEDist_le_hausdorffEDist_of_mem hξX
          have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 : ℝ) / ((k : ℝ) + 1)) :=
            ENNReal.ofReal_pos.mpr (by positivity)
          exact (ENNReal.lt_add_right hk.ne hpos.ne').trans_le' h1
        obtain ⟨z, hz, hdist⟩ := (infEDist_lt_iff).mp hinf_lt
        rw [edist_comm] at hdist
        exact ⟨z, hz, hdist.le⟩
      classical
      let S : ℕ → Set α := fun k ↦
        if hk : edist (X k) Xinf < ⊤ then
          _root_.closure (range fun ξ : ((Xinf ⊓ Y : Compacts α) : Set α) ↦
            (hpoint k hk ξ.1 ξ.2).choose)
        else
          ∅
      have hS_sub : ∀ k, S k ⊆ (X k : Set α) := by
        intro k
        dsimp only [S]
        split_ifs with hk
        · refine (X k).isCompact.isClosed.closure_subset_iff.mpr ?_
          rintro _ ⟨ξ, rfl⟩
          exact (hpoint k hk ξ.1 ξ.2).choose_spec.1
        · exact empty_subset _
      have hS_comp : ∀ k, IsCompact (S k) := fun k ↦
        (X k).isCompact.of_isClosed_subset
          (by dsimp only [S]; split_ifs <;> [exact isClosed_closure; exact isClosed_empty])
          (hS_sub k)
      let Z : ℕ → Compacts α := fun k ↦ ⟨S k, hS_comp k⟩
      have hZ_mem : ∀ k, Z k ∈ 𝔛 := by
        intro k
        have heq : X k ⊓ Z k = Z k := inf_of_le_right (hS_sub k)
        rw [← heq]
        exact h𝔛.inf_mem (X k) (hX_mem k) (Z k)
      have hZ_tendsto : Tendsto Z atTop (𝓝 (Xinf ⊓ Y)) := by
        rw [tendsto_iff_edist_tendsto_0]
        have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hsum : Tendsto (fun k : ℕ ↦ edist (X k) Xinf +
            ENNReal.ofReal ((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
          have h := hedist_tendsto.add (ENNReal.tendsto_ofReal hinv)
          rwa [ENNReal.ofReal_zero, add_zero] at h
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
          (Eventually.of_forall fun _ ↦ zero_le) ?_
        refine hev_lt.mono fun k hk ↦ ?_
        rw [Compacts.edist_eq]
        refine hausdorffEDist_le_of_mem_edist ?_ ?_
        · intro w hw
          have hw' : w ∈ _root_.closure (range fun ξ : ((Xinf ⊓ Y : Compacts α) : Set α) ↦
              (hpoint k hk ξ.1 ξ.2).choose) := by
            change w ∈ S k at hw
            dsimp only [S] at hw
            split_ifs at hw
            exact hw
          have hrange_bound : ∀ u ∈ range (fun ξ : ((Xinf ⊓ Y : Compacts α) : Set α) ↦
              (hpoint k hk ξ.1 ξ.2).choose),
              infEDist u ((Xinf ⊓ Y : Compacts α) : Set α) ≤
                edist (X k) Xinf + ENNReal.ofReal ((1 : ℝ) / ((k : ℝ) + 1)) := by
            rintro _ ⟨ξ, rfl⟩
            exact (infEDist_le_edist_of_mem ξ.2).trans (hpoint k hk ξ.1 ξ.2).choose_spec.2
          have hcl_bound : infEDist w ((Xinf ⊓ Y : Compacts α) : Set α) ≤
              edist (X k) Xinf + ENNReal.ofReal ((1 : ℝ) / ((k : ℝ) + 1)) := by
            have hclosed_set : IsClosed {u : α | infEDist u ((Xinf ⊓ Y : Compacts α) : Set α) ≤
                edist (X k) Xinf + ENNReal.ofReal ((1 : ℝ) / ((k : ℝ) + 1))} :=
              isClosed_le continuous_infEDist continuous_const
            exact hclosed_set.closure_subset_iff.mpr hrange_bound hw'
          obtain ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩ :=
            (Xinf ⊓ Y).isCompact.exists_infEDist_eq_edist hne w
          exact ⟨ξ₀, hξ₀_mem, hξ₀_eq ▸ hcl_bound⟩
        · intro ξ hξ
          let z := (hpoint k hk ξ hξ).choose
          have hz_mem : z ∈ (Z k : Set α) := by
            change z ∈ S k
            dsimp only [S]
            split_ifs
            exact subset_closure ⟨⟨ξ, hξ⟩, rfl⟩
          exact ⟨z, hz_mem, by rw [edist_comm]; exact (hpoint k hk ξ hξ).choose_spec.2⟩
      exact mem_closure_of_tendsto hZ_tendsto (Eventually.of_forall hZ_mem)

/-- **Proposition 2**: every information ensemble `𝔛` equipped with
the induced Hausdorff extended distance and set intersection `(· ⊓ ·)` is an information space. -/
theorem IsInformationEnsemble.isInformationSpace {α : Type*} [EMetricSpace α] [T2Space α]
    {𝔛 : Set (Compacts α)} (h𝔛 : IsInformationEnsemble 𝔛) :
    IsInformationSpace 𝔛 (fun X Y ↦ ⟨X.1 ⊓ Y.1, h𝔛.inf_mem X.1 X.2 Y.1⟩) :=
  ⟨fun a b c ↦ Subtype.ext (inf_assoc a.1 b.1 c.1)⟩

/-! ### Section 3.2: Extreme sets (boundary `∂𝔛`) -/

/-- The boundary `∂𝔛` of extreme sets of an information ensemble `𝔛`
(Section 3.2): sets `X ∈ closure 𝔛` that are inclusion-maximal in
`closure 𝔛`. -/
def extremeSets {α : Type*} [TopologicalSpace α] (𝔛 : Set (Compacts α)) : Set (Compacts α) :=
  {X ∈ closure 𝔛 | ∀ Y ∈ closure 𝔛, X ≤ Y → Y = X}

/-- Definitional membership in `extremeSets 𝔛`. -/
@[simp, grind =]
theorem mem_extremeSets_iff {α : Type*} [TopologicalSpace α]
    {𝔛 : Set (Compacts α)} {X : Compacts α} :
    X ∈ extremeSets 𝔛 ↔ X ∈ closure 𝔛 ∧ ∀ Y ∈ closure 𝔛, X ≤ Y → Y = X := Iff.rfl

/-- Every extreme set of `𝔛` belongs to `closure 𝔛`. -/
theorem extremeSets_subset_closure {α : Type*} [TopologicalSpace α] (𝔛 : Set (Compacts α)) :
    extremeSets 𝔛 ⊆ closure 𝔛 :=
  fun _ h ↦ h.1

/-- Zorn existence of dominating extreme sets when `closure 𝔛` is compact in `Compacts α`
(Section 3.2). -/
theorem exists_mem_extremeSets_ge_of_isCompact {α : Type*} [TopologicalSpace α] [T2Space α]
    {𝔛 : Set (Compacts α)} (hcomp : IsCompact (closure 𝔛))
    {Y : Compacts α} (hY : Y ∈ closure 𝔛) :
    ∃ X ∈ extremeSets 𝔛, Y ≤ X := by
  have hB_comp : IsCompact (⋃ K ∈ closure 𝔛, (K : Set α)) :=
    Compacts.isCompact_biUnion_coe_of_isCompact hcomp
  have hchain : ∀ c ⊆ closure 𝔛, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ closure 𝔛, ∀ z ∈ c, z ≤ ub := by
    intro c hc_sub hc_chain y hyc
    have hU_sub : _root_.closure (⋃ K ∈ c, (K : Set α)) ⊆ ⋃ K ∈ closure 𝔛, (K : Set α) := by
      refine hB_comp.isClosed.closure_subset_iff.mpr ?_
      exact iUnion₂_subset fun K hKc ↦ subset_biUnion_of_mem (hc_sub hKc)
    let U : Compacts α :=
      ⟨_root_.closure (⋃ K ∈ c, (K : Set α)), hB_comp.of_isClosed_subset isClosed_closure hU_sub⟩
    have hU_mem : U ∈ closure 𝔛 := by
      rw [← hcomp.isClosed.closure_eq, _root_.mem_closure_iff]
      intro W hW hUW
      have hW_nhds : W ∈ 𝓝 U := hW.mem_nhds hUW
      rw [Compacts.isTopologicalBasis.mem_nhds_iff] at hW_nhds
      obtain ⟨_, ⟨u, ⟨hu_fin, hu_open⟩, rfl⟩, ⟨hU_upper, hU_lower⟩, hBW⟩ := hW_nhds
      have hex_hit : ∀ V ∈ u, ∃ K ∈ c, ((K : Set α) ∩ V).Nonempty := by
        intro V hV
        obtain ⟨x, hxU, hxV⟩ := hU_lower V hV
        have hx_cl : x ∈ _root_.closure (⋃ K ∈ c, (K : Set α)) := hxU
        obtain ⟨z, hzV, hz_union⟩ :=
          _root_.mem_closure_iff.mp hx_cl V (hu_open V hV) hxV
        obtain ⟨K, hKc, hzK⟩ := mem_iUnion₂.mp hz_union
        exact ⟨K, hKc, z, hzK, hzV⟩
      classical
      let f : u → Compacts α := fun V ↦ (hex_hit V.1 V.2).choose
      have hf_mem : ∀ V : u, f V ∈ c := fun V ↦ (hex_hit V.1 V.2).choose_spec.1
      let S : Finset (Compacts α) := insert y (hu_fin.toFinset.attach.image fun V ↦
        f ⟨V.1, hu_fin.mem_toFinset.mp V.2⟩)
      have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
      have hS_sub : (S : Set (Compacts α)) ⊆ c := by
        intro K hK
        simp only [S, Finset.coe_insert, Finset.coe_image, mem_insert_iff, mem_image] at hK
        rcases hK with rfl | ⟨V, _, rfl⟩
        · exact hyc
        · exact hf_mem _
      have hex_max : ∀ T : Finset (Compacts α), T.Nonempty → (T : Set (Compacts α)) ⊆ c →
          ∃ Kmax ∈ c, ∀ Z ∈ T, Z ≤ Kmax := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro hne; simp at hne
        | @insert a T ha ih =>
          intro _ hsub
          have hac : a ∈ c := hsub (Finset.mem_insert_self a T)
          rcases T.eq_empty_or_nonempty with rfl | hTne
          · exact ⟨a, hac, fun Z hZ ↦ by simp only [Finset.mem_insert,
              Finset.notMem_empty, or_false] at hZ; rw [hZ]⟩
          · obtain ⟨m, hmc, hm⟩ := ih hTne fun z hz ↦ hsub (Finset.mem_insert_of_mem hz)
            by_cases h_eq : a = m
            · subst h_eq
              refine ⟨a, hac, fun Z hZ ↦ ?_⟩
              rcases Finset.mem_insert.mp hZ with rfl | hZT
              · exact le_rfl
              · exact hm Z hZT
            · rcases hc_chain hac hmc h_eq with ham | hma
              · refine ⟨m, hmc, fun Z hZ ↦ ?_⟩
                rcases Finset.mem_insert.mp hZ with rfl | hZT
                · exact ham
                · exact hm Z hZT
              · refine ⟨a, hac, fun Z hZ ↦ ?_⟩
                rcases Finset.mem_insert.mp hZ with rfl | hZT
                · exact le_rfl
                · exact (hm Z hZT).trans hma
      obtain ⟨Kmax, hKmax_mem, hKmax_ge⟩ := hex_max S hS_ne hS_sub
      refine ⟨Kmax, hBW ⟨?_, ?_⟩, hc_sub hKmax_mem⟩
      · exact ((subset_biUnion_of_mem hKmax_mem).trans subset_closure).trans hU_upper
      · intro V hV
        let V' : u := ⟨V, hV⟩
        have hfV_in_S : f V' ∈ S := by
          simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists]
          right
          exact ⟨V, hu_fin.mem_toFinset.mpr hV, rfl⟩
        have hle : f V' ≤ Kmax := hKmax_ge (f V') hfV_in_S
        exact (hex_hit V hV).choose_spec.2.mono (inter_subset_inter_left V hle)
    refine ⟨U, hU_mem, fun K hKc ↦ ?_⟩
    exact (subset_biUnion_of_mem hKc).trans subset_closure
  obtain ⟨X, hXY, hmax⟩ := zorn_le_nonempty₀ (closure 𝔛) hchain Y hY
  exact ⟨X, ⟨hmax.prop, fun Z hZ hXZ ↦ hmax.eq_of_ge hZ hXZ⟩, hXY⟩

/-- Minimal representation of a compact closed information ensemble by its boundary `∂𝔛`
(Section 3.2, line 278): `closure 𝔛 = {Y | ∃ X ∈ extremeSets 𝔛, Y ≤ X}`. -/
theorem closure_eq_of_isCompact_closure {α : Type*} [EMetricSpace α] [T2Space α]
    {𝔛 : Set (Compacts α)} (h𝔛 : IsInformationEnsemble 𝔛) (hcomp : IsCompact (closure 𝔛)) :
    closure 𝔛 = {Y : Compacts α | ∃ X ∈ extremeSets 𝔛, Y ≤ X} := by
  have hcl_ens : IsInformationEnsemble (closure 𝔛) := h𝔛.closure
  ext Y
  constructor
  · exact exists_mem_extremeSets_ge_of_isCompact hcomp
  · rintro ⟨X, hX, hYX⟩
    rw [isInformationEnsemble_iff_forall_le] at hcl_ens
    exact hcl_ens.2 X hX.1 Y hYX

/-- Counterexample for Section 3.2: without compactness/boundedness
of `closure 𝔛`, the boundary `∂𝔛` can be empty even for closed information ensembles. For
`𝔛 = Set.univ : Set (Compacts (StateSpace 1))`, `extremeSets 𝔛 = ∅` and the extreme-set
representation of `closure 𝔛` fails. -/
theorem extremeSets_univ_compacts_eq_empty :
    extremeSets (Set.univ : Set (Compacts (StateSpace 1))) = ∅ ∧
      closure (Set.univ : Set (Compacts (StateSpace 1))) ≠
        {Y : Compacts (StateSpace 1) |
          ∃ X ∈ extremeSets (Set.univ : Set (Compacts (StateSpace 1))), Y ≤ X} := by
  have hempty : extremeSets (Set.univ : Set (Compacts (StateSpace 1))) = ∅ := by
    ext X
    simp only [mem_extremeSets_iff, closure_univ, mem_univ, true_and, mem_empty_iff_false,
      iff_false, not_forall, exists_prop]
    obtain ⟨R, hR⟩ := X.isCompact.isBounded.subset_closedBall (0 : StateSpace 1)
    let x₀ : StateSpace 1 := EuclideanSpace.single 0 (max R 0 + 1)
    have hx₀_not : x₀ ∉ (X : Set (StateSpace 1)) := by
      intro hx
      have hdist := Metric.mem_closedBall.mp (hR hx)
      have hle : |x₀ 0| ≤ ‖x₀‖ := by simpa using PiLp.norm_apply_le x₀ 0
      have hx₀0 : x₀ 0 = max R 0 + 1 := by simp [x₀]
      rw [dist_zero_right] at hdist
      linarith [le_abs_self (x₀ 0), le_max_left R 0]
    refine ⟨X ⊔ {x₀}, le_sup_left, fun h_eq ↦ hx₀_not ?_⟩
    have hx_mem : x₀ ∈ (X ⊔ ({x₀} : Compacts (StateSpace 1)) : Compacts (StateSpace 1)) :=
      Or.inr (mem_singleton x₀)
    rwa [h_eq] at hx_mem
  refine ⟨hempty, fun h ↦ ?_⟩
  have hbot : (⊥ : Compacts (StateSpace 1)) ∈
      closure (Set.univ : Set (Compacts (StateSpace 1))) := by simp
  rw [h, hempty] at hbot
  simp at hbot

/-! ### Section 3.3: Meta-information spaces `𝕀^n` and `𝕀_c^n` -/

/-- A closed information ensemble `𝔛 ∈ 𝕀^n` (Section 3.3, line 284). -/
@[ext]
structure ClosedEnsemble (α : Type*) [TopologicalSpace α] [T2Space α] where
  /-- The underlying closed collection of compact sets. -/
  carrier : Closeds (Compacts α)
  /-- Information-ensemble closure property. -/
  isEnsemble : IsInformationEnsemble (carrier : Set (Compacts α))

/-- A compact information ensemble `𝔛 ∈ 𝕀_c^n` (Section 3.3, line 284). -/
@[ext]
structure CompactEnsemble (α : Type*) [TopologicalSpace α] [T2Space α] where
  /-- The underlying compact collection of compact sets. -/
  carrier : Compacts (Compacts α)
  /-- Information-ensemble closure property. -/
  isEnsemble : IsInformationEnsemble (carrier : Set (Compacts α))

/-- Coercion from `ClosedEnsemble α` to `Set (Compacts α)`. -/
instance {α : Type*} [TopologicalSpace α] [T2Space α] :
    SetLike (ClosedEnsemble α) (Compacts α) where
  coe 𝔛 := (𝔛.carrier : Set (Compacts α))
  coe_injective 𝔛 𝔜 h := by
    cases 𝔛
    cases 𝔜
    congr
    exact SetLike.coe_injective h

/-- Coercion from `CompactEnsemble α` to `Set (Compacts α)`. -/
instance {α : Type*} [TopologicalSpace α] [T2Space α] :
    SetLike (CompactEnsemble α) (Compacts α) where
  coe 𝔛 := (𝔛.carrier : Set (Compacts α))
  coe_injective 𝔛 𝔜 h := by
    cases 𝔛
    cases 𝔜
    congr
    exact SetLike.coe_injective h

/-- Every compact information ensemble is a closed information ensemble. -/
def CompactEnsemble.toClosedEnsemble {α : Type*} [TopologicalSpace α] [T2Space α]
    (𝔛 : CompactEnsemble α) : ClosedEnsemble α where
  carrier := ⟨(𝔛.carrier : Set (Compacts α)), 𝔛.carrier.isCompact.isClosed⟩
  isEnsemble := 𝔛.isEnsemble

/-- Underlying set of `CompactEnsemble.toClosedEnsemble 𝔛`. -/
@[simp, grind =]
theorem CompactEnsemble.coe_toClosedEnsemble {α : Type*} [TopologicalSpace α] [T2Space α]
    (𝔛 : CompactEnsemble α) :
    ((𝔛.toClosedEnsemble : ClosedEnsemble α) : Set (Compacts α)) =
      (𝔛 : Set (Compacts α)) := by
  unfold CompactEnsemble.toClosedEnsemble
  rfl

/-- Membership in `CompactEnsemble.toClosedEnsemble 𝔛`. -/
@[simp, grind =]
theorem CompactEnsemble.mem_toClosedEnsemble_iff {α : Type*} [TopologicalSpace α] [T2Space α]
    {𝔛 : CompactEnsemble α} {X : Compacts α} :
    X ∈ 𝔛.toClosedEnsemble ↔ X ∈ 𝔛 := by
  rw [← SetLike.mem_coe, coe_toClosedEnsemble]
  rfl

/-- Induced extended metric on `ClosedEnsemble α` via `Closeds (Compacts α)`. -/
noncomputable instance {α : Type*} [EMetricSpace α] [T2Space α] :
    EMetricSpace (ClosedEnsemble α) :=
  EMetricSpace.induced ClosedEnsemble.carrier
    (fun _ _ h ↦ ClosedEnsemble.ext h) inferInstance

/-- Induced extended metric on `CompactEnsemble α` via `Compacts (Compacts α)`. -/
noncomputable instance {α : Type*} [EMetricSpace α] [T2Space α] :
    EMetricSpace (CompactEnsemble α) :=
  EMetricSpace.induced CompactEnsemble.carrier
    (fun _ _ h ↦ CompactEnsemble.ext h) inferInstance

/-- The meta-learning operator `𝔛 ⊓ 𝔜 := {X ∩ Y | X ∈ 𝔛, Y ∈ 𝔜}` (Section 3.3, line 286). -/
def metaLearn {α : Type*} [TopologicalSpace α] [T2Space α]
    (𝔛 𝔜 : Set (Compacts α)) : Set (Compacts α) :=
  {Z : Compacts α | ∃ X ∈ 𝔛, ∃ Y ∈ 𝔜, Z = X ⊓ Y}

/-- Definitional membership in `metaLearn 𝔛 𝔜`. -/
@[simp, grind =]
theorem mem_metaLearn_iff {α : Type*} [TopologicalSpace α] [T2Space α]
    {𝔛 𝔜 : Set (Compacts α)} {Z : Compacts α} :
    Z ∈ metaLearn 𝔛 𝔜 ↔ ∃ X ∈ 𝔛, ∃ Y ∈ 𝔜, Z = X ⊓ Y := Iff.rfl

/-- **Equation** in Proposition 3: for any two information ensembles
`𝔛, 𝔜`, `𝔛 ⊓ 𝔜 = 𝔛 ∩ 𝔜`. -/
theorem IsInformationEnsemble.metaLearn_eq_inter {α : Type*} [TopologicalSpace α] [T2Space α]
    {𝔛 𝔜 : Set (Compacts α)} (h𝔛 : IsInformationEnsemble 𝔛) (h𝔜 : IsInformationEnsemble 𝔜) :
    metaLearn 𝔛 𝔜 = 𝔛 ∩ 𝔜 := by
  ext Z
  constructor
  · rintro ⟨X, hX, Y, hY, rfl⟩
    exact ⟨h𝔛.inf_mem X hX Y, by rw [inf_comm]; exact h𝔜.inf_mem Y hY X⟩
  · intro hZ
    exact ⟨Z, hZ.1, Z, hZ.2, (inf_idem Z).symm⟩

/-- Meta-learning product on `ClosedEnsemble α`. -/
def ClosedEnsemble.learn {α : Type*} [TopologicalSpace α] [T2Space α]
    (𝔛 𝔜 : ClosedEnsemble α) : ClosedEnsemble α where
  carrier := 𝔛.carrier ⊓ 𝔜.carrier
  isEnsemble := 𝔛.isEnsemble.inter 𝔜.isEnsemble

/-- Underlying set of `ClosedEnsemble.learn 𝔛 𝔜` equals `𝔛 ∩ 𝔜`. -/
theorem ClosedEnsemble.coe_learn_eq_inter {α : Type*} [TopologicalSpace α] [T2Space α]
    (𝔛 𝔜 : ClosedEnsemble α) :
    ((𝔛.learn 𝔜 : ClosedEnsemble α) : Set (Compacts α)) =
      (𝔛 : Set (Compacts α)) ∩ (𝔜 : Set (Compacts α)) := by
  unfold ClosedEnsemble.learn
  rfl

/-- Membership characterization for `ClosedEnsemble.learn`. -/
@[simp, grind =]
theorem ClosedEnsemble.mem_learn_iff {α : Type*} [TopologicalSpace α] [T2Space α]
    {𝔛 𝔜 : ClosedEnsemble α} {Z : Compacts α} :
    Z ∈ 𝔛.learn 𝔜 ↔ Z ∈ 𝔛 ∧ Z ∈ 𝔜 := by
  rw [← SetLike.mem_coe, coe_learn_eq_inter]
  rfl

/-- Underlying set of `ClosedEnsemble.learn 𝔛 𝔜` equals `metaLearn 𝔛 𝔜 = 𝔛 ∩ 𝔜`. -/
theorem ClosedEnsemble.coe_learn_eq_metaLearn {α : Type*} [TopologicalSpace α] [T2Space α]
    (𝔛 𝔜 : ClosedEnsemble α) :
    ((𝔛.learn 𝔜 : ClosedEnsemble α) : Set (Compacts α)) =
      metaLearn (𝔛 : Set (Compacts α)) (𝔜 : Set (Compacts α)) :=
  (𝔛.isEnsemble.metaLearn_eq_inter 𝔜.isEnsemble).symm

/-- **Proposition 3**: `(𝕀^n, Δ_H, ⊓)` is an information space. -/
theorem isInformationSpace_closedEnsemble (α : Type*) [EMetricSpace α] [T2Space α] :
    IsInformationSpace (ClosedEnsemble α) ClosedEnsemble.learn :=
  ⟨fun a b c ↦ ClosedEnsemble.ext (inf_assoc a.carrier b.carrier c.carrier)⟩

/-- Meta-learning product on `CompactEnsemble α`. -/
def CompactEnsemble.learn {α : Type*} [TopologicalSpace α] [T2Space α]
    (𝔛 𝔜 : CompactEnsemble α) : CompactEnsemble α where
  carrier := 𝔛.carrier ⊓ 𝔜.carrier
  isEnsemble := 𝔛.isEnsemble.inter 𝔜.isEnsemble

/-- Underlying set of `CompactEnsemble.learn 𝔛 𝔜` equals `𝔛 ∩ 𝔜`. -/
theorem CompactEnsemble.coe_learn_eq_inter {α : Type*} [TopologicalSpace α] [T2Space α]
    (𝔛 𝔜 : CompactEnsemble α) :
    ((𝔛.learn 𝔜 : CompactEnsemble α) : Set (Compacts α)) =
      (𝔛 : Set (Compacts α)) ∩ (𝔜 : Set (Compacts α)) := by
  unfold CompactEnsemble.learn
  rfl

/-- Membership characterization for `CompactEnsemble.learn`. -/
@[simp, grind =]
theorem CompactEnsemble.mem_learn_iff {α : Type*} [TopologicalSpace α] [T2Space α]
    {𝔛 𝔜 : CompactEnsemble α} {Z : Compacts α} :
    Z ∈ 𝔛.learn 𝔜 ↔ Z ∈ 𝔛 ∧ Z ∈ 𝔜 := by
  rw [← SetLike.mem_coe, coe_learn_eq_inter]
  rfl

/-- Underlying set of `CompactEnsemble.learn 𝔛 𝔜` equals `metaLearn 𝔛 𝔜 = 𝔛 ∩ 𝔜`. -/
theorem CompactEnsemble.coe_learn_eq_metaLearn {α : Type*} [TopologicalSpace α] [T2Space α]
    (𝔛 𝔜 : CompactEnsemble α) :
    ((𝔛.learn 𝔜 : CompactEnsemble α) : Set (Compacts α)) =
      metaLearn (𝔛 : Set (Compacts α)) (𝔜 : Set (Compacts α)) :=
  (𝔛.isEnsemble.metaLearn_eq_inter 𝔜.isEnsemble).symm

/-- **Corollary 1** (Section 3.3, line 328): `(𝕀_c^n, Δ_H, ⊓)` is an information space. -/
theorem isInformationSpace_compactEnsemble (α : Type*) [EMetricSpace α] [T2Space α] :
    IsInformationSpace (CompactEnsemble α) CompactEnsemble.learn :=
  ⟨fun a b c ↦ CompactEnsemble.ext (inf_assoc a.carrier b.carrier c.carrier)⟩

/-- Continuous image `f(𝔛) := {f(X) | X ∈ 𝔛}` of an information ensemble (`paper.tex`
lines 340--344). -/
def ensembleImage {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) (𝔛 : Set (Compacts α)) : Set (Compacts β) :=
  Compacts.map f hf '' 𝔛

/-- Membership characterization for `ensembleImage f hf 𝔛`. -/
@[simp, grind =]
theorem mem_ensembleImage_iff {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) (𝔛 : Set (Compacts α)) (Y : Compacts β) :
    Y ∈ ensembleImage f hf 𝔛 ↔ ∃ X ∈ 𝔛, Compacts.map f hf X = Y :=
  Iff.rfl

/-- Continuous images preserve `IsInformationEnsemble` (`paper.tex` lines 340--344). -/
theorem isInformationEnsemble_ensembleImage {α β : Type*} [TopologicalSpace α] [T2Space α]
    [TopologicalSpace β] [T2Space β] {f : α → β} (hf : Continuous f)
    {𝔛 : Set (Compacts α)} (h𝔛 : IsInformationEnsemble 𝔛) :
    IsInformationEnsemble (ensembleImage f hf 𝔛) where
  bot_mem := ⟨⊥, h𝔛.bot_mem, Compacts.ext (by simp)⟩
  inf_mem Z hZ Y := by
    rcases hZ with ⟨X, hX, rfl⟩
    let K : Compacts α :=
      ⟨(X : Set α) ∩ f ⁻¹' (Y : Set β), X.isCompact.inter_right (Y.isCompact.isClosed.preimage hf)⟩
    have hK_le : K ≤ X := inter_subset_left
    have hK_mem : K ∈ 𝔛 :=
      (isInformationEnsemble_iff_forall_le.mp h𝔛).2 X hX K hK_le
    refine ⟨K, hK_mem, Compacts.ext ?_⟩
    change f '' ((X : Set α) ∩ f ⁻¹' (Y : Set β)) = (f '' (X : Set α)) ∩ (Y : Set β)
    exact image_inter_preimage f (X : Set α) (Y : Set β)

/-- Continuous image `f(𝔛)` of a compact information ensemble (`CompactEnsemble`). -/
def CompactEnsemble.image {α β : Type*} [TopologicalSpace α] [T2Space α]
    [TopologicalSpace β] [T2Space β] (f : α → β) (hf : Continuous f)
    (𝔛 : CompactEnsemble α) : CompactEnsemble β where
  carrier := ⟨ensembleImage f hf (𝔛 : Set (Compacts α)),
    𝔛.carrier.isCompact.image hf.compacts_map⟩
  isEnsemble := isInformationEnsemble_ensembleImage hf 𝔛.isEnsemble

/-- Underlying set of `CompactEnsemble.image f hf 𝔛`. -/
@[simp, grind =]
theorem CompactEnsemble.coe_image {α β : Type*} [TopologicalSpace α] [T2Space α]
    [TopologicalSpace β] [T2Space β] (f : α → β) (hf : Continuous f)
    (𝔛 : CompactEnsemble α) :
    ((𝔛.image f hf : CompactEnsemble β) : Set (Compacts β)) =
      ensembleImage f hf (𝔛 : Set (Compacts α)) := by
  unfold CompactEnsemble.image
  rfl

/-- Membership characterization for `CompactEnsemble.image`. -/
@[simp, grind =]
theorem CompactEnsemble.mem_image_iff {α β : Type*} [TopologicalSpace α] [T2Space α]
    [TopologicalSpace β] [T2Space β] (f : α → β) (hf : Continuous f)
    (𝔛 : CompactEnsemble α) (Y : Compacts β) :
    Y ∈ 𝔛.image f hf ↔ ∃ X ∈ 𝔛, Compacts.map f hf X = Y :=
  Iff.rfl

/-- Counterexample for Section 3.3 (`paper.tex` lines 340--344): a continuous map need not map
closed information ensembles (`ClosedEnsemble`) to closed ensembles. Taking
`𝔛 = {X ∈ 𝕂_c^1 | X.Subsingleton}` (closed in `Compacts (StateSpace 1)`) and
`f(x) = exp(x)`, the image ensemble omits `{0}` in its closure. -/
theorem closedEnsemble_image_not_closed_counterexample :
    ∃ (𝔛 : ClosedEnsemble (StateSpace 1)) (f : StateSpace 1 → StateSpace 1)
      (hf : Continuous f),
      ¬ IsClosed (ensembleImage f hf (𝔛 : Set (Compacts (StateSpace 1)))) := by
  have hS_closed : IsClosed
      {X : Compacts (StateSpace 1) | (X : Set (StateSpace 1)).Subsingleton} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro X hX
    rw [mem_compl_iff, mem_ofPred_eq, Set.not_subsingleton_iff] at hX
    obtain ⟨a, ha, b, hb, hab⟩ := hX
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
    refine ⟨Compacts.vietorisLower U ∩ Compacts.vietorisLower V, ?_,
      (Compacts.isOpen_vietorisLower hU).inter (Compacts.isOpen_vietorisLower hV),
      ⟨⟨a, ha, haU⟩, ⟨b, hb, hbV⟩⟩⟩
    rintro Y ⟨⟨u, huY, huU⟩, ⟨v, hvY, hvV⟩⟩ hY_sub
    have huv : u = v := hY_sub huY hvY
    exact hUV.le_bot ⟨huU, huv ▸ hvV⟩
  let 𝔛 : ClosedEnsemble (StateSpace 1) :=
    { carrier := ⟨{X : Compacts (StateSpace 1) | (X : Set (StateSpace 1)).Subsingleton}, hS_closed⟩
      isEnsemble :=
        { bot_mem := by simp
          inf_mem := fun X hX Y ↦ hX.anti inter_subset_left } }
  let f : StateSpace 1 → StateSpace 1 := fun x ↦ WithLp.toLp 2 ![Real.exp (x 0)]
  have hf : Continuous f := by
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)) ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    exact Real.continuous_exp.comp ((EuclideanSpace.proj (0 : Fin 1)).continuous)
  refine ⟨𝔛, f, hf, fun hclosed ↦ ?_⟩
  have htend_pts : Tendsto (fun k : ℕ ↦ f (WithLp.toLp 2 ![-(k : ℝ)])) atTop
      (𝓝 (0 : StateSpace 1)) := by
    have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ))) atTop (𝓝 (0 : ℝ)) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hpi : Tendsto (fun k : ℕ ↦ fun _ : Fin 1 ↦ Real.exp (-(k : ℝ))) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr fun _ ↦ hexp
    have htoLp : Tendsto (fun k : ℕ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.exp (-(k : ℝ))))
        atTop (𝓝 (0 : StateSpace 1)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).continuousAt.tendsto.comp hpi
    refine htoLp.congr fun k ↦ ?_
    ext i; fin_cases i; simp [f]
  have htend_comp : Tendsto (fun k : ℕ ↦ ({f (WithLp.toLp 2 ![-(k : ℝ)])} : Compacts _))
      atTop (𝓝 ({(0 : StateSpace 1)} : Compacts (StateSpace 1))) :=
    Compacts.continuous_singleton.continuousAt.tendsto.comp htend_pts
  have hmem_clo : ({(0 : StateSpace 1)} : Compacts (StateSpace 1)) ∈
      ensembleImage f hf (𝔛 : Set (Compacts (StateSpace 1))) := by
    refine hclosed.mem_of_tendsto htend_comp (Eventually.of_forall fun k ↦ ?_)
    refine ⟨{WithLp.toLp 2 ![-(k : ℝ)]}, subsingleton_singleton, ?_⟩
    exact Compacts.ext (by simp)
  rcases hmem_clo with ⟨X, _, hX0⟩
  have h0_mem : (0 : StateSpace 1) ∈ (Compacts.map f hf X : Set (StateSpace 1)) := by
    rw [hX0]; exact mem_singleton 0
  rcases h0_mem with ⟨x, _, hx⟩
  have hx0 : (f x) 0 = (0 : StateSpace 1) 0 := congrArg (fun v : StateSpace 1 ↦ v 0) hx
  simp [f] at hx0

/-! ### Section 3.4: Tutorial sensor meta-learning example -/

section SensorExample

/-- The closed sensor information ensemble `\label{eq::sensorV}` in `ℝ^1`:
`𝔙 = {X ∈ 𝕂_c^1 | ∃ a : ℝ, X ⊆ [a, a + 2]}`. -/
def sensorEnsemble1D : ClosedEnsemble (StateSpace 1) where
  carrier :=
    { carrier := {X : Compacts (StateSpace 1) |
        ∃ a : ℝ, ∀ x ∈ (X : Set (StateSpace 1)), x 0 ∈ Icc a (a + 2)}
      isClosed' := by
        rw [← isSeqClosed_iff_isClosed]
        intro X X₀ hX hX₀
        by_cases hbot : X₀ = ⊥
        · refine ⟨0, fun x hx ↦ ?_⟩
          rw [hbot] at hx
          exact False.elim hx
        · have hne : (X₀ : Set (StateSpace 1)).Nonempty := by
            rw [nonempty_iff_ne_empty]
            intro hemp
            exact hbot (Compacts.ext hemp)
          obtain ⟨x₀, hx₀⟩ := hne
          choose a ha using hX
          have hedist_tendsto : Tendsto (fun k ↦ edist (X k) X₀) atTop (𝓝 0) :=
            tendsto_iff_edist_tendsto_0.mp hX₀
          have hev_lt1 : ∀ᶠ k in atTop, edist (X k) X₀ < 1 :=
            hedist_tendsto.eventually (gt_mem_nhds zero_lt_one)
          have habdd : ∃ K₀ : ℕ, ∀ k ≥ K₀, a k ∈ Icc (x₀ 0 - 3) (x₀ 0 + 1) := by
            obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_lt1
            refine ⟨K₀, fun k hk ↦ ?_⟩
            have hk1 : edist (X k) X₀ < ENNReal.ofReal 1 := by simpa using hK₀ k hk
            have hinf1 : infEDist x₀ (X k : Set (StateSpace 1)) < ENNReal.ofReal 1 := by
              have h1 : infEDist x₀ (X k : Set (StateSpace 1)) ≤ edist (X k) X₀ := by
                rw [Compacts.edist_eq, hausdorffEDist_comm]
                exact infEDist_le_hausdorffEDist_of_mem hx₀
              exact h1.trans_lt hk1
            obtain ⟨z, hz, hzx₀⟩ := (infEDist_lt_iff).mp hinf1
            have hdist_lt1 : dist z x₀ < 1 := by
              rw [edist_comm, edist_dist] at hzx₀
              exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hzx₀
            have hcoord : |z 0 - x₀ 0| < 1 := by
              have hle : |z 0 - x₀ 0| ≤ dist z x₀ := by
                rw [dist_eq_norm]
                simpa [Real.dist_eq] using PiLp.norm_apply_le (z - x₀) 0
              exact hle.trans_lt hdist_lt1
            have hza : z 0 ∈ Icc (a k) (a k + 2) := ha k z hz
            rw [abs_lt] at hcoord
            constructor <;> linarith [hza.1, hza.2]
          obtain ⟨K₀, hK₀⟩ := habdd
          obtain ⟨a₀, _, φ, hφ_mono, haφ⟩ :=
            isCompact_Icc.tendsto_subseq (fun m ↦ hK₀ (m + K₀) (Nat.le_add_left K₀ m))
          refine ⟨a₀, fun x hx ↦ ?_⟩
          have hedist_φ : Tendsto (fun m ↦ edist (X (φ m + K₀)) X₀) atTop (𝓝 0) :=
            hedist_tendsto.comp ((tendsto_add_atTop_nat K₀).comp hφ_mono.tendsto_atTop)
          have hclose : ∀ ε > 0, x 0 ∈ Icc (a₀ - ε) (a₀ + 2 + ε) := by
            intro ε hε
            have hev_e : ∀ᶠ m in atTop, edist (X (φ m + K₀)) X₀ < ENNReal.ofReal (ε / 2) :=
              hedist_φ.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))
            have hev_a : ∀ᶠ m in atTop, |a (φ m + K₀) - a₀| < ε / 2 := by
              rw [Metric.tendsto_atTop] at haφ
              obtain ⟨M, hM⟩ := haφ (ε / 2) (half_pos hε)
              exact eventually_atTop.mpr ⟨M, fun m hm ↦ by simpa [Real.dist_eq] using hM m hm⟩
            obtain ⟨m, hm1, hm2⟩ := (hev_e.and hev_a).exists
            have hinf_e : infEDist x (X (φ m + K₀) : Set (StateSpace 1)) <
                ENNReal.ofReal (ε / 2) := by
              have h1 : infEDist x (X (φ m + K₀) : Set (StateSpace 1)) ≤
                  edist (X (φ m + K₀)) X₀ := by
                rw [Compacts.edist_eq, hausdorffEDist_comm]
                exact infEDist_le_hausdorffEDist_of_mem hx
              exact h1.trans_lt hm1
            obtain ⟨z, hz, hzx⟩ := (infEDist_lt_iff).mp hinf_e
            have hdist_e : dist z x < ε / 2 := by
              rw [edist_comm, edist_dist] at hzx
              exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp hzx
            have hcoord : |z 0 - x 0| < ε / 2 := by
              have hle : |z 0 - x 0| ≤ dist z x := by
                rw [dist_eq_norm]
                simpa [Real.dist_eq] using PiLp.norm_apply_le (z - x) 0
              exact hle.trans_lt hdist_e
            have hza := ha (φ m + K₀) z hz
            rw [abs_lt] at hcoord hm2
            constructor <;> linarith [hza.1, hza.2]
          constructor
          · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            linarith [(hclose ε hε).1]
          · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            linarith [(hclose ε hε).2] }
  isEnsemble :=
    ⟨⟨0, fun _ hx ↦ False.elim hx⟩,
      fun _ ⟨a, ha⟩ _ ↦ ⟨a, fun x hx ↦ ha x hx.1⟩⟩

/-- Underlying set characterization for `sensorEnsemble1D`. -/
theorem coe_sensorEnsemble1D :
    (sensorEnsemble1D : Set (Compacts (StateSpace 1))) =
      {X : Compacts (StateSpace 1) |
        ∃ a : ℝ, ∀ x ∈ (X : Set (StateSpace 1)), x 0 ∈ Icc a (a + 2)} := by
  unfold sensorEnsemble1D
  rfl

/-- Membership characterization for `sensorEnsemble1D`. -/
@[simp, grind =]
theorem mem_sensorEnsemble1D_iff {X : Compacts (StateSpace 1)} :
    X ∈ sensorEnsemble1D ↔
      ∃ a : ℝ, ∀ x ∈ (X : Set (StateSpace 1)), x 0 ∈ Icc a (a + 2) := by
  rw [← SetLike.mem_coe, coe_sensorEnsemble1D]
  rfl

/-- The compact prior information ensemble `𝔛 = {X ∈ 𝕂_c^1 | X ⊆ [-3, 3]}` (Section 3.4). -/
def priorEnsemble1D : CompactEnsemble (StateSpace 1) where
  carrier :=
    { carrier := {X : Compacts (StateSpace 1) |
        ∀ x ∈ (X : Set (StateSpace 1)), x 0 ∈ Icc (-3 : ℝ) 3}
      isCompact' := by
        let B : Set (StateSpace 1) := {x | x 0 ∈ Icc (-3 : ℝ) 3}
        have hB_cl : IsClosed B :=
          isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
        have hB_bdd : Bornology.IsBounded B := by
          rw [Metric.isBounded_iff]
          refine ⟨6, fun x hx y hy ↦ ?_⟩
          have hdist : dist x y = |x 0 - y 0| := by
            rw [EuclideanSpace.dist_eq]
            simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
          rw [hdist, abs_le]
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
        have hB_comp : IsCompact B := isCompact_iff_isClosed_bounded.mpr ⟨hB_cl, hB_bdd⟩
        have heq : {X : Compacts (StateSpace 1) |
            ∀ x ∈ (X : Set (StateSpace 1)), x 0 ∈ Icc (-3 : ℝ) 3} =
            Compacts.vietorisUpper B := rfl
        rw [heq]
        exact Compacts.isCompact_vietorisUpper hB_comp }
  isEnsemble :=
    ⟨fun _ hx ↦ False.elim hx,
      fun _ hX _ x hx ↦ hX x hx.1⟩

/-- Underlying set characterization for `priorEnsemble1D`. -/
theorem coe_priorEnsemble1D :
    (priorEnsemble1D : Set (Compacts (StateSpace 1))) =
      {X : Compacts (StateSpace 1) |
        ∀ x ∈ (X : Set (StateSpace 1)), x 0 ∈ Icc (-3 : ℝ) 3} := by
  unfold priorEnsemble1D
  rfl

/-- Membership characterization for `priorEnsemble1D`. -/
@[simp, grind =]
theorem mem_priorEnsemble1D_iff {X : Compacts (StateSpace 1)} :
    X ∈ priorEnsemble1D ↔ ∀ x ∈ (X : Set (StateSpace 1)), x 0 ∈ Icc (-3 : ℝ) 3 := by
  rw [← SetLike.mem_coe, coe_priorEnsemble1D]
  rfl

/-- Explicit posterior formula in Section 3.4 (line 368):
`𝔛 ⊓ 𝔙 = {X ∈ 𝕂_c^1 | ∃ a : ℝ, X ⊆ [max a (-3), 2 + min 1 a]}`. -/
theorem posteriorEnsemble1D_eq :
    ((priorEnsemble1D.toClosedEnsemble.learn sensorEnsemble1D : ClosedEnsemble (StateSpace 1)) :
      Set (Compacts (StateSpace 1))) =
      {X : Compacts (StateSpace 1) |
        ∃ a : ℝ, ∀ x ∈ (X : Set (StateSpace 1)), x 0 ∈ Icc (max a (-3)) (2 + min 1 a)} := by
  ext X
  change (∀ x ∈ (X : Set (StateSpace 1)), x 0 ∈ Icc (-3 : ℝ) 3) ∧
      (∃ a : ℝ, ∀ x ∈ (X : Set (StateSpace 1)), x 0 ∈ Icc a (a + 2)) ↔
    ∃ a : ℝ, ∀ x ∈ (X : Set (StateSpace 1)), x 0 ∈ Icc (max a (-3)) (2 + min 1 a)
  constructor
  · rintro ⟨hprior, a, hsens⟩
    refine ⟨a, fun x hx ↦ ?_⟩
    have hp := hprior x hx
    have hs := hsens x hx
    refine ⟨max_le hs.1 hp.1, ?_⟩
    rcases le_total 1 a with h1a | ha1
    · rw [min_eq_left h1a]
      linarith [hp.2]
    · rw [min_eq_right ha1]
      linarith [hs.2]
  · rintro ⟨a, hpost⟩
    refine ⟨fun x hx ↦ ?_, a, fun x hx ↦ ?_⟩
    · have h := hpost x hx
      refine ⟨(le_max_right a (-3)).trans h.1, ?_⟩
      have hmin : min 1 a ≤ 1 := min_le_left 1 a
      linarith [h.2]
    · have h := hpost x hx
      refine ⟨(le_max_left a (-3)).trans h.1, ?_⟩
      have hmin : min 1 a ≤ a := min_le_right 1 a
      linarith [h.2]

end SensorExample

end InformationEnsembles

end Papers.arxiv_2307_04146
