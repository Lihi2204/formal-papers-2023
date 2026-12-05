module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan E S, Soumen Maity, Abhishek
   Sahu, Saket Saurabh, "An Improved Exact Algorithm for Knot-Free Vertex Deletion",
   arXiv:2303.10866, https://arxiv.org/abs/2303.10866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10866.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Section 2 Auxiliary Results and Reduction Rules (`arXiv:2303.10866`)

This module proves all auxiliary results and reduction rules of Section 2.1 of
`arXiv:2303.10866` (`main.tex`):

* `isKnotFreeIn_iff_forall_reaches_sink`, `isKnotFree_iff_forall_reaches_sink`:
  Proposition 1 (`prop:1`, Bessy et al. 2019).
* `outNbrsSet_sinksIn_eq_of_isMinimalKFVDIn`, `cor1_outNbrsSet_sinks_eq`:
  Corollary 1 (`cor1`, Bessy et al. 2019).
* `rr1_feasible_eq_univ`, `rr1_kfvdOpt_empty`: Reduction Rule 1 (`rr1`).
* `rr2_isOptimalKFVDIn_iff`, `rr2_isPlainMinimalWithSinksIn_imp`, `rr2_kfvdOpt_eq_of_mem_U`:
  Reduction Rule 2 (`rr2`).
* `rr3_isOptimalKFVDIn_iff`, `rr3_isPlainMinimalWithSinksIn_imp`, `rr3_kfvdOpt_eq_of_mem_U`:
  Reduction Rule 3 (`rr3`).
* `claim1_minimalFeasible`: Proposition 2 (`claim:1`, with the exact self-exclusion
  `outReach D W U x \ {x}`).
* `prop2_forward_minimalFeasible`, `prop2_backward_feasible`, `prop2_plainMinimal_forward`,
  `prop2_backward_isKFVDIn`: Proposition 3 (`prop:2`).
* `cor2_kfvdOpt_eq`: Corollary 2 (`cor2`).
* `phi4_updateSink_add_drop4`, `phi4_updateInstance_some_add`, `phi4_updateNonSinks_singleton`:
  exact integer potential-drop identities for `update` (`Algorithm 1`).
-/

public section

namespace Papers.arxiv_2303_10866

variable {V : Type*}

/-! ### Proposition 1 (`prop:1`): Knot-freeness iff every vertex reaches a sink -/

/-- `Proposition 1` (`prop:1`): a finite loopless induced sub-digraph `D[W]` is knot-free if and
only if every vertex `v ∈ W` has a directed path in `D[W]` to some sink of `D[W]`. -/
theorem isKnotFreeIn_iff_forall_reaches_sink {D : Digraph V} [Std.Irrefl D.Adj] {W : Finset V} :
    IsKnotFreeIn D W ↔ ∀ v ∈ W, ∃ s, IsSinkIn D W s ∧ ReachesIn D W v s := by
  classical
  constructor
  · intro hkf v hv
    let reach : V → Finset V := fun u ↦ W.filter fun w ↦ ReachesIn D W u w
    have hA_ne : (reach v).Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, reachesIn_refl D W v⟩⟩
    obtain ⟨w, hwA, hw_min⟩ :=
      Finset.exists_min_image (reach v) (fun u ↦ (reach u).card) hA_ne
    have hwW : w ∈ W := (Finset.mem_filter.mp hwA).1
    have hvw : ReachesIn D W v w := (Finset.mem_filter.mp hwA).2
    have hreach_sc : ∀ u ∈ reach w, ReachesIn D W u w := by
      intro u hu
      have huW : u ∈ W := (Finset.mem_filter.mp hu).1
      have hwu : ReachesIn D W w u := (Finset.mem_filter.mp hu).2
      have hsub : reach u ⊆ reach w := by
        intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, reachesIn_trans hwu hz.2⟩
      have huA : u ∈ reach v := Finset.mem_filter.mpr ⟨huW, reachesIn_trans hvw hwu⟩
      have hcard : (reach w).card ≤ (reach u).card := hw_min u huA
      have heq : reach u = reach w := Finset.eq_of_subset_of_card_le hsub hcard
      have hw_in : w ∈ reach u := heq ▸ Finset.mem_filter.mpr ⟨hwW, reachesIn_refl D W w⟩
      exact (Finset.mem_filter.mp hw_in).2
    have hcard_lt : (reach w).card < 2 := by
      by_contra hge
      push Not at hge
      refine hkf (reach w) ⟨Finset.filter_subset _ W, hge, ?_, ?_⟩
      · intro a ha b hb
        have ha_w := hreach_sc a ha
        have hb_w := hreach_sc b hb
        have hwa := (Finset.mem_filter.mp ha).2
        have hwb := (Finset.mem_filter.mp hb).2
        exact ⟨reachesIn_trans ha_w hwb, reachesIn_trans hb_w hwa⟩
      · intro a ha z hzW hadj
        have haW := (Finset.mem_filter.mp ha).1
        have hwa := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨hzW, reachesIn_trans hwa (reachesIn_single haW hzW hadj)⟩
    refine ⟨w, ⟨hwW, fun z hzW hadj ↦ ?_⟩, hvw⟩
    have hz_ne : z ≠ w := fun h ↦ irrefl w (h ▸ hadj)
    have hw_mem : w ∈ reach w := Finset.mem_filter.mpr ⟨hwW, reachesIn_refl D W w⟩
    have hz_mem : z ∈ reach w := Finset.mem_filter.mpr ⟨hzW, reachesIn_single hwW hzW hadj⟩
    have hpair : ({w, z} : Finset V) ⊆ reach w := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hw_mem
      · rw [Finset.mem_singleton.mp hx]; exact hz_mem
    have h2 : 2 ≤ (reach w).card := by
      calc 2 = ({w, z} : Finset V).card := (Finset.card_pair hz_ne.symm).symm
        _ ≤ (reach w).card := Finset.card_le_card hpair
    omega
  · intro hall K hK
    have hK_ne : K.Nonempty := Finset.card_pos.mp (by have := hK.two_le_card; omega)
    obtain ⟨v, hvK⟩ := hK_ne
    obtain ⟨s, hs_sink, hvs⟩ := hall v (hK.subset hvK)
    have hstay : ∀ {a b : V}, a ∈ K → ReachesIn D W a b → b ∈ K := by
      intro a b ha hreach
      induction hreach with
      | refl => exact ha
      | tail _ hstep ih => exact hK.closed_out _ ih _ hstep.2.1 hstep.2.2
    have hsK : s ∈ K := hstay hvK hvs
    have hK_erase : (K.erase s).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hsK]
      have := hK.two_le_card
      omega
    obtain ⟨u, hu⟩ := hK_erase
    have hu_ne : u ≠ s := Finset.ne_of_mem_erase hu
    have huK : u ∈ K := Finset.mem_of_mem_erase hu
    have hsu : ReachesIn D W s u := (hK.stronglyConnected s hsK u huK).fwd
    exact hu_ne (reachesIn_eq_of_isSinkIn hs_sink hsu)

/-- `Proposition 1` (`prop:1`) on a finite loopless digraph `D`. -/
theorem isKnotFree_iff_forall_reaches_sink [Fintype V] {D : Digraph V} [Std.Irrefl D.Adj] :
    IsKnotFree D ↔ ∀ v : V, ∃ s, IsSinkIn D Finset.univ s ∧ ReachesIn D Finset.univ v s := by
  rw [isKnotFree_iff_isKnotFreeIn, isKnotFreeIn_iff_forall_reaches_sink]
  simp only [Finset.mem_univ, forall_true_left]

/-! ### Corollary 1 (`cor1`) and sink-neighborhood properties -/

/-- Every out-neighbor of a sink in `D[W \ S]` must lie in `S`. -/
theorem outNbrs_subset_of_isSinkIn_sdiff [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {W S : Finset V} {s : V} (hs : IsSinkIn D (W \ S) s) :
    outNbrs D W s ⊆ S := by
  intro w hw
  rw [mem_outNbrs_iff] at hw
  by_contra hwS
  exact hs.no_out w (Finset.mem_sdiff.mpr ⟨hw.1, hwS⟩) hw.2

/-- For any `S ⊆ W`, `N⁺(Z) ⊆ S` where `Z` is the sink set of `D[W \ S]`. -/
theorem outNbrsSet_sinksIn_subset [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {W S : Finset V} :
    outNbrsSet D W (sinksIn D (W \ S)) ⊆ S := by
  intro w hw
  rw [mem_outNbrsSet_iff] at hw
  obtain ⟨hwW, z, hz, hadj⟩ := hw
  exact outNbrs_subset_of_isSinkIn_sdiff (mem_sinksIn_iff.mp hz) (mem_outNbrs_iff.mpr ⟨hwW, hadj⟩)

/-- Adding back a vertex `v ∈ S` that is not in `N⁺(Z)` preserves feasibility when either `v` is
undecided (`v ∈ U`) or `v` has an out-neighbor in `W \ S`. -/
theorem isFeasible_erase_of_not_mem_outNbrsSet [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {W U S : Finset V} {v : V}
    (hS : IsFeasible D W U S) (hvS : v ∈ S)
    (hnot : v ∉ outNbrsSet D W (sinksIn D (W \ S)))
    (hv_ok : v ∈ U ∨ ∃ w ∈ W \ S, D.Adj v w) :
    IsFeasible D W U (S.erase v) := by
  have hvW : v ∈ W := hS.kfvd.subset hvS
  have hsub_WS : W \ S ⊆ W \ S.erase v :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl W) (Finset.erase_subset v S)
  have hmem_sdiff : ∀ u, u ∈ W \ S.erase v ↔ u = v ∨ u ∈ W \ S := by
    intro u
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨huW, hnot'⟩
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨huW, fun huS ↦ hnot' ⟨huv, huS⟩⟩
    · rintro (rfl | ⟨huW, huS⟩)
      · exact ⟨hvW, fun h ↦ h.1 rfl⟩
      · exact ⟨huW, fun h ↦ huS h.2⟩
  have hsinks_keep : ∀ z, IsSinkIn D (W \ S) z → IsSinkIn D (W \ S.erase v) z := by
    intro z hz
    refine ⟨hsub_WS hz.mem, fun w hw hadj ↦ ?_⟩
    rcases (hmem_sdiff w).mp hw with rfl | hw'
    · exact hnot (mem_outNbrsSet_iff.mpr ⟨hvW, z, mem_sinksIn_iff.mpr hz, hadj⟩)
    · exact hz.no_out w hw' hadj
  have hkf_S := isKnotFreeIn_iff_forall_reaches_sink.mp hS.kfvd.knotFree
  have hkf_new : IsKnotFreeIn D (W \ S.erase v) := by
    rw [isKnotFreeIn_iff_forall_reaches_sink]
    intro u hu
    rcases (hmem_sdiff u).mp hu with huv | hu'
    · subst huv
      by_cases hu_sink : IsSinkIn D (W \ S.erase u) u
      · exact ⟨u, hu_sink, reachesIn_refl D _ u⟩
      · have hex : ∃ w ∈ W \ S, D.Adj u w := by
          rcases hv_ok with _ | hex
          · obtain ⟨w, hw, hadj⟩ := (not_isSinkIn_iff hu).mp hu_sink
            rcases (hmem_sdiff w).mp hw with hwu | hw'
            · exact (irrefl u (hwu ▸ hadj)).elim
            · exact ⟨w, hw', hadj⟩
          · exact hex
        obtain ⟨w, hw, hadj⟩ := hex
        obtain ⟨s, hs, hws⟩ := hkf_S w hw
        exact ⟨s, hsinks_keep s hs,
          reachesIn_trans (reachesIn_single hu (hsub_WS hw) hadj) (reachesIn_mono hsub_WS hws)⟩
    · obtain ⟨s, hs, hus⟩ := hkf_S u hu'
      exact ⟨s, hsinks_keep s hs, reachesIn_mono hsub_WS hus⟩
  refine ⟨⟨(Finset.erase_subset v S).trans hS.kfvd.subset, hkf_new⟩, fun s hs ↦ ?_⟩
  rcases (hmem_sdiff s).mp hs.mem with rfl | hs'
  · rcases hv_ok with hvU | ⟨w, hw, hadj⟩
    · exact hvU
    · exact (hs.no_out w (hsub_WS hw) hadj).elim
  · exact hS.sinks_mem s ⟨hs', fun w hw hadj ↦ hs.no_out w (hsub_WS hw) hadj⟩

/-- Key dominance lemma: in any minimal feasible solution `S` of `(D[W], U)`, every undecided
vertex `v ∈ U` whose out-neighbors all lie in `S` cannot be in `S`, hence is a sink in `D[W \ S]`.
-/
theorem isSinkIn_of_mem_undecided_of_outNbrs_subset [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {W U S : Finset V} {v : V}
    (hU : U ⊆ W) (hmin : IsMinimalFeasible D W U S) (hvU : v ∈ U)
    (hout : outNbrs D W v ⊆ S) :
    IsSinkIn D (W \ S) v := by
  have hvS : v ∉ S := by
    intro hvS
    have hvW : v ∈ W := hU hvU
    have hsub_WS : W \ S ⊆ W \ S.erase v :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl W) (Finset.erase_subset v S)
    have hmem_sdiff : ∀ u, u ∈ W \ S.erase v ↔ u = v ∨ u ∈ W \ S := by
      intro u
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨huW, hnot'⟩
        by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr ⟨huW, fun huS ↦ hnot' ⟨huv, huS⟩⟩
      · rintro (rfl | ⟨huW, huS⟩)
        · exact ⟨hvW, fun h ↦ h.1 rfl⟩
        · exact ⟨huW, fun h ↦ huS h.2⟩
    have hv_sink : IsSinkIn D (W \ S.erase v) v := by
      refine ⟨(hmem_sdiff v).mpr (Or.inl rfl), fun w hw hadj ↦ ?_⟩
      rcases (hmem_sdiff w).mp hw with hwv | hw'
      · exact irrefl v (hwv ▸ hadj)
      · exact (Finset.mem_sdiff.mp hw').2
          (hout (mem_outNbrs_iff.mpr ⟨(Finset.mem_sdiff.mp hw').1, hadj⟩))
    have hkf_S := isKnotFreeIn_iff_forall_reaches_sink.mp hmin.feasible.kfvd.knotFree
    have hkf_new : IsKnotFreeIn D (W \ S.erase v) := by
      rw [isKnotFreeIn_iff_forall_reaches_sink]
      intro u hu
      rcases (hmem_sdiff u).mp hu with rfl | hu'
      · exact ⟨u, hv_sink, reachesIn_refl D _ u⟩
      · obtain ⟨s, hs, hus⟩ := hkf_S u hu'
        by_cases hs_still : IsSinkIn D (W \ S.erase v) s
        · exact ⟨s, hs_still, reachesIn_mono hsub_WS hus⟩
        · have hsv : D.Adj s v := by
            obtain ⟨w, hw, hadj⟩ := (not_isSinkIn_iff (hsub_WS hs.mem)).mp hs_still
            rcases (hmem_sdiff w).mp hw with rfl | hw'
            · exact hadj
            · exact (hs.no_out w hw' hadj).elim
          exact ⟨v, hv_sink, reachesIn_trans (reachesIn_mono hsub_WS hus)
            (reachesIn_single (hsub_WS hs.mem) hv_sink.mem hsv)⟩
    have hfeas : IsFeasible D W U (S.erase v) := by
      refine ⟨⟨(Finset.erase_subset v S).trans hmin.feasible.kfvd.subset, hkf_new⟩, fun s hs ↦ ?_⟩
      rcases (hmem_sdiff s).mp hs.mem with rfl | hs'
      · exact hvU
      · exact hmin.feasible.sinks_mem s ⟨hs', fun w hw hadj ↦ hs.no_out w (hsub_WS hw) hadj⟩
    exact hmin.minimal (S.erase v) (Finset.erase_ssubset hvS) hfeas
  refine ⟨Finset.mem_sdiff.mpr ⟨hU hvU, hvS⟩, fun w hw hadj ↦ ?_⟩
  exact (Finset.mem_sdiff.mp hw).2 (hout (mem_outNbrs_iff.mpr ⟨(Finset.mem_sdiff.mp hw).1, hadj⟩))

/-- In any minimal feasible solution `S` of `(D[W], U)`, every undecided vertex in `S` lies in
`N⁺(Z)` where `Z` is the sink set of `D[W \ S]`. -/
theorem mem_outNbrsSet_sinksIn_of_mem_of_mem_undecided [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {W U S : Finset V} {v : V}
    (hmin : IsMinimalFeasible D W U S) (hvS : v ∈ S) (hvU : v ∈ U) :
    v ∈ outNbrsSet D W (sinksIn D (W \ S)) := by
  by_contra hnot
  exact hmin.minimal (S.erase v) (Finset.erase_ssubset hvS)
    (isFeasible_erase_of_not_mem_outNbrsSet hmin.feasible hvS hnot (Or.inl hvU))

/-- `Corollary 1` (`cor1`, Bessy et al. 2019) on an induced sub-digraph `D[W]`: for any minimal
knot-free vertex deletion set `S` of `D[W]`, `N⁺(Z) = S` where `Z` is the sink set of `D[W \ S]`.
-/
theorem outNbrsSet_sinksIn_eq_of_isMinimalKFVDIn [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {W S : Finset V}
    (hmin : IsMinimalKFVDIn D W S) :
    outNbrsSet D W (sinksIn D (W \ S)) = S := by
  apply Finset.Subset.antisymm outNbrsSet_sinksIn_subset
  intro v hvS
  have hmf : IsMinimalFeasible D W W S :=
    ⟨⟨hmin.kfvd, fun _ hs ↦ (Finset.mem_sdiff.mp hs.mem).1⟩,
      fun S' hss hfeas ↦ hmin.minimal S' hss hfeas.kfvd⟩
  exact mem_outNbrsSet_sinksIn_of_mem_of_mem_undecided hmf hvS (hmin.kfvd.subset hvS)

/-- `Corollary 1` (`cor1`, Bessy et al. 2019) on a finite loopless digraph `D`: for any minimal
knot-free vertex deletion set `S`, `N⁺(Z) = S` where `Z` is the sink set of `D - S`. -/
theorem cor1_outNbrsSet_sinks_eq [Fintype V] [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {S : Finset V} (hmin : IsMinimalKFVD D S) :
    outNbrsSet D Finset.univ (sinksIn D (Finset.univ \ S)) = S :=
  outNbrsSet_sinksIn_eq_of_isMinimalKFVDIn (isMinimalKFVD_iff_isMinimalKFVDIn.mp hmin)

/-! ### Reduction Rules 1, 2, and 3 (`rr1`, `rr2`, `rr3`) -/

/-- `Reduction Rule 1` (`rr1`): if all vertices in `W` are semi-decided (`U = ∅`), then every
feasible solution for `(D[W], ∅)` equals `W`. -/
theorem rr1_feasible_eq_univ [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    {W S : Finset V} (hS : IsFeasible D W ∅ S) : S = W := by
  apply Finset.Subset.antisymm hS.kfvd.subset
  intro v hvW
  by_contra hvS
  obtain ⟨s, hs, _⟩ :=
    isKnotFreeIn_iff_forall_reaches_sink.mp hS.kfvd.knotFree v (Finset.mem_sdiff.mpr ⟨hvW, hvS⟩)
  exact Finset.notMem_empty s (hS.sinks_mem s hs)

/-- `Reduction Rule 1` (`rr1`) optimal value: `KFVD(D[W], ∅) = |W|`. -/
theorem rr1_kfvdOpt_empty [DecidableEq V] (D : Digraph V) [Std.Irrefl D.Adj] (W : Finset V) :
    kfvdOpt D W ∅ = W.card := by
  obtain ⟨S, hS, hcard⟩ := exists_isOptimalFeasible D W ∅
  rw [← hcard, rr1_feasible_eq_univ hS.feasible]

/-- Helper for `Reduction Rule 2`: a plain KFVD of `D[W \ {v}]` is a plain KFVD of `D[W]` when
`N⁻(v) = ∅`. -/
theorem rr2_isKFVDIn_of_erase [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W S : Finset V} {v : V}
    (hin : inNbrs D W v = ∅) (hS : IsKFVDIn D (W.erase v) S) :
    IsKFVDIn D W S := by
  have hsub : W.erase v \ S ⊆ W \ S :=
    Finset.sdiff_subset_sdiff (Finset.erase_subset v W) (Finset.Subset.refl S)
  have hno_in : ∀ u ∈ W, ¬ D.Adj u v := fun u hu hadj ↦
    Finset.notMem_empty u (hin ▸ mem_inNbrs_iff.mpr ⟨hu, hadj⟩)
  have hsinks : ∀ s, IsSinkIn D (W.erase v \ S) s → IsSinkIn D (W \ S) s := by
    intro s hs
    refine ⟨hsub hs.mem, fun w hw hadj ↦ ?_⟩
    by_cases hwv : w = v
    · exact hno_in s (Finset.mem_sdiff.mp (hsub hs.mem)).1 (hwv ▸ hadj)
    · exact hs.no_out w (Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨hwv, (Finset.mem_sdiff.mp hw).1⟩, (Finset.mem_sdiff.mp hw).2⟩) hadj
  refine ⟨hS.subset.trans (Finset.erase_subset v W), ?_⟩
  rw [isKnotFreeIn_iff_forall_reaches_sink]
  have hkf := isKnotFreeIn_iff_forall_reaches_sink.mp hS.knotFree
  intro u hu
  by_cases huv : u = v
  · subst huv
    by_cases hv_sink : IsSinkIn D (W \ S) u
    · exact ⟨u, hv_sink, reachesIn_refl D _ u⟩
    · obtain ⟨w, hw, hadj⟩ := (not_isSinkIn_iff hu).mp hv_sink
      have hw_ne : w ≠ u := fun h ↦ irrefl u (h ▸ hadj)
      have hw_er : w ∈ W.erase u \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne, (Finset.mem_sdiff.mp hw).1⟩,
          (Finset.mem_sdiff.mp hw).2⟩
      obtain ⟨s, hs, hws⟩ := hkf w hw_er
      exact ⟨s, hsinks s hs,
        reachesIn_trans (reachesIn_single hu hw hadj) (reachesIn_mono hsub hws)⟩
  · have hu_er : u ∈ W.erase v \ S :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huv, (Finset.mem_sdiff.mp hu).1⟩,
        (Finset.mem_sdiff.mp hu).2⟩
    obtain ⟨s, hs, hus⟩ := hkf u hu_er
    exact ⟨s, hsinks s hs, reachesIn_mono hsub hus⟩

/-- Helper for `Reduction Rule 2`: removing a source `v` preserves any plain KFVD `S` not
containing `v` and keeps its remaining sinks inside the old sink set. -/
theorem rr2_erase_of_isKFVDIn [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W S : Finset V} {v : V}
    (hin : inNbrs D W v = ∅) (hS : IsKFVDIn D W S) (hvS : v ∉ S) :
    IsKFVDIn D (W.erase v) S ∧
      ∀ s, IsSinkIn D (W.erase v \ S) s → IsSinkIn D (W \ S) s := by
  have hno_in : ∀ u ∈ W, ¬ D.Adj u v := fun u hu hadj ↦
    Finset.notMem_empty u (hin ▸ mem_inNbrs_iff.mpr ⟨hu, hadj⟩)
  have hS_er : S ⊆ W.erase v := fun u hu ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hvS (h ▸ hu), hS.subset hu⟩
  have hsub : W.erase v \ S ⊆ W \ S :=
    Finset.sdiff_subset_sdiff (Finset.erase_subset v W) (Finset.Subset.refl S)
  have hsinks : ∀ s, IsSinkIn D (W.erase v \ S) s → IsSinkIn D (W \ S) s := by
    intro s hs
    refine ⟨hsub hs.mem, fun w hw hadj ↦ ?_⟩
    by_cases hwv : w = v
    · exact hno_in s (Finset.mem_sdiff.mp (hsub hs.mem)).1 (hwv ▸ hadj)
    · exact hs.no_out w (Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨hwv, (Finset.mem_sdiff.mp hw).1⟩, (Finset.mem_sdiff.mp hw).2⟩) hadj
  have hpath_avoid : ∀ {a b : V}, a ≠ v → ReachesIn D (W \ S) a b →
      ReachesIn D (W.erase v \ S) a b := by
    intro a b hav hreach
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact reachesIn_refl D _ _
    | head hstep _ ih =>
      rename_i x y hreach'
      have hy_ne : y ≠ v := fun h ↦
        hno_in x (Finset.mem_sdiff.mp hstep.1).1 (h ▸ hstep.2.2)
      have hx_er : x ∈ W.erase v \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hav, (Finset.mem_sdiff.mp hstep.1).1⟩,
          (Finset.mem_sdiff.mp hstep.1).2⟩
      have hy_er : y ∈ W.erase v \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy_ne, (Finset.mem_sdiff.mp hstep.2.1).1⟩,
          (Finset.mem_sdiff.mp hstep.2.1).2⟩
      exact reachesIn_trans (reachesIn_single hx_er hy_er hstep.2.2) (ih hy_ne)
  refine ⟨⟨hS_er, ?_⟩, hsinks⟩
  rw [isKnotFreeIn_iff_forall_reaches_sink]
  have hkf := isKnotFreeIn_iff_forall_reaches_sink.mp hS.knotFree
  intro u hu
  have hu_ne : u ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).1
  obtain ⟨s, hs, hus⟩ := hkf u (hsub hu)
  have hpath := hpath_avoid hu_ne hus
  have hs_er : s ∈ W.erase v \ S := reachesIn_mem_right hu hpath
  exact ⟨s, ⟨hs_er, fun w hw hadj ↦ hs.no_out w (hsub hw) hadj⟩, hpath⟩

/-- `Reduction Rule 2` (`rr2`) for minimal plain KFVDs. -/
theorem rr2_isMinimalKFVDIn_iff [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W S : Finset V} {v : V}
    (hin : inNbrs D W v = ∅) :
    IsMinimalKFVDIn D W S ↔ IsMinimalKFVDIn D (W.erase v) S := by
  constructor
  · intro hmin
    have hvS : v ∉ S := by
      intro hvS
      have hcor := outNbrsSet_sinksIn_eq_of_isMinimalKFVDIn hmin
      rw [← hcor, mem_outNbrsSet_iff] at hvS
      obtain ⟨_, z, hz, hadj⟩ := hvS
      have hzW : z ∈ W := (Finset.mem_sdiff.mp (mem_sinksIn_iff.mp hz).mem).1
      exact Finset.notMem_empty z (hin ▸ mem_inNbrs_iff.mpr ⟨hzW, hadj⟩)
    refine ⟨(rr2_erase_of_isKFVDIn hin hmin.kfvd hvS).1, fun S' hss hS' ↦ ?_⟩
    exact hmin.minimal S' hss (rr2_isKFVDIn_of_erase hin hS')
  · intro hmin
    refine ⟨rr2_isKFVDIn_of_erase hin hmin.kfvd, fun S' hss hS' ↦ ?_⟩
    have hvS : v ∉ S := fun hv ↦ (Finset.mem_erase.mp (hmin.kfvd.subset hv)).1 rfl
    have hvS' : v ∉ S' := fun hv ↦ hvS (hss.subset hv)
    exact hmin.minimal S' hss (rr2_erase_of_isKFVDIn hin hS' hvS').1

/-- `Reduction Rule 2` (`rr2`): for a source `v` (`N⁻(v) = ∅`), `S` is an optimal KFVD of
`D[W]` if and only if `S` is an optimal KFVD of `D[W \ {v}]`. -/
theorem rr2_isOptimalKFVDIn_iff [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W S : Finset V} {v : V}
    (hin : inNbrs D W v = ∅) :
    IsOptimalKFVDIn D W S ↔ IsOptimalKFVDIn D (W.erase v) S := by
  constructor
  · intro hopt
    have hmin := (rr2_isMinimalKFVDIn_iff hin).mp (isMinimalKFVDIn_of_isOptimalKFVDIn hopt)
    exact ⟨hmin.kfvd, fun S' hS' ↦ hopt.optimal S' (rr2_isKFVDIn_of_erase hin hS')⟩
  · intro hopt
    have hmin := (rr2_isMinimalKFVDIn_iff hin).mpr (isMinimalKFVDIn_of_isOptimalKFVDIn hopt)
    refine ⟨hmin.kfvd, fun S' hS' ↦ ?_⟩
    obtain ⟨M, hMS', hM⟩ := exists_isMinimalKFVDIn_subset hS'
    have hM_er := ((rr2_isMinimalKFVDIn_iff hin).mp hM).kfvd
    exact (hopt.optimal M hM_er).trans (Finset.card_le_card hMS')

/-- `Reduction Rule 2` preservation for the algorithm invariant `IsPlainMinimalWithSinksIn`
(valid for both undecided and semi-decided sources `v`). -/
theorem rr2_isPlainMinimalWithSinksIn_imp [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V} {v : V}
    (hin : inNbrs D W v = ∅)
    (h : IsPlainMinimalWithSinksIn D W U S) :
    IsPlainMinimalWithSinksIn D (W.erase v) (U.erase v) S := by
  have hmin_er := (rr2_isMinimalKFVDIn_iff hin).mp h.minimalKFVD
  have hvS : v ∉ S := fun hv ↦ (Finset.mem_erase.mp (hmin_er.kfvd.subset hv)).1 rfl
  have hsinks := (rr2_erase_of_isKFVDIn hin h.minimalKFVD.kfvd hvS).2
  refine ⟨hmin_er, fun s hs ↦ Finset.mem_erase.mpr ?_⟩
  exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hs.mem).1).1, h.sinks_mem s (hsinks s hs)⟩

/-- `Reduction Rule 2` on `(D[W], U)` when the source `v` is undecided (`v ∈ U`). -/
theorem rr2_kfvdOpt_eq_of_mem_U [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {v : V}
    (hvU : v ∈ U) (hin : inNbrs D W v = ∅) :
    kfvdOpt D W U = kfvdOpt D (W.erase v) (U.erase v) := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_isOptimalFeasible D (W.erase v) (U.erase v)
    rw [← hcard]
    have hkf := rr2_isKFVDIn_of_erase hin hS.feasible.kfvd
    refine kfvdOpt_le_card ⟨hkf, fun s hs ↦ ?_⟩
    by_cases hsv : s = v
    · exact hsv ▸ hvU
    · have hs_er : IsSinkIn D (W.erase v \ S) s := by
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hsv, (Finset.mem_sdiff.mp hs.mem).1⟩,
          (Finset.mem_sdiff.mp hs.mem).2⟩, fun w hw hadj ↦ ?_⟩
        exact hs.no_out w
          (Finset.sdiff_subset_sdiff (Finset.erase_subset v W) (Finset.Subset.refl S) hw) hadj
      exact Finset.mem_of_mem_erase (hS.feasible.sinks_mem s hs_er)
  · obtain ⟨S, hS, hcard⟩ := exists_isOptimalFeasible D W U
    rw [← hcard]
    have hmin := isMinimalFeasible_of_isOptimalFeasible hS
    have hvS : v ∉ S := by
      intro hvS
      have hmem := mem_outNbrsSet_sinksIn_of_mem_of_mem_undecided hmin hvS hvU
      rw [mem_outNbrsSet_iff] at hmem
      obtain ⟨_, z, hz, hadj⟩ := hmem
      exact Finset.notMem_empty z
        (hin ▸ mem_inNbrs_iff.mpr ⟨(Finset.mem_sdiff.mp (mem_sinksIn_iff.mp hz).mem).1, hadj⟩)
    obtain ⟨hkf_er, hsinks⟩ := rr2_erase_of_isKFVDIn hin hS.feasible.kfvd hvS
    refine kfvdOpt_le_card ⟨hkf_er, fun s hs ↦ Finset.mem_erase.mpr ?_⟩
    exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hs.mem).1).1,
      hS.feasible.sinks_mem s (hsinks s hs)⟩

/-! ### Proposition 2 (`claim:1`), Proposition 3 (`prop:2`), Corollary 2 (`cor2`), and `RR3` -/

/-- Helper for `Proposition 2` (`claim:1`): if `x` is a sink in `D[W \ S]` for a minimal feasible
solution `S` of `(D[W], U)`, then `S` is disjoint from `R⁻(x)`. -/
theorem disjoint_inReach_of_isMinimalFeasible [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {W U S : Finset V} {x : V}
    (hmin : IsMinimalFeasible D W U S) (hx : IsSinkIn D (W \ S) x) :
    Disjoint S (inReach D W x) := by
  have hxW : x ∈ W := (Finset.mem_sdiff.mp hx.mem).1
  have hxS : x ∉ S := (Finset.mem_sdiff.mp hx.mem).2
  have hout : outNbrs D W x ⊆ S := outNbrs_subset_of_isSinkIn_sdiff hx
  rw [Finset.disjoint_left]
  intro y hyS hy_in
  let Y : Finset V := S ∩ inReach D W x
  let S' : Finset V := S \ Y
  have hyY : y ∈ Y := Finset.mem_inter.mpr ⟨hyS, hy_in⟩
  have hss : S' ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩
    have : y ∈ S' := heq ▸ hyS
    exact (Finset.mem_sdiff.mp this).2 hyY
  have hout_S' : outNbrs D W x ⊆ S' := by
    intro w hw
    refine Finset.mem_sdiff.mpr ⟨hout hw, fun hwY ↦ ?_⟩
    exact Finset.disjoint_left.mp (inReach_disjoint_outNbrs W x) (Finset.mem_inter.mp hwY).2 hw
  have hreach_in_S' : ∀ u ∈ inReach D W x, ReachesIn D (W \ S') u x := by
    intro u hu
    have hreach := (mem_inReach_iff.mp hu).2
    clear hu
    have hsub_r : ∀ z, ReachesIn D (W \ outNbrs D W x) z x → z ∈ W \ S' := by
      intro z hz
      have hz_in : z ∈ inReach D W x := mem_inReach_iff.mpr ⟨hxW, hz⟩
      refine Finset.mem_sdiff.mpr ⟨inReach_subset W x hz_in, fun hzS' ↦ ?_⟩
      exact (Finset.mem_sdiff.mp hzS').2
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hzS').1, hz_in⟩)
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact reachesIn_refl D _ x
    | head hstep hrest ih =>
      rename_i a b
      have ha : a ∈ W \ S' := hsub_r a (Relation.ReflTransGen.head hstep hrest)
      have hb : b ∈ W \ S' := hsub_r b hrest
      exact reachesIn_trans (reachesIn_single ha hb hstep.2.2) ih
  have hx_sink' : IsSinkIn D (W \ S') x := by
    refine ⟨Finset.mem_sdiff.mpr ⟨hxW, fun hx' ↦ hxS (Finset.sdiff_subset hx')⟩,
      fun w hw hadj ↦ ?_⟩
    exact (Finset.mem_sdiff.mp hw).2
      (hout_S' (mem_outNbrs_iff.mpr ⟨(Finset.mem_sdiff.mp hw).1, hadj⟩))
  have hsub_WS : W \ S ⊆ W \ S' :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl W) Finset.sdiff_subset
  have hmem_WS' : ∀ u, u ∈ W \ S' ↔ u ∈ W \ S ∨ u ∈ Y := by
    intro u
    simp only [S', Y, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨huW, hnot⟩
      by_cases huS : u ∈ S
      · right
        by_contra huR
        exact hnot ⟨huS, fun h ↦ huR ⟨huS, h.2⟩⟩
      · exact Or.inl ⟨huW, huS⟩
    · rintro (⟨huW, huS⟩ | ⟨huS, huR⟩)
      · exact ⟨huW, fun h ↦ huS h.1⟩
      · exact ⟨hmin.feasible.kfvd.subset huS, fun h ↦ h.2 ⟨huS, huR⟩⟩
  have hkf' : IsKnotFreeIn D (W \ S') := by
    rw [isKnotFreeIn_iff_forall_reaches_sink]
    have hkf_S := isKnotFreeIn_iff_forall_reaches_sink.mp hmin.feasible.kfvd.knotFree
    intro u hu
    rcases (hmem_WS' u).mp hu with huS | huY
    · obtain ⟨s, hs, hus⟩ := hkf_S u huS
      by_cases hs' : IsSinkIn D (W \ S') s
      · exact ⟨s, hs', reachesIn_mono hsub_WS hus⟩
      · obtain ⟨w, hw, hadj⟩ := (not_isSinkIn_iff (hsub_WS hs.mem)).mp hs'
        rcases (hmem_WS' w).mp hw with hwS | hwY
        · exact (hs.no_out w hwS hadj).elim
        · exact ⟨x, hx_sink', reachesIn_trans (reachesIn_mono hsub_WS hus)
            (reachesIn_trans (reachesIn_single (hsub_WS hs.mem) hw hadj)
              (hreach_in_S' w (Finset.mem_inter.mp hwY).2))⟩
    · exact ⟨x, hx_sink', hreach_in_S' u (Finset.mem_inter.mp huY).2⟩
  have hfeas' : IsFeasible D W U S' := by
    refine ⟨⟨Finset.sdiff_subset.trans hmin.feasible.kfvd.subset, hkf'⟩, fun s hs ↦ ?_⟩
    rcases (hmem_WS' s).mp hs.mem with hsS | hsY
    · exact hmin.feasible.sinks_mem s ⟨hsS, fun w hw hadj ↦ hs.no_out w (hsub_WS hw) hadj⟩
    · have hs_ne : s ≠ x := fun h ↦ hxS (h ▸ (Finset.mem_inter.mp hsY).1)
      obtain ⟨w, hw, hadj, _⟩ :=
        exists_step_of_reachesIn_ne (hreach_in_S' s (Finset.mem_inter.mp hsY).2) hs_ne
      exact (hs.no_out w hw hadj).elim
  exact hmin.minimal S' hss hfeas'

/-- `Proposition 2` (`claim:1`, sharpened with self-exclusion `outReach D W U x \ {x}`):
if `S` is a minimal feasible solution for `(D[W], U)` and `x` is a sink in `D[W \ S]`, then
1. `N⁺(x) ⊆ S`,
2. `S ∩ R⁻(x) = ∅`, and
3. `Z ∩ (R⁺(x) \ {x}) = ∅` where `Z` is the sink set of `D[W \ S]`. -/
theorem claim1_minimalFeasible [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V} {x : V}
    (hmin : IsMinimalFeasible D W U S) (hx : IsSinkIn D (W \ S) x) :
    outNbrs D W x ⊆ S ∧
      Disjoint S (inReach D W x) ∧
      Disjoint (sinksIn D (W \ S)) (outReach D W U x \ {x}) := by
  refine ⟨outNbrs_subset_of_isSinkIn_sdiff hx,
    disjoint_inReach_of_isMinimalFeasible hmin hx, ?_⟩
  rw [Finset.disjoint_left]
  intro s hs_sink hs_out
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hs_out
  obtain ⟨hs_or, hs_ne⟩ := hs_out
  have hs_sink' : IsSinkIn D (W \ S) s := mem_sinksIn_iff.mp hs_sink
  have hdisj_s : Disjoint S (inReach D W s) :=
    disjoint_inReach_of_isMinimalFeasible hmin hs_sink'
  have hx_in_s : x ∈ inReach D W s := (mem_outReach_iff.mp hs_or).2
  have ⟨hsW, hreach⟩ := mem_inReach_iff.mp hx_in_s
  obtain ⟨w, hw_sdiff, hadj, hrest⟩ := exists_step_of_reachesIn_ne hreach (Ne.symm hs_ne)
  have hw_in_s : w ∈ inReach D W s := mem_inReach_iff.mpr ⟨hsW, hrest⟩
  have hwW : w ∈ W := (Finset.mem_sdiff.mp hw_sdiff).1
  have hwS : w ∈ S := outNbrs_subset_of_isSinkIn_sdiff hx (mem_outNbrs_iff.mpr ⟨hwW, hadj⟩)
  exact Finset.disjoint_left.mp hdisj_s hwS hw_in_s

/-- `Proposition 3` (`prop:2`, backward plain direction): if `x ∈ W` and `S'` is a plain KFVD of
`D[W \ R(x)]`, then `N⁺(x) ∪ S'` is a plain KFVD of `D[W]` with `N⁺(x)` disjoint from `S'`. -/
theorem prop2_backward_isKFVDIn [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W S' : Finset V} {x : V}
    (hxW : x ∈ W) (hS' : IsKFVDIn D (W \ reachSet D W x) S') :
    IsKFVDIn D W (outNbrs D W x ∪ S') ∧
      Disjoint (outNbrs D W x) S' ∧
      ∀ s, IsSinkIn D (W \ (outNbrs D W x ∪ S')) s →
        s = x ∨ IsSinkIn D ((W \ reachSet D W x) \ S') s := by
  let S : Finset V := outNbrs D W x ∪ S'
  have hdisj_S' : Disjoint (reachSet D W x) S' := by
    rw [Finset.disjoint_right]
    intro u hu
    exact (Finset.mem_sdiff.mp (hS'.subset hu)).2
  have hdisj_out : Disjoint (outNbrs D W x) S' :=
    hdisj_S'.mono_left (outNbrs_subset_reachSet D W x)
  have hdisj_in : Disjoint (inReach D W x) S' :=
    hdisj_S'.mono_left (inReach_subset_reachSet D W x)
  have hS_sub : S ⊆ W :=
    Finset.union_subset (outNbrs_subset D W x) (hS'.subset.trans Finset.sdiff_subset)
  have hsub_rem : (W \ reachSet D W x) \ S' ⊆ W \ S := by
    intro u hu
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hu
    refine Finset.mem_sdiff.mpr ⟨hu.1.1, fun huS ↦ ?_⟩
    rcases Finset.mem_union.mp huS with hu_out | huS'
    · exact hu.1.2 (outNbrs_subset_reachSet D W x hu_out)
    · exact hu.2 huS'
  have hmem_WS : ∀ u, u ∈ W \ S ↔ u ∈ inReach D W x ∨ u ∈ (W \ reachSet D W x) \ S' := by
    intro u
    simp only [S, Finset.mem_sdiff, Finset.mem_union, mem_reachSet_iff]
    constructor
    · rintro ⟨huW, hnot⟩
      push Not at hnot
      by_cases hu_in : u ∈ inReach D W x
      · exact Or.inl hu_in
      · exact Or.inr ⟨⟨huW, fun h ↦ h.elim hnot.1 hu_in⟩, hnot.2⟩
    · rintro (hu_in | ⟨⟨huW, hnot⟩, huS'⟩)
      · refine ⟨inReach_subset W x hu_in, fun h ↦ ?_⟩
        rcases h with h_out | hS'_u
        · exact Finset.disjoint_left.mp (inReach_disjoint_outNbrs W x) hu_in h_out
        · exact Finset.disjoint_left.mp hdisj_in hu_in hS'_u
      · refine ⟨huW, fun h ↦ ?_⟩
        rcases h with h_out | hS'_u
        · exact hnot (Or.inl h_out)
        · exact huS' hS'_u
  have hreach_x : ∀ u ∈ inReach D W x, ReachesIn D (W \ S) u x := by
    intro u hu
    have hreach := (mem_inReach_iff.mp hu).2
    clear hu
    have hsub_r : ∀ z, ReachesIn D (W \ outNbrs D W x) z x → z ∈ W \ S := fun z hz ↦
      (hmem_WS z).mpr (Or.inl (mem_inReach_iff.mpr ⟨hxW, hz⟩))
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact reachesIn_refl D _ x
    | head hstep hrest ih =>
      rename_i a b
      exact reachesIn_trans (reachesIn_single (hsub_r a (Relation.ReflTransGen.head hstep hrest))
        (hsub_r b hrest) hstep.2.2) ih
  have hx_sink : IsSinkIn D (W \ S) x := by
    refine ⟨(hmem_WS x).mpr (Or.inl (self_mem_inReach hxW)), fun w hw hadj ↦ ?_⟩
    exact (Finset.mem_sdiff.mp hw).2
      (Finset.mem_union_left _ (mem_outNbrs_iff.mpr ⟨(Finset.mem_sdiff.mp hw).1, hadj⟩))
  have hkf : IsKnotFreeIn D (W \ S) := by
    rw [isKnotFreeIn_iff_forall_reaches_sink]
    have hkf' := isKnotFreeIn_iff_forall_reaches_sink.mp hS'.knotFree
    intro u hu
    rcases (hmem_WS u).mp hu with hu_in | hu_rem
    · exact ⟨x, hx_sink, hreach_x u hu_in⟩
    · obtain ⟨s, hs, hus⟩ := hkf' u hu_rem
      by_cases hs_sink : IsSinkIn D (W \ S) s
      · exact ⟨s, hs_sink, reachesIn_mono hsub_rem hus⟩
      · obtain ⟨w, hw, hadj⟩ := (not_isSinkIn_iff (hsub_rem hs.mem)).mp hs_sink
        rcases (hmem_WS w).mp hw with hw_in | hw_rem
        · exact ⟨x, hx_sink, reachesIn_trans (reachesIn_mono hsub_rem hus)
            (reachesIn_trans (reachesIn_single (hsub_rem hs.mem) hw hadj) (hreach_x w hw_in))⟩
        · exact (hs.no_out w hw_rem hadj).elim
  refine ⟨⟨hS_sub, hkf⟩, hdisj_out, fun s hs ↦ ?_⟩
  rcases (hmem_WS s).mp hs.mem with hs_in | hs_rem
  · by_cases hsx : s = x
    · exact Or.inl hsx
    · obtain ⟨w, hw, hadj, _⟩ := exists_step_of_reachesIn_ne (hreach_x s hs_in) hsx
      exact (hs.no_out w hw hadj).elim
  · exact Or.inr ⟨hs_rem, fun w hw hadj ↦ hs.no_out w (hsub_rem hw) hadj⟩

/-- `Proposition 3` (`prop:2`, backward feasible direction): if `x ∈ U ⊆ W` and `S'` is feasible
for `updateSink D W U x`, then `N⁺(x) ∪ S'` is feasible for `(D[W], U)`. -/
theorem prop2_backward_feasible [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S' : Finset V} {x : V}
    (hU : U ⊆ W) (hxU : x ∈ U)
    (hS' : IsFeasible D (updateSink D W U x).1 (updateSink D W U x).2 S') :
    IsFeasible D W U (outNbrs D W x ∪ S') := by
  have hkf' : IsKFVDIn D (W \ reachSet D W x) S' := by
    rw [← updateSink_fst D W U x]
    exact hS'.kfvd
  obtain ⟨hkf, _, hsinks⟩ := prop2_backward_isKFVDIn (hU hxU) hkf'
  refine ⟨hkf, fun s hs ↦ ?_⟩
  rcases hsinks s hs with rfl | hs'
  · exact hxU
  · have hmem := hS'.sinks_mem s (by rw [updateSink_fst]; exact hs')
    rw [updateSink_snd, Finset.mem_sdiff, Finset.mem_sdiff] at hmem
    exact hmem.1.1

/-- Helper for `Proposition 3` (`prop:2`, forward direction): if `S` is a minimal feasible solution
with sink `x`, then `S \ N⁺(x)` is a plain KFVD of `D[W \ R(x)]` whose sinks are sinks of
`D[W \ S]` distinct from `x`. -/
private theorem prop2_forward_core [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V} {x : V}
    (hmin : IsMinimalFeasible D W U S) (hx : IsSinkIn D (W \ S) x) :
    let S' := S \ outNbrs D W x
    S = outNbrs D W x ∪ S' ∧
      IsKFVDIn D (W \ reachSet D W x) S' ∧
      ∀ s, IsSinkIn D ((W \ reachSet D W x) \ S') s →
        IsSinkIn D (W \ S) s ∧ s ≠ x := by
  obtain ⟨hout, hdisj_in, _⟩ := claim1_minimalFeasible hmin hx
  have hxW : x ∈ W := (Finset.mem_sdiff.mp hx.mem).1
  let S' := S \ outNbrs D W x
  have hS_eq : S = outNbrs D W x ∪ S' := (Finset.union_sdiff_of_subset hout).symm
  have hS'_sub : S' ⊆ W \ reachSet D W x := by
    intro u hu
    rw [Finset.mem_sdiff] at hu ⊢
    refine ⟨hmin.feasible.kfvd.subset hu.1, fun huR ↦ ?_⟩
    rcases mem_reachSet_iff.mp huR with hu_out | hu_in
    · exact hu.2 hu_out
    · exact Finset.disjoint_left.mp hdisj_in hu.1 hu_in
  have hsub_rem : (W \ reachSet D W x) \ S' ⊆ W \ S := by
    intro u hu
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hu
    refine Finset.mem_sdiff.mpr ⟨hu.1.1, fun huS ↦ ?_⟩
    rw [hS_eq, Finset.mem_union] at huS
    rcases huS with hu_out | huS'
    · exact hu.1.2 (outNbrs_subset_reachSet D W x hu_out)
    · exact hu.2 huS'
  have hsinks : ∀ s, IsSinkIn D ((W \ reachSet D W x) \ S') s →
      IsSinkIn D (W \ S) s ∧ s ≠ x := by
    intro s hs
    have hs_rem := Finset.mem_sdiff.mp hs.mem
    have hs_W := Finset.mem_sdiff.mp hs_rem.1
    have hs_ne : s ≠ x := fun h ↦ hs_W.2 (h.symm ▸ self_mem_reachSet hxW)
    refine ⟨⟨hsub_rem hs.mem, fun w hw hadj ↦ ?_⟩, hs_ne⟩
    have hw_WS := Finset.mem_sdiff.mp hw
    by_cases hwR : w ∈ reachSet D W x
    · rcases mem_reachSet_iff.mp hwR with hw_out | hw_in
      · exact hw_WS.2 (hout hw_out)
      · have hs_not_out : s ∉ outNbrs D W x :=
          fun h ↦ hs_W.2 (outNbrs_subset_reachSet D W x h)
        have hs_in : s ∈ inReach D W x := by
          rw [mem_inReach_iff] at hw_in ⊢
          have hw_mem : w ∈ W \ outNbrs D W x :=
            reachesIn_mem_left (Finset.mem_sdiff.mpr ⟨hxW, not_mem_outNbrs_self W x⟩) hw_in.2
          exact ⟨hxW, reachesIn_trans
            (reachesIn_single (Finset.mem_sdiff.mpr ⟨hs_W.1, hs_not_out⟩) hw_mem hadj) hw_in.2⟩
        exact hs_W.2 (inReach_subset_reachSet D W x hs_in)
    · have hwS' : w ∉ S' := fun h ↦ hw_WS.2 (Finset.sdiff_subset h)
      exact hs.no_out w (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hw_WS.1, hwR⟩, hwS'⟩) hadj
  have hpath_stay : ∀ {a b : V}, a ∈ (W \ reachSet D W x) \ S' → ReachesIn D (W \ S) a b →
      ReachesIn D ((W \ reachSet D W x) \ S') a b := by
    intro a b ha hreach
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact reachesIn_refl D _ _
    | head hstep hrest ih =>
      rename_i u v
      have hu_rem := Finset.mem_sdiff.mp ha
      have hu_W := Finset.mem_sdiff.mp hu_rem.1
      have hv_WS := Finset.mem_sdiff.mp hstep.2.1
      have hv_not_R : v ∉ reachSet D W x := by
        intro hvR
        rcases mem_reachSet_iff.mp hvR with hv_out | hv_in
        · exact hv_WS.2 (hout hv_out)
        · have hu_not_out : u ∉ outNbrs D W x :=
            fun h ↦ hu_W.2 (outNbrs_subset_reachSet D W x h)
          have hu_in : u ∈ inReach D W x := by
            rw [mem_inReach_iff] at hv_in ⊢
            have hv_mem : v ∈ W \ outNbrs D W x :=
              reachesIn_mem_left (Finset.mem_sdiff.mpr ⟨hxW, not_mem_outNbrs_self W x⟩) hv_in.2
            exact ⟨hxW, reachesIn_trans
              (reachesIn_single (Finset.mem_sdiff.mpr ⟨hu_W.1, hu_not_out⟩) hv_mem hstep.2.2)
              hv_in.2⟩
          exact hu_W.2 (inReach_subset_reachSet D W x hu_in)
      have hv_rem : v ∈ (W \ reachSet D W x) \ S' :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv_WS.1, hv_not_R⟩,
          fun h ↦ hv_WS.2 (Finset.sdiff_subset h)⟩
      exact reachesIn_trans (reachesIn_single ha hv_rem hstep.2.2) (ih hv_rem)
  have hkf' : IsKnotFreeIn D ((W \ reachSet D W x) \ S') := by
    rw [isKnotFreeIn_iff_forall_reaches_sink]
    have hkf_S := isKnotFreeIn_iff_forall_reaches_sink.mp hmin.feasible.kfvd.knotFree
    intro u hu
    obtain ⟨s, hs, hus⟩ := hkf_S u (hsub_rem hu)
    have hpath := hpath_stay hu hus
    have hs_rem : s ∈ (W \ reachSet D W x) \ S' := reachesIn_mem_right hu hpath
    exact ⟨s, ⟨hs_rem, fun w hw hadj ↦ hs.no_out w (hsub_rem hw) hadj⟩, hpath⟩
  exact ⟨hS_eq, ⟨hS'_sub, hkf'⟩, hsinks⟩

/-- `Proposition 3` (`prop:2`, forward feasible direction): if `S` is a minimal feasible solution
for `(D[W], U)` and `x` is a sink in `D[W \ S]`, then `S = N⁺(x) ∪ S'` where `S' = S \ N⁺(x)` is
a minimal feasible solution for `updateSink D W U x`. -/
theorem prop2_forward_minimalFeasible [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V} {x : V}
    (hU : U ⊆ W) (hmin : IsMinimalFeasible D W U S) (hx : IsSinkIn D (W \ S) x) :
    S = outNbrs D W x ∪ (S \ outNbrs D W x) ∧
      IsMinimalFeasible D (updateSink D W U x).1 (updateSink D W U x).2 (S \ outNbrs D W x) := by
  obtain ⟨_, _, hdisj_out⟩ := claim1_minimalFeasible hmin hx
  obtain ⟨hS_eq, hkf', hsinks⟩ := prop2_forward_core hmin hx
  have hxU : x ∈ U := hmin.feasible.sinks_mem x hx
  have hfeas' : IsFeasible D (updateSink D W U x).1 (updateSink D W U x).2 (S \ outNbrs D W x) := by
    refine ⟨by rw [updateSink_fst]; exact hkf', fun s hs ↦ ?_⟩
    rw [updateSink_fst] at hs
    obtain ⟨hs_old, hs_ne⟩ := hsinks s hs
    have hs_rem := (Finset.mem_sdiff.mp hs.mem).1
    have hs_not_R := (Finset.mem_sdiff.mp hs_rem).2
    have hs_not_or : s ∉ outReach D W U x := by
      intro hmem
      exact Finset.disjoint_left.mp hdisj_out (mem_sinksIn_iff.mpr hs_old)
        (Finset.mem_sdiff.mpr ⟨hmem, Finset.notMem_singleton.mpr hs_ne⟩)
    rw [updateSink_snd, Finset.mem_sdiff, Finset.mem_sdiff]
    exact ⟨⟨hmin.feasible.sinks_mem s hs_old, hs_not_R⟩, hs_not_or⟩
  refine ⟨hS_eq, hfeas', fun S'' hss hS'' ↦ ?_⟩
  have hfeas_big := prop2_backward_feasible hU hxU hS''
  have hss_big : outNbrs D W x ∪ S'' ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
    · rw [hS_eq]
      exact Finset.union_subset_union_right hss.subset
    · obtain ⟨u, huS', huS''⟩ := Finset.exists_of_ssubset hss
      have hu_not_out : u ∉ outNbrs D W x := (Finset.mem_sdiff.mp huS').2
      have huS : u ∈ S := (Finset.mem_sdiff.mp huS').1
      rw [← heq, Finset.mem_union] at huS
      exact huS.elim hu_not_out huS''
  exact hmin.minimal (outNbrs D W x ∪ S'') hss_big hfeas_big

/-- `Proposition 3` (`prop:2`) for the plain-minimal algorithm invariant
`IsPlainMinimalWithSinksIn`. -/
theorem prop2_plainMinimal_forward [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V} {x : V}
    (hpm : IsPlainMinimalWithSinksIn D W U S) (hx : IsSinkIn D (W \ S) x) :
    S = outNbrs D W x ∪ (S \ outNbrs D W x) ∧
      Disjoint (outNbrs D W x) (S \ outNbrs D W x) ∧
      IsPlainMinimalWithSinksIn D (updateSink D W U x).1 (updateSink D W U x).2
        (S \ outNbrs D W x) := by
  have hmin := isMinimalFeasible_of_isPlainMinimalWithSinksIn hpm
  obtain ⟨_, _, hdisj_out⟩ := claim1_minimalFeasible hmin hx
  obtain ⟨hS_eq, hkf', hsinks⟩ := prop2_forward_core hmin hx
  have hxW : x ∈ W := (Finset.mem_sdiff.mp hx.mem).1
  refine ⟨hS_eq, Finset.disjoint_sdiff,
    ⟨⟨by rw [updateSink_fst]; exact hkf', fun S'' hss hS'' ↦ ?_⟩, fun s hs ↦ ?_⟩⟩
  · rw [updateSink_fst] at hS''
    have hkf_big := (prop2_backward_isKFVDIn hxW hS'').1
    have hss_big : outNbrs D W x ∪ S'' ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩
      · rw [hS_eq]
        exact Finset.union_subset_union_right hss.subset
      · obtain ⟨u, huS', huS''⟩ := Finset.exists_of_ssubset hss
        have hu_not_out : u ∉ outNbrs D W x := (Finset.mem_sdiff.mp huS').2
        have huS : u ∈ S := (Finset.mem_sdiff.mp huS').1
        rw [← heq, Finset.mem_union] at huS
        exact huS.elim hu_not_out huS''
    exact hpm.minimalKFVD.minimal (outNbrs D W x ∪ S'') hss_big hkf_big
  · rw [updateSink_fst] at hs
    obtain ⟨hs_old, hs_ne⟩ := hsinks s hs
    have hs_rem := (Finset.mem_sdiff.mp hs.mem).1
    have hs_not_R := (Finset.mem_sdiff.mp hs_rem).2
    have hs_not_or : s ∉ outReach D W U x := by
      intro hmem
      exact Finset.disjoint_left.mp hdisj_out (mem_sinksIn_iff.mpr hs_old)
        (Finset.mem_sdiff.mpr ⟨hmem, Finset.notMem_singleton.mpr hs_ne⟩)
    rw [updateSink_snd, Finset.mem_sdiff, Finset.mem_sdiff]
    exact ⟨⟨hpm.sinks_mem s hs_old, hs_not_R⟩, hs_not_or⟩

/-- `Corollary 2` (`cor2`): if `S` is an optimal feasible solution for `(D[W], U)` and `x` is a
sink in `D[W \ S]`, then `|S| = |N⁺(x)| + KFVD(update(D, φ, x, -))`. -/
theorem cor2_kfvdOpt_eq [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V} {x : V}
    (hU : U ⊆ W) (hopt : IsOptimalFeasible D W U S) (hx : IsSinkIn D (W \ S) x) :
    S.card = (outNbrs D W x).card +
      kfvdOpt D (updateSink D W U x).1 (updateSink D W U x).2 := by
  have hmin := isMinimalFeasible_of_isOptimalFeasible hopt
  have hxU : x ∈ U := hopt.feasible.sinks_mem x hx
  obtain ⟨hS_eq, hmin'⟩ := prop2_forward_minimalFeasible hU hmin hx
  have hcard_split : S.card = (outNbrs D W x).card + (S \ outNbrs D W x).card := by
    conv_lhs => rw [hS_eq]
    exact Finset.card_union_of_disjoint Finset.disjoint_sdiff
  have hle1 : (outNbrs D W x).card + kfvdOpt D (updateSink D W U x).1 (updateSink D W U x).2 ≤
      S.card := by
    rw [hcard_split]
    exact Nat.add_le_add_left (kfvdOpt_le_card hmin'.feasible) _
  obtain ⟨S', hS', hcard'⟩ :=
    exists_isOptimalFeasible D (updateSink D W U x).1 (updateSink D W U x).2
  have hfeas_big := prop2_backward_feasible hU hxU hS'.feasible
  have hkf' : IsKFVDIn D (W \ reachSet D W x) S' := by
    rw [← updateSink_fst D W U x]
    exact hS'.feasible.kfvd
  have hdisj := (prop2_backward_isKFVDIn (hU hxU) hkf').2.1
  have hle2 : S.card ≤
      (outNbrs D W x).card + kfvdOpt D (updateSink D W U x).1 (updateSink D W U x).2 := by
    rw [← hcard', ← Finset.card_union_of_disjoint hdisj]
    exact hopt.optimal _ hfeas_big
  omega

/-- `Reduction Rule 3` (`rr3`) for minimal plain KFVDs: when `v ∈ W` is a sink (`N⁺(v) = ∅`),
`S` is a minimal plain KFVD of `D[W]` iff `S` is a minimal plain KFVD of `D[W \ R(v)]`. -/
theorem rr3_isMinimalKFVDIn_iff [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W S : Finset V} {v : V}
    (hvW : v ∈ W) (hout : outNbrs D W v = ∅) :
    IsMinimalKFVDIn D W S ↔ IsMinimalKFVDIn D (W \ reachSet D W v) S := by
  constructor
  · intro hmin
    have hv_sink : IsSinkIn D (W \ S) v := by
      have hmf : IsMinimalFeasible D W W S :=
        ⟨⟨hmin.kfvd, fun _ hs ↦ (Finset.mem_sdiff.mp hs.mem).1⟩,
          fun S' hss hfeas ↦ hmin.minimal S' hss hfeas.kfvd⟩
      exact isSinkIn_of_mem_undecided_of_outNbrs_subset (Finset.Subset.refl W) hmf hvW
        (by simp [hout])
    have hpm : IsPlainMinimalWithSinksIn D W W S :=
      ⟨hmin, fun _ hs ↦ (Finset.mem_sdiff.mp hs.mem).1⟩
    have hfwd := (prop2_plainMinimal_forward hpm hv_sink).2.2.minimalKFVD
    rw [updateSink_fst, hout, Finset.sdiff_empty] at hfwd
    exact hfwd
  · intro hmin'
    have hkf : IsKFVDIn D W S := by
      have h := (prop2_backward_isKFVDIn hvW hmin'.kfvd).1
      simpa [hout] using h
    refine ⟨hkf, fun S' hss hS' ↦ ?_⟩
    obtain ⟨M, hMS', hM⟩ := exists_isMinimalKFVDIn_subset hS'
    have hM_sink : IsSinkIn D (W \ M) v := by
      have hmf : IsMinimalFeasible D W W M :=
        ⟨⟨hM.kfvd, fun _ hs ↦ (Finset.mem_sdiff.mp hs.mem).1⟩,
          fun T hT hfeas ↦ hM.minimal T hT hfeas.kfvd⟩
      exact isSinkIn_of_mem_undecided_of_outNbrs_subset (Finset.Subset.refl W) hmf hvW
        (by simp [hout])
    have hM_pm : IsPlainMinimalWithSinksIn D W W M :=
      ⟨hM, fun _ hs ↦ (Finset.mem_sdiff.mp hs.mem).1⟩
    have hM' := (prop2_plainMinimal_forward hM_pm hM_sink).2.2.minimalKFVD.kfvd
    rw [updateSink_fst, hout, Finset.sdiff_empty] at hM'
    exact hmin'.minimal M (lt_of_le_of_lt hMS' hss) hM'

/-- `Reduction Rule 3` (`rr3`): for a sink `v ∈ W` (`N⁺(v) = ∅`), `S` is an optimal KFVD of
`D[W]` if and only if `S` is an optimal KFVD of `D[W \ R(v)]`. -/
theorem rr3_isOptimalKFVDIn_iff [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W S : Finset V} {v : V}
    (hvW : v ∈ W) (hout : outNbrs D W v = ∅) :
    IsOptimalKFVDIn D W S ↔ IsOptimalKFVDIn D (W \ reachSet D W v) S := by
  constructor
  · intro hopt
    have hmin := (rr3_isMinimalKFVDIn_iff hvW hout).mp (isMinimalKFVDIn_of_isOptimalKFVDIn hopt)
    refine ⟨hmin.kfvd, fun S' hS' ↦ hopt.optimal S' ?_⟩
    simpa [hout] using (prop2_backward_isKFVDIn hvW hS').1
  · intro hopt
    have hmin := (rr3_isMinimalKFVDIn_iff hvW hout).mpr (isMinimalKFVDIn_of_isOptimalKFVDIn hopt)
    refine ⟨hmin.kfvd, fun S' hS' ↦ ?_⟩
    obtain ⟨M, hMS', hM⟩ := exists_isMinimalKFVDIn_subset hS'
    have hM' := ((rr3_isMinimalKFVDIn_iff hvW hout).mp hM).kfvd
    exact (hopt.optimal M hM').trans (Finset.card_le_card hMS')

/-- `Reduction Rule 3` preservation for the algorithm invariant `IsPlainMinimalWithSinksIn`
(valid for both undecided and semi-decided sinks `v`: if `v ∉ U`, no solution exists so the
implication holds vacuously). -/
theorem rr3_isPlainMinimalWithSinksIn_imp [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U S : Finset V} {v : V}
    (hvW : v ∈ W) (hout : outNbrs D W v = ∅)
    (h : IsPlainMinimalWithSinksIn D W U S) :
    IsPlainMinimalWithSinksIn D (W \ reachSet D W v) (U \ reachSet D W v) S := by
  have hv_sink : IsSinkIn D (W \ S) v := by
    have hmf : IsMinimalFeasible D W W S :=
      ⟨⟨h.minimalKFVD.kfvd, fun _ hs ↦ (Finset.mem_sdiff.mp hs.mem).1⟩,
        fun S' hss hfeas ↦ h.minimalKFVD.minimal S' hss hfeas.kfvd⟩
    exact isSinkIn_of_mem_undecided_of_outNbrs_subset (Finset.Subset.refl W) hmf hvW
      (by simp [hout])
  have hfwd := (prop2_plainMinimal_forward h hv_sink).2.2
  rw [updateSink_fst, updateSink_snd, hout, Finset.sdiff_empty] at hfwd
  exact ⟨hfwd.minimalKFVD, fun s hs ↦ Finset.sdiff_subset (hfwd.sinks_mem s hs)⟩

/-- `Reduction Rule 3` on `(D[W], U)` when the sink `v` is undecided (`v ∈ U`). -/
theorem rr3_kfvdOpt_eq_of_mem_U [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {v : V}
    (hU : U ⊆ W) (hvU : v ∈ U) (hout : outNbrs D W v = ∅) :
    kfvdOpt D W U = kfvdOpt D (W \ reachSet D W v) (U \ reachSet D W v) := by
  have hvW : v ∈ W := hU hvU
  apply le_antisymm
  · obtain ⟨S', hS', hcard'⟩ :=
      exists_isOptimalFeasible D (W \ reachSet D W v) (U \ reachSet D W v)
    rw [← hcard']
    obtain ⟨hkf, _, hsinks⟩ := prop2_backward_isKFVDIn hvW hS'.feasible.kfvd
    simp only [hout, Finset.empty_union] at hkf hsinks
    refine kfvdOpt_le_card ⟨hkf, fun s hs ↦ ?_⟩
    rcases hsinks s hs with rfl | hs'
    · exact hvU
    · exact (Finset.mem_sdiff.mp (hS'.feasible.sinks_mem s hs')).1
  · obtain ⟨S, hS, hcard⟩ := exists_isOptimalFeasible D W U
    have hmin := isMinimalFeasible_of_isOptimalFeasible hS
    have hv_sink : IsSinkIn D (W \ S) v :=
      isSinkIn_of_mem_undecided_of_outNbrs_subset hU hmin hvU (by simp [hout])
    have hcor := cor2_kfvdOpt_eq hU hS hv_sink
    rw [hout, Finset.card_empty, zero_add] at hcor
    rw [← hcard, hcor]
    obtain ⟨S', hS', hcard'⟩ :=
      exists_isOptimalFeasible D (updateSink D W U v).1 (updateSink D W U v).2
    rw [← hcard']
    have hfeas' : IsFeasible D (W \ reachSet D W v) (U \ reachSet D W v) S' := by
      have h := isFeasible_mono_undecided (U₂ := U \ reachSet D W v)
        (by rw [updateSink_snd]; exact Finset.sdiff_subset) hS'.feasible
      rwa [updateSink_fst] at h
    exact kfvdOpt_le_card hfeas'

/-! ### Exact integer potential-drop identities for `update` (`Algorithm 1`) -/

/-- Exact integer drop identity for `update(D, φ, x, -)`:
`φ₄(W', U') + 4 * ψ(x) = φ₄(W, U)`. -/
theorem phi4_updateSink_add_drop4 [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {x : V} (hU : U ⊆ W) :
    phi4 (updateSink D W U x).1 (updateSink D W U x).2 + drop4 D W U x = phi4 W U := by
  have hR_sub : reachSet D W x ⊆ W := reachSet_subset W x
  have hU'_sub : (updateSink D W U x).2 ⊆ (updateSink D W U x).1 :=
    updateSink_snd_subset_fst D hU x
  have hU_eq : (updateSink D W U x).2 =
      (U \ reachSet D W x) \ (outReach D W U x \ reachSet D W x) := by
    ext v
    rw [updateSink_snd]
    simp only [Finset.mem_sdiff]
    tauto
  have hOR_sub : outReach D W U x \ reachSet D W x ⊆ U \ reachSet D W x := by
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    exact ⟨(mem_outReach_iff.mp hv.1).1, hv.2⟩
  have hR_phi : phi4 (reachSet D W x) U =
      3 * (U ∩ reachSet D W x).card + (reachSet D W x).card := by
    rw [phi4_congr_inter, phi4_eq_three_mul_card_add Finset.inter_subset_right]
  rw [phi4_eq_three_mul_card_add hU'_sub, phi4_eq_three_mul_card_add hU, drop4_eq, hR_phi, hU_eq,
    Finset.card_sdiff_of_subset hOR_sub, updateSink_fst, Finset.card_sdiff_of_subset hR_sub]
  have hU_split : (U \ reachSet D W x).card + (U ∩ reachSet D W x).card = U.card :=
    Finset.card_sdiff_add_card_inter U (reachSet D W x)
  have hle1 : (outReach D W U x \ reachSet D W x).card ≤ (U \ reachSet D W x).card :=
    Finset.card_le_card hOR_sub
  have hle2 : (reachSet D W x).card ≤ W.card := Finset.card_le_card hR_sub
  omega

/-- Exact integer drop identity for `update(D, φ, x, NS)`:
`φ₄(W', U') + 4 * ψ(x) + 3 * |(NS ∩ U) \ (R(x) ∪ R⁺(x))| = φ₄(W, U)`. -/
theorem phi4_updateInstance_some_add [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U NS : Finset V} {x : V} (hU : U ⊆ W) :
    phi4 (updateInstance D W U (some x) NS).1 (updateInstance D W U (some x) NS).2 +
      drop4 D W U x +
      3 * ((NS ∩ U) \ (reachSet D W x ∪ outReach D W U x)).card = phi4 W U := by
  have hU1 : (updateSink D W U x).2 ⊆ (updateSink D W U x).1 :=
    updateSink_snd_subset_fst D hU x
  have hU2 : (updateInstance D W U (some x) NS).2 ⊆ (updateInstance D W U (some x) NS).1 :=
    updateInstance_snd_subset_fst D hU (some x) NS
  have hset_eq : (updateSink D W U x).2 ∩ NS =
      (NS ∩ U) \ (reachSet D W x ∪ outReach D W U x) := by
    ext v
    rw [updateSink_snd]
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hcard_eq : (updateInstance D W U (some x) NS).2.card +
      ((NS ∩ U) \ (reachSet D W x ∪ outReach D W U x)).card =
      (updateSink D W U x).2.card := by
    rw [← hset_eq, updateInstance_some_snd]
    exact Finset.card_sdiff_add_card_inter (updateSink D W U x).2 NS
  have h1 := phi4_updateSink_add_drop4 (D := D) (x := x) hU
  rw [phi4_eq_three_mul_card_add hU2, updateInstance_some_fst]
  rw [phi4_eq_three_mul_card_add hU1] at h1
  omega

/-- Exact integer drop identity for `update(D, φ, -, {x})`:
`φ₄(W, U \ {x}) + 3 = φ₄(W, U)` for `x ∈ U ⊆ W`. -/
theorem phi4_updateNonSinks_singleton [DecidableEq V] {W U : Finset V} {x : V}
    (hU : U ⊆ W) (hxU : x ∈ U) :
    phi4 W (U.erase x) + 3 = phi4 W U := by
  have hU' : U.erase x ⊆ W := (Finset.erase_subset x U).trans hU
  rw [phi4_eq_three_mul_card_add hU', phi4_eq_three_mul_card_add hU, Finset.card_erase_of_mem hxU]
  have hpos : 0 < U.card := Finset.card_pos.mpr ⟨x, hxU⟩
  omega

end Papers.arxiv_2303_10866
