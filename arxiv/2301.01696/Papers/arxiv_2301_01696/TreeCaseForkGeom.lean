module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeCaseForkCore
import Papers.arxiv_2301_01696.TreeCaseForkDefAPI

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.3 (`TreeCaseForkGeom`): Invalid-Tree Involution (`lem:blah`) & External 2-Paths

This module proves the two geometric engines of Section 4.3 (`arXiv:2301.01696`, `sec:caseF`):
1. Unique fork parents `forkParent`, unconditional non-core degree preservation
   `fork_nonCore_deg_eq`, and the exact even-source count `fork_even_source_card` (`2 * (2k)^2`).
2. `ForkInvalidAt`, `ForkInvalid` (`def:invalidTrees`), `quotientForwardMap_not_ForkInvalid`, and
   the explicit fixed-point-free involution `forkInvalidInvolution` (`lem:blah`) under odd colour
   class cardinalities.
3. External `2`-paths `IsExternalS` (`def:hi`), the parameterized induction step
   `fork_external_rays_step` / `fork_external_twoPaths_step`, `lem_anotherlongRays`, and
   `lem_longRays`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. Fork Source Colours, Unique Parents, Non-Core Degree Preservation & Even Source Count -/

section ForkBasicGeom

/-- The `forkQ` colour assigned to designated source `sources[idx]`. -/
@[expose]
def forkSourceColor (idx : ℕ) : ℕ :=
  if idx % 2 = 0 then forkV1 (idx / 2) else forkV2 (idx / 2)

theorem forkSourceColor_def (idx : ℕ) :
    forkSourceColor idx = (if idx % 2 = 0 then forkV1 (idx / 2) else forkV2 (idx / 2)) := rfl

theorem forkSourceColor_lt {k idx : ℕ} (hidx : idx < 2 * (2 * k * (2 * k))) :
    forkSourceColor idx < 2 * (2 * k * (2 * k)) := by
  unfold forkSourceColor; simp only [forkV1_def, forkV2_def]
  split_ifs <;> omega

theorem forkSourceColor_inj {i₁ i₂ : ℕ} (h : forkSourceColor i₁ = forkSourceColor i₂) :
    i₁ = i₂ := by
  unfold forkSourceColor at h; simp only [forkV1_def, forkV2_def] at h
  split_ifs at h <;> omega

theorem forkSourceColor_mem_Q {k a b idx : ℕ} (hk : 2 ≤ k)
    (hidx : idx < 2 * (2 * k * (2 * k))) :
    forkSourceColor idx ∈ (forkQ k a b).vertices := by
  rw [forkQ_mem_vertices_iff hk]
  left
  refine ⟨idx / 2, by omega, ?_⟩
  unfold forkSourceColor
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem forkSource_coreVal {T : Graph} {k a b : ℕ}
    {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (_hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    {idx : ℕ} (hidx : idx < 2 * (2 * k * (2 * k))) :
    coreVal (forkCoreMap k a b sources raysA raysB) (sources.getD idx 0) =
      forkSourceColor idx := by
  refine coreVal_eq_of_mem hspec.nodup_fst ?_
  simp only [forkCoreMap_def]
  rw [List.mem_flatMap]
  refine ⟨idx / 2, List.mem_range.mpr (by omega), ?_⟩
  unfold forkSourceColor
  by_cases hev : idx % 2 = 0
  · simp only [hev, ↓reduceIte]
    have h2 : 2 * (idx / 2) = idx := by omega
    rw [h2]
    simp only [List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl trivial)))))
  · simp only [hev, ↓reduceIte]
    have h2 : 2 * (idx / 2) + 1 = idx := by omega
    rw [h2]
    simp only [List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl (Or.inr (Or.inl trivial)))

theorem forkSource_mem_T {T : Graph} {k a b : ℕ}
    {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    {idx : ℕ} (hidx : idx < 2 * (2 * k * (2 * k))) :
    sources.getD idx 0 ∈ T.vertices := by
  rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
  exact hw.hsrc_mem _ (List.getElem_mem _)

theorem forkSource_mem_C {T : Graph} {k a b : ℕ}
    {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    {idx : ℕ} (hidx : idx < 2 * (2 * k * (2 * k))) :
    sources.getD idx 0 ∈ coreVerts (forkCoreMap k a b sources raysA raysB) := by
  rw [forkWitness_mem_coreVerts_iff hw]
  refine ⟨idx / 2, by omega, ?_⟩
  by_cases hev : idx % 2 = 0
  · left; rw [show 2 * (idx / 2) = idx by omega]
  · right; right; right; left; rw [show 2 * (idx / 2) + 1 = idx by omega]

theorem forkCoreVerts_deg_ge3_iff {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    {v : {u // u ∈ T.vertices}} (hvC : v.1 ∈ coreVerts (forkCoreMap k a b sources raysA raysB)) :
    (have : T.induced.LocallyFinite := by classical infer_instance
      3 ≤ T.induced.degree v) ↔ v.1 ∈ sources := by
  classical
  set N := 2 * k * (2 * k)
  constructor
  · intro hdeg
    rcases (forkWitness_mem_coreVerts_iff hw v.1).mp hvC with
      ⟨u, hu, h1 | ⟨t, ht, h2⟩ | ⟨t, ht, h3⟩ | h4 | ⟨t, ht, h5⟩ | ⟨t, ht, h6⟩⟩
    · rw [h1, List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
      exact List.getElem_mem _
    · exfalso
      obtain ⟨w, hwn, hr, hlen⟩ := hw.hrayA_at (2 * u) (by omega)
      have hwV := ((mem_treeNbrs_iff T _ _).mp hwn).1
      rw [List.getD_eq_getElem _ 0 (by omega)] at h2
      exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hwV v.2 hr hdeg
        (by omega) (by omega) h2.symm
    · exfalso
      obtain ⟨w, hwn, hr, hlen, _⟩ := hw.hrayB_at (2 * u) (by omega)
      have hwV := ((mem_treeNbrs_iff T _ _).mp hwn).1
      rw [List.getD_eq_getElem _ 0 (by omega)] at h3
      exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hwV v.2 hr hdeg
        (by omega) (by omega) h3.symm
    · rw [h4, List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
      exact List.getElem_mem _
    · exfalso
      obtain ⟨w, hwn, hr, hlen⟩ := hw.hrayA_at (2 * u + 1) (by omega)
      have hwV := ((mem_treeNbrs_iff T _ _).mp hwn).1
      rw [List.getD_eq_getElem _ 0 (by omega)] at h5
      exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hwV v.2 hr hdeg
        (by omega) (by omega) h5.symm
    · exfalso
      obtain ⟨w, hwn, hr, hlen, _⟩ := hw.hrayB_at (2 * u + 1) (by omega)
      have hwV := ((mem_treeNbrs_iff T _ _).mp hwn).1
      rw [List.getD_eq_getElem _ 0 (by omega)] at h6
      exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hwV v.2 hr hdeg
        (by omega) (by omega) h6.symm
  · intro hvS
    have hf := hw.hsrc_fork v.1 hvS
    exact hf.2.2.1

/-- Every designated source `s = sources[idx]` has a UNIQUE non-ray neighbour `p` in `T`, and
`p ∉ C` (`def:substructs_forks`). -/
theorem forkParent_exists_unique {T : Graph} (_hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    {idx : ℕ} (hidx : idx < 2 * (2 * k * (2 * k))) :
    have : T.induced.LocallyFinite := by classical infer_instance
    ∃! p : {v // v ∈ T.vertices},
      T.induced.Adj ⟨sources.getD idx 0, forkSource_mem_T hw hidx⟩ p ∧
      ¬IsRayNbr T.induced ⟨sources.getD idx 0, forkSource_mem_T hw hidx⟩ p := by
  classical
  let s : {v // v ∈ T.vertices} := ⟨sources.getD idx 0, forkSource_mem_T hw hidx⟩
  have hs_mem : s.1 ∈ sources := by
    dsimp only [s]
    rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
    exact List.getElem_mem _
  have hfork : IsABFork T.induced a b s := hw.hsrc_fork s.1 hs_mem
  have hdegnl : degnl T.induced s = 1 := hfork.2.2.2.1
  have hsp := Finset.card_filter_add_card_filter_not
    (s := T.induced.neighborFinset s) (p := fun w => IsRayNbr T.induced s w)
  have hdeg_eq : (T.induced.neighborFinset s).card = T.induced.degree s :=
    SimpleGraph.card_neighborFinset_eq_degree (G := T.induced) (v := s)
  have hray_eq : ((T.induced.neighborFinset s).filter fun w => IsRayNbr T.induced s w).card =
      degl T.induced s := by
    simp only [degl_def, rayNbrs_def]
  have hcard1 : ((T.induced.neighborFinset s).filter fun w => ¬IsRayNbr T.induced s w).card =
    1 := by
    simp only [degnl_def] at hdegnl; omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨p, hp⟩
  refine ⟨p, ?_, fun q hq => ?_⟩
  · have hpm : p ∈ (T.induced.neighborFinset s).filter (fun w => ¬IsRayNbr T.induced s w) := by
      rw [hp]; exact Finset.mem_singleton_self p
    rw [Finset.mem_filter, T.induced.mem_neighborFinset] at hpm
    exact hpm
  · have hqm : q ∈ (T.induced.neighborFinset s).filter (fun w => ¬IsRayNbr T.induced s w) :=
      Finset.mem_filter.mpr ⟨(T.induced.mem_neighborFinset _ _).mpr hq.1, hq.2⟩
    rw [hp, Finset.mem_singleton] at hqm
    exact hqm

/-- The unique non-ray neighbour `p_v^j` of `sources[idx]` in `T` (`def:substructs_forks`). -/
noncomputable def forkParent {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (idx : ℕ) (hidx : idx < 2 * (2 * k * (2 * k))) : {v // v ∈ T.vertices} :=
  (forkParent_exists_unique hT hw hidx).choose

theorem forkParent_spec {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    {idx : ℕ} (hidx : idx < 2 * (2 * k * (2 * k))) :
    have : T.induced.LocallyFinite := by classical infer_instance
    T.induced.Adj ⟨sources.getD idx 0, forkSource_mem_T hw hidx⟩ (forkParent hT hw idx hidx) ∧
    ¬IsRayNbr T.induced ⟨sources.getD idx 0, forkSource_mem_T hw hidx⟩
      (forkParent hT hw idx hidx) :=
  (forkParent_exists_unique hT hw hidx).choose_spec.1

theorem forkParent_not_mem_C {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    {idx : ℕ} (hidx : idx < 2 * (2 * k * (2 * k))) :
    (forkParent hT hw idx hidx).1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB) := by
  classical
  let s : {v // v ∈ T.vertices} := ⟨sources.getD idx 0, forkSource_mem_T hw hidx⟩
  let p := forkParent hT hw idx hidx
  have hsp := forkParent_spec hT hw hidx
  intro hpC
  have hs_mem : s.1 ∈ sources := by
    dsimp only [s]; rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
    exact List.getElem_mem _
  have hsrc_ge3 : 3 ≤ sources.length := by
    have := hw.hk; rw [hw.hsrc_len]; nlinarith
  have hno_src_adj : ∀ idx' (hidx' : idx' < 2 * (2 * k * (2 * k))),
      p.1 ≠ sources.getD idx' 0 := by
    intro idx' hidx' heq
    have hidx'_mem : sources.getD idx' 0 ∈ sources := by
      rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
      exact List.getElem_mem _
    have hs_f : IsFork T.induced s := ⟨(hw.hsrc_fork s.1 hs_mem).2.2.1,
      (hw.hsrc_fork s.1 hs_mem).2.2.2.1⟩
    have hp_f : IsFork T.induced p := by
      have hf := hw.hsrc_fork p.1 (heq ▸ hidx'_mem)
      exact ⟨hf.2.2.1, hf.2.2.2.1⟩
    have h3 : ∃ a₃ : {v // v ∈ T.vertices}, a₃ ≠ s ∧ a₃ ≠ p ∧ IsFork T.induced a₃ := by
      have hex3 : ∃ i₃, ∃ hi₃ : i₃ < sources.length, sources[i₃]'hi₃ ≠ s.1 ∧
          sources[i₃]'hi₃ ≠ p.1 := by
        by_cases h0 : sources[0]'(by omega) ≠ s.1 ∧ sources[0]'(by omega) ≠ p.1
        · exact ⟨0, by omega, h0.1, h0.2⟩
        · by_cases h1 : sources[1]'(by omega) ≠ s.1 ∧ sources[1]'(by omega) ≠ p.1
          · exact ⟨1, by omega, h1.1, h1.2⟩
          · refine ⟨2, by omega, ?_, ?_⟩
            · intro h2s
              rcases not_and_or.mp h0 with h0s | h0p
              · rw [not_not] at h0s
                have := hw.hsrc_nodup.getElem_inj_iff.mp (h0s.trans h2s.symm); omega
              · rw [not_not] at h0p
                rcases not_and_or.mp h1 with h1s | h1p
                · rw [not_not] at h1s
                  have := hw.hsrc_nodup.getElem_inj_iff.mp (h1s.trans h2s.symm); omega
                · rw [not_not] at h1p
                  have := hw.hsrc_nodup.getElem_inj_iff.mp (h0p.trans h1p.symm); omega
            · intro h2p
              rcases not_and_or.mp h0 with h0s | h0p
              · rw [not_not] at h0s
                rcases not_and_or.mp h1 with h1s | h1p
                · rw [not_not] at h1s
                  have := hw.hsrc_nodup.getElem_inj_iff.mp (h0s.trans h1s.symm); omega
                · rw [not_not] at h1p
                  have := hw.hsrc_nodup.getElem_inj_iff.mp (h1p.trans h2p.symm); omega
              · rw [not_not] at h0p
                have := hw.hsrc_nodup.getElem_inj_iff.mp (h0p.trans h2p.symm); omega
      rcases hex3 with ⟨i₃, hi₃, h3s, h3p⟩
      have hf3 := hw.hsrc_fork _ (List.getElem_mem hi₃)
      exact ⟨⟨sources[i₃]'hi₃, hw.hsrc_mem _ (List.getElem_mem hi₃)⟩,
        fun h => h3s (congrArg Subtype.val h), fun h => h3p (congrArg Subtype.val h),
        ⟨hf3.2.2.1, hf3.2.2.2.1⟩⟩
    rcases h3 with ⟨a₃, h3s, h3p, hf3⟩
    exact obs_sources_nonadjacent hT hs_f hp_f hf3
      (T.induced.ne_of_adj hsp.1) h3s.symm h3p.symm hsp.1
  have hray_contra : ∀ (idx' : ℕ) (hidx' : idx' < 2 * (2 * k * (2 * k))) (r : List ℕ) (len : ℕ)
      (w₀ : ℕ) (hw₀ : w₀ ∈ treeNbrs T (sources.getD idx' 0))
      (hr : rayEndLen T (sources.getD idx' 0) w₀ = some r) (hrlen : r.length = len + 1)
      (t : ℕ) (ht : t < len), p.1 = r.getD (t + 1) 0 → False := by
    intro idx' hidx' r len w₀ hw₀ hr hrlen t ht hp_eq
    have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
    have hp_get : r[t + 1]'(by omega) = p.1 := by
      rw [← List.getD_eq_getElem r 0 (by omega)]; exact hp_eq.symm
    have hcases := rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw hidx') hw₀V hr
      (t := t + 1) (by omega) (by omega) s.2 (by rw [hp_get]; exact hsp.1.symm)
    have hs_deg : 3 ≤ T.induced.degree s := (hw.hsrc_fork s.1 hs_mem).2.2.1
    rcases hcases with hprev | ⟨hlt, hnext⟩
    · by_cases ht0 : t = 0
      · subst ht0
        have hp_props := rayEndLen_eq_some_props hT (forkSource_mem_T hw hidx') hw₀V hr
        have hs_eq_r0 : s.1 = sources.getD idx' 0 := by
          have h0 := hp_props.2.2.2.2.1
          rw [List.getElem?_eq_getElem (by omega)] at h0
          exact hprev.trans (Option.some.inj h0)
        have hp_eq_w0 : p.1 = w₀ := by
          have h1 := hp_props.2.2.2.2.2.1
          rw [List.getElem?_eq_getElem (by omega)] at h1
          exact hp_get.symm.trans (Option.some.inj h1)
        have hray_s : IsRayNbr T.induced s p := by
          have hs' : s = ⟨sources.getD idx' 0, forkSource_mem_T hw hidx'⟩ := Subtype.ext hs_eq_r0
          have hp' : p = ⟨w₀, hw₀V⟩ := Subtype.ext hp_eq_w0
          rw [hs', hp']
          rcases hp_props.1.2 with ⟨ℓr, qr, hqr, hqr1⟩
          exact ⟨r.length - 1, hp_props.1.1, ℓr, qr, hqr, hqr1⟩
        exact hsp.2 hray_s
      · exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw hidx') hw₀V s.2 hr hs_deg
          (by omega) (by omega) hprev.symm
    · exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw hidx') hw₀V s.2 hr hs_deg
        (by omega) hlt hnext.symm
  rcases (forkWitness_mem_coreVerts_iff hw p.1).mp hpC with
    ⟨u, hu, h1 | ⟨t, ht, h2⟩ | ⟨t, ht, h3⟩ | h4 | ⟨t, ht, h5⟩ | ⟨t, ht, h6⟩⟩
  · exact hno_src_adj (2 * u) (by omega) h1
  · obtain ⟨w₀, hw₀, hr, hlen⟩ := hw.hrayA_at (2 * u) (by omega)
    exact hray_contra (2 * u) (by omega) _ a w₀ hw₀ hr hlen t ht h2
  · obtain ⟨w₀, hw₀, hr, hlen, _⟩ := hw.hrayB_at (2 * u) (by omega)
    exact hray_contra (2 * u) (by omega) _ b w₀ hw₀ hr hlen t ht h3
  · exact hno_src_adj (2 * u + 1) (by omega) h4
  · obtain ⟨w₀, hw₀, hr, hlen⟩ := hw.hrayA_at (2 * u + 1) (by omega)
    exact hray_contra (2 * u + 1) (by omega) _ a w₀ hw₀ hr hlen t ht h5
  · obtain ⟨w₀, hw₀, hr, hlen, _⟩ := hw.hrayB_at (2 * u + 1) (by omega)
    exact hray_contra (2 * u + 1) (by omega) _ b w₀ hw₀ hr hlen t ht h6

/-- Unconditional non-core degree preservation for ANY rainbow `T`-copy `S` in `quotientHost`
(since cross-edges only attach at `sources`, whose `forkQ`-colours are pairwise distinct!). -/
theorem fork_nonCore_deg_eq {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    {t : {v // v ∈ T.vertices}} (ht : t.1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB))
    (huS : ⟨2 * t.1 + 1, (quotientHost_mem_vertices_iff (2 * t.1 + 1)).mpr
      (Or.inr ⟨t.1, t.2, ht, rfl⟩)⟩ ∈ S.verts) :
    have : S.coe.LocallyFinite := by classical infer_instance
    have : T.induced.LocallyFinite := by classical infer_instance
    S.coe.degree ⟨⟨2 * t.1 + 1, (quotientHost_mem_vertices_iff (2 * t.1 + 1)).mpr
      (Or.inr ⟨t.1, t.2, ht, rfl⟩)⟩, huS⟩ = T.induced.degree t := by
  classical
  let coreMap := forkCoreMap k a b sources raysA raysB
  let C := coreVerts coreMap
  let u₀ : S.verts := ⟨⟨2 * t.1 + 1, (quotientHost_mem_vertices_iff (2 * t.1 + 1)).mpr
    (Or.inr ⟨t.1, t.2, ht, rfl⟩)⟩, huS⟩
  have hS_vert_cases : ∀ u : S.verts, (∃ g ∈ x.host.vertices, u.1.1 = 2 * g) ∨
      ∃ w ∈ T.vertices, w ∉ C ∧ u.1.1 = 2 * w + 1 := fun u =>
    (quotientHost_mem_vertices_iff u.1.1).mp u.1.2
  have hodd_all : ∀ w : {v // v ∈ T.vertices}, w.1 ∉ C →
      ∃ hwV, (⟨2 * w.1 + 1, hwV⟩ : {z // z ∈ _}) ∈ S.verts := fun w hwn => by
    have hne_deg : ∃ y ∈ T.vertices, T.toSimpleGraph.Adj w.1 y := by
      have hconn := hT.1
      have h1 : ∃ s ∈ T.vertices, s ≠ w.1 :=
        ⟨sources.getD 0 0, forkSource_mem_T hw (by have := hw.hk; nlinarith),
          fun h => hwn (h ▸ forkSource_mem_C hw (by have := hw.hk; nlinarith))⟩
      rcases h1 with ⟨s, hs, hne⟩
      obtain ⟨p⟩ := hconn w ⟨s, hs⟩
      cases p with
      | nil => exact absurd rfl hne
      | @cons _ y _ hadj _ => exact ⟨y.1, y.2, hadj⟩
    rcases hne_deg with ⟨y, hyV, hwy⟩
    by_cases hyC : y ∈ C
    · have hct := (rainbow_crossTarget_spec hspec hIso hRain w.2 hwn hyC hwy).2
      exact ⟨hct.choose, S.edge_vert hct.choose_spec.choose_spec⟩
    · have hne : w.1 ≠ y := T.toSimpleGraph.ne_of_adj hwy
      have hmem : ordPair w.1 y ∈ canonicalEdges T := (mem_canonicalEdges_iff T _).mpr
        ⟨by simp only [ordPair_def]; split_ifs <;> omega,
         by simp only [ordPair_def]; split_ifs; exacts [w.2, hyV],
         by simp only [ordPair_def]; split_ifs; exacts [hyV, w.2],
         by simp only [ordPair_def]; split_ifs; exacts [hwy, hwy.symm]⟩
      obtain ⟨⟨s, hs⟩, ⟨a₁, a₂, hse, hcol⟩, _⟩ :=
        quotientRainbow_unique_edge_of_color hspec hIso hRain (List.idxOf_lt_length_of_mem hmem)
      rw [quotientHost_hasEdgeColor_iff] at hcol
      rcases hcol with ⟨e', he', hidx', hcase⟩
      have heq : e' = ordPair w.1 y := by
        have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem he')
        have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
        have g1' : (canonicalEdges T)[(canonicalEdges T).idxOf (ordPair w.1 y)]'
            (List.idxOf_lt_length_of_mem hmem) = e' := by simpa [hidx'.symm] using g1
        exact g1'.symm.trans g2
      subst heq
      have h1nc : (ordPair w.1 y).1 ∉ C := by simp only [ordPair_def]; split_ifs; exacts [hwn, hyC]
      have h2nc : (ordPair w.1 y).2 ∉ C := by simp only [ordPair_def]; split_ifs; exacts [hyC, hwn]
      rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact absurd h1 h1nc
      · exact absurd h1 h1nc
      · exact absurd h2 h2nc
      · simp only [ordPair_def] at ha hb
        split_ifs at ha hb
        · exact ⟨by rw [← ha]; exact a₁.1.2, by
            have : (⟨2 * w.1 + 1, by rw [← ha]; exact a₁.1.2⟩ : {z // z ∈ _}) = a₁.1 :=
              Subtype.ext ha.symm
            rw [this]; exact a₁.2⟩
        · exact ⟨by rw [← hb]; exact a₂.1.2, by
            have : (⟨2 * w.1 + 1, by rw [← hb]; exact a₂.1.2⟩ : {z // z ∈ _}) = a₂.1 :=
              Subtype.ext hb.symm
            rw [this]; exact a₂.2⟩
      · simp only [ordPair_def] at ha hb
        split_ifs at ha hb
        · exact ⟨by rw [← hb]; exact a₂.1.2, by
            have : (⟨2 * w.1 + 1, by rw [← hb]; exact a₂.1.2⟩ : {z // z ∈ _}) = a₂.1 :=
              Subtype.ext hb.symm
            rw [this]; exact a₂.2⟩
        · exact ⟨by rw [← ha]; exact a₁.1.2, by
            have : (⟨2 * w.1 + 1, by rw [← ha]; exact a₁.1.2⟩ : {z // z ∈ _}) = a₁.1 :=
              Subtype.ext ha.symm
            rw [this]; exact a₁.2⟩
  let embOdd : {w : {v // v ∈ T.vertices} // w.1 ∉ C} → S.verts := fun w =>
    ⟨⟨2 * w.1.1 + 1, (hodd_all w.1 w.2).choose⟩, (hodd_all w.1 w.2).choose_spec⟩
  have hodd_adj : ∀ w : {v // v ∈ T.vertices}, (hw' : w.1 ∉ C) →
      (S.coe.Adj u₀ (embOdd ⟨w, hw'⟩) ↔ T.induced.Adj t w) := fun w hw' => by
    constructor
    · intro hadj
      obtain ⟨e, he, hcol⟩ := quotientRainbow_edge_has_color hadj
      rw [quotientHost_hasEdgeColor_iff] at hcol
      rcases hcol with ⟨e', he', _, hcase⟩
      have heT := (mem_canonicalEdges_iff T e').mp he'
      rcases hcase with ⟨_, _, _, _, _, _, _, _, h1, _⟩ |
          ⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
          ⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
          ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · dsimp only [u₀, embOdd] at h1; omega
      · dsimp only [u₀, embOdd] at h1; omega
      · dsimp only [u₀, embOdd] at h2; omega
      · dsimp only [u₀, embOdd] at h1; omega
      · dsimp only [u₀, embOdd] at h2; omega
      · dsimp only [u₀, embOdd] at h1 h2
        have h1' : t.1 = e'.1 := by omega
        have h2' : w.1 = e'.2 := by omega
        change T.toSimpleGraph.Adj t.1 w.1
        rw [h1', h2']; exact heT.2.2.2
      · dsimp only [u₀, embOdd] at h1 h2
        have h1' : t.1 = e'.2 := by omega
        have h2' : w.1 = e'.1 := by omega
        change T.toSimpleGraph.Adj t.1 w.1
        rw [h1', h2']; exact heT.2.2.2.symm
    · intro hadj
      have hne : t.1 ≠ w.1 := T.toSimpleGraph.ne_of_adj hadj
      have hmem : ordPair t.1 w.1 ∈ canonicalEdges T := (mem_canonicalEdges_iff T _).mpr
        ⟨by simp only [ordPair_def]; split_ifs <;> omega,
         by simp only [ordPair_def]; split_ifs; exacts [t.2, w.2],
         by simp only [ordPair_def]; split_ifs; exacts [w.2, t.2],
         by simp only [ordPair_def]; split_ifs; exacts [hadj, hadj.symm]⟩
      obtain ⟨⟨s, hs⟩, ⟨a₁, a₂, hse, hcol⟩, _⟩ :=
        quotientRainbow_unique_edge_of_color hspec hIso hRain (List.idxOf_lt_length_of_mem hmem)
      rw [quotientHost_hasEdgeColor_iff] at hcol
      rcases hcol with ⟨e', he', hidx', hcase⟩
      have heq : e' = ordPair t.1 w.1 := by
        have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem he')
        have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
        have g1' : (canonicalEdges T)[(canonicalEdges T).idxOf (ordPair t.1 w.1)]'
            (List.idxOf_lt_length_of_mem hmem) = e' := by simpa [hidx'.symm] using g1
        exact g1'.symm.trans g2
      subst heq
      have h1nc : (ordPair t.1 w.1).1 ∉ C := by
        simp only [ordPair_def]; split_ifs; exacts [ht, hw']
      have h2nc : (ordPair t.1 w.1).2 ∉ C := by
        simp only [ordPair_def]; split_ifs; exacts [hw', ht]
      have hs_adj : S.coe.Adj a₁ a₂ := by
        dsimp only at hse; rw [hse, SimpleGraph.mem_edgeSet] at hs; exact hs
      rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact absurd h1 h1nc
      · exact absurd h1 h1nc
      · exact absurd h2 h2nc
      · simp only [ordPair_def] at ha hb
        split_ifs at ha hb
        · have h1' : a₁ = u₀ := Subtype.ext (Subtype.ext ha)
          have h2' : a₂ = embOdd ⟨w, hw'⟩ := Subtype.ext (Subtype.ext hb)
          rwa [h1', h2'] at hs_adj
        · have h1' : a₁ = embOdd ⟨w, hw'⟩ := Subtype.ext (Subtype.ext ha)
          have h2' : a₂ = u₀ := Subtype.ext (Subtype.ext hb)
          rw [h1', h2'] at hs_adj; exact hs_adj.symm
      · simp only [ordPair_def] at ha hb
        split_ifs at ha hb
        · have h1' : a₁ = embOdd ⟨w, hw'⟩ := Subtype.ext (Subtype.ext ha)
          have h2' : a₂ = u₀ := Subtype.ext (Subtype.ext hb)
          rw [h1', h2'] at hs_adj; exact hs_adj.symm
        · have h1' : a₁ = u₀ := Subtype.ext (Subtype.ext ha)
          have h2' : a₂ = embOdd ⟨w, hw'⟩ := Subtype.ext (Subtype.ext hb)
          rwa [h1', h2'] at hs_adj
  -- Construct an explicit bijection `T.induced.neighborSet t → S.coe.neighborSet u₀`
  -- so `Fintype.card_congr` avoids any `Finset` / `Fintype` instance unification!
  let fwd : T.induced.neighborSet t → S.coe.neighborSet u₀ := fun w =>
    if hwnc : w.1.1 ∉ C then
      ⟨embOdd ⟨w.1, hwnc⟩, (hodd_adj w.1 hwnc).mpr w.2⟩
    else
      have hwC : w.1.1 ∈ C := not_not.mp hwnc
      have hsp := (rainbow_crossTarget_spec hspec hIso hRain t.2 ht hwC w.2).2
      ⟨⟨⟨2 * (rainbow_crossTarget hspec hIso hRain t.2 ht hwC w.2).1,
          hsp.choose_spec.choose⟩, S.edge_vert hsp.choose_spec.choose_spec.symm⟩, by
        have hu_pt : (⟨2 * t.1 + 1, hsp.choose⟩ : {z // z ∈ _}) = u₀.1 := Subtype.ext rfl
        have hadjS : S.Adj u₀.1 ⟨2 * (rainbow_crossTarget hspec hIso hRain t.2 ht hwC w.2).1,
            hsp.choose_spec.choose⟩ := by
          rw [← hu_pt]; exact hsp.choose_spec.choose_spec
        exact hadjS⟩
  have hfwd_inj : Function.Injective fwd := by
    intro a b hab
    have hval := congrArg (fun z : S.coe.neighborSet u₀ => z.1.1.1) hab
    dsimp only [fwd] at hval
    by_cases ha : a.1.1 ∉ C <;> by_cases hb : b.1.1 ∉ C
    · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hb)] at hval
      dsimp only [embOdd] at hval
      exact Subtype.ext (Subtype.ext (by omega))
    · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_right_of_eq_false (eq_false hb)] at hval
      dsimp only [embOdd] at hval; omega
    · rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_left_of_eq_true (eq_true hb)] at hval
      dsimp only [embOdd] at hval; omega
    · rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_right_of_eq_false (eq_false hb)] at hval
      dsimp only at hval
      have haC : a.1.1 ∈ C := not_not.mp ha
      have hbC : b.1.1 ∈ C := not_not.mp hb
      have hge : (rainbow_crossTarget hspec hIso hRain t.2 ht haC a.2).1 =
          (rainbow_crossTarget hspec hIso hRain t.2 ht hbC b.2).1 := by omega
      have hcol_a := (rainbow_crossTarget_spec hspec hIso hRain t.2 ht haC a.2).1
      have hcol_b := (rainbow_crossTarget_spec hspec hIso hRain t.2 ht hbC b.2).1
      have hcv : coreVal coreMap a.1.1 = coreVal coreMap b.1.1 := by
        rw [← hcol_a, ← hcol_b, hge]
      obtain ⟨ia, hia, ha_eq⟩ := List.getElem_of_mem (hcross_src t.1 a.1.1 t.2 ht haC a.2)
      obtain ⟨ib, hib, hb_eq⟩ := List.getElem_of_mem (hcross_src t.1 b.1.1 t.2 ht hbC b.2)
      have ha_get : a.1.1 = sources.getD ia 0 := by
        rw [List.getD_eq_getElem sources 0 hia]; exact ha_eq.symm
      have hb_get : b.1.1 = sources.getD ib 0 := by
        rw [List.getD_eq_getElem sources 0 hib]; exact hb_eq.symm
      rw [ha_get, hb_get, forkSource_coreVal hw hspec (by rw [← hw.hsrc_len]; exact hia),
        forkSource_coreVal hw hspec (by rw [← hw.hsrc_len]; exact hib)] at hcv
      have hi_eq := forkSourceColor_inj hcv
      exact Subtype.ext (Subtype.ext (by rw [ha_get, hb_get, hi_eq]))
  have hfwd_surj : Function.Surjective fwd := by
    intro ⟨u, hadj⟩
    rcases hS_vert_cases u with ⟨_, _, _⟩ | ⟨w, hwV, hwnc, hwu⟩
    · obtain ⟨e, _, hcol⟩ := quotientRainbow_edge_has_color hadj
      rw [quotientHost_hasEdgeColor_iff] at hcol
      rcases hcol with ⟨e', he', _, hcase⟩
      have heT := (mem_canonicalEdges_iff T e').mp he'
      have hpair : ∃ y ∈ T.vertices, y ∈ C ∧ T.toSimpleGraph.Adj t.1 y ∧
          ∃ g' ∈ x.host.vertices, lookupCol x.host x.colList g' = coreVal coreMap y ∧
            u.1.1 = 2 * g' := by
        rcases hcase with ⟨_, _, _, _, _, _, _, _, h1, _⟩ |
            ⟨h1c, _, g', hg'V, hg'col, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
            ⟨_, h2c, g', hg'V, hg'col, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
            ⟨_, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩
        · dsimp only [u₀] at h1; omega
        · dsimp only [u₀] at h1; omega
        · dsimp only [u₀] at h1
          have hte : t.1 = e'.2 := by omega
          exact ⟨e'.1, heT.2.1, h1c, hte ▸ heT.2.2.2.symm, g', hg'V, hg'col, h2⟩
        · dsimp only [u₀] at h1; omega
        · dsimp only [u₀] at h1
          have hte : t.1 = e'.1 := by omega
          exact ⟨e'.2, heT.2.2.1, h2c, hte ▸ heT.2.2.2, g', hg'V, hg'col, h2⟩
        · omega
        · omega
      rcases hpair with ⟨y, hyV, hyC, hty, g', hg'V, hg'col, hu_eq'⟩
      have huniq1 :=
        (quotientRainbow_unique_crossEdge hspec hIso hRain t.2 ht hyC hty).choose_spec.2
          ⟨g', hg'V⟩ ⟨hg'col, ⟨u₀.1.2, by rw [← hu_eq']; exact u.1.2, by
            have hu_pt : (⟨2 * g', by rw [← hu_eq']; exact u.1.2⟩ : {z // z ∈ _}) = u.1 :=
              Subtype.ext hu_eq'.symm
            rw [hu_pt]; exact hadj⟩⟩
      have huniq2 :=
        (quotientRainbow_unique_crossEdge hspec hIso hRain t.2 ht hyC hty).choose_spec.2
          (rainbow_crossTarget hspec hIso hRain t.2 ht hyC hty)
          (rainbow_crossTarget_spec hspec hIso hRain t.2 ht hyC hty)
      have hge : g' = (rainbow_crossTarget hspec hIso hRain t.2 ht hyC hty).1 :=
        congrArg Subtype.val (huniq1.trans huniq2.symm)
      refine ⟨⟨⟨y, hyV⟩, hty⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      dsimp only [fwd]
      rw [dite_eq_right_of_eq_false (eq_false (not_not.mpr hyC))]
      dsimp only; omega
    · have hu_eq : u = embOdd ⟨⟨w, hwV⟩, hwnc⟩ := Subtype.ext (Subtype.ext hwu)
      have htw : T.induced.Adj t ⟨w, hwV⟩ :=
        (hodd_adj ⟨w, hwV⟩ hwnc).mp (hu_eq ▸ hadj)
      refine ⟨⟨⟨w, hwV⟩, htw⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      dsimp only [fwd]
      rw [dite_eq_left_of_eq_true (eq_true hwnc)]
      dsimp only [embOdd]; omega
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  exact (Nat.card_congr (Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩)).symm

/-- **Exact Even-Source Count**: for ANY rainbow `T`-copy `S` in `quotientHost`, `S` has
EXACTLY `2 * (2 * k * (2 * k))` even vertices of degree `≥ 3`! -/
theorem fork_even_source_card {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S) :
    have : Fintype S.verts := by classical infer_instance
    have : S.coe.LocallyFinite := by classical infer_instance
    ((Finset.univ : Finset S.verts).filter
      (fun u => u.1.1 % 2 = 0 ∧ 3 ≤ S.coe.degree u)).card = 2 * (2 * k * (2 * k)) := by
  classical
  let coreMap := forkCoreMap k a b sources raysA raysB
  let C := coreVerts coreMap
  obtain ⟨e⟩ := hIso
  -- Total degree `≥ 3` vertices in `S` equals total degree `≥ 3` vertices in `T`.
  have htot : ((Finset.univ : Finset S.verts).filter (fun u => 3 ≤ S.coe.degree u)).card =
      ((Finset.univ : Finset {v // v ∈ T.vertices}).filter
        (fun v => 3 ≤ T.induced.degree v)).card := by
    refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
    · intro u hu
      have h1 := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hdeg := e.degree_eq u
      rw [hdeg]; exact h1
    · intro u₁ _ u₂ _ h; exact e.injective h
    · intro v hv
      have h1 := (Finset.mem_filter.mp hv).2
      refine ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply v⟩
      have hdeg := e.degree_eq (e.symm v)
      rw [e.apply_symm_apply] at hdeg
      rw [← hdeg]; exact h1
  -- Split `S` degree-`≥ 3` vertices into even and odd; split `T` into `C` and `∉ C`.
  have hS_sp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset S.verts).filter (fun u => 3 ≤ S.coe.degree u))
    (p := fun u : S.verts => u.1.1 % 2 = 0)
  have hT_sp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset {v // v ∈ T.vertices}).filter (fun v => 3 ≤ T.induced.degree v))
    (p := fun v : {v // v ∈ T.vertices} => v.1 ∈ C)
  -- Odd `S` sources biject with non-core `T` sources via `u.1.1 = 2 * t.1 + 1`.
  have hodd_src : (((Finset.univ : Finset S.verts).filter (fun u => 3 ≤ S.coe.degree u)).filter
      (fun u => ¬u.1.1 % 2 = 0)).card =
      (((Finset.univ : Finset {v // v ∈ T.vertices}).filter (fun v => 3 ≤
        T.induced.degree v)).filter
        (fun v => v.1 ∉ C)).card := by
    have hS_vert_cases : ∀ u : S.verts, (∃ g ∈ x.host.vertices, u.1.1 = 2 * g) ∨
        ∃ w ∈ T.vertices, w ∉ C ∧ u.1.1 = 2 * w + 1 := fun u =>
      (quotientHost_mem_vertices_iff u.1.1).mp u.1.2
    have hmem_of_odd : ∀ u : S.verts, u.1.1 % 2 = 1 →
        ∃ t : {v // v ∈ T.vertices}, t.1 ∉ C ∧ u.1.1 = 2 * t.1 + 1 := fun u hodd => by
      rcases hS_vert_cases u with ⟨g, _, hg⟩ | ⟨w, hwV, hwnc, hwu⟩
      · omega
      · exact ⟨⟨w, hwV⟩, hwnc, hwu⟩
    refine Finset.card_bij
      (fun u hu =>
        (hmem_of_odd u (by have := (Finset.mem_filter.mp hu).2; omega)).choose)
      (fun u hu => by
        have huf := Finset.mem_filter.mp hu
        have huf1 := Finset.mem_filter.mp huf.1
        have hsp := (hmem_of_odd u (by omega)).choose_spec
        set t := (hmem_of_odd u (by omega)).choose
        have huS : ⟨2 * t.1 + 1, (quotientHost_mem_vertices_iff (2 * t.1 + 1)).mpr
            (Or.inr ⟨t.1, t.2, hsp.1, rfl⟩)⟩ ∈ S.verts := by
          have : (⟨2 * t.1 + 1, (quotientHost_mem_vertices_iff (2 * t.1 + 1)).mpr
              (Or.inr ⟨t.1, t.2, hsp.1, rfl⟩)⟩ : {z // z ∈ _}) = u.1 := Subtype.ext hsp.2.symm
          rw [this]; exact u.2
        have hdeg := fork_nonCore_deg_eq hT hw hspec hcross_src ⟨e⟩ hRain hsp.1 huS
        have hu_eq : (⟨⟨2 * t.1 + 1, _⟩, huS⟩ : S.verts) = u :=
          Subtype.ext (Subtype.ext hsp.2.symm)
        rw [hu_eq] at hdeg
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [← hdeg]; exact huf1.2⟩, hsp.1⟩)
      (fun u₁ hu₁ u₂ hu₂ heq => by
        have h1 := (hmem_of_odd u₁ (by have := (Finset.mem_filter.mp hu₁).2; omega)).choose_spec.2
        have h2 := (hmem_of_odd u₂ (by have := (Finset.mem_filter.mp hu₂).2; omega)).choose_spec.2
        exact Subtype.ext (Subtype.ext (by rw [h1, h2, heq])))
      (fun t ht => by
        have htf := Finset.mem_filter.mp ht
        have htf1 := Finset.mem_filter.mp htf.1
        have hdeg3 : 3 ≤ T.induced.degree t := htf1.2
        have hne_deg : ∃ y ∈ T.vertices, T.toSimpleGraph.Adj t.1 y := by
          have hpos : 0 < (T.induced.neighborFinset t).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
          exact ⟨y.1, y.2, (T.induced.mem_neighborFinset _ _).mp hy⟩
        rcases hne_deg with ⟨y, hyV, hty⟩
        have huS : ⟨2 * t.1 + 1, (quotientHost_mem_vertices_iff (2 * t.1 + 1)).mpr
            (Or.inr ⟨t.1, t.2, htf.2, rfl⟩)⟩ ∈ S.verts := by
          by_cases hyC : y ∈ C
          · have hct := (rainbow_crossTarget_spec hspec ⟨e⟩ hRain t.2 htf.2 hyC hty).2
            exact S.edge_vert hct.choose_spec.choose_spec
          · have hne : t.1 ≠ y := T.toSimpleGraph.ne_of_adj hty
            have hmem : ordPair t.1 y ∈ canonicalEdges T := (mem_canonicalEdges_iff T _).mpr
              ⟨by simp only [ordPair_def]; split_ifs <;> omega,
               by simp only [ordPair_def]; split_ifs; exacts [t.2, hyV],
               by simp only [ordPair_def]; split_ifs; exacts [hyV, t.2],
               by simp only [ordPair_def]; split_ifs; exacts [hty, hty.symm]⟩
            obtain ⟨⟨s, _⟩, ⟨a₁, a₂, _, hcol⟩, _⟩ :=
              quotientRainbow_unique_edge_of_color hspec ⟨e⟩ hRain
                (List.idxOf_lt_length_of_mem hmem)
            rw [quotientHost_hasEdgeColor_iff] at hcol
            rcases hcol with ⟨e', he', hidx', hcase⟩
            have heq : e' = ordPair t.1 y := by
              have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem he')
              have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
              have g1' : (canonicalEdges T)[(canonicalEdges T).idxOf (ordPair t.1 y)]'
                  (List.idxOf_lt_length_of_mem hmem) = e' := by simpa [hidx'.symm] using g1
              exact g1'.symm.trans g2
            subst heq
            have h1nc : (ordPair t.1 y).1 ∉ C := by
              simp only [ordPair_def]; split_ifs; exacts [htf.2, hyC]
            have h2nc : (ordPair t.1 y).2 ∉ C := by
              simp only [ordPair_def]; split_ifs; exacts [hyC, htf.2]
            rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
            · exact absurd h1 h1nc
            · exact absurd h1 h1nc
            · exact absurd h2 h2nc
            · simp only [ordPair_def] at ha hb; split_ifs at ha hb
              · convert a₁.2 using 1; exact Subtype.ext ha.symm
              · convert a₂.2 using 1; exact Subtype.ext hb.symm
            · simp only [ordPair_def] at ha hb; split_ifs at ha hb
              · convert a₂.2 using 1; exact Subtype.ext hb.symm
              · convert a₁.2 using 1; exact Subtype.ext ha.symm
        let u : S.verts := ⟨⟨2 * t.1 + 1, (quotientHost_mem_vertices_iff (2 * t.1 + 1)).mpr
          (Or.inr ⟨t.1, t.2, htf.2, rfl⟩)⟩, huS⟩
        have hdeg := fork_nonCore_deg_eq hT hw hspec hcross_src ⟨e⟩ hRain htf.2 huS
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hdeg]; exact hdeg3⟩, by dsimp only [u]; omega⟩, ?_⟩
        have hsp := (hmem_of_odd u (by dsimp only [u]; omega)).choose_spec.2
        dsimp only [u] at hsp
        exact Subtype.ext (by omega))
  -- Core `T` sources are exactly `sources`, of cardinality `2 * (2 * k * (2 * k))`!
  have hcore_src : (((Finset.univ : Finset {v // v ∈ T.vertices}).filter
      (fun v => 3 ≤ T.induced.degree v)).filter (fun v => v.1 ∈ C)).card =
      2 * (2 * k * (2 * k)) := by
    have himg : (((Finset.univ : Finset {v // v ∈ T.vertices}).filter
        (fun v => 3 ≤ T.induced.degree v)).filter (fun v => v.1 ∈ C)).image Subtype.val =
        sources.toFinset := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨v, ⟨hdeg, hvC⟩, rfl⟩
        exact (forkCoreVerts_deg_ge3_iff hT hw hvC).mp hdeg
      · intro hzS
        obtain ⟨idx, hidx, hze⟩ := List.getElem_of_mem hzS
        have hzC : z ∈ C := by
          rw [← hze, ← List.getD_eq_getElem sources 0 hidx]
          exact forkSource_mem_C hw (by rw [← hw.hsrc_len]; exact hidx)
        exact ⟨⟨z, hw.hsrc_mem z hzS⟩, ⟨(forkCoreVerts_deg_ge3_iff hT hw hzC).mpr hzS, hzC⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
      List.toFinset_card_of_nodup hw.hsrc_nodup, hw.hsrc_len]
  have heq_f : ((Finset.univ : Finset S.verts).filter
      (fun u => u.1.1 % 2 = 0 ∧ 3 ≤ S.coe.degree u)) =
      ((Finset.univ : Finset S.verts).filter (fun u => 3 ≤ S.coe.degree u)).filter
        (fun u => u.1.1 % 2 = 0) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  dsimp only
  convert (show ((Finset.univ : Finset S.verts).filter
      (fun u => u.1.1 % 2 = 0 ∧ 3 ≤ S.coe.degree u)).card = 2 * (2 * k * (2 * k)) by
    rw [heq_f]; omega)

end ForkBasicGeom

/-! ### 4. Soundness and Completeness of `findCaseFork` -/

section ForkFinderCorrectness

theorem findCaseFork_sound {T : Graph} (hT : T.induced.IsTree) {k : ℕ}
    {cert : GridMinorCert} {coreMap : List (ℕ × ℕ)}
    (hfind : findCaseFork k T = some (cert, coreMap)) :
    ∃ a b sources raysA raysB,
      ForkWitness T k a b sources raysA raysB ∧
      cert = forkQCert k a b ∧
      coreMap = forkCoreMap k a b sources raysA raysB := by
  classical
  simp only [findCaseFork_def] at hfind
  split_ifs at hfind with hk2
  have hk : 2 ≤ k := by omega
  obtain ⟨_, a0, _, _, hfind2, _⟩ := List.findSome?_eq_some_iff.mp hfind
  obtain ⟨_, d0, _, _, htry, _⟩ := List.findSome?_eq_some_iff.mp hfind2
  set a := a0 + 1
  set b := a + d0
  simp only [tryCaseForkAB_def] at htry
  split_ifs at htry with hlen
  simp only [Option.some.injEq, Prod.mk.injEq] at htry
  rcases htry with ⟨rfl, rfl⟩
  set N := 2 * k * (2 * k)
  set cands := (graphVerts T).filter fun s => isABForkBool T a b s
  set sorted := sortDescBy (deglBool T) cands
  set sources := sorted.take (2 * N)
  set raysA := sources.map (pickForkRayA T a)
  set raysB := sources.map (pickForkRayB T a b)
  have hperm : sorted.Perm cands := sortDescBy_perm (deglBool T) cands
  have hsorted_nd : sorted.Nodup := hperm.nodup_iff.mpr ((graphVerts_nodup T).filter _)
  have hsrc_len : sources.length = 2 * N := by simp [sources, Nat.min_eq_left hlen]
  have hsrc_sub : ∀ s ∈ sources, s ∈ cands := fun s hs =>
    hperm.subset (List.mem_of_mem_take hs)
  have hsrc_mem : ∀ s ∈ sources, s ∈ T.vertices := fun s hs =>
    (mem_graphVerts_iff T s).mp (List.mem_filter.mp (hsrc_sub s hs)).1
  have hsrc_fork : ∀ s (hs : s ∈ sources),
      have : T.induced.LocallyFinite := by classical infer_instance
      IsABFork T.induced a b ⟨s, hsrc_mem s hs⟩ := fun s hs =>
    (isABForkBool_eq_true_iff hT (hsrc_mem s hs)).mp (List.mem_filter.mp (hsrc_sub s hs)).2
  have hpickA : ∀ s (hs : s ∈ sources),
      ∃ w ∈ treeNbrs T s, rayEndLen T s w = some (pickForkRayA T a s) ∧
        (pickForkRayA T a s).length = a + 1 := by
    intro s hs
    have hfk := hsrc_fork s hs
    have hdeg_pos : 0 < degla T.induced ⟨s, hsrc_mem s hs⟩ a := by
      rcases hfk.2.2.2.2 with ⟨_, h1, _⟩ | ⟨_, h1⟩ <;> omega
    simp only [degla_def, rayNbrsLen_def] at hdeg_pos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg_pos
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨p, hp_rel, hp_len⟩ := rayEndLen_of_isRayNbrLen hT (hsrc_mem s hs) w.2 hw.2
    let fl := (treeNbrs T s).filterMap fun w' =>
      match rayEndLen T s w' with
      | some p' => if p'.length = a + 1 then some p' else none
      | none => none
    have hp_mem : p ∈ fl := List.mem_filterMap.mpr
      ⟨w.1, (mem_treeNbrs_iff T s w.1).mpr ⟨w.2, hw.1⟩,
        by rw [hp_rel]; simp only [hp_len, ↓reduceIte]⟩
    have hfl_pos : 0 < fl.length := List.length_pos_of_mem hp_mem
    have h0_mem : pickForkRayA T a s ∈ fl := by
      simp only [pickForkRayA_def]
      change fl.getD 0 [] ∈ fl
      rw [List.getD_eq_getElem fl [] hfl_pos]
      exact List.getElem_mem hfl_pos
    obtain ⟨w₀, hw₀, hfm⟩ := List.mem_filterMap.mp h0_mem
    cases hr : rayEndLen T s w₀ with
    | none => rw [hr] at hfm; cases hfm
    | some p₀ =>
      rw [hr] at hfm; dsimp only at hfm
      split_ifs at hfm with hl₀
      simp only [Option.some.injEq] at hfm
      subst hfm; exact ⟨w₀, hw₀, hr, hl₀⟩
  have hpickB : ∀ s (hs : s ∈ sources),
      ∃ w ∈ treeNbrs T s, rayEndLen T s w = some (pickForkRayB T a b s) ∧
        (pickForkRayB T a b s).length = b + 1 ∧ pickForkRayB T a b s ≠ pickForkRayA T a s := by
    intro s hs
    have hfk := hsrc_fork s hs
    obtain ⟨wA, hwA, hrA, hlA⟩ := hpickA s hs
    have hex_w : ∃ w ∈ treeNbrs T s, ∃ p, rayEndLen T s w = some p ∧
        p.length = b + 1 ∧ p ≠ pickForkRayA T a s := by
      by_cases hab' : a = b
      · rw [← hab'] at hfk ⊢
        have hgt1 : 1 < degla T.induced ⟨s, hsrc_mem s hs⟩ a := by
          rcases hfk.2.2.2.2 with ⟨hne, _⟩ | ⟨_, h1⟩
          · exact absurd rfl hne
          · exact h1
        simp only [degla_def, rayNbrsLen_def] at hgt1
        obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp hgt1
        have hne_one : u₁.1 ≠ wA ∨ u₂.1 ≠ wA := by
          by_contra h; push Not at h; exact hne12 (Subtype.ext (h.1.trans h.2.symm))
        have hgo : ∀ u, u ∈ (T.induced.neighborFinset ⟨s, hsrc_mem s hs⟩).filter
            (fun w => IsRayNbrLen T.induced ⟨s, hsrc_mem s hs⟩ w a) → u.1 ≠ wA →
            ∃ w ∈ treeNbrs T s, ∃ p, rayEndLen T s w = some p ∧
              p.length = a + 1 ∧ p ≠ pickForkRayA T a s := by
          intro u hu hneU
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
          obtain ⟨p, hp_rel, hp_len⟩ := rayEndLen_of_isRayNbrLen hT (hsrc_mem s hs) u.2 hu.2
          refine ⟨u.1, (mem_treeNbrs_iff T s u.1).mpr ⟨u.2, hu.1⟩, p, hp_rel, hp_len, fun heq => ?_⟩
          have hp1 := (rayEndLen_eq_some_props hT (hsrc_mem s hs) u.2 hp_rel).2.2.2.2.2.1
          have hA1 := (rayEndLen_eq_some_props hT (hsrc_mem s hs)
            ((mem_treeNbrs_iff T s wA).mp hwA).1 hrA).2.2.2.2.2.1
          rw [heq] at hp1
          exact hneU (Option.some.inj (hp1.symm.trans hA1))
        rcases hne_one with h1 | h2
        · exact hgo u₁ hu₁ h1
        · exact hgo u₂ hu₂ h2
      · have hposB : 0 < degla T.induced ⟨s, hsrc_mem s hs⟩ b := by
          rcases hfk.2.2.2.2 with ⟨_, _, h2⟩ | ⟨heq, _⟩
          · exact h2
          · exact absurd heq hab'
        simp only [degla_def, rayNbrsLen_def] at hposB
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hposB
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
        obtain ⟨p, hp_rel, hp_len⟩ := rayEndLen_of_isRayNbrLen hT (hsrc_mem s hs) w.2 hw.2
        refine ⟨w.1, (mem_treeNbrs_iff T s w.1).mpr ⟨w.2, hw.1⟩, p, hp_rel, hp_len, fun heq => ?_⟩
        rw [heq, hlA] at hp_len; exact hab' (by omega)
    rcases hex_w with ⟨w, hwn, p, hp_rel, hp_len, hp_ne⟩
    let fl := (treeNbrs T s).filterMap fun w' =>
      match rayEndLen T s w' with
      | some p' => if p'.length = b + 1 && !decide (p' = pickForkRayA T a s) then some p' else none
      | none => none
    have hp_mem : p ∈ fl := List.mem_filterMap.mpr ⟨w, hwn, by rw [hp_rel]; simp [hp_len, hp_ne]⟩
    have hfl_pos : 0 < fl.length := List.length_pos_of_mem hp_mem
    have h0_mem : pickForkRayB T a b s ∈ fl := by
      simp only [pickForkRayB_def]
      change fl.getD 0 [] ∈ fl
      rw [List.getD_eq_getElem fl [] hfl_pos]
      exact List.getElem_mem hfl_pos
    obtain ⟨w₀, hw₀, hfm⟩ := List.mem_filterMap.mp h0_mem
    cases hr : rayEndLen T s w₀ with
    | none => rw [hr] at hfm; cases hfm
    | some p₀ =>
      rw [hr] at hfm; dsimp only at hfm
      split_ifs at hfm with hcnd
      simp only [Option.some.injEq] at hfm
      subst hfm
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hcnd
      exact ⟨w₀, hw₀, hr, hcnd.1, hcnd.2⟩
  refine ⟨a, b, sources, raysA, raysB, ⟨hk, by omega, by omega, hsrc_len,
    hsorted_nd.sublist (List.take_sublist _ _), hsrc_mem, hsrc_fork,
    (sortDescBy_pairwise (deglBool T) cands).sublist (List.take_sublist _ _),
    by simp [raysA, hsrc_len, N], by simp [raysB, hsrc_len, N], ?_, ?_⟩, rfl, rfl⟩
  · intro idx hidx
    have hgetS : sources.getD idx 0 = sources[idx]'(by omega) :=
      List.getD_eq_getElem sources 0 (by omega)
    have hgetA : raysA.getD idx [] = pickForkRayA T a (sources[idx]'(by omega)) := by
      dsimp only [raysA]
      rw [List.getD_eq_getElem _ [] (by simp [hsrc_len]; omega), List.getElem_map]
    rw [hgetS, hgetA]
    exact hpickA _ (List.getElem_mem _)
  · intro idx hidx
    have hgetS : sources.getD idx 0 = sources[idx]'(by omega) :=
      List.getD_eq_getElem sources 0 (by omega)
    have hgetA : raysA.getD idx [] = pickForkRayA T a (sources[idx]'(by omega)) := by
      dsimp only [raysA]
      rw [List.getD_eq_getElem _ [] (by simp [hsrc_len]; omega), List.getElem_map]
    have hgetB : raysB.getD idx [] = pickForkRayB T a b (sources[idx]'(by omega)) := by
      dsimp only [raysB]
      rw [List.getD_eq_getElem _ [] (by simp [hsrc_len]; omega), List.getElem_map]
    rw [hgetS, hgetA, hgetB]
    exact hpickB _ (List.getElem_mem _)

theorem findCaseFork_complete {T : Graph} (hT : T.induced.IsTree) {k a b : ℕ}
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hfork : have : T.induced.LocallyFinite := by classical infer_instance
      HasForkNumGe T.induced a b (2 * (2 * k * (2 * k)))) :
    (findCaseFork k T).isSome = true := by
  classical
  set a' := min a b
  set b' := max a b
  have ha' : 1 ≤ a' := le_min ha hb
  have hab' : a' ≤ b' := min_le_max
  rcases hfork with ⟨S, hScard, hSfork, _⟩
  have hSfork' : ∀ s ∈ S, IsABFork T.induced a' b' s := by
    intro s hs
    have h := hSfork s hs
    refine ⟨ha', le_trans ha' hab', h.2.2.1, h.2.2.2.1, ?_⟩
    rcases le_total a b with hle | hle
    · have hae : a' = a := min_eq_left hle
      have hbe : b' = b := max_eq_right hle
      rw [hae, hbe]; exact h.2.2.2.2
    · have hae : a' = b := min_eq_right hle
      have hbe : b' = a := max_eq_left hle
      rw [hae, hbe]
      rcases h.2.2.2.2 with ⟨hne, h1, h2⟩ | ⟨heq, h1⟩
      · exact Or.inl ⟨hne.symm, h2, h1⟩
      · exact Or.inr ⟨heq.symm, by rwa [← heq]⟩
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by nlinarith)
  rcases hS_ne with ⟨s₀, hs₀⟩
  have hb'_lt : b' < (graphVerts T).length := by
    have hfk := hSfork' s₀ hs₀
    have hposB : 0 < degla T.induced s₀ b' := by
      rcases hfk.2.2.2.2 with ⟨_, _, h2⟩ | ⟨heq, h1⟩
      · exact h2
      · rw [← heq]; omega
    simp only [degla_def, rayNbrsLen_def] at hposB
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hposB
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨p, hp_rel, hp_len⟩ := rayEndLen_of_isRayNbrLen hT s₀.2 w.2 hw.2
    have hp := rayEndLen_eq_some_props hT s₀.2 w.2 hp_rel
    have hsub : p.toFinset ⊆ (graphVerts T).toFinset := fun x hx =>
      List.mem_toFinset.mpr ((mem_graphVerts_iff T x).mpr (hp.2.2.2.1 x (List.mem_toFinset.mp hx)))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hp.2.2.1, List.toFinset_card_of_nodup (graphVerts_nodup T),
      hp_len] at hcard
    omega
  have htry_some : (tryCaseForkAB k T a' b').isSome = true := by
    simp only [tryCaseForkAB_def]
    set cands := (graphVerts T).filter fun s => isABForkBool T a' b' s
    set sorted := sortDescBy (deglBool T) cands
    have hlen_eq : sorted.length = cands.length := (sortDescBy_perm (deglBool T) cands).length_eq
    have hge : 2 * (2 * k * (2 * k)) ≤ cands.length := by
      rw [← List.toFinset_card_of_nodup ((graphVerts_nodup T).filter _)]
      have hcard_map : S.card = (S.image Subtype.val).card :=
        (Finset.card_image_of_injective S Subtype.val_injective).symm
      rw [hcard_map] at hScard
      refine le_trans hScard (Finset.card_le_card fun v hv => ?_)
      rw [Finset.mem_image] at hv
      rcases hv with ⟨s, hs, rfl⟩
      rw [List.mem_toFinset, List.mem_filter, mem_graphVerts_iff]
      exact ⟨s.2, (isABForkBool_eq_true_iff hT s.2).mpr (hSfork' s hs)⟩
    have hge' : 2 * (2 * k * (2 * k)) ≤ sorted.length := by omega
    simp only [hge', ↓reduceIte, Option.isSome_some]
  simp only [findCaseFork_def]
  simp only [show ¬k < 2 by omega, ↓reduceIte, Option.isSome_iff_exists]
  cases hres : (List.range (graphVerts T).length).findSome? (fun a0 =>
      (List.range ((graphVerts T).length - a0)).findSome? fun d0 =>
        tryCaseForkAB k T (a0 + 1) (a0 + 1 + d0)) with
  | some val => exact ⟨val, rfl⟩
  | none =>
    exfalso
    have h1 := List.findSome?_eq_none_iff.mp hres (a' - 1) (List.mem_range.mpr (by omega))
    have h2 := List.findSome?_eq_none_iff.mp h1 (b' - a') (List.mem_range.mpr (by omega))
    have hae : a' - 1 + 1 = a' := by omega
    have hbe : a' + (b' - a') = b' := by omega
    rw [hae, hbe] at h2
    rw [h2] at htry_some
    cases htry_some

end ForkFinderCorrectness

end Papers.arxiv_2301_01696
