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

public import Papers.arxiv_2301_01696.TreeCaseForkTools

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.3 (`TreeCaseForkExt`): External `2`-Paths, `lem:anotherlongRays` & `lem:longRays`

This module defines `IsExternalS` (`def:hi`) and proves the unified external `2`-path step
`fork_external_step`, `lem_anotherlongRays`, and `lem_longRays` (`arXiv:2301.01696`,
Section 4.3, `main.tex:1729-1809`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 2. External `2`-Paths (`def:hi`), Unified Step, `lem:anotherlongRays` & `lem:longRays` -/

section ForkExternal

/-- **Definition `def:hi`** (`arXiv:2301.01696`, Section 4.3, `main.tex:1729`):
a walk `p` in `S` is **external** if every internal vertex is ODD (`∉ V(G)`) and no edge of `p`
has both endpoints EVEN (i.e., `p` contains no edge of `G`). -/
@[expose]
def IsExternalS {T : Graph} {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    {u v : S.verts} (p : S.coe.Walk u v) : Prop :=
  (∀ i, 0 < i → i < p.length → (p.getVert i).1.1 % 2 = 1) ∧
  (∀ i, i < p.length → (p.getVert i).1.1 % 2 = 1 ∨ (p.getVert (i + 1)).1.1 % 2 = 1)

/-- Transfer `SimpleGraph.IsTree` along a graph isomorphism. -/
theorem iso_isTree {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : H.IsTree) : G.IsTree := by
  have : Nonempty V := ⟨e.symm hH.1.nonempty.some⟩
  refine ⟨SimpleGraph.Connected.mk fun u v => ?_, fun u c hc => ?_⟩
  · obtain ⟨p⟩ := hH.1 (e u) (e v)
    exact ⟨(p.map e.symm.toHom).copy (by simp) (by simp)⟩
  · exact hH.isAcyclic (c.map e.toHom) (hc.map e.injective)

theorem IsExternalS.reverse {T : Graph} {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    {u v : S.verts} {p : S.coe.Walk u v} (h : IsExternalS p) : IsExternalS p.reverse := by
  refine ⟨fun i hi1 hi2 => ?_, fun i hi => ?_⟩
  · rw [SimpleGraph.Walk.length_reverse] at hi2
    rw [SimpleGraph.Walk.getVert_reverse p i]
    exact h.1 (p.length - i) (by omega) (by omega)
  · rw [SimpleGraph.Walk.length_reverse] at hi
    rw [SimpleGraph.Walk.getVert_reverse p i, SimpleGraph.Walk.getVert_reverse p (i + 1)]
    have h2 := h.2 (p.length - (i + 1)) (by omega)
    rw [show p.length - (i + 1) + 1 = p.length - i by omega] at h2
    exact h2.symm

/-- The finset of chosen ray leaves in `T` (from `raysA` and `raysB`) of a given length `t`. -/
@[expose]
def forkChosenLeaves {T : Graph} {k a b : ℕ} {sources : List ℕ}
    {raysA raysB : List (List ℕ)} (_hw : ForkWitness T k a b sources raysA raysB)
    (t : ℕ) : Finset {v // v ∈ T.vertices} :=
  Finset.univ.filter fun ℓ =>
    (t = a ∧ ∃ idx < 2 * (2 * k * (2 * k)), ℓ.1 = (raysA.getD idx []).getD a 0) ∨
    (t = b ∧ ∃ idx < 2 * (2 * k * (2 * k)), ℓ.1 = (raysB.getD idx []).getD b 0)

theorem forkChosenLeaves_def {T : Graph} {k a b : ℕ} {sources : List ℕ}
    {raysA raysB : List (List ℕ)} (hw : ForkWitness T k a b sources raysA raysB) (t : ℕ) :
    forkChosenLeaves hw t =
      Finset.univ.filter (fun ℓ =>
        (t = a ∧ ∃ idx < 2 * (2 * k * (2 * k)), ℓ.1 = (raysA.getD idx []).getD a 0) ∨
        (t = b ∧ ∃ idx < 2 * (2 * k * (2 * k)), ℓ.1 = (raysB.getD idx []).getD b 0)) := rfl

/-- Any ray of `T` whose leaf is NOT in `forkChosenLeaves hw t` lies completely outside `C`
on all indices `≥ 1`! -/
theorem fork_nonChosen_ray_tail_not_C {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (_hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {s ℓ : {v // v ∈ T.vertices}} {t : ℕ} {p : T.induced.Walk s ℓ}
    (hr : have : T.induced.LocallyFinite := (by classical infer_instance)
      IsRay T.induced t p)
    (hnot : ℓ ∉ forkChosenLeaves hw t) :
    ∀ i, 1 ≤ i → i ≤ p.length →
      (p.getVert i).1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB) := by
  classical
  let C := coreVerts (forkCoreMap k a b sources raysA raysB)
  have hlen : p.length = t := hr.1.2.1
  have ht1 : 1 ≤ t := hr.1.2.2.1
  have hdeg_le2 : ∀ i, 1 ≤ i → i ≤ p.length → T.induced.degree (p.getVert i) ≤ 2 := by
    intro i hi1 hi2
    by_cases hL : i = p.length
    · subst hL; rw [p.getVert_length]; have := hr.2.2; omega
    · have := hr.1.2.2.2.2.2 i (by omega) (by omega); omega
  -- First prove: if `p.getVert i ∈ C` for some `1 ≤ i ≤ p.length`, then `p.getVert i` is on one of
  -- the designated rays `raysA[idx]` or `raysB[idx]`, hence `p` coincides with that designated ray,
  -- contradicting `hnot`!
  intro i hi1 hi2 hiC
  have hnot_src : (p.getVert i).1 ∉ sources := by
    intro hm
    have hf := hw.hsrc_fork _ hm
    have h3 : 3 ≤ T.induced.degree (p.getVert i) := hf.2.2.1
    have h2 := hdeg_le2 i hi1 hi2
    omega
  -- Helper: if `p.getVert i = r[j]` (`1 ≤ j < r.length`) for a `rayEndLen` ray `r` of length `len +
  -- 1`,
  -- then `p` is the SAME ray as `r`, so `t = len` and `ℓ.1 = r.getD len 0`!
  have hsame_ray : ∀ (idx : ℕ) (hidx : idx < 2 * (2 * k * (2 * k))) (r : List ℕ) (len : ℕ)
      (w₀ : ℕ) (hw₀ : w₀ ∈ treeNbrs T (sources.getD idx 0))
      (hr' : rayEndLen T (sources.getD idx 0) w₀ = some r) (hrlen : r.length = len + 1)
      (j : ℕ) (hj : j < len), (p.getVert i).1 = r.getD (j + 1) 0 →
      t = len ∧ ℓ.1 = r.getD len 0 := by
    intro idx hidx r len w₀ hw₀ hr' hrlen j hj heq
    have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
    have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw hidx) hw₀V hr'
    rcases hpr.1.2 with ⟨ℓr, qr, hqr, hqr1⟩
    have hlen_qr : qr.length = len := by rw [hqr.1.2.1]; omega
    -- Walk `qr` visits `r[0], ..., r[len]`: specifically `r.getD (j + 1) 0` lies in `qr.support`
    -- (and `ℓr.1 = r.getD len 0`)!
    have hqr_get' : ∀ m (hm : m ≤ len), (qr.getVert m).1 = r[m]'(by omega) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro hm
        match m with
        | 0 =>
          rw [qr.getVert_zero]
          have h0 := hpr.2.2.2.2.1
          rw [List.getElem?_eq_getElem (by omega)] at h0
          exact (Option.some.inj h0).symm
        | 1 =>
          rw [hqr1]
          have h1 := hpr.2.2.2.2.2.1
          rw [List.getElem?_eq_getElem (by omega)] at h1
          exact (Option.some.inj h1).symm
        | m' + 2 =>
          have hcur := ihm (m' + 1) (by omega) (by omega)
          have hprv := ihm m' (by omega) (by omega)
          have hadj : T.toSimpleGraph.Adj (r[m' + 1]'(by omega)) (qr.getVert (m' + 2)).1 := by
            rw [← hcur]; exact qr.adj_getVert_succ (by omega)
          have hcases := rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw hidx) hw₀V hr'
            (t := m' + 1) (by omega) (by omega) (qr.getVert (m' + 2)).2 hadj
          rcases hcases with hback | ⟨_, hfwd⟩
          · exfalso
            have hne : qr.getVert m' ≠ qr.getVert (m' + 2) := fun h => by
              rw [SimpleGraph.Walk.getVert_eq_support_getElem qr (by omega),
                SimpleGraph.Walk.getVert_eq_support_getElem qr (by omega)] at h
              have := hqr.1.1.support_nodup.getElem_inj_iff.mp h; omega
            exact hne (Subtype.ext (hprv.trans hback.symm))
          · exact hfwd
    -- Now `p.getVert i = qr.getVert (j + 1)`!
    have hpt_eq : p.getVert i = qr.getVert (j + 1) := Subtype.ext (by
      rw [heq, hqr_get' (j + 1) (by omega), List.getD_eq_getElem r 0 (by omega)])
    -- Both `p` and `qr` are rays sharing `p.getVert i = qr.getVert (j + 1)`.
    -- If `j + 1 = len`, then `p.getVert i = ℓr` has degree `1`, so `i = p.length` and `ℓ = ℓr`!
    -- If `j + 1 < len`, then `deg (p.getVert i) = 2`! Wait: from `p.getVert i`, both `p` and `qr`
    -- go to a leaf in one direction (degree-1 end) and a source in the other direction (degree ≥
    -- 3)!
    -- Even simpler: by `tree_ray_unique_of_leaf` we only need `ℓ = ℓr`!
    -- Walk in `T`: `p.getVert i` is in `hT.sector s (p.getVert 1)` (degree ≤ 2) AND in
    -- `hT.sector ⟨sources.getD idx 0, _⟩ ⟨w₀, hw₀V⟩` (degree ≤ 2).
    -- Since `qr` is a ray, the UNIQUE leaf in `hT.sector ⟨sources.getD idx 0, _⟩ ⟨w₀, hw₀V⟩` is
    -- `ℓr`,
    -- and every vertex of `p` after `s` stays in that sector!
    have hℓ_eq : ℓ = ℓr := by
      -- `qr.getVert (j + 1)` has degree `≤ 2`. Case split: is `p.getVert i` a leaf (`deg = 1`)?
      by_cases hleaf : T.induced.degree (p.getVert i) = 1
      · have hiL : i = p.length := by
          by_contra h; have := hr.1.2.2.2.2.2 i (by omega) (by omega); omega
        have hjL : j + 1 = qr.length := by
          by_contra h
          have := hqr.1.2.2.2.2.2 (j + 1) (by omega) (by omega)
          rw [← hpt_eq] at this; omega
        rw [← p.getVert_length, ← hiL, hpt_eq, hjL, qr.getVert_length]
      · -- `deg (p.getVert i) = 2`: both `i < p.length` and `j + 1 < qr.length`!
        have hiL : i < p.length := by
          by_contra h; have h1 : i = p.length := by omega
          subst h1; rw [p.getVert_length] at hleaf; exact hleaf hr.2.2
        have hjL : j + 1 < qr.length := by
          by_contra h; have h1 : j + 1 = qr.length := by omega
          rw [hpt_eq, h1, qr.getVert_length] at hleaf; exact hleaf hqr.2.2
        -- The two neighbours of `p.getVert i` are `{p[i-1], p[i+1]} = {qr[j], qr[j+2]}`.
        -- Walking from `p.getVert i` along `p` forward reaches leaf `ℓ` (`deg = 1`), and walking
        -- backward reaches source `s` (`deg ≥ 3`); along `qr`, forward reaches leaf `ℓr` (`deg =
        -- 1`)
        -- and backward reaches source `sources[idx]` (`deg ≥ 3`).
        -- By `tree_twoPath_len_eq_of_common_deg2`, `p.length = qr.length`, AND matching directions
        -- forces the leaf-side direction of `p` to equal the leaf-side direction of `qr`!
        -- Prove directly: walk forward from `u = p[i] = qr[j+1]` with matching next step `v`:
        have hstep_end : ∀ {a₁ b₁ a₂ b₂ : {v // v ∈ T.vertices}} {k₁ k₂ : ℕ}
            (q₁ : T.induced.Walk a₁ b₁) (q₂ : T.induced.Walk a₂ b₂),
            IsTwoPath T.induced k₁ q₁ → IsTwoPath T.induced k₂ q₂ →
            ∀ m₁ m₂, 0 < m₁ → m₁ < k₁ → 0 < m₂ → m₂ < k₂ →
              q₁.getVert m₁ = q₂.getVert m₂ →
              q₁.getVert (m₁ + 1) = q₂.getVert (m₂ + 1) →
              b₁ = b₂ := by
          intro a₁ b₁ a₂ b₂ k₁ k₂ q₁ q₂ hq₁ hq₂ m₁ m₂ hm1a hm1b hm2a hm2b h0 h1
          have hst : ∀ d, m₁ + d ≤ k₁ → m₂ + d ≤ k₂ →
              q₁.getVert (m₁ + d) = q₂.getVert (m₂ + d) := by
            intro d
            induction d using Nat.strongRecOn with
            | ind d ih =>
              intro hd1 hd2
              match d with
              | 0 => simpa using h0
              | 1 => simpa using h1
              | d' + 2 =>
                have hcur := ih (d' + 1) (by omega) (by omega) (by omega)
                have hprv := ih d' (by omega) (by omega) (by omega)
                have hdeg2 : (T.induced.neighborFinset (q₁.getVert (m₁ + (d' + 1)))).card = 2 := by
                  rw [SimpleGraph.card_neighborFinset_eq_degree]
                  exact hq₁.2.2.2.2.2 (m₁ + (d' + 1)) (by omega) (by omega)
                have hp_adj : T.induced.Adj (q₁.getVert (m₁ + (d' + 1))) (q₁.getVert (m₁ +
                  d')) := by
                  have := (q₁.adj_getVert_succ (i := m₁ + d') (by rw [hq₁.2.1]; omega)).symm
                  rwa [show m₁ + d' + 1 = m₁ + (d' + 1) by omega] at this
                have hn1 : T.induced.Adj (q₁.getVert (m₁ + (d' + 1)))
                    (q₁.getVert (m₁ + (d' + 2))) := by
                  have := q₁.adj_getVert_succ (i := m₁ + (d' + 1)) (by rw [hq₁.2.1]; omega)
                  rwa [show m₁ + (d' + 1) + 1 = m₁ + (d' + 2) by omega] at this
                have hn2 : T.induced.Adj (q₁.getVert (m₁ + (d' + 1)))
                    (q₂.getVert (m₂ + (d' + 2))) := by
                  rw [hcur]
                  have := q₂.adj_getVert_succ (i := m₂ + (d' + 1)) (by rw [hq₂.2.1]; omega)
                  rwa [show m₂ + (d' + 1) + 1 = m₂ + (d' + 2) by omega] at this
                have hne1 : q₁.getVert (m₁ + d') ≠ q₁.getVert (m₁ + (d' + 2)) := fun h => by
                  rw [SimpleGraph.Walk.getVert_eq_support_getElem q₁ (by rw [hq₁.2.1]; omega),
                    SimpleGraph.Walk.getVert_eq_support_getElem q₁ (by rw [hq₁.2.1]; omega)] at h
                  have := hq₁.1.support_nodup.getElem_inj_iff.mp h; omega
                have hne2 : q₁.getVert (m₁ + d') ≠ q₂.getVert (m₂ + (d' + 2)) := by
                  rw [hprv]; intro h
                  rw [SimpleGraph.Walk.getVert_eq_support_getElem q₂ (by rw [hq₂.2.1]; omega),
                    SimpleGraph.Walk.getVert_eq_support_getElem q₂ (by rw [hq₂.2.1]; omega)] at h
                  have := hq₂.1.support_nodup.getElem_inj_iff.mp h; omega
                have hsub : ({q₁.getVert (m₁ + d'), q₁.getVert (m₁ + (d' + 2))} :
                    Finset {v // v ∈ T.vertices}) ⊆
                    T.induced.neighborFinset (q₁.getVert (m₁ + (d' + 1))) := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hp_adj
                  · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hn1
                have heq' := Finset.eq_of_subset_of_card_le hsub
                  (by rw [Finset.card_pair hne1, hdeg2])
                have hm2 : q₂.getVert (m₂ + (d' + 2)) ∈
                    ({q₁.getVert (m₁ + d'), q₁.getVert (m₁ + (d' + 2))} :
                      Finset {v // v ∈ T.vertices}) := by
                  rw [heq']; exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hn2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
                rcases hm2 with h | h
                · exact absurd h.symm hne2
                · exact h.symm
          have hd_eq : k₁ - m₁ = k₂ - m₂ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hm := hst (k₁ - m₁) (by omega) (by omega)
              have hb : q₁.getVert (m₁ + (k₁ - m₁)) = b₁ := by
                rw [show m₁ + (k₁ - m₁) = q₁.length by rw [hq₁.2.1]; omega, q₁.getVert_length]
              rw [hb] at hm
              exact hq₁.2.2.2.2.1
                (hm ▸ hq₂.2.2.2.2.2 (m₂ + (k₁ - m₁)) (by omega) (by omega))
            · have hm := hst (k₂ - m₂) (by omega) (by omega)
              have hb : q₂.getVert (m₂ + (k₂ - m₂)) = b₂ := by
                rw [show m₂ + (k₂ - m₂) = q₂.length by rw [hq₂.2.1]; omega, q₂.getVert_length]
              rw [hb] at hm
              exact hq₂.2.2.2.2.1
                (hm ▸ hq₁.2.2.2.2.2 (m₁ + (k₂ - m₂)) (by omega) (by omega))
          have hm := hst (k₁ - m₁) (by omega) (by omega)
          rwa [show m₁ + (k₁ - m₁) = q₁.length by rw [hq₁.2.1]; omega, q₁.getVert_length,
            show m₂ + (k₁ - m₁) = q₂.length by rw [hq₂.2.1]; omega, q₂.getVert_length] at hm
        have hnbr : p.getVert (i + 1) = qr.getVert (j + 2) ∨
            p.getVert (i + 1) = qr.getVert j := by
          have hadj : T.toSimpleGraph.Adj (r[j + 1]'(by omega)) (p.getVert (i + 1)).1 := by
            rw [← hqr_get' (j + 1) (by omega), ← hpt_eq]; exact p.adj_getVert_succ hiL
          rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw hidx) hw₀V hr'
              (t := j + 1) (by omega) (by omega) (p.getVert (i + 1)).2 hadj with hprev | ⟨_, hnxt⟩
          · right; exact Subtype.ext (hprev.trans (hqr_get' j (by omega)).symm)
          · left; exact Subtype.ext (hnxt.trans (hqr_get' (j + 2) (by omega)).symm)
        rcases hnbr with hfwd | hback
        · exact hstep_end p qr hr.1 hqr.1 i (j + 1) (by omega) (by omega) (by omega)
            (by omega) hpt_eq hfwd
        · exfalso
          have hqr_rev : IsTwoPath T.induced (r.length - 1) qr.reverse :=
            ⟨hqr.1.1.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hqr.1.2.1, hqr.1.2.2.1,
              hqr.1.2.2.2.2.1, hqr.1.2.2.2.1, fun m hm1 hm2 => by
                rw [congrArg (fun v => T.induced.degree v) (SimpleGraph.Walk.getVert_reverse qr m)]
                exact hqr.1.2.2.2.2.2 (qr.length - m) (by rw [hqr.1.2.1]; omega)
                  (by rw [hqr.1.2.1]; omega)⟩
          have hbad := hstep_end p qr.reverse hr.1 hqr_rev i (qr.length - (j + 1))
            (by omega) (by omega) (by omega) (by omega)
            (by
              rw [SimpleGraph.Walk.getVert_reverse qr (qr.length - (j + 1)),
                show qr.length - (qr.length - (j + 1)) = j + 1 by omega]
              exact hpt_eq)
            (by
              rw [SimpleGraph.Walk.getVert_reverse qr (qr.length - (j + 1) + 1),
                show qr.length - (qr.length - (j + 1) + 1) = j by omega]
              exact hback)
          have hdeg_s : 3 ≤ T.induced.degree ⟨sources.getD idx 0, forkSource_mem_T hw hidx⟩ :=
            hqr.2.1
          rw [← hbad] at hdeg_s
          have := hr.2.2; omega
    subst hℓ_eq
    have ⟨ht_eq, _⟩ := tree_ray_unique_of_leaf hr hqr
    refine ⟨by omega, ?_⟩
    rw [← qr.getVert_length, hlen_qr, hqr_get' len le_rfl, List.getD_eq_getElem r 0 (by omega)]
  rcases (forkWitness_mem_coreVerts_iff hw (p.getVert i).1).mp hiC with
    ⟨u, hu, h1 | ⟨j, hj, h2⟩ | ⟨j, hj, h3⟩ | h4 | ⟨j, hj, h5⟩ | ⟨j, hj, h6⟩⟩
  · exact hnot_src (h1 ▸ by
      rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]; exact List.getElem_mem _)
  · obtain ⟨w₀, hw₀, hr', hlen'⟩ := hw.hrayA_at (2 * u) (by omega)
    have ⟨ht, hℓ⟩ := hsame_ray (2 * u) (by omega) _ a w₀ hw₀ hr' hlen' j hj h2
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, 2 * u, by omega, hℓ⟩⟩)
  · obtain ⟨w₀, hw₀, hr', hlen', _⟩ := hw.hrayB_at (2 * u) (by omega)
    have ⟨ht, hℓ⟩ := hsame_ray (2 * u) (by omega) _ b w₀ hw₀ hr' hlen' j hj h3
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ht, 2 * u, by omega, hℓ⟩⟩)
  · exact hnot_src (h4 ▸ by
      rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]; exact List.getElem_mem _)
  · obtain ⟨w₀, hw₀, hr', hlen'⟩ := hw.hrayA_at (2 * u + 1) (by omega)
    have ⟨ht, hℓ⟩ := hsame_ray (2 * u + 1) (by omega) _ a w₀ hw₀ hr' hlen' j hj h5
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, 2 * u + 1, by omega, hℓ⟩⟩)
  · obtain ⟨w₀, hw₀, hr', hlen', _⟩ := hw.hrayB_at (2 * u + 1) (by omega)
    have ⟨ht, hℓ⟩ := hsame_ray (2 * u + 1) (by omega) _ b w₀ hw₀ hr' hlen' j hj h6
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ht, 2 * u + 1, by omega, hℓ⟩⟩)

/-- Every internal vertex of any non-ray `2`-path in `T` lies outside `C`! -/
theorem fork_nonRay_twoPath_int_not_C {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    {u v : {z // z ∈ T.vertices}} {t : ℕ} {p : T.induced.Walk u v}
    (hp : have : T.induced.LocallyFinite := (by classical infer_instance)
      IsTwoPath T.induced t p)
    (hu3 : have : T.induced.LocallyFinite := (by classical infer_instance)
      3 ≤ T.induced.degree u)
    (hv3 : have : T.induced.LocallyFinite := (by classical infer_instance)
      3 ≤ T.induced.degree v) :
    ∀ i, 0 < i → i < p.length →
      (p.getVert i).1 ∉ coreVerts (forkCoreMap k a b sources raysA raysB) := by
  classical
  intro i hi1 hi2 hiC
  have hdeg2 : T.induced.degree (p.getVert i) = 2 :=
    hp.2.2.2.2.2 i hi1 (by rw [← hp.2.1]; exact hi2)
  have hnot_src : (p.getVert i).1 ∉ sources := fun hm => by
    have h3 : 3 ≤ T.induced.degree (p.getVert i) := (hw.hsrc_fork _ hm).2.2.1; omega
  have hcontra_ray : ∀ (idx : ℕ) (hidx : idx < 2 * (2 * k * (2 * k))) (r : List ℕ) (len : ℕ)
      (w₀ : ℕ) (hw₀ : w₀ ∈ treeNbrs T (sources.getD idx 0))
      (hr' : rayEndLen T (sources.getD idx 0) w₀ = some r) (hrlen : r.length = len + 1)
      (j : ℕ) (hj : j < len), (p.getVert i).1 = r.getD (j + 1) 0 → False := by
    intro idx hidx r len w₀ hw₀ hr' hrlen j hj heq
    have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
    have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw hidx) hw₀V hr'
    rcases hpr.1.2 with ⟨ℓr, qr, hqr, _⟩
    -- Every vertex of `r` at index `≥ 1` lies in `hT.sector s w₀`, where every vertex has degree `≤
    -- 2`.
    -- Yet walking from `p.getVert i` along `p` to BOTH `u` and `v` avoids `sources[idx]` in at
    -- least one direction (since `p` is a simple path, `sources[idx]` can appear at most once in
    -- `p`!),
    -- so at least one of `{u, v}` lies in `hT.sector s w₀`, contradicting `deg u, deg v ≥ 3`!
    have hsec_deg : ∀ z ∈ hT.sector ⟨sources.getD idx 0, forkSource_mem_T hw hidx⟩ ⟨w₀, hw₀V⟩,
        T.induced.degree z ≤ 2 :=
      ((isRayNbrLen_iff_sector hT hqr.2.1 hpr.1.1 (r.length - 1)).mp hpr.1).1
    have hpi_sec : p.getVert i ∈
        hT.sector ⟨sources.getD idx 0, forkSource_mem_T hw hidx⟩ ⟨w₀, hw₀V⟩ := by
      have hp_get : r[j + 1]'(by omega) = (p.getVert i).1 := by
        rw [← List.getD_eq_getElem r 0 (by omega)]; exact heq.symm
      -- Build path along `r[0..j+1]`!
      let f : Fin (j + 2) → {z // z ∈ T.vertices} :=
        fun m => ⟨r[m.1]'(by omega), hpr.2.2.2.1 _ (List.getElem_mem _)⟩
      have hf_inj : Function.Injective f := fun m₁ m₂ h =>
        Fin.ext (hpr.2.2.1.getElem_inj_iff.mp (congrArg Subtype.val h))
      have hf_adj : ∀ m : Fin (j + 1), T.induced.Adj (f m.castSucc) (f m.succ) := fun m =>
        hpr.2.2.2.2.2.2.1 m.1 (by omega)
      have hf0 : f 0 = ⟨sources.getD idx 0, forkSource_mem_T hw hidx⟩ :=
        Subtype.ext (Option.some.inj (by
          dsimp only [f]; simp only [Fin.val_zero]
          rw [← List.getElem?_eq_getElem (by omega : 0 < r.length)]
          exact hpr.2.2.2.2.1))
      have hf1 : f ⟨1, by omega⟩ = ⟨w₀, hw₀V⟩ := Subtype.ext (Option.some.inj (by
        dsimp only [f]; rw [← List.getElem?_eq_getElem (by omega : 1 < r.length)]
        exact hpr.2.2.2.2.2.1))
      have hfl : f ⟨j + 1, by omega⟩ = p.getVert i := Subtype.ext hp_get
      have hcp : ∀ {a₁ a₂ b₁ b₂ : {z // z ∈ T.vertices}} (h1 : a₁ = a₂) (h2 : b₁ = b₂)
          (W : T.induced.Walk a₁ b₁), W.IsPath → (W.copy h1 h2).IsPath := by
        rintro _ _ _ _ rfl rfl W hW; exact hW
      have hup := hT.uniquePath_eq_of_isPath (hcp hf0 hfl _ (walkOfPath_isPath f hf_inj hf_adj))
      rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.isAncestor_def, ← hup,
        SimpleGraph.Walk.support_copy, walkOfPath_support, List.mem_map]
      exact ⟨⟨1, by omega⟩, List.mem_finRange _, hf1⟩
    -- Walking along any walk avoiding `s₀` stays inside `hT.sector s₀ w₀`!
    let s₀ : {z // z ∈ T.vertices} := ⟨sources.getD idx 0, forkSource_mem_T hw hidx⟩
    have hstay : ∀ {a b : {z // z ∈ T.vertices}} (W : T.induced.Walk a b),
        a ∈ hT.sector s₀ ⟨w₀, hw₀V⟩ → s₀ ∉ W.support → b ∈ hT.sector s₀ ⟨w₀, hw₀V⟩ := by
      intro a b W
      induction W with
      | nil => intro ha _; exact ha
      | @cons a₁ a₂ b' hadj W' ih =>
        intro ha hav
        have ha2_ne : a₂ ≠ s₀ := fun h => hav (by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (h ▸ SimpleGraph.Walk.start_mem_support W'))
        have ha2 : a₂ ∈ hT.sector s₀ ⟨w₀, hw₀V⟩ := by
          rcases (hT.adj_iff_isChild_or_isChild (o := s₀)).mp hadj with hc | hpar
          · exact hT.isAncestor_trans ha hc.isAncestor
          · obtain ⟨c, ⟨hxc, hcb⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child
              (o := s₀) (u := s₀) (v := a₂)).mp ⟨hT.isAncestor_root _ _, ha2_ne⟩
            have hcw : c = ⟨w₀, hw₀V⟩ := by
              by_contra hne
              exact Set.disjoint_left.mp
                (hT.disjoint_sector_of_isChild_ne hxc ⟨hpr.1.1, hT.isAncestor_root _ _⟩ hne)
                (hT.isAncestor_trans hcb hpar.isAncestor) ha
            rwa [← hcw]
        exact ih ha2 (fun h => hav (List.mem_cons_of_mem _ h))
    -- Look at `p.dropUntil (p.getVert i)` (to `v`) and `(p.takeUntil (p.getVert i)).reverse` (to
    -- `u`):
    -- `s₀` cannot lie in BOTH (since `s₀ ≠ p.getVert i` and `p` is a simple path)!
    have hs0_ne : s₀ ≠ p.getVert i := fun h => by
      have h3 : 3 ≤ T.induced.degree s₀ := hqr.2.1; rw [h] at h3; omega
    by_cases hs_drop : s₀ ∈ (p.dropUntil (p.getVert i) (p.getVert_mem_support i)).support
    · have hs_not_take :
          s₀ ∉ (p.takeUntil (p.getVert i) (p.getVert_mem_support i)).reverse.support := by
        intro hm
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm
        have hnd := hp.1.support_nodup
        have happ := SimpleGraph.Walk.take_spec p (p.getVert_mem_support i)
        rw [← happ, SimpleGraph.Walk.support_append] at hnd
        have hcons_all : ∀ {a b : {z // z ∈ T.vertices}} (W : T.induced.Walk a b),
            W.support = a :: W.support.tail := fun W => by cases W <;> rfl
        rw [hcons_all] at hs_drop
        rcases List.mem_cons.mp hs_drop with h1 | htail
        · exact hs0_ne h1
        · rw [List.nodup_append] at hnd
          exact hnd.2.2 s₀ hm s₀ htail rfl
      have hu_sec := hstay (p.takeUntil (p.getVert i) (p.getVert_mem_support i)).reverse
        hpi_sec hs_not_take
      have := hsec_deg u hu_sec; omega
    · have hv_sec := hstay (p.dropUntil (p.getVert i) (p.getVert_mem_support i)) hpi_sec hs_drop
      have := hsec_deg v hv_sec; omega
  rcases (forkWitness_mem_coreVerts_iff hw (p.getVert i).1).mp hiC with
    ⟨u', hu', h1 | ⟨j, hj, h2⟩ | ⟨j, hj, h3⟩ | h4 | ⟨j, hj, h5⟩ | ⟨j, hj, h6⟩⟩
  · exact hnot_src (h1 ▸ by
      rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]; exact List.getElem_mem _)
  · obtain ⟨w₀, hw₀, hr', hlen'⟩ := hw.hrayA_at (2 * u') (by omega)
    exact hcontra_ray (2 * u') (by omega) _ a w₀ hw₀ hr' hlen' j hj h2
  · obtain ⟨w₀, hw₀, hr', hlen', _⟩ := hw.hrayB_at (2 * u') (by omega)
    exact hcontra_ray (2 * u') (by omega) _ b w₀ hw₀ hr' hlen' j hj h3
  · exact hnot_src (h4 ▸ by
      rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]; exact List.getElem_mem _)
  · obtain ⟨w₀, hw₀, hr', hlen'⟩ := hw.hrayA_at (2 * u' + 1) (by omega)
    exact hcontra_ray (2 * u' + 1) (by omega) _ a w₀ hw₀ hr' hlen' j hj h5
  · obtain ⟨w₀, hw₀, hr', hlen', _⟩ := hw.hrayB_at (2 * u' + 1) (by omega)
    exact hcontra_ray (2 * u' + 1) (by omega) _ b w₀ hw₀ hr' hlen' j hj h6

/-- **Unified External `2`-Path Step** (serves `lem:anotherlongRays`, `lem:longRays`, Claim 1,
and Claim 2):
Suppose for a given `t ≥ 1` and a set `ExcRays : Finset S.verts` of even-vertex length-`t` ray
leaves of cardinality `(forkChosenLeaves hw t).card`:
- No length-`t` ray in `S` ending in `ExcRays` contains an odd vertex, and
- For every `t' > t`, every length-`t'` ray in `S` containing an odd vertex is external, and
  every length-`t'` non-ray `2`-path in `S` is external.
Then:
1. Every length-`t` ray in `S` whose leaf is NOT in `ExcRays` is **external** and has an ODD leaf.
2. Every length-`t` non-ray `2`-path in `S` is **external**. -/
theorem fork_external_step {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    [Fintype S.verts] [S.coe.LocallyFinite]
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    (t : ℕ) (ht1 : 1 ≤ t)
    (ExcRays : Finset S.verts)
    (hExc_sub : ExcRays ⊆ rayLeaves S.coe t)
    (hExc_even : ∀ ℓ ∈ ExcRays, ℓ.1.1 % 2 = 0)
    (hExc_card : ExcRays.card = (forkChosenLeaves hw t).card)
    (hExc_noOdd : ∀ (s ℓ : S.verts) (q : S.coe.Walk s ℓ), IsRay S.coe t q → ℓ ∈ ExcRays →
      ∀ i ≤ q.length, (q.getVert i).1.1 % 2 = 0)
    (hIH_ray : ∀ t' > t, ∀ (s ℓ : S.verts) (q : S.coe.Walk s ℓ), IsRay S.coe t' q →
      (∃ i ≤ q.length, (q.getVert i).1.1 % 2 = 1) → IsExternalS q)
    (hIH_tp : ∀ t' > t, ∀ (u v : S.verts) (q : S.coe.Walk u v),
      IsTwoPath S.coe t' q → 3 ≤ S.coe.degree u → 3 ≤ S.coe.degree v → IsExternalS q) :
    (∀ (s ℓ : S.verts) (q : S.coe.Walk s ℓ), IsRay S.coe t q → ℓ ∉ ExcRays →
      IsExternalS q ∧ ℓ.1.1 % 2 = 1) ∧
    (∀ (u v : S.verts) (q : S.coe.Walk u v),
      IsTwoPath S.coe t q → 3 ≤ S.coe.degree u → 3 ≤ S.coe.degree v → IsExternalS q) := by
  classical
  let coreMap := forkCoreMap k a b sources raysA raysB
  let C := coreVerts coreMap
  obtain ⟨eIso⟩ := hIso
  have hS_tree : S.coe.IsTree := iso_isTree eIso hT
  have hS_src : ∃ z : S.verts, 3 ≤ S.coe.degree z := by
    let s0 : {v // v ∈ T.vertices} := ⟨sources.getD 0 0, forkSource_mem_T hw
      (by have := hw.hk; nlinarith)⟩
    have hs0_m : s0.1 ∈ sources := by
      dsimp only [s0]
      rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; have := hw.hk; nlinarith)]
      exact List.getElem_mem _
    refine ⟨eIso.symm s0, ?_⟩
    have := eIso.degree_eq (eIso.symm s0)
    rw [eIso.apply_symm_apply] at this
    rw [← this]; exact (hw.hsrc_fork s0.1 hs0_m).2.2.1
  -- Non-core embedding `embOdd` and edge lifting!
  have hodd_all : ∀ w : {v // v ∈ T.vertices}, w.1 ∉ C →
      ∃ hwV, (⟨2 * w.1 + 1, hwV⟩ : {z // z ∈ _}) ∈ S.verts := fun w hw' => by
    have hne_deg : ∃ y ∈ T.vertices, T.toSimpleGraph.Adj w.1 y := by
      have h1 : ∃ s ∈ T.vertices, s ≠ w.1 :=
        ⟨sources.getD 0 0, forkSource_mem_T hw (by have := hw.hk; nlinarith),
          fun h => hw' (h ▸ forkSource_mem_C hw (by have := hw.hk; nlinarith))⟩
      rcases h1 with ⟨s, hs, hne⟩
      obtain ⟨p⟩ := hT.1 w ⟨s, hs⟩
      cases p with
      | nil => exact absurd rfl hne
      | @cons _ y _ hadj _ => exact ⟨y.1, y.2, hadj⟩
    rcases hne_deg with ⟨y, hyV, hwy⟩
    by_cases hyC : y ∈ C
    · have hct := (rainbow_crossTarget_spec hspec ⟨eIso⟩ hRain w.2 hw' hyC hwy).2
      exact ⟨hct.choose, S.edge_vert hct.choose_spec.choose_spec⟩
    · have hne : w.1 ≠ y := T.toSimpleGraph.ne_of_adj hwy
      have hmem : ordPair w.1 y ∈ canonicalEdges T := (mem_canonicalEdges_iff T _).mpr
        ⟨by simp only [ordPair_def]; split_ifs <;> omega,
         by simp only [ordPair_def]; split_ifs <;> first | exact w.2 | exact hyV,
         by simp only [ordPair_def]; split_ifs <;> first | exact hyV | exact w.2,
         by simp only [ordPair_def]; split_ifs <;> first | exact hwy | exact hwy.symm⟩
      obtain ⟨⟨_, _⟩, ⟨a₁, a₂, _, hcol⟩, _⟩ :=
        quotientRainbow_unique_edge_of_color hspec ⟨eIso⟩ hRain (List.idxOf_lt_length_of_mem hmem)
      rw [quotientHost_hasEdgeColor_iff] at hcol
      rcases hcol with ⟨e', he', hidx', hcase⟩
      have heq : e' = ordPair w.1 y := by
        have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem he')
        have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
        have g1' : (canonicalEdges T)[(canonicalEdges T).idxOf (ordPair w.1 y)]'
            (List.idxOf_lt_length_of_mem hmem) = e' := by simpa [hidx'.symm] using g1
        exact g1'.symm.trans g2
      subst heq
      have h1nc : (ordPair w.1 y).1 ∉ C := by
        simp only [ordPair_def]; split_ifs <;> first | exact hw' | exact hyC
      have h2nc : (ordPair w.1 y).2 ∉ C := by
        simp only [ordPair_def]; split_ifs <;> first | exact hyC | exact hw'
      rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact absurd h1 h1nc
      · exact absurd h1 h1nc
      · exact absurd h2 h2nc
      · simp only [ordPair_def] at ha hb; split_ifs at ha hb
        · exact ⟨by rw [← ha]; exact a₁.1.2, by convert a₁.2 using 1; exact Subtype.ext ha.symm⟩
        · exact ⟨by rw [← hb]; exact a₂.1.2, by convert a₂.2 using 1; exact Subtype.ext hb.symm⟩
      · simp only [ordPair_def] at ha hb; split_ifs at ha hb
        · exact ⟨by rw [← hb]; exact a₂.1.2, by convert a₂.2 using 1; exact Subtype.ext hb.symm⟩
        · exact ⟨by rw [← ha]; exact a₁.1.2, by convert a₁.2 using 1; exact Subtype.ext ha.symm⟩
  let embOdd : {w : {v // v ∈ T.vertices} // w.1 ∉ C} → S.verts := fun w =>
    ⟨⟨2 * w.1.1 + 1, (hodd_all w.1 w.2).choose⟩, (hodd_all w.1 w.2).choose_spec⟩
  have hembOdd_val : ∀ w, (embOdd w).1.1 = 2 * w.1.1 + 1 := fun _ => rfl
  have hembOdd_inj : Function.Injective embOdd := fun a b h => by
    have := congrArg (fun z : S.verts => z.1.1) h; dsimp only [embOdd] at this
    exact Subtype.ext (Subtype.ext (by omega))
  have hdeg_odd : ∀ w : {v // v ∈ T.vertices}, (hw' : w.1 ∉ C) →
      S.coe.degree (embOdd ⟨w, hw'⟩) = T.induced.degree w := fun w hw' => by
    have hmemS : ⟨2 * w.1 + 1, (quotientHost_mem_vertices_iff (2 * w.1 + 1)).mpr
        (Or.inr ⟨w.1, w.2, hw', rfl⟩)⟩ ∈ S.verts := by
      have heq : (⟨2 * w.1 + 1, (quotientHost_mem_vertices_iff (2 * w.1 + 1)).mpr
          (Or.inr ⟨w.1, w.2, hw', rfl⟩)⟩ : {z // z ∈ _}) = (embOdd ⟨w, hw'⟩).1 := Subtype.ext rfl
      rw [heq]; exact (embOdd ⟨w, hw'⟩).2
    have h1 := fork_nonCore_deg_eq hT hw hspec hcross_src ⟨eIso⟩ hRain hw' hmemS
    have hpt : (⟨⟨2 * w.1 + 1, (quotientHost_mem_vertices_iff (2 * w.1 + 1)).mpr
        (Or.inr ⟨w.1, w.2, hw', rfl⟩)⟩, hmemS⟩ : S.verts) = embOdd ⟨w, hw'⟩ :=
      Subtype.ext (Subtype.ext rfl)
    have hdeg_nat : ∀ {V : Type} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)],
        G.degree v = Nat.card (G.neighborSet v) := by
      intro _ G v _
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset,
        Set.toFinset_card, Fintype.card_eq_nat_card]
    rw [hdeg_nat, hdeg_nat]
    dsimp only at h1
    rw [hdeg_nat, hdeg_nat] at h1
    rw [← hpt]; exact h1
  have hodd_adj : ∀ w₁ w₂ : {v // v ∈ T.vertices}, (h1 : w₁.1 ∉ C) → (h2 : w₂.1 ∉ C) →
      T.induced.Adj w₁ w₂ → S.coe.Adj (embOdd ⟨w₁, h1⟩) (embOdd ⟨w₂, h2⟩) := by
    intro w₁ w₂ h1 h2 hadj
    have hne : w₁.1 ≠ w₂.1 := T.toSimpleGraph.ne_of_adj hadj
    have hmem : ordPair w₁.1 w₂.1 ∈ canonicalEdges T := (mem_canonicalEdges_iff T _).mpr
      ⟨by simp only [ordPair_def]; split_ifs <;> omega,
       by simp only [ordPair_def]; split_ifs <;> first | exact w₁.2 | exact w₂.2,
       by simp only [ordPair_def]; split_ifs <;> first | exact w₂.2 | exact w₁.2,
       by simp only [ordPair_def]; split_ifs <;> first | exact hadj | exact hadj.symm⟩
    obtain ⟨⟨s, hs⟩, ⟨a₁, a₂, hse, hcol⟩, _⟩ :=
      quotientRainbow_unique_edge_of_color hspec ⟨eIso⟩ hRain (List.idxOf_lt_length_of_mem hmem)
    rw [quotientHost_hasEdgeColor_iff] at hcol
    rcases hcol with ⟨e', he', hidx', hcase⟩
    have heq : e' = ordPair w₁.1 w₂.1 := by
      have g1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem he')
      have g2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
      have g1' : (canonicalEdges T)[(canonicalEdges T).idxOf (ordPair w₁.1 w₂.1)]'
          (List.idxOf_lt_length_of_mem hmem) = e' := by simpa [hidx'.symm] using g1
      exact g1'.symm.trans g2
    subst heq
    have h1nc : (ordPair w₁.1 w₂.1).1 ∉ C := by
      simp only [ordPair_def]; split_ifs <;> first | exact h1 | exact h2
    have h2nc : (ordPair w₁.1 w₂.1).2 ∉ C := by
      simp only [ordPair_def]; split_ifs <;> first | exact h2 | exact h1
    have hs_adj : S.coe.Adj a₁ a₂ := by dsimp only at hse; rw [hse] at hs; exact hs
    rcases hcase with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · exact absurd hc h1nc
    · exact absurd hc h1nc
    · exact absurd hc h2nc
    · simp only [ordPair_def] at ha hb; split_ifs at ha hb
      · rw [show a₁ = embOdd ⟨w₁, h1⟩ from Subtype.ext (Subtype.ext ha),
          show a₂ = embOdd ⟨w₂, h2⟩ from Subtype.ext (Subtype.ext hb)] at hs_adj; exact hs_adj
      · rw [show a₁ = embOdd ⟨w₂, h2⟩ from Subtype.ext (Subtype.ext ha),
          show a₂ = embOdd ⟨w₁, h1⟩ from Subtype.ext (Subtype.ext hb)] at hs_adj; exact hs_adj.symm
    · simp only [ordPair_def] at ha hb; split_ifs at ha hb
      · rw [show a₁ = embOdd ⟨w₂, h2⟩ from Subtype.ext (Subtype.ext ha),
          show a₂ = embOdd ⟨w₁, h1⟩ from Subtype.ext (Subtype.ext hb)] at hs_adj; exact hs_adj.symm
      · rw [show a₁ = embOdd ⟨w₁, h1⟩ from Subtype.ext (Subtype.ext ha),
          show a₂ = embOdd ⟨w₂, h2⟩ from Subtype.ext (Subtype.ext hb)] at hs_adj; exact hs_adj
  -- Cross-edge lift: given `w ∉ C`, `y ∈ C`, `T.induced.Adj w y`, produces an EVEN vertex `yS :
  -- S.verts`
  -- adjacent to `embOdd ⟨w, hw⟩` with `yS.1.1 = 2 * rainbow_crossTarget w y`!
  let liftEnd : ∀ (w y : {v // v ∈ T.vertices}), w.1 ∉ C → T.induced.Adj w y → S.verts :=
    fun w y hw' hadj =>
      if hyC : y.1 ∈ C then
        let sp := (rainbow_crossTarget_spec hspec ⟨eIso⟩ hRain w.2 hw' hyC hadj).2
        ⟨⟨2 * (rainbow_crossTarget hspec ⟨eIso⟩ hRain w.2 hw' hyC hadj).1,
          sp.choose_spec.choose⟩, S.edge_vert sp.choose_spec.choose_spec.symm⟩
      else embOdd ⟨y, hyC⟩
  have hliftEnd_adj : ∀ (w y : {v // v ∈ T.vertices}) (hw' : w.1 ∉ C) (hadj : T.induced.Adj w y),
      S.coe.Adj (embOdd ⟨w, hw'⟩) (liftEnd w y hw' hadj) := by
    intro w y hw' hadj
    dsimp only [liftEnd]
    split_ifs with hyC
    · have sp := (rainbow_crossTarget_spec hspec ⟨eIso⟩ hRain w.2 hw' hyC hadj).2
      change S.Adj (embOdd ⟨w, hw'⟩).1 _
      have heq : (embOdd ⟨w, hw'⟩).1 = ⟨2 * w.1 + 1, sp.choose⟩ := Subtype.ext rfl
      rw [heq]; exact sp.choose_spec.choose_spec
    · exact hodd_adj w y hw' hyC hadj
  have hliftEnd_par : ∀ (w y : {v // v ∈ T.vertices}) (hw' : w.1 ∉ C) (hadj : T.induced.Adj w y),
      y.1 ∈ C → (liftEnd w y hw' hadj).1.1 % 2 = 0 := by
    intro w y hw' hadj hyC
    dsimp only [liftEnd]; simp only [hyC, ↓reduceDIte]; exact Nat.mul_mod_right 2 _
  -- Helper: lift ANY non-chosen length-`t` ray `p : T.induced.Walk s ℓ` (`ℓ ∉ forkChosenLeaves hw
  -- t`)
  -- to an external length-`t` ray in `S` ending at `embOdd ⟨ℓ, _⟩`!
  have hlift_ray : ∀ ℓ ∈ (rayLeaves T.induced t) \ (forkChosenLeaves hw t),
      ∃ (hℓnc : ℓ.1 ∉ C) (sS : S.verts) (q : S.coe.Walk sS (embOdd ⟨ℓ, hℓnc⟩)),
        IsRay S.coe t q ∧ IsExternalS q := by
    intro ℓ hℓ
    rw [Finset.mem_sdiff] at hℓ
    have hℓ_r := (Finset.mem_filter.mp hℓ.1).2
    rcases hℓ_r with ⟨s, p, hr⟩
    have htail_nc := fork_nonChosen_ray_tail_not_C hT hw hcross_src hr hℓ.2
    have hlen_p : p.length = t := hr.1.2.1
    have hℓnc : ℓ.1 ∉ C := by
      have := htail_nc t (by omega) (by omega)
      rwa [← hlen_p, p.getVert_length] at this
    have h1nc : (p.getVert 1).1 ∉ C := htail_nc 1 (by omega) (by omega)
    have h1adj : T.induced.Adj (p.getVert 1) s := by
      have := (p.adj_getVert_succ (i := 0) (by omega)).symm
      rwa [p.getVert_zero] at this
    let sS := liftEnd (p.getVert 1) s h1nc h1adj
    -- Build the length-`t` path `q : S.coe.Walk sS (embOdd ⟨ℓ, hℓnc⟩)`!
    let f : Fin (t + 1) → S.verts := fun j =>
      if hj : j.1 = 0 then sS
      else embOdd ⟨p.getVert j.1, htail_nc j.1 (by omega) (by omega)⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ h => by
      dsimp only [f] at h
      split_ifs at h with h1 h2 h2
      · exact Fin.ext (by omega)
      · exfalso
        -- `sS = embOdd ⟨p.getVert j₂, _⟩`: impossible if `s ∈ C` (parity!), and if `s ∉ C` then
        -- `s = p.getVert j₂`, contradicting `p.IsPath`!
        dsimp only [sS, liftEnd] at h
        split_ifs at h with hsC
        · have := congrArg (fun z : S.verts => z.1.1) h; dsimp only [embOdd] at this; omega
        · have hs_eq : s = p.getVert j₂.1 := congrArg Subtype.val (hembOdd_inj h)
          have hs_eq' : p.getVert 0 = p.getVert j₂.1 := p.getVert_zero.trans hs_eq
          rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
            SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at hs_eq'
          have := hr.1.1.support_nodup.getElem_inj_iff.mp hs_eq'; omega
      · exfalso
        dsimp only [sS, liftEnd] at h
        split_ifs at h with hsC
        · have := congrArg (fun z : S.verts => z.1.1) h; dsimp only [embOdd] at this; omega
        · have hs_eq : p.getVert j₁.1 = s := congrArg Subtype.val (hembOdd_inj h)
          have hs_eq' : p.getVert j₁.1 = p.getVert 0 := hs_eq.trans p.getVert_zero.symm
          rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
            SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at hs_eq'
          have := hr.1.1.support_nodup.getElem_inj_iff.mp hs_eq'; omega
      · have heq := congrArg Subtype.val (hembOdd_inj h)
        dsimp only at heq
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
          SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at heq
        exact Fin.ext (hr.1.1.support_nodup.getElem_inj_iff.mp heq)
    have hf_adj : ∀ j : Fin t, S.coe.Adj (f j.castSucc) (f j.succ) := fun j => by
      dsimp only [f]
      by_cases hj0 : j.1 = 0
      · simp only [Fin.val_castSucc, hj0, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false]
        exact (hliftEnd_adj (p.getVert 1) s h1nc h1adj).symm
      · simp only [Fin.val_castSucc, hj0, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false]
        exact hodd_adj _ _ _ _ (p.adj_getVert_succ (by omega))
    have hf0 : f 0 = sS := by simp [f]
    have hft : f ⟨t, by omega⟩ = embOdd ⟨ℓ, hℓnc⟩ := by
      dsimp only [f]; simp only [show t ≠ 0 by omega, ↓reduceDIte]
      congr 1; exact Subtype.ext (by dsimp only; rw [← hlen_p, p.getVert_length])
    let q : S.coe.Walk sS (embOdd ⟨ℓ, hℓnc⟩) := (walkOfPath f hf_adj).copy hf0 hft
    have hq_path : q.IsPath := by
      have hcp : ∀ {a₁ a₂ b₁ b₂ : S.verts} (h1 : a₁ = a₂) (h2 : b₁ = b₂)
          (W : S.coe.Walk a₁ b₁), W.IsPath → (W.copy h1 h2).IsPath := by
        rintro _ _ _ _ rfl rfl W hW; exact hW
      exact hcp hf0 hft _ (walkOfPath_isPath f hf_inj hf_adj)
    have hq_len : q.length = t := by rw [SimpleGraph.Walk.length_copy, walkOfPath_length]
    have hq_gv : ∀ j (hj : j ≤ t), q.getVert j = f ⟨j, by omega⟩ := fun j hj => by
      rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert f hf_adj j hj]
    have hq_int : ∀ i, 0 < i → i < q.length → S.coe.degree (q.getVert i) = 2 := fun i hi1 hi2 => by
      have hfi : f ⟨i, by omega⟩ = embOdd ⟨p.getVert i, htail_nc i (by omega) (by omega)⟩ := by
        dsimp only [f]; simp only [show i ≠ 0 by omega, ↓reduceDIte]
      rw [congrArg (fun v => S.coe.degree v) ((hq_gv i (by omega)).trans hfi)]
      exact (hdeg_odd (p.getVert i) (htail_nc i (by omega) (by omega))).trans
        (hr.1.2.2.2.2.2 i hi1 (by omega))
    have hq_leaf : S.coe.degree (embOdd ⟨ℓ, hℓnc⟩) = 1 := by
      rw [hdeg_odd]; exact hr.2.2
    -- Prove `3 ≤ S.coe.degree sS` (ruling out `deg = 1` and `deg = 2`)!
    have hsS_deg3 : 3 ≤ S.coe.degree sS := by
      have hpos : 1 ≤ S.coe.degree sS := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨embOdd ⟨p.getVert 1, h1nc⟩,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (hliftEnd_adj _ _ h1nc h1adj).symm⟩
      by_contra hlt3
      by_cases h1 : S.coe.degree sS = 1
      · exact tree_path_not_both_leaves hS_tree.1 hS_src q hq_path (by omega) hq_int h1 hq_leaf
      · have h2 : S.coe.degree sS = 2 := by omega
        -- Extend `q` past `sS` (`deg = 2`) using `tree_extend_twoPath`!
        obtain ⟨u', v', q', hq'2, hq'le, hq'sub, _, hq'v, hq'lt, hq'cl⟩ :=
          tree_extend_twoPath hS_tree hS_src q hq_path (by omega) hq_int
        have hv' : v' = embOdd ⟨ℓ, hℓnc⟩ := hq'v (by omega)
        subst hv'
        have hlt_t : t < q'.length := by rw [← hq_len]; exact hq'lt (Or.inl h2)
        have hq'_ray : IsRay S.coe q'.length q' := by
          rcases hq'cl with hr' | hrr | ⟨_, hv3⟩
          · exact hr'
          · exfalso; have := hrr.2.1; simp only [IsSource_def] at this; omega
          · omega
        -- Since `embOdd ⟨ℓ, hℓnc⟩` is ODD, `q'` contains an odd vertex, so by `hIH_ray` `q'` is
        -- EXTERNAL!
        -- Therefore `sS` (an internal vertex of `q'`, since `sS ∈ q.support ⊆ q'.support` and `deg
        -- sS = 2`)
        -- MUST BE ODD!
        have hq'_ext : IsExternalS q' :=
          hIH_ray q'.length hlt_t u' (embOdd ⟨ℓ, hℓnc⟩) q' hq'_ray
            ⟨q'.length, le_rfl, by rw [q'.getVert_length]; exact by dsimp only [embOdd]; omega⟩
        have hsS_in : sS ∈ q'.support := hq'sub q.start_mem_support
        obtain ⟨idx, hidx_eq, hidx_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hsS_in
        have hidx0 : 0 < idx := by
          by_contra h; have h0 : idx = 0 := by omega
          subst h0; rw [q'.getVert_zero] at hidx_eq; exact hq'2.2.2.2.1 (hidx_eq ▸ h2)
        have hidxL : idx < q'.length := by
          by_contra h; have hL : idx = q'.length := by omega
          subst hL; rw [q'.getVert_length] at hidx_eq; exact hq'2.2.2.2.2.1 (hidx_eq ▸ h2)
        have hsS_odd : sS.1.1 % 2 = 1 := hidx_eq ▸ hq'_ext.1 idx hidx0 hidxL
        -- Yet if `s ∈ C` then `sS` is EVEN (contradiction!), and if `s ∉ C` then `deg sS = deg s ≥
        -- 3`!
        by_cases hsC : s.1 ∈ C
        · have := hliftEnd_par (p.getVert 1) s h1nc h1adj hsC
          dsimp only [sS] at hsS_odd; omega
        · have hsS_eq : sS = embOdd ⟨s, hsC⟩ := by
            dsimp only [sS, liftEnd]; simp only [hsC, ↓reduceDIte]
          rw [congrArg (fun v => S.coe.degree v) hsS_eq, hdeg_odd] at h2
          have h3 : 3 ≤ T.induced.degree s := hr.2.1; omega
    have hq_ext : IsExternalS q := by
      refine ⟨fun i hi1 hi2 => ?_, fun i hi => ?_⟩
      · rw [hq_gv i (by omega)]; dsimp only [f]
        simp only [show i ≠ 0 by omega, ↓reduceDIte]; dsimp only [embOdd]; omega
      · right; rw [hq_gv (i + 1) (by omega)]; dsimp only [f]
        simp only [show i + 1 ≠ 0 by omega, ↓reduceDIte]; dsimp only [embOdd]; omega
    exact ⟨hℓnc, sS, q, ⟨⟨hq_path, hq_len, ht1, by omega, by omega,
        fun i hi1 hi2 => hq_int i hi1 (by rw [hq_len]; exact hi2)⟩, hsS_deg3, hq_leaf⟩,
      hq_ext⟩
  -- Helper: any vertex `r[len]` at the end of `rayEndLen T s w = some r` (`r.length = len + 1`)
  -- is a length-`len` ray leaf in `T.induced`!
  have hray_leaf_mem : ∀ (idx : ℕ) (hidx : idx < 2 * (2 * k * (2 * k))) (r : List ℕ) (len : ℕ)
      (w₀ : ℕ) (hw₀ : w₀ ∈ treeNbrs T (sources.getD idx 0)),
      rayEndLen T (sources.getD idx 0) w₀ = some r → r.length = len + 1 →
      ∀ (ℓ : {v // v ∈ T.vertices}), ℓ.1 = r.getD len 0 → ℓ ∈ rayLeaves T.induced len := by
    intro idx hidx r len w₀ hw₀ hr' hlen' ℓ hℓeq
    have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
    have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw hidx) hw₀V hr'
    rcases hpr.1.2 with ⟨ℓr, qr, hqr, hqr1⟩
    have hlen_qr : qr.length = len := by rw [hqr.1.2.1]; omega
    have hqr_get : ∀ m (hm : m ≤ len), (qr.getVert m).1 = r[m]'(by omega) := by
      intro m; induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro hm
        match m with
        | 0 =>
          rw [qr.getVert_zero]
          have h0 := hpr.2.2.2.2.1
          rw [List.getElem?_eq_getElem (by omega)] at h0; exact (Option.some.inj h0).symm
        | 1 =>
          rw [hqr1]
          have h1 := hpr.2.2.2.2.2.1
          rw [List.getElem?_eq_getElem (by omega)] at h1; exact (Option.some.inj h1).symm
        | m' + 2 =>
          have hcur := ihm (m' + 1) (by omega) (by omega)
          have hprv := ihm m' (by omega) (by omega)
          have hadj : T.toSimpleGraph.Adj (r[m' + 1]'(by omega)) (qr.getVert (m' + 2)).1 := by
            rw [← hcur]; exact qr.adj_getVert_succ (by omega)
          rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw hidx) hw₀V hr'
              (t := m' + 1) (by omega) (by omega) (qr.getVert (m' + 2)).2 hadj with
              hback | ⟨_, hfwd⟩
          · exfalso
            have hne : qr.getVert m' ≠ qr.getVert (m' + 2) := fun h => by
              rw [SimpleGraph.Walk.getVert_eq_support_getElem qr (by omega),
                SimpleGraph.Walk.getVert_eq_support_getElem qr (by omega)] at h
              have := hqr.1.1.support_nodup.getElem_inj_iff.mp h; omega
            exact hne (Subtype.ext (hprv.trans hback.symm))
          · exact hfwd
    have hℓr_eq : ℓr = ℓ := Subtype.ext (by
      have h1 := hqr_get len le_rfl
      have hgl : qr.getVert len = ℓr := by rw [← hlen_qr, qr.getVert_length]
      rw [hgl] at h1
      rw [h1, hℓeq, List.getD_eq_getElem r 0 (by omega)])
    rw [rayLeaves_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨_, qr.copy rfl hℓr_eq, by
      subst hℓr_eq; simpa [hlen', Nat.add_sub_cancel] using hqr⟩⟩
  -- PART 1: Counting on `rayLeaves S.coe t`!
  have hpart1 : ∀ (s ℓ : S.verts) (q : S.coe.Walk s ℓ), IsRay S.coe t q → ℓ ∉ ExcRays →
      IsExternalS q ∧ ℓ.1.1 % 2 = 1 := by
    let NonCh := (rayLeaves T.induced t) \ (forkChosenLeaves hw t)
    have hch_sub : forkChosenLeaves hw t ⊆ rayLeaves T.induced t := by
      intro ℓ hℓ
      rw [forkChosenLeaves, Finset.mem_filter] at hℓ
      rcases hℓ.2 with ⟨ht, idx, hidx, hℓeq⟩ | ⟨ht, idx, hidx, hℓeq⟩
      · rw [ht]
        obtain ⟨w₀, hw₀, hr', hlen'⟩ := hw.hrayA_at idx hidx
        exact hray_leaf_mem idx hidx _ a w₀ hw₀ hr' hlen' ℓ hℓeq
      · rw [ht]
        obtain ⟨w₀, hw₀, hr', hlen', _⟩ := hw.hrayB_at idx hidx
        exact hray_leaf_mem idx hidx _ b w₀ hw₀ hr' hlen' ℓ hℓeq
    let img : Finset S.verts := NonCh.attach.image fun ⟨ℓ, hℓ⟩ =>
      embOdd ⟨ℓ, (hlift_ray ℓ hℓ).choose⟩
    have himg_sub : img ⊆ (rayLeaves S.coe t) \ ExcRays := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨⟨ℓ, hℓ⟩, _, rfl⟩
      obtain ⟨sS, qS, hqS_ray, _⟩ := (hlift_ray ℓ hℓ).choose_spec
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨sS, qS, hqS_ray⟩⟩, fun hmem => ?_⟩
      have hev := hExc_even _ hmem
      dsimp only at hev
      have hodd : (embOdd ⟨ℓ, (hlift_ray ℓ hℓ).choose⟩).1.1 % 2 = 1 := by
        dsimp only [embOdd]; omega
      omega
    have himg_card : img.card = NonCh.card := by
      rw [Finset.card_image_of_injective _ (fun ⟨ℓ₁, _⟩ ⟨ℓ₂, _⟩ h =>
        Subtype.ext (congrArg (fun z : {w : {v // v ∈ T.vertices} // w.1 ∉ C} => z.1)
          (hembOdd_inj h))), Finset.card_attach]
    have hcard_T := Finset.card_sdiff_add_card_eq_card hch_sub
    have hcard_S := Finset.card_sdiff_add_card_eq_card hExc_sub
    have hiso_c := iso_rayLeaves_card eIso t
    have himg_eq : img = (rayLeaves S.coe t) \ ExcRays :=
      Finset.eq_of_subset_of_card_le himg_sub (by dsimp only [NonCh] at himg_card; omega)
    intro s ℓ q hq hnot
    have hℓ_in : ℓ ∈ img := by
      rw [himg_eq, Finset.mem_sdiff]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, q, hq⟩⟩, hnot⟩
    rw [Finset.mem_image] at hℓ_in
    rcases hℓ_in with ⟨⟨ℓT, hℓT⟩, _, rfl⟩
    obtain ⟨sS, qS, hqS_ray, hqS_ext⟩ := (hlift_ray ℓT hℓT).choose_spec
    have hs_eq : s = sS := (tree_ray_unique_of_leaf hq hqS_ray).2
    subst hs_eq
    have hq_eq : q = qS :=
      (hS_tree.uniquePath_eq_of_isPath hq.1.1).trans
        (hS_tree.uniquePath_eq_of_isPath hqS_ray.1.1).symm
    subst hq_eq
    exact ⟨hqS_ext, by dsimp only [embOdd]; omega⟩
  -- PART 2: Lift every non-ray length-`t` `2`-path of `T` to `S` and count on `twoPathPairs S.coe
  -- t`!
  -- First, helper: two sources `u₁, u₂ ∈ T` (`deg ≥ 3`) that lift to the SAME vertex of `S`
  -- must be equal (using `hembOdd_inj` for non-core and `forkSourceColor_inj` for core)!
  have hsrc_inj : ∀ {x₁ x₂ : ℕ}, x₁ ∈ sources → x₂ ∈ sources →
      coreVal coreMap x₁ = coreVal coreMap x₂ → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ hcv
    obtain ⟨i₁, hi₁, h1e⟩ := List.getElem_of_mem hx₁
    obtain ⟨i₂, hi₂, h2e⟩ := List.getElem_of_mem hx₂
    have h1g : x₁ = sources.getD i₁ 0 := by
      rw [List.getD_eq_getElem sources 0 hi₁]; exact h1e.symm
    have h2g : x₂ = sources.getD i₂ 0 := by
      rw [List.getD_eq_getElem sources 0 hi₂]; exact h2e.symm
    rw [h1g, h2g, forkSource_coreVal hw hspec (by rw [← hw.hsrc_len]; exact hi₁),
      forkSource_coreVal hw hspec (by rw [← hw.hsrc_len]; exact hi₂)] at hcv
    rw [h1g, h2g, forkSourceColor_inj hcv]
  have hliftEnd_src_inj : ∀ (u₁ u₂ w₁ w₂ : {v // v ∈ T.vertices})
      (hw₁ : w₁.1 ∉ C) (hw₂ : w₂.1 ∉ C)
      (hadj₁ : T.induced.Adj w₁ u₁) (hadj₂ : T.induced.Adj w₂ u₂),
      3 ≤ T.induced.degree u₁ → 3 ≤ T.induced.degree u₂ →
      liftEnd w₁ u₁ hw₁ hadj₁ = liftEnd w₂ u₂ hw₂ hadj₂ → u₁ = u₂ := by
    intro u₁ u₂ w₁ w₂ hw₁ hw₂ hadj₁ hadj₂ hd₁ hd₂ heq
    dsimp only [liftEnd] at heq
    split_ifs at heq with h1 h2 h2
    · have hg_eq : (rainbow_crossTarget hspec ⟨eIso⟩ hRain w₁.2 hw₁ h1 hadj₁).1 =
          (rainbow_crossTarget hspec ⟨eIso⟩ hRain w₂.2 hw₂ h2 hadj₂).1 := by
        have := congrArg (fun z : S.verts => z.1.1) heq; dsimp only at this; omega
      have hcol1 := (rainbow_crossTarget_spec hspec ⟨eIso⟩ hRain w₁.2 hw₁ h1 hadj₁).1
      have hcol2 := (rainbow_crossTarget_spec hspec ⟨eIso⟩ hRain w₂.2 hw₂ h2 hadj₂).1
      have hcv_eq : coreVal coreMap u₁.1 = coreVal coreMap u₂.1 := by
        rw [← hcol1, ← hcol2, hg_eq]
      have hs₁ := (forkCoreVerts_deg_ge3_iff hT hw h1).mp hd₁
      have hs₂ := (forkCoreVerts_deg_ge3_iff hT hw h2).mp hd₂
      exact Subtype.ext (hsrc_inj hs₁ hs₂ hcv_eq)
    · exfalso; have := congrArg (fun z : S.verts => z.1.1) heq
      dsimp only [embOdd] at this; omega
    · exfalso; have := congrArg (fun z : S.verts => z.1.1) heq
      dsimp only [embOdd] at this; omega
    · exact congrArg Subtype.val (hembOdd_inj heq)
  -- Helper: two non-core / core endpoints of `S` along a lifted length-`t` path `q : S.coe.Walk uS
  -- vS`
  -- with `IsExternalS q` and degree-2 interior MUST BOTH have degree `≥ 3`!
  have htwoPath_ends_deg3 : ∀ {u v : {v // v ∈ T.vertices}} {uS vS : S.verts}
      (q : S.coe.Walk uS vS),
      q.IsPath → q.length = t →
      (∀ i, 0 < i → i < q.length → S.coe.degree (q.getVert i) = 2) →
      IsExternalS q →
      (u.1 ∈ C → uS.1.1 % 2 = 0) → (u.1 ∉ C → S.coe.degree uS = T.induced.degree u) →
      (v.1 ∈ C → vS.1.1 % 2 = 0) → (v.1 ∉ C → S.coe.degree vS = T.induced.degree v) →
      3 ≤ T.induced.degree u → 3 ≤ T.induced.degree v →
      3 ≤ S.coe.degree uS ∧ 3 ≤ S.coe.degree vS := by
    intro u v uS vS q hqp hql hqi hqe huC huNC hvC hvNC hu3 hv3
    have hq_hasOdd : ∃ i ≤ q.length, (q.getVert i).1.1 % 2 = 1 := by
      rcases hqe.2 0 (by omega) with h0 | h1
      · exact ⟨0, by omega, h0⟩
      · exact ⟨1, by omega, h1⟩
    have hnot2 : S.coe.degree uS ≠ 2 ∧ S.coe.degree vS ≠ 2 := by
      have hcontra2 : S.coe.degree uS = 2 ∨ S.coe.degree vS = 2 → False := fun h2 => by
        obtain ⟨u', v', q', hq'2, hq'le, hq'sub, _, _, hq'lt, hq'cl⟩ :=
          tree_extend_twoPath hS_tree hS_src q hqp (by omega) hqi
        have hlt_t : t < q'.length := by rw [← hql]; exact hq'lt h2
        have hq'_hasOdd : ∃ i ≤ q'.length, (q'.getVert i).1.1 % 2 = 1 := by
          rcases hq_hasOdd with ⟨j, hj, hjodd⟩
          obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
            (hq'sub (q.getVert_mem_support j))
          exact ⟨i, hi_le, hi_eq.symm ▸ hjodd⟩
        have hq'_ext : IsExternalS q' := by
          rcases hq'cl with hr' | hrr | ⟨hu'3, hv'3⟩
          · exact hIH_ray q'.length hlt_t u' v' q' hr' hq'_hasOdd
          · rcases hq'_hasOdd with ⟨i, hi, hio⟩
            have hrev_odd : ∃ i' ≤ q'.reverse.length, (q'.reverse.getVert i').1.1 % 2 = 1 :=
              ⟨q'.length - i, by rw [SimpleGraph.Walk.length_reverse]; omega, by
                rw [SimpleGraph.Walk.getVert_reverse q' (q'.length - i),
                  show q'.length - (q'.length - i) = i by omega]; exact hio⟩
            have he := hIH_ray q'.length hlt_t v' u' q'.reverse hrr hrev_odd
            simpa using he.reverse
          · exact hIH_tp q'.length hlt_t u' v' q' hq'2 hu'3 hv'3
        have hdeg2_odd : ∀ z ∈ q.support, S.coe.degree z = 2 → z.1.1 % 2 = 1 := fun z hz hdz => by
          obtain ⟨idx, hidx_eq, hidx_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp
            (hq'sub hz)
          have h0 : 0 < idx := by
            by_contra h; have h0' : idx = 0 := by omega
            subst h0'; rw [q'.getVert_zero] at hidx_eq; exact hq'2.2.2.2.1 (hidx_eq ▸ hdz)
          have hL : idx < q'.length := by
            by_contra h; have hL' : idx = q'.length := by omega
            subst hL'; rw [q'.getVert_length] at hidx_eq; exact hq'2.2.2.2.2.1 (hidx_eq ▸ hdz)
          exact hidx_eq ▸ hq'_ext.1 idx h0 hL
        rcases h2 with hu2 | hv2
        · have hodd := hdeg2_odd uS q.start_mem_support hu2
          by_cases hc : u.1 ∈ C
          · have := huC hc; omega
          · have := huNC hc; omega
        · have hodd := hdeg2_odd vS q.end_mem_support hv2
          by_cases hc : v.1 ∈ C
          · have := hvC hc; omega
          · have := hvNC hc; omega
      exact ⟨fun h => hcontra2 (Or.inl h), fun h => hcontra2 (Or.inr h)⟩
    have hu_pos : 1 ≤ S.coe.degree uS := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨q.getVert 1,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (by
          simpa [q.getVert_zero] using q.adj_getVert_succ (i := 0) (by omega))⟩
    have hv_pos : 1 ≤ S.coe.degree vS := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨q.getVert (t - 1),
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (by
          have := (q.adj_getVert_succ (i := t - 1) (by omega)).symm
          rwa [show t - 1 + 1 = q.length by omega, q.getVert_length] at this)⟩
    have hu_ne1 : S.coe.degree uS ≠ 1 := fun hu1 => by
      have hv_ne1 : S.coe.degree vS ≠ 1 := fun hv1 =>
        tree_path_not_both_leaves hS_tree.1 hS_src q hqp (by omega) hqi hu1 hv1
      have hv3' : 3 ≤ S.coe.degree vS := by omega
      have huC' : u.1 ∈ C := by
        by_contra hnc; have := huNC hnc; omega
      have huEv : uS.1.1 % 2 = 0 := huC huC'
      have hray_rev : IsRay S.coe t q.reverse :=
        ⟨⟨hqp.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hql, ht1,
            by omega, by omega, fun i hi1 hi2 => by
              rw [congrArg (fun v => S.coe.degree v) (SimpleGraph.Walk.getVert_reverse q i)]
              exact hqi (q.length - i) (by omega) (by omega)⟩,
          hv3', hu1⟩
      by_cases hex : uS ∈ ExcRays
      · rcases hq_hasOdd with ⟨i, hi, hio⟩
        have hev := hExc_noOdd vS uS q.reverse hray_rev hex (q.length - i)
          (by rw [SimpleGraph.Walk.length_reverse]; omega)
        rw [SimpleGraph.Walk.getVert_reverse q (q.length - i),
          show q.length - (q.length - i) = i by omega] at hev
        omega
      · have := (hpart1 vS uS q.reverse hray_rev hex).2; omega
    have hv_ne1 : S.coe.degree vS ≠ 1 := fun hv1 => by
      have hu3' : 3 ≤ S.coe.degree uS := by omega
      have hvC' : v.1 ∈ C := by
        by_contra hnc; have := hvNC hnc; omega
      have hvEv : vS.1.1 % 2 = 0 := hvC hvC'
      have hray : IsRay S.coe t q :=
        ⟨⟨hqp, hql, ht1, by omega, by omega,
          fun i hi1 hi2 => hqi i hi1 (by rw [hql]; exact hi2)⟩, hu3', hv1⟩
      by_cases hex : vS ∈ ExcRays
      · rcases hq_hasOdd with ⟨i, hi, hio⟩
        have hev := hExc_noOdd uS vS q hray hex i hi; omega
      · have := (hpart1 uS vS q hray hex).2; omega
    exact ⟨by omega, by omega⟩
  -- Lift ANY `(u, v) ∈ twoPathPairs T.induced t` to `(uS, vS) ∈ twoPathPairs S.coe t` with an
  -- external witness `q` AND the canonical endpoint identification property!
  have hlift_tp : ∀ uv ∈ twoPathPairs T.induced t,
      ∃ (uS vS : S.verts) (q : S.coe.Walk uS vS),
        IsTwoPath S.coe t q ∧ 3 ≤ S.coe.degree uS ∧ 3 ≤ S.coe.degree vS ∧ IsExternalS q ∧
        (∀ hnc : uv.1.1 ∉ C, uS = embOdd ⟨uv.1, hnc⟩) ∧
        (uv.1.1 ∈ C → uS.1.1 % 2 = 0 ∧ ∃ g ∈ x.host.vertices, uS.1.1 = 2 * g ∧
          lookupCol x.host x.colList g = coreVal coreMap uv.1.1) ∧
        (∀ hnc : uv.2.1 ∉ C, vS = embOdd ⟨uv.2, hnc⟩) ∧
        (uv.2.1 ∈ C → vS.1.1 % 2 = 0 ∧ ∃ g ∈ x.host.vertices, vS.1.1 = 2 * g ∧
          lookupCol x.host x.colList g = coreVal coreMap uv.2.1) := by
    intro ⟨u, v⟩ huv
    rw [twoPathPairs_def, Finset.mem_filter] at huv
    rcases huv.2 with ⟨p, hp, hu3, hv3⟩
    have hlen_p : p.length = t := hp.2.1
    have hlift_prop : ∀ (w y : {z // z ∈ T.vertices}) (hw' : w.1 ∉ C) (hadj : T.induced.Adj w y),
        (∀ hnc : y.1 ∉ C, liftEnd w y hw' hadj = embOdd ⟨y, hnc⟩) ∧
        (y.1 ∈ C → (liftEnd w y hw' hadj).1.1 % 2 = 0 ∧
          ∃ g ∈ x.host.vertices, (liftEnd w y hw' hadj).1.1 = 2 * g ∧
            lookupCol x.host x.colList g = coreVal coreMap y.1) := by
      intro w y hw' hadj
      refine ⟨fun hnc => by dsimp only [liftEnd]; simp only [hnc, ↓reduceDIte], fun hyC => ?_⟩
      refine ⟨hliftEnd_par w y hw' hadj hyC, ?_⟩
      let g := rainbow_crossTarget hspec ⟨eIso⟩ hRain w.2 hw' hyC hadj
      refine ⟨g.1, g.2, ?_, (rainbow_crossTarget_spec hspec ⟨eIso⟩ hRain w.2 hw' hyC hadj).1⟩
      dsimp only [liftEnd, g]; simp only [hyC, ↓reduceDIte]
    by_cases ht_eq1 : t = 1
    · -- `t = 1`: `T.induced.Adj u v`, and NOT both `u, v ∈ C` (by `obs_sources_nonadjacent`)!
      have huv_adj : T.induced.Adj u v := by
        have := p.adj_getVert_succ (i := 0) (by omega)
        rwa [p.getVert_zero, show (0 : ℕ) + 1 = p.length by omega, p.getVert_length] at this
      have hnot_both : ¬(u.1 ∈ C ∧ v.1 ∈ C) := by
        rintro ⟨huC, hvC⟩
        have hus := (forkCoreVerts_deg_ge3_iff hT hw huC).mp hu3
        have hvs := (forkCoreVerts_deg_ge3_iff hT hw hvC).mp hv3
        obtain ⟨i₁, hi₁, h1e⟩ := List.getElem_of_mem hus
        obtain ⟨i₂, hi₂, h2e⟩ := List.getElem_of_mem hvs
        have hN4 : 4 ≤ 2 * k * (2 * k) := by have := hw.hk; nlinarith
        have hne12 : i₁ ≠ i₂ := fun h => by
          subst h; exact T.induced.loopless.irrefl u (by
            have : u = v := Subtype.ext (h1e.symm.trans h2e); rwa [← this] at huv_adj)
        have hex3 : ∃ i₃ < sources.length, i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
          rw [hw.hsrc_len]
          by_cases h0 : 0 ≠ i₁ ∧ 0 ≠ i₂
          · exact ⟨0, by omega, h0.1, h0.2⟩
          · by_cases h1 : 1 ≠ i₁ ∧ 1 ≠ i₂
            · exact ⟨1, by omega, h1.1, h1.2⟩
            · exact ⟨2, by omega, by omega, by omega⟩
        rcases hex3 with ⟨i₃, hi₃, h31, h32⟩
        let s₃ : {z // z ∈ T.vertices} := ⟨sources[i₃]'hi₃, hw.hsrc_mem _ (List.getElem_mem _)⟩
        have hf1 := hw.hsrc_fork u.1 hus
        have hf2 := hw.hsrc_fork v.1 hvs
        have hf3 := hw.hsrc_fork s₃.1 (List.getElem_mem _)
        exact obs_sources_nonadjacent hT ⟨hf1.2.2.1, hf1.2.2.2.1⟩ ⟨hf2.2.2.1, hf2.2.2.2.1⟩
          ⟨hf3.2.2.1, hf3.2.2.2.1⟩
          (fun h => hne12 (hw.hsrc_nodup.getElem_inj_iff.mp
            (h1e.trans ((congrArg Subtype.val h).trans h2e.symm))))
          (fun h => h31.symm (hw.hsrc_nodup.getElem_inj_iff.mp
            (h1e.trans (congrArg Subtype.val h))))
          (fun h => h32.symm (hw.hsrc_nodup.getElem_inj_iff.mp
            (h2e.trans (congrArg Subtype.val h))))
          huv_adj
      by_cases huC : u.1 ∈ C
      · have hvC : v.1 ∉ C := fun h => hnot_both ⟨huC, h⟩
        let uS := liftEnd v u hvC huv_adj.symm
        let vS := embOdd ⟨v, hvC⟩
        have hadjS : S.coe.Adj uS vS := (hliftEnd_adj v u hvC huv_adj.symm).symm
        let q : S.coe.Walk uS vS := SimpleGraph.Walk.cons hadjS SimpleGraph.Walk.nil
        have hqp : q.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by simp [S.coe.ne_of_adj hadjS])
        have hql : q.length = t := by simp [q, ht_eq1]
        have hqi : ∀ i, 0 < i → i < q.length → S.coe.degree (q.getVert i) = 2 := by
          intro i hi1 hi2; omega
        have hqe : IsExternalS q := ⟨fun i hi1 hi2 => by omega, fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; right
          simp only [q, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero,
            vS, embOdd]; omega⟩
        obtain ⟨huS3, hvS3⟩ := htwoPath_ends_deg3 q hqp hql hqi hqe
          (hliftEnd_par v u hvC huv_adj.symm) (fun hnc => absurd huC hnc)
          (fun hc => absurd hc hvC) (fun _ => hdeg_odd v hvC) hu3 hv3
        have hp_u := hlift_prop v u hvC huv_adj.symm
        exact ⟨uS, vS, q, ⟨hqp, hql, ht1, by omega, by omega,
            fun i hi1 hi2 => hqi i hi1 (by rw [hql]; exact hi2)⟩, huS3, hvS3, hqe,
          hp_u.1, hp_u.2, fun _ => rfl, fun hc => absurd hc hvC⟩
      · let uS := embOdd ⟨u, huC⟩
        let vS := liftEnd u v huC huv_adj
        have hadjS : S.coe.Adj uS vS := hliftEnd_adj u v huC huv_adj
        let q : S.coe.Walk uS vS := SimpleGraph.Walk.cons hadjS SimpleGraph.Walk.nil
        have hqp : q.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by simp [S.coe.ne_of_adj hadjS])
        have hql : q.length = t := by simp [q, ht_eq1]
        have hqi : ∀ i, 0 < i → i < q.length → S.coe.degree (q.getVert i) = 2 := by
          intro i hi1 hi2; omega
        have hqe : IsExternalS q := ⟨fun i hi1 hi2 => by omega, fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; left
          simp only [q, SimpleGraph.Walk.getVert_zero, uS, embOdd]; omega⟩
        obtain ⟨huS3, hvS3⟩ := htwoPath_ends_deg3 q hqp hql hqi hqe
          (fun hc => absurd hc huC) (fun _ => hdeg_odd u huC)
          (hliftEnd_par u v huC huv_adj) (fun hnc => by
            have hvS_eq : vS = embOdd ⟨v, hnc⟩ := by
              dsimp only [vS, liftEnd]; simp only [hnc, ↓reduceDIte]
            rw [congrArg (fun z => S.coe.degree z) hvS_eq]; exact hdeg_odd v hnc) hu3 hv3
        have hp_v := hlift_prop u v huC huv_adj
        exact ⟨uS, vS, q, ⟨hqp, hql, ht1, by omega, by omega,
            fun i hi1 hi2 => hqi i hi1 (by rw [hql]; exact hi2)⟩, huS3, hvS3, hqe,
          fun _ => rfl, fun hc => absurd hc huC, hp_v.1, hp_v.2⟩
    · -- `t ≥ 2`: every internal vertex `p.getVert i` (`0 < i < t`) is `∉ C`!
      have ht2 : 2 ≤ t := by omega
      have hint_nc := fork_nonRay_twoPath_int_not_C hT hw hp hu3 hv3
      have h1nc : (p.getVert 1).1 ∉ C := hint_nc 1 (by omega) (by omega)
      have htm1_nc : (p.getVert (t - 1)).1 ∉ C := hint_nc (t - 1) (by omega) (by omega)
      have h1adj : T.induced.Adj (p.getVert 1) u := by
        have := (p.adj_getVert_succ (i := 0) (by omega)).symm; rwa [p.getVert_zero] at this
      have htm1_adj : T.induced.Adj (p.getVert (t - 1)) v := by
        have := p.adj_getVert_succ (i := t - 1) (by omega)
        rwa [show t - 1 + 1 = p.length by omega, p.getVert_length] at this
      let uS := liftEnd (p.getVert 1) u h1nc h1adj
      let vS := liftEnd (p.getVert (t - 1)) v htm1_nc htm1_adj
      let f : Fin (t + 1) → S.verts := fun j =>
        if hj0 : j.1 = 0 then uS
        else if hjL : j.1 = t then vS
        else embOdd ⟨p.getVert j.1, hint_nc j.1 (by omega) (by omega)⟩
      have hf_inj : Function.Injective f := fun j₁ j₂ h => by
        dsimp only [f] at h
        have hne_uv : u ≠ v := fun heq => by
          have heq' : p.getVert 0 = p.getVert p.length :=
            (p.getVert_zero.trans heq).trans p.getVert_length.symm
          rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
            SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at heq'
          have := hp.1.support_nodup.getElem_inj_iff.mp heq'; omega
        have hne_end_int : ∀ (w y : {z // z ∈ T.vertices}) (hw' : w.1 ∉ C)
            (hadj : T.induced.Adj w y) (k' : ℕ) (hk1 : 0 < k') (hk2 : k' < t)
            (hy_eq : y = u ∨ y = v),
            liftEnd w y hw' hadj ≠ embOdd ⟨p.getVert k', hint_nc k' hk1 (by omega)⟩ := by
          intro w y hw' hadj k' hk1 hk2 hy_eq heq'
          dsimp only [liftEnd] at heq'
          split_ifs at heq' with hyC
          · have := congrArg (fun z : S.verts => z.1.1) heq'; dsimp only [embOdd] at this; omega
          · have he := congrArg Subtype.val (hembOdd_inj heq')
            dsimp only at he
            rcases hy_eq with rfl | rfl
            · have he' : p.getVert 0 = p.getVert k' := p.getVert_zero.trans he
              rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
                SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at he'
              have := hp.1.support_nodup.getElem_inj_iff.mp he'; omega
            · have he' : p.getVert p.length = p.getVert k' := p.getVert_length.trans he
              rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
                SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at he'
              have := hp.1.support_nodup.getElem_inj_iff.mp he'; omega
        split_ifs at h with h1 h2 h2 h3 h4 h4 h5 h6
        · exact Fin.ext (by omega)
        · exact absurd (hliftEnd_src_inj u v _ _ h1nc htm1_nc h1adj htm1_adj hu3 hv3 h) hne_uv
        · exact absurd h (hne_end_int _ u h1nc h1adj j₂.1 (by omega) (by omega) (Or.inl rfl))
        · exact absurd (hliftEnd_src_inj u v _ _ h1nc htm1_nc h1adj htm1_adj hu3 hv3 h.symm) hne_uv
        · exact Fin.ext (by omega)
        · exact absurd h (hne_end_int _ v htm1_nc htm1_adj j₂.1 (by omega) (by omega) (Or.inr rfl))
        · exact absurd h.symm (hne_end_int _ u h1nc h1adj j₁.1 (by omega) (by omega) (Or.inl rfl))
        · exact absurd h.symm
            (hne_end_int _ v htm1_nc htm1_adj j₁.1 (by omega) (by omega) (Or.inr rfl))
        · have he := congrArg Subtype.val (hembOdd_inj h)
          dsimp only at he
          rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
            SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at he
          exact Fin.ext (hp.1.support_nodup.getElem_inj_iff.mp he)
      have hf_adj : ∀ j : Fin t, S.coe.Adj (f j.castSucc) (f j.succ) := fun j => by
        dsimp only [f]
        by_cases hj0 : j.1 = 0
        · simp only [Fin.val_castSucc, hj0, ↓reduceDIte, Fin.val_succ,
            show ¬(0 + 1 = 0) by omega, show ¬(0 + 1 = t) by omega]
          exact (hliftEnd_adj (p.getVert 1) u h1nc h1adj).symm
        · by_cases hjL : j.1 + 1 = t
          · simp only [Fin.val_castSucc, hj0, show ¬(j.1 = t) by omega, ↓reduceDIte,
              Fin.val_succ, hjL, show ¬(t = 0) by omega]
            have hje : j.1 = t - 1 := by omega
            have heq_w : embOdd ⟨p.getVert j.1, hint_nc j.1 (by omega) (by omega)⟩ =
                embOdd ⟨p.getVert (t - 1), htm1_nc⟩ := by
              congr 1; exact Subtype.ext (by dsimp only; rw [hje])
            rw [heq_w]; exact hliftEnd_adj (p.getVert (t - 1)) v htm1_nc htm1_adj
          · simp only [Fin.val_castSucc, hj0, show ¬(j.1 = t) by omega, ↓reduceDIte,
              Fin.val_succ, show ¬(j.1 + 1 = 0) by omega, hjL]
            exact hodd_adj _ _ _ _ (p.adj_getVert_succ (by omega))
      have hf0 : f 0 = uS := by simp [f]
      have hft : f ⟨t, by omega⟩ = vS := by simp [f, show t ≠ 0 by omega]
      let q : S.coe.Walk uS vS := (walkOfPath f hf_adj).copy hf0 hft
      have hqp : q.IsPath := by
        have hcp : ∀ {a₁ a₂ b₁ b₂ : S.verts} (h1 : a₁ = a₂) (h2 : b₁ = b₂)
            (W : S.coe.Walk a₁ b₁), W.IsPath → (W.copy h1 h2).IsPath := by
          rintro _ _ _ _ rfl rfl W hW; exact hW
        exact hcp hf0 hft _ (walkOfPath_isPath f hf_inj hf_adj)
      have hql : q.length = t := by rw [SimpleGraph.Walk.length_copy, walkOfPath_length]
      have hq_gv : ∀ j (hj : j ≤ t), q.getVert j = f ⟨j, by omega⟩ := fun j hj => by
        rw [SimpleGraph.Walk.getVert_copy, walkOfPath_getVert f hf_adj j hj]
      have hqi : ∀ i, 0 < i → i < q.length → S.coe.degree (q.getVert i) = 2 := fun i hi1 hi2 => by
        have hfi : f ⟨i, by omega⟩ = embOdd ⟨p.getVert i, hint_nc i (by omega) (by omega)⟩ := by
          dsimp only [f]; simp only [show i ≠ 0 by omega, show i ≠ t by omega, ↓reduceDIte]
        rw [congrArg (fun v => S.coe.degree v) ((hq_gv i (by omega)).trans hfi)]
        exact (hdeg_odd (p.getVert i) (hint_nc i (by omega) (by omega))).trans
          (hp.2.2.2.2.2 i hi1 (by omega))
      have hqe : IsExternalS q := by
        refine ⟨fun i hi1 hi2 => ?_, fun i hi => ?_⟩
        · rw [hq_gv i (by omega)]; dsimp only [f]
          simp only [show i ≠ 0 by omega, show i ≠ t by omega, ↓reduceDIte]
          dsimp only [embOdd]; omega
        · by_cases hi0 : i = 0
          · right; rw [hq_gv (i + 1) (by omega)]; dsimp only [f]
            simp only [show i + 1 ≠ 0 by omega, show i + 1 ≠ t by omega, ↓reduceDIte]
            dsimp only [embOdd]; omega
          · left; rw [hq_gv i (by omega)]; dsimp only [f]
            simp only [show i ≠ 0 by omega, show i ≠ t by omega, ↓reduceDIte]
            dsimp only [embOdd]; omega
      obtain ⟨huS3, hvS3⟩ := htwoPath_ends_deg3 q hqp hql hqi hqe
        (hliftEnd_par _ u h1nc h1adj)
        (fun hnc => by
          have huS_eq : uS = embOdd ⟨u, hnc⟩ := by
            dsimp only [uS, liftEnd]; simp only [hnc, ↓reduceDIte]
          rw [congrArg (fun z => S.coe.degree z) huS_eq]; exact hdeg_odd u hnc)
        (hliftEnd_par _ v htm1_nc htm1_adj)
        (fun hnc => by
          have hvS_eq : vS = embOdd ⟨v, hnc⟩ := by
            dsimp only [vS, liftEnd]; simp only [hnc, ↓reduceDIte]
          rw [congrArg (fun z => S.coe.degree z) hvS_eq]; exact hdeg_odd v hnc)
        hu3 hv3
      have hp_u := hlift_prop (p.getVert 1) u h1nc h1adj
      have hp_v := hlift_prop (p.getVert (t - 1)) v htm1_nc htm1_adj
      exact ⟨uS, vS, q, ⟨hqp, hql, ht1, by omega, by omega,
          fun i hi1 hi2 => hqi i hi1 (by rw [hql]; exact hi2)⟩, huS3, hvS3, hqe,
        hp_u.1, hp_u.2, hp_v.1, hp_v.2⟩
  -- Count on `twoPathPairs S.coe t`!
  have hpart2 : ∀ (u v : S.verts) (q : S.coe.Walk u v),
      IsTwoPath S.coe t q → 3 ≤ S.coe.degree u → 3 ≤ S.coe.degree v → IsExternalS q := by
    let TTP := twoPathPairs T.induced t
    let imgTP : Finset (S.verts × S.verts) := TTP.attach.image fun ⟨uv, huv⟩ =>
      ((hlift_tp uv huv).choose, (hlift_tp uv huv).choose_spec.choose)
    have himg_sub : imgTP ⊆ twoPathPairs S.coe t := by
      intro p hp; rw [Finset.mem_image] at hp
      rcases hp with ⟨⟨uv, huv⟩, _, rfl⟩
      obtain ⟨qS, hqS2, huS3, hvS3, _⟩ := (hlift_tp uv huv).choose_spec.choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨qS, hqS2, huS3, hvS3⟩⟩
    have himg_inj : Function.Injective (fun x : {uv // uv ∈ TTP} =>
        ((hlift_tp x.1 x.2).choose, (hlift_tp x.1 x.2).choose_spec.choose)) := by
      intro ⟨⟨u₁, v₁⟩, h1⟩ ⟨⟨u₂, v₂⟩, h2⟩ heq
      have hu_eq : (hlift_tp (u₁, v₁) h1).choose = (hlift_tp (u₂, v₂) h2).choose :=
        congrArg Prod.fst heq
      have hv_eq : (hlift_tp (u₁, v₁) h1).choose_spec.choose =
          (hlift_tp (u₂, v₂) h2).choose_spec.choose := congrArg Prod.snd heq
      have hsp1 := (hlift_tp (u₁, v₁) h1).choose_spec.choose_spec
      have hsp2 := (hlift_tp (u₂, v₂) h2).choose_spec.choose_spec
      have hd1 := (Finset.mem_filter.mp h1).2
      have hd2 := (Finset.mem_filter.mp h2).2
      have hcoord : ∀ (a₁ a₂ : {z // z ∈ T.vertices}) (zS : S.verts),
          3 ≤ T.induced.degree a₁ → 3 ≤ T.induced.degree a₂ →
          (∀ hnc : a₁.1 ∉ C, zS = embOdd ⟨a₁, hnc⟩) →
          (a₁.1 ∈ C → zS.1.1 % 2 = 0 ∧ ∃ g ∈ x.host.vertices, zS.1.1 = 2 * g ∧
            lookupCol x.host x.colList g = coreVal coreMap a₁.1) →
          (∀ hnc : a₂.1 ∉ C, zS = embOdd ⟨a₂, hnc⟩) →
          (a₂.1 ∈ C → zS.1.1 % 2 = 0 ∧ ∃ g ∈ x.host.vertices, zS.1.1 = 2 * g ∧
            lookupCol x.host x.colList g = coreVal coreMap a₂.1) → a₁ = a₂ := by
        intro a₁ a₂ zS ha₁ ha₂ h1nc h1c h2nc h2c
        by_cases c1 : a₁.1 ∈ C <;> by_cases c2 : a₂.1 ∈ C
        · obtain ⟨_, g₁, _, hg1, hc1⟩ := h1c c1
          obtain ⟨_, g₂, _, hg2, hc2⟩ := h2c c2
          have hg : g₁ = g₂ := by omega
          have hcv : coreVal coreMap a₁.1 = coreVal coreMap a₂.1 := by rw [← hc1, ← hc2, hg]
          exact Subtype.ext (hsrc_inj
            ((forkCoreVerts_deg_ge3_iff hT hw c1).mp ha₁)
            ((forkCoreVerts_deg_ge3_iff hT hw c2).mp ha₂) hcv)
        · exfalso; have h1e := (h1c c1).1; have h2e := h2nc c2
          rw [h2e] at h1e; dsimp only [embOdd] at h1e; omega
        · exfalso; have h2e := (h2c c2).1; have h1e := h1nc c1
          rw [h1e] at h2e; dsimp only [embOdd] at h2e; omega
        · exact congrArg Subtype.val (hembOdd_inj ((h1nc c1).symm.trans (h2nc c2)))
      have hu : u₁ = u₂ := hcoord u₁ u₂ _ hd1.choose_spec.2.1 hd2.choose_spec.2.1
        hsp1.choose_spec.2.2.2.2.1 hsp1.choose_spec.2.2.2.2.2.1
        (hu_eq ▸ hsp2.choose_spec.2.2.2.2.1) (hu_eq ▸ hsp2.choose_spec.2.2.2.2.2.1)
      have hv : v₁ = v₂ := hcoord v₁ v₂ _ hd1.choose_spec.2.2 hd2.choose_spec.2.2
        hsp1.choose_spec.2.2.2.2.2.2.1 hsp1.choose_spec.2.2.2.2.2.2.2
        (hv_eq ▸ hsp2.choose_spec.2.2.2.2.2.2.1) (hv_eq ▸ hsp2.choose_spec.2.2.2.2.2.2.2)
      exact Subtype.ext (Prod.ext hu hv)
    have himg_card : imgTP.card = TTP.card := by
      rw [Finset.card_image_of_injective _ himg_inj, Finset.card_attach]
    have hiso_tp := iso_twoPathPairs_card eIso t
    have himg_eq : imgTP = twoPathPairs S.coe t :=
      Finset.eq_of_subset_of_card_le himg_sub (by dsimp only [TTP] at himg_card; omega)
    intro u v q hq hu3 hv3
    have huv_in : (u, v) ∈ imgTP := by
      rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, hq, hu3, hv3⟩⟩
    rw [Finset.mem_image] at huv_in
    rcases huv_in with ⟨⟨uv, huv⟩, _, heq⟩
    have hu_e : (hlift_tp uv huv).choose = u := congrArg Prod.fst heq
    have hv_e : (hlift_tp uv huv).choose_spec.choose = v := congrArg Prod.snd heq
    obtain ⟨qS, hqS2, _, _, hqS_ext, _⟩ := (hlift_tp uv huv).choose_spec.choose_spec
    let qS' : S.coe.Walk u v := qS.copy hu_e hv_e
    have hqS'_path : qS'.IsPath := by
      have hcp : ∀ {a₁ a₂ b₁ b₂ : S.verts} (h1 : a₁ = a₂) (h2 : b₁ = b₂)
          (W : S.coe.Walk a₁ b₁), W.IsPath → (W.copy h1 h2).IsPath := by
        rintro _ _ _ _ rfl rfl W hW; exact hW
      exact hcp hu_e hv_e qS hqS2.1
    have hq_eq : q = qS' :=
      (hS_tree.uniquePath_eq_of_isPath hq.1).trans
        (hS_tree.uniquePath_eq_of_isPath hqS'_path).symm
    rw [hq_eq]
    refine ⟨fun i hi1 hi2 => ?_, fun i hi => ?_⟩
    · rw [SimpleGraph.Walk.length_copy] at hi2
      rw [SimpleGraph.Walk.getVert_copy]; exact hqS_ext.1 i hi1 hi2
    · rw [SimpleGraph.Walk.length_copy] at hi
      rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_copy]; exact hqS_ext.2 i hi
  exact ⟨hpart1, hpart2⟩

/-- **Lemma `lem:anotherlongRays`** (`arXiv:2301.01696`, Section 4.3, `main.tex:1744`):
for any `t > b`, if every `2`-path of length `> t` in `S` is external, then every `2`-path
(ray or non-ray) of length `t` in `S` is external, and every length-`t` ray has an ODD leaf. -/
theorem lem_anotherlongRays {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    [S.coe.LocallyFinite]
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    (t : ℕ) (hbt : b < t)
    (hIH_ray : ∀ t' > t, ∀ (s ℓ : S.verts) (q : S.coe.Walk s ℓ), IsRay S.coe t' q → IsExternalS q)
    (hIH_tp : ∀ t' > t, ∀ (u v : S.verts) (q : S.coe.Walk u v),
      IsTwoPath S.coe t' q → 3 ≤ S.coe.degree u → 3 ≤ S.coe.degree v → IsExternalS q) :
    (∀ (s ℓ : S.verts) (q : S.coe.Walk s ℓ), IsRay S.coe t q →
      IsExternalS q ∧ ℓ.1.1 % 2 = 1) ∧
    (∀ (u v : S.verts) (q : S.coe.Walk u v),
      IsTwoPath S.coe t q → 3 ≤ S.coe.degree u → 3 ≤ S.coe.degree v → IsExternalS q) := by
  classical
  have hch_empty : forkChosenLeaves hw t = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ; rw [forkChosenLeaves, Finset.mem_filter] at hℓ
    have := hw.hab
    rcases hℓ.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hstep := fork_external_step hT hw hspec hcross_src hIso hRain t
    (by have := hw.ha; have := hw.hab; omega)
    ∅ (Finset.empty_subset _) (fun _ h => absurd h (Finset.notMem_empty _))
    (by rw [hch_empty]; rfl) (fun _ _ _ _ h => absurd h (Finset.notMem_empty _))
    (fun t' ht' s ℓ q hq _ => hIH_ray t' ht' s ℓ q hq) hIH_tp
  exact ⟨fun s ℓ q hq => hstep.1 s ℓ q hq (Finset.notMem_empty _), hstep.2⟩

/-- **Lemma `lem:longRays`** (`arXiv:2301.01696`, Section 4.3, `main.tex:1770`):
for EVERY `t > b`, every `2`-path (ray or non-ray) of length `t` in `S` is external, and every
ray of length `t > b` in `S` has an ODD leaf. -/
theorem lem_longRays {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance}
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    [S.coe.LocallyFinite]
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S) :
    ∀ t > b,
      (∀ (s ℓ : S.verts) (q : S.coe.Walk s ℓ), IsRay S.coe t q →
        IsExternalS q ∧ ℓ.1.1 % 2 = 1) ∧
      (∀ (u v : S.verts) (q : S.coe.Walk u v),
        IsTwoPath S.coe t q → 3 ≤ S.coe.degree u → 3 ≤ S.coe.degree v → IsExternalS q) := by
  classical
  -- Downward strong induction on `n = Fintype.card S.verts - t`!
  suffices ∀ n t, b < t → Fintype.card S.verts - t ≤ n →
      (∀ (s ℓ : S.verts) (q : S.coe.Walk s ℓ), IsRay S.coe t q →
        IsExternalS q ∧ ℓ.1.1 % 2 = 1) ∧
      (∀ (u v : S.verts) (q : S.coe.Walk u v),
        IsTwoPath S.coe t q → 3 ≤ S.coe.degree u → 3 ≤ S.coe.degree v → IsExternalS q) from
    fun t hbt => this (Fintype.card S.verts - t) t hbt le_rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t hbt hle
    by_cases hbig : Fintype.card S.verts ≤ t
    · -- No simple path in `S` can have length `t ≥ Fintype.card S.verts`!
      have hno : ∀ {u v : S.verts} (q : S.coe.Walk u v), IsTwoPath S.coe t q → False := by
        intro u v q hq
        have hc := Finset.card_le_univ q.support.toFinset
        rw [List.toFinset_card_of_nodup hq.1.support_nodup, SimpleGraph.Walk.length_support,
          hq.2.1] at hc
        omega
      exact ⟨fun _ _ q hq => absurd hq.1 (hno q), fun _ _ q hq _ _ => absurd hq (hno q)⟩
    · exact lem_anotherlongRays hT hw hspec hcross_src hIso hRain t hbt
        (fun t' ht' s ℓ q hq => (ih (Fintype.card S.verts - t') (by omega) t' (by omega) le_rfl).1
          s ℓ q hq |>.1)
        (fun t' ht' u v q hq hu hv =>
          (ih (Fintype.card S.verts - t') (by omega) t' (by omega) le_rfl).2 u v q hq hu hv)

end ForkExternal

end Papers.arxiv_2301_01696
