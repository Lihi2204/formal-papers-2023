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

public import Papers.arxiv_2301_01696.TreeCaseStarCore
public import Papers.arxiv_2301_01696.TreeCaseStarAux

import Mathlib.Tactic.Linarith

/-!
# Section 4.2 (Unbounded Star Number): Unique Fracture, Counting Bijection, and `⊕W[1]`-Hardness

This module completes Section 4.2 of `arXiv:2301.01696`:
1. `lem_unique_fracture_caseStar` (`lem:unique_fracture_caseStar`): every rainbow `T`-copy `S` in
   `quotientHost ((T, starCoreMap k d rays), x)` induces the exact target fracture `coreFracture`
   (and attaches every cross edge at the corresponding core ray endpoint).
2. `lem_success_stars` (`lem:success_stars`): exact cardinality equality (hence mod-2 parity
   equality) between rainbow `T`-copies in `quotientHost` and `#ColEmb((Q_star ♯ τ, c_τ) → (G, c))`.
3. `lem_TreeHardnessCaseStar` (`lem:TreeHardnessCaseStar`): unconditional `⊕W[1]`-hardness of
   `ParitySub 𝒯` for every recursively enumerable class `𝒯` of trees of unbounded star number.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. Coordinate & Graph Properties of a `StarWitness` -/
/-! ### 3. Unique Fracture (`lem:unique_fracture_caseStar`) & Counting (`lem:success_stars`) -/

section StarUniqueFracture

/-- **Combined rigidity for Section 4.2**: every rainbow `T`-copy `S` in `quotientHost` induces the
canonical fracture `coreFracture hspec` AND matches every cross-edge target with the core endpoint
of the adjacent core edge. -/
private theorem star_rainbow_rigid {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays)
    (hspec : QuotientCoreSpec T (starQ k d) (starCoreMap k d rays))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = starQ k d)
    {S : (quotientHost ((T, starCoreMap k d rays), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, starCoreMap k d rays), x)).2.IsRainbow S) :
    rainbow_inducedFracture hspec hIso hRain = coreFracture hspec ∧
    ∀ {z y y' : ℕ} (hz : z ∈ T.vertices) (hzn : z ∉ coreVerts (starCoreMap k d rays))
      (hy : y ∈ coreVerts (starCoreMap k d rays)) (hy' : y' ∈ coreVerts (starCoreMap k d rays))
      (hzy : T.toSimpleGraph.Adj z y) (hyy' : T.toSimpleGraph.Adj y y'),
      rainbow_crossTarget hspec hIso hRain hz hzn hy hzy =
        rainbow_coreEndpt hspec hIso hRain hy hy' hyy' := by
  classical
  let coreMap := starCoreMap k d rays
  let C := coreVerts coreMap
  set N := 2 * k * (2 * k) with hN_def
  have hk : 2 ≤ k := hw.hk
  have hd : 3 ≤ d := hw.hd
  have hs_nc : s ∉ C := starWitness_s_not_mem_core hT hw
  have hIsoE : S.coe ≃g T.induced := Classical.choice hIso
  have hS_tree : S.coe.IsTree := by
    have : Nonempty S.verts := ⟨hIsoE.symm ⟨s, hw.hs⟩⟩
    refine ⟨⟨fun u v => ?_⟩, fun u p hp => ?_⟩
    · obtain ⟨w⟩ := hT.1.preconnected (hIsoE u) (hIsoE v)
      exact ⟨(w.map hIsoE.symm.toHom).copy (hIsoE.symm_apply_apply u) (hIsoE.symm_apply_apply v)⟩
    · exact hT.2 (p.map hIsoE.toHom) (by
        rw [SimpleGraph.Walk.isCycle_def] at hp ⊢
        refine ⟨?_, fun hnil => hp.2.1 (by cases p <;> simp at hnil ⊢), ?_⟩
        · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
          exact hp.1.edges_nodup.map (Sym2.map.injective hIsoE.injective)
        · rw [SimpleGraph.Walk.support_map]
          cases hsp : p.support with
          | nil => exact absurd hsp (SimpleGraph.Walk.support_ne_nil p)
          | cons a l => rw [hsp] at hp; simpa using hp.2.2.map hIsoE.injective)
  let NonCore := {t : {v // v ∈ T.vertices} // t.1 ∉ C}
  let embOdd : NonCore → S.verts := fun t =>
    let hm := quotientRainbow_nonCore_mem hspec hIso hRain t.1.2 t.2
    ⟨⟨2 * t.1.1 + 1, hm.choose⟩, hm.choose_spec⟩
  have hembOdd_val : ∀ t : NonCore, (embOdd t).1.1 = 2 * t.1.1 + 1 := fun _ => rfl
  have hembOdd_inj : Function.Injective embOdd := fun t₁ t₂ h => by
    have hv := congrArg (fun w : S.verts => w.1.1) h; simp only [hembOdd_val] at hv
    exact Subtype.ext (Subtype.ext (by omega))
  have hodd_eq_emb : ∀ u : S.verts, u.1.1 % 2 = 1 → ∃ t : NonCore, u = embOdd t := by
    intro u hmod
    rcases (quotientHost_mem_vertices_iff u.1.1).mp u.1.2 with ⟨_, _, hge⟩ | ⟨t, htV, htNC, hte⟩
    · omega
    · exact ⟨⟨⟨t, htV⟩, htNC⟩, Subtype.ext (Subtype.ext (by rw [hte, hembOdd_val]))⟩
  let aVM : ∀ v m, v < N → m < 6 → {g // g ∈ x.host.vertices} := fun v m hv hm =>
    rainbow_crossTarget hspec hIso hRain hw.hs hs_nc
      (starWitness_mem_coreVerts.mpr ⟨v, hv, m, hm, 0, by omega, rfl⟩)
      (starWitness_adj_s_zero hT hw hv hm)
  let aVMVert : ∀ v m, v < N → m < 6 → S.verts := fun v m hv hm =>
    let hsp := (rainbow_crossTarget_spec hspec hIso hRain hw.hs hs_nc
      (starWitness_mem_coreVerts.mpr ⟨v, hv, m, hm, 0, by omega, rfl⟩)
      (starWitness_adj_s_zero hT hw hv hm)).2
    ⟨⟨2 * (aVM v m hv hm).1, hsp.choose_spec.choose⟩, S.edge_vert hsp.choose_spec.choose_spec.symm⟩
  have haVM_col : ∀ v m hv hm,
      lookupCol x.host x.colList (aVM v m hv hm).1 = starRayImg k d v m 0 := fun v m hv hm =>
    ((rainbow_crossTarget_spec hspec hIso hRain hw.hs hs_nc
      (starWitness_mem_coreVerts.mpr ⟨v, hv, m, hm, 0, by omega, rfl⟩)
      (starWitness_adj_s_zero hT hw hv hm)).1).trans (starWitness_coreVal hT hw hv hm (by omega))
  have haVM_inj : ∀ v₁ m₁ hv₁ hm₁ v₂ m₂ hv₂ hm₂,
      (aVM v₁ m₁ hv₁ hm₁).1 = (aVM v₂ m₂ hv₂ hm₂).1 → v₁ = v₂ ∧ m₁ = m₂ :=
    fun v₁ m₁ hv₁ hm₁ v₂ m₂ hv₂ hm₂ heq =>
      starRayImg_zero_inj hd hm₁ hm₂ (by rw [← haVM_col v₁ m₁ hv₁ hm₁, ← haVM_col v₂ m₂ hv₂ hm₂,
        heq])
  obtain ⟨hcross_raw, hray_raw⟩ := star_rainbow_phase1 hT hw hspec hx hpat hIso hRain
  have hcross_S_only : ∀ (t : NonCore) (u : S.verts),
      u.1.1 % 2 = 0 → S.coe.Adj (embOdd t) u →
      t.1.1 = s ∧ ∃ (v : ℕ) (hv : v < N) (m : ℕ) (hm : m < 6), u = aVMVert v m hv hm := by
    intro t u hu_ev hadj
    obtain ⟨hts, v, hv, m, hm, huv⟩ := hcross_raw (embOdd t) u (by simp [hembOdd_val]) hu_ev hadj
    exact ⟨by simp only [hembOdd_val] at hts; omega, v, hv, m, hm, Subtype.ext (Subtype.ext huv)⟩
  have hall_aVM_ray : ∀ v m (hv : v < N) (hm : m < 6),
      IsRayNbrLen S.coe (embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩) (aVMVert v m hv hm) d := fun v m hv hm =>
    hray_raw _ _ v hv m hm rfl rfl
  have hdeg_eq_of_eq : ∀ {V : Type} (G : SimpleGraph V) {u v : V} (h : u = v)
      [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)],
      G.degree u = G.degree v := by
    intro V G u v h i₁ i₂; subst h; congr 1; exact Subsingleton.elim i₁ i₂
  -- Step 4: Extract the `6 * N` length-`d` rays `P v m : Fin (d + 1) → S.verts`, show their tails
  -- partition all even vertices of `S`, and identify the `Q`-colour of every single vertex!
  let sVert : S.verts := embOdd ⟨⟨s, hw.hs⟩, hs_nc⟩
  let rayWalk : ∀ (v : Fin N) (m : Fin 6),
      Σ (ℓ : S.verts), S.coe.Walk sVert ℓ := fun v m =>
    let h := hall_aVM_ray v.1 m.1 v.2 m.2
    ⟨h.2.choose, h.2.choose_spec.choose⟩
  have hrayWalk_spec : ∀ (v : Fin N) (m : Fin 6),
      IsTwoPath S.coe d (rayWalk v m).2 ∧ S.coe.degree (rayWalk v m).1 = 1 ∧
      (rayWalk v m).2.getVert 1 = aVMVert v.1 m.1 v.2 m.2 := fun v m => by
    have hsp := (hall_aVM_ray v.1 m.1 v.2 m.2).2.choose_spec.choose_spec
    exact ⟨hsp.1.1, hsp.1.2.2, hsp.2⟩
  let P : Fin N → Fin 6 → ℕ → S.verts := fun v m t => (rayWalk v m).2.getVert t
  have hP0 : ∀ v m, P v m 0 = sVert := fun v m => SimpleGraph.Walk.getVert_zero _
  have hP1 : ∀ v m, P v m 1 = aVMVert v.1 m.1 v.2 m.2 := fun v m => (hrayWalk_spec v m).2.2
  have hP_adj : ∀ v m t, t < d → S.coe.Adj (P v m t) (P v m (t + 1)) := fun v m t ht =>
    (rayWalk v m).2.adj_getVert_succ (by rw [(hrayWalk_spec v m).1.2.1]; exact ht)
  have hP_deg2 : ∀ v m t, 1 ≤ t → t < d → S.coe.degree (P v m t) = 2 := fun v m t h1 h2 =>
    (hrayWalk_spec v m).1.2.2.2.2.2 t h1 h2
  have hP_deg1 : ∀ v m, S.coe.degree (P v m d) = 1 := fun v m => by
    have hld : P v m d = (rayWalk v m).1 :=
      (congrArg (rayWalk v m).2.getVert (hrayWalk_spec v m).1.2.1.symm).trans
        (rayWalk v m).2.getVert_length
    exact (hdeg_eq_of_eq S.coe hld).trans (hrayWalk_spec v m).2.1
  have hP_inj_on_ray : ∀ v m t₁ t₂, t₁ ≤ d → t₂ ≤ d → P v m t₁ = P v m t₂ → t₁ = t₂ := by
    intro v m t₁ t₂ h1 h2 heq
    have hlen := (hrayWalk_spec v m).1.2.1
    have hnd := (hrayWalk_spec v m).1.1.support_nodup
    have hsp : (rayWalk v m).2.support[t₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        (rayWalk v m).2.support[t₂]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega),
        ← SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega)]
      exact heq
    exact hnd.getElem_inj_iff.mp hsp
  -- Every `P v m (t + 1)` (`t < d`) is an even vertex of `S`.
  have hP_even : ∀ v m t, t < d → (P v m (t + 1)).1.1 % 2 = 0 := by
    intro v m t
    induction t with
    | zero =>
      intro _; rw [hP1]
      change (2 * (aVM v.1 m.1 v.2 m.2).1) % 2 = 0; omega
    | succ r ih =>
      intro hr
      have hr_ev := ih (by omega)
      by_contra hodd
      have hodd' : (P v m (r + 2)).1.1 % 2 = 1 := by
        have : r + 1 + 1 = r + 2 := by omega
        rw [this] at hodd; omega
      obtain ⟨t', ht'⟩ := hodd_eq_emb (P v m (r + 2)) hodd'
      have hadj := (hP_adj v m (r + 1) (by omega)).symm
      rw [ht'] at hadj
      have ht's := (hcross_S_only t' (P v m (r + 1)) hr_ev hadj).1
      have heq0 : P v m (r + 2) = P v m 0 := by
        rw [ht', hP0]; congr 1; exact Subtype.ext (Subtype.ext ht's)
      have := hP_inj_on_ray v m (r + 2) 0 (by omega) (by omega) heq0
      omega
  -- Tails `{P v m (t + 1) | t < d}` are pairwise disjoint across `(v, m, t)`!
  have hP_inj : ∀ v₁ m₁ t₁ v₂ m₂ t₂, t₁ < d → t₂ < d →
      P v₁ m₁ (t₁ + 1) = P v₂ m₂ (t₂ + 1) → v₁ = v₂ ∧ m₁ = m₂ ∧ t₁ = t₂ := by
    intro v₁ m₁ t₁ v₂ m₂ t₂ ht₁ ht₂ heq
    let htake1 := (rayWalk v₁ m₁).2.takeUntil (P v₁ m₁ (t₁ + 1))
      ((rayWalk v₁ m₁).2.getVert_mem_support (t₁ + 1))
    let htake2 := (rayWalk v₂ m₂).2.takeUntil (P v₂ m₂ (t₂ + 1))
      ((rayWalk v₂ m₂).2.getVert_mem_support (t₂ + 1))
    have hp1 : htake1.IsPath := (hrayWalk_spec v₁ m₁).1.1.takeUntil _
    have hp2 : htake2.IsPath := (hrayWalk_spec v₂ m₂).1.1.takeUntil _
    have hpath_copy : ∀ {u u' v v'} (h1 : u = u') (h2 : v = v') (q : S.coe.Walk u v),
        q.IsPath → (q.copy h1 h2).IsPath := by
      intros; subst_vars; assumption
    have hcopy : (htake2.copy rfl heq.symm).IsPath := hpath_copy rfl heq.symm htake2 hp2
    have huniq := (hS_tree.existsUnique_path sVert (P v₁ m₁ (t₁ + 1))).unique hp1 hcopy
    have hne1 : P v₁ m₁ (t₁ + 1) ≠ sVert := fun h => by
      have := hP_inj_on_ray v₁ m₁ (t₁ + 1) 0 (by omega) (by omega) (h.trans (hP0 v₁ m₁).symm)
      omega
    have hne2 : P v₂ m₂ (t₂ + 1) ≠ sVert := fun h => by
      have := hP_inj_on_ray v₂ m₂ (t₂ + 1) 0 (by omega) (by omega) (h.trans (hP0 v₂ m₂).symm)
      omega
    have hlen1_pos : 1 ≤ htake1.length := by
      by_contra h0
      have hl0 : htake1.length = 0 := by omega
      exact hne1 (SimpleGraph.Walk.eq_of_length_eq_zero hl0).symm
    have hlen2_pos : 1 ≤ htake2.length := by
      by_contra h0
      have hl0 : htake2.length = 0 := by omega
      exact hne2 (SimpleGraph.Walk.eq_of_length_eq_zero hl0).symm
    have hgv1_eq : htake1.getVert 1 = P v₁ m₁ 1 := by
      have hspec1 := SimpleGraph.Walk.take_spec (rayWalk v₁ m₁).2
        ((rayWalk v₁ m₁).2.getVert_mem_support (t₁ + 1))
      have h := congrArg (fun q => q.getVert 1) hspec1
      rw [SimpleGraph.Walk.getVert_append] at h
      split_ifs at h with hlt
      · exact h
      · have hl1 : htake1.length = 1 := by
          have : ¬ 1 < htake1.length := hlt
          omega
        have hd0 : ((rayWalk v₁ m₁).2.dropUntil (P v₁ m₁ (t₁ + 1))
            ((rayWalk v₁ m₁).2.getVert_mem_support (t₁ + 1))).getVert 0 =
            P v₁ m₁ (t₁ + 1) := SimpleGraph.Walk.getVert_zero _
        have hsub0 : 1 - ((rayWalk v₁ m₁).2.takeUntil (P v₁ m₁ (t₁ + 1))
            ((rayWalk v₁ m₁).2.getVert_mem_support (t₁ + 1))).length = 0 := by
          change 1 - htake1.length = 0; omega
        rw [hsub0, hd0] at h
        exact (congrArg htake1.getVert hl1.symm).trans
          ((SimpleGraph.Walk.getVert_length htake1).trans h)
    have hgv2_eq : htake2.getVert 1 = P v₂ m₂ 1 := by
      have hspec2 := SimpleGraph.Walk.take_spec (rayWalk v₂ m₂).2
        ((rayWalk v₂ m₂).2.getVert_mem_support (t₂ + 1))
      have h := congrArg (fun q => q.getVert 1) hspec2
      rw [SimpleGraph.Walk.getVert_append] at h
      split_ifs at h with hlt
      · exact h
      · have hl1 : htake2.length = 1 := by
          have : ¬ 1 < htake2.length := hlt
          omega
        have hd0 : ((rayWalk v₂ m₂).2.dropUntil (P v₂ m₂ (t₂ + 1))
            ((rayWalk v₂ m₂).2.getVert_mem_support (t₂ + 1))).getVert 0 =
            P v₂ m₂ (t₂ + 1) := SimpleGraph.Walk.getVert_zero _
        have hsub0 : 1 - ((rayWalk v₂ m₂).2.takeUntil (P v₂ m₂ (t₂ + 1))
            ((rayWalk v₂ m₂).2.getVert_mem_support (t₂ + 1))).length = 0 := by
          change 1 - htake2.length = 0; omega
        rw [hsub0, hd0] at h
        exact (congrArg htake2.getVert hl1.symm).trans
          ((SimpleGraph.Walk.getVert_length htake2).trans h)
    have hgv1 := congrArg (fun q => q.getVert 1) huniq
    rw [SimpleGraph.Walk.getVert_copy, hgv1_eq, hgv2_eq, hP1, hP1] at hgv1
    have hv12 := congrArg (fun w : S.verts => w.1.1) hgv1
    obtain ⟨hv, hm⟩ := haVM_inj v₁.1 m₁.1 v₁.2 m₁.2 v₂.1 m₂.1 v₂.2 m₂.2 (by
      change 2 * (aVM v₁.1 m₁.1 v₁.2 m₁.2).1 = 2 * (aVM v₂.1 m₂.1 v₂.2 m₂.2).1 at hv12
      omega)
    have hv' : v₁ = v₂ := Fin.ext hv
    have hm' : m₁ = m₂ := Fin.ext hm
    subst hv'; subst hm'
    refine ⟨rfl, rfl, ?_⟩
    have := hP_inj_on_ray v₁ m₁ (t₁ + 1) (t₂ + 1) (by omega) (by omega) heq
    omega
  -- Every even vertex of `S` equals `P v m (t + 1)` for some `(v, m, t)`.
  have hP_surj_even : ∀ u : S.verts, u.1.1 % 2 = 0 →
      ∃ (v : Fin N) (m : Fin 6) (t : Fin d), u = P v m (t.1 + 1) := by
    let EvenS : Finset S.verts := Finset.univ.filter fun u => u.1.1 % 2 = 0
    have hEven_card : EvenS.card = 6 * N * d := by
      have hS_tot : Fintype.card S.verts = Fintype.card {v // v ∈ T.vertices} :=
        Fintype.card_congr hIsoE.toEquiv
      have hS_sp := (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S.verts))
        (p := fun u : S.verts => u.1.1 % 2 = 0)).symm
      have hT_sp := (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset {v // v ∈ T.vertices}))
        (p := fun t : {v // v ∈ T.vertices} => t.1 ∈ C)).symm
      have hOdd_eq : (Finset.univ.filter fun u : S.verts => ¬u.1.1 % 2 = 0).card =
          (Finset.univ.filter fun t : {v // v ∈ T.vertices} => t.1 ∉ C).card := by
        refine Finset.card_bij
          (fun u hu => (hodd_eq_emb u (by have := (Finset.mem_filter.mp hu).2; omega)).choose.1)
          (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hodd_eq_emb u (by have := (Finset.mem_filter.mp hu).2; omega)).choose.2⟩)
          (fun u₁ hu₁ u₂ hu₂ heq => by
            rw [(hodd_eq_emb u₁ (by have := (Finset.mem_filter.mp hu₁).2; omega)).choose_spec,
                (hodd_eq_emb u₂ (by have := (Finset.mem_filter.mp hu₂).2; omega)).choose_spec]
            congr 1; exact Subtype.ext heq)
          (fun t ht => by
            have htNC := (Finset.mem_filter.mp ht).2
            refine ⟨embOdd ⟨t, htNC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [hembOdd_val]⟩,
              congrArg Subtype.val (hembOdd_inj
                (hodd_eq_emb (embOdd ⟨t, htNC⟩) (by simp [hembOdd_val])).choose_spec).symm⟩)
      have hC_card : (Finset.univ.filter fun t : {v // v ∈ T.vertices} => t.1 ∈ C).card =
          6 * N * d := by
        have hbij := Finset.card_bij
          (s := (Finset.univ : Finset ((Fin N × Fin 6) × Fin d)))
          (t := Finset.univ.filter fun t : {v // v ∈ T.vertices} => t.1 ∈ C)
          (fun p _ => ⟨starCoreVert rays p.1.1.1 p.1.2.1 p.2.1,
            hspec.core_sub_T _ (starWitness_mem_coreVerts.mpr
              ⟨p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2, p.2.1, p.2.2, rfl⟩)⟩)
          (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            starWitness_mem_coreVerts.mpr ⟨p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2, p.2.1, p.2.2, rfl⟩⟩)
          (fun p₁ _ p₂ _ heq => by
            obtain ⟨h1, h2, h3⟩ := starWitness_coord_inj hT hw p₁.1.1.2 p₁.1.2.2 p₁.2.2
              p₂.1.1.2 p₂.1.2.2 p₂.2.2 (congrArg Subtype.val heq)
            exact Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)) (Fin.ext h3))
          (fun t ht => by
            rcases starWitness_mem_coreVerts.mp (Finset.mem_filter.mp ht).2 with
              ⟨v, hv, m, hm, step, hstep, hteq⟩
            exact ⟨((⟨v, hv⟩, ⟨m, hm⟩), ⟨step, hstep⟩), Finset.mem_univ _, Subtype.ext hteq.symm⟩)
        rw [← hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
        ring
      change (Finset.univ.filter fun u : S.verts => u.1.1 % 2 = 0).card = 6 * N * d
      rw [Finset.card_univ] at hS_sp hT_sp
      omega
    let img := Finset.univ.image fun p : (Fin N × Fin 6) × Fin d => P p.1.1 p.1.2 (p.2.1 + 1)
    have himg_sub : img ⊆ EvenS := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨p, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_even p.1.1 p.1.2 p.2.1 p.2.2⟩
    have himg_card : img.card = 6 * N * d := by
      rw [Finset.card_image_of_injective _ fun p₁ p₂ h => by
        obtain ⟨h1, h2, h3⟩ := hP_inj p₁.1.1 p₁.1.2 p₁.2.1 p₂.1.1 p₂.1.2 p₂.2.1 p₁.2.2 p₂.2.2 h
        exact Prod.ext (Prod.ext h1 h2) (Fin.ext h3),
        Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      ring
    have himg_eq : img = EvenS := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    intro u hu_even
    have hu_in : u ∈ img := by
      rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_even⟩
    rcases Finset.mem_image.mp hu_in with ⟨⟨⟨v, m⟩, t⟩, _, rfl⟩
    exact ⟨v, m, t, rfl⟩
  -- Every `S`-edge between two even vertices is consecutive along the SAME ray `P v m`.
  have hP_adj_only : ∀ (v₁ : Fin N) (m₁ : Fin 6) (t₁ : Fin d) (w : S.verts),
      w.1.1 % 2 = 0 → S.coe.Adj (P v₁ m₁ (t₁.1 + 1)) w →
      (∃ ht : t₁.1 + 1 < d, w = P v₁ m₁ (t₁.1 + 2)) ∨
      (∃ ht : 1 ≤ t₁.1, w = P v₁ m₁ t₁.1) := by
    intro v₁ m₁ t₁ w hw_ev hadj
    by_cases hlast : t₁.1 + 1 = d
    · have hdeg1 : S.coe.degree (P v₁ m₁ (t₁.1 + 1)) = 1 :=
        (hdeg_eq_of_eq S.coe (congrArg (P v₁ m₁) hlast)).trans (hP_deg1 v₁ m₁)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hdeg1
      rcases hdeg1 with ⟨z, hz⟩
      have hw_in : w ∈ S.coe.neighborFinset (P v₁ m₁ (t₁.1 + 1)) :=
        (SimpleGraph.mem_neighborFinset ..).mpr hadj
      have hp_in : P v₁ m₁ t₁.1 ∈ S.coe.neighborFinset (P v₁ m₁ (t₁.1 + 1)) :=
        (SimpleGraph.mem_neighborFinset ..).mpr (hP_adj v₁ m₁ t₁.1 (by omega)).symm
      rw [hz, Finset.mem_singleton] at hw_in hp_in
      exact Or.inr ⟨by omega, hw_in.trans hp_in.symm⟩
    · have hdeg2 := hP_deg2 v₁ m₁ (t₁.1 + 1) (by omega) (by omega)
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg2
      have hne_pn : P v₁ m₁ t₁.1 ≠ P v₁ m₁ (t₁.1 + 2) := fun h => by
        have := hP_inj_on_ray v₁ m₁ t₁.1 (t₁.1 + 2) (by omega) (by omega) h; omega
      have hsub : ({P v₁ m₁ t₁.1, P v₁ m₁ (t₁.1 + 2)} : Finset S.verts) ⊆
          S.coe.neighborFinset (P v₁ m₁ (t₁.1 + 1)) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact (hP_adj v₁ m₁ t₁.1 (by omega)).symm
        · exact hP_adj v₁ m₁ (t₁.1 + 1) (by omega)
      have heq_set : ({P v₁ m₁ t₁.1, P v₁ m₁ (t₁.1 + 2)} : Finset S.verts) =
          S.coe.neighborFinset (P v₁ m₁ (t₁.1 + 1)) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_pn, hdeg2])
      have hw_in : w ∈ ({P v₁ m₁ t₁.1, P v₁ m₁ (t₁.1 + 2)} : Finset S.verts) := by
        rw [heq_set, SimpleGraph.mem_neighborFinset]; exact hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl
      · by_cases ht0 : t₁.1 = 0
        · rw [ht0, hP0] at hw_ev; simp [sVert, hembOdd_val] at hw_ev
        · exact Or.inr ⟨by omega, rfl⟩
      · exact Or.inl ⟨by omega, rfl⟩
  -- Define `colP v m t := lookupCol x.host x.colList ((P v m (t + 1)).1.1 / 2)`.
  let colP : Fin N → Fin 6 → ℕ → ℕ := fun v m t =>
    lookupCol x.host x.colList ((P v m (t + 1)).1.1 / 2)
  have hcolP0 : ∀ v m, colP v m 0 = starRayImg k d v.1 m.1 0 := fun v m => by
    dsimp only [colP]; rw [hP1]
    change lookupCol x.host x.colList ((2 * (aVM v.1 m.1 v.2 m.2).1) / 2) = _
    rw [Nat.mul_div_right _ (by omega)]
    exact haVM_col v.1 m.1 v.2 m.2
  -- Every consecutive edge `(P v m (t+1), P v m (t+2))` (`t + 1 < d`) maps to an edge of `starQ k
  -- d`
  -- AND is a host edge in `x.host`!
  have hP_step_Q : ∀ (v : Fin N) (m : Fin 6) (t : ℕ), t + 1 < d →
      (starQ k d).toSimpleGraph.Adj (colP v m t) (colP v m (t + 1)) ∧
      x.host.toSimpleGraph.Adj ((P v m (t + 1)).1.1 / 2) ((P v m (t + 2)).1.1 / 2) ∧
      ((P v m (t + 1)).1.1 / 2) ∈ x.host.vertices ∧
      ((P v m (t + 2)).1.1 / 2) ∈ x.host.vertices := by
    intro v m t ht
    have hadj := hP_adj v m (t + 1) (by omega)
    obtain ⟨e, he, hcol⟩ := quotientRainbow_edge_has_color hadj
    rw [quotientHost_hasEdgeColor_iff] at hcol
    rcases hcol with ⟨e', he', _, hcase⟩
    have he'_T := (mem_canonicalEdges_iff T e').mp he'
    have hev1 := hP_even v m t (by omega)
    have hev2 : (P v m (t + 2)).1.1 % 2 = 0 := by
      have := hP_even v m (t + 1) ht
      rwa [show t + 1 + 1 = t + 2 by omega] at this
    rw [show t + 1 + 1 = t + 2 by omega] at hcase
    rcases hcase with ⟨h1c, h2c, g₁, g₂, hg₁, hg₂, hadjG, hord, h1, h2⟩ |
        ⟨_, _, _, _, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, _, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩ |
        ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · have hd1 : (P v m (t + 1)).1.1 / 2 = g₁ := by omega
      have hd2 : (P v m (t + 2)).1.1 / 2 = g₂ := by omega
      have hQadj : (starQ k d).toSimpleGraph.Adj (coreVal coreMap e'.1) (coreVal coreMap e'.2) :=
        hspec.edge_maps e'.1 e'.2 h1c h2c he'_T.2.2.2
      refine ⟨?_, hd1 ▸ hd2 ▸ hadjG, hd1 ▸ hg₁, hd2 ▸ hg₂⟩
      dsimp only [colP]; rw [hd1, hd2]
      rcases ordPair_eq_iff.mp hord with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact hQadj
      · rw [ha, hb]; exact hQadj.symm
    all_goals omega
  -- Depth bound along every ray `P v m`: `starDepth k d (colP v m t) ≤ t`!
  have hcolP_depth : ∀ (v : Fin N) (m : Fin 6) (t : ℕ), t < d →
      starDepth k d (colP v m t) ≤ t := by
    intro v m t
    induction t with
    | zero =>
      intro _
      rw [hcolP0]
      have hsp0 : starRayImg k d v.1 m.1 0 < 2 * k * (2 * k) * starSpineStride d := by
        have hvN : v.1 < 2 * k * (2 * k) := by rw [← hN_def]; exact v.2
        have hc : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2 ∨ m.1 = 3 ∨ m.1 = 4 ∨ m.1 = 5 := by omega
        rcases hc with h | h | h | h | h | h <;>
          simp only [h, starRayImg_def, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
            OfNat.ofNat_ne_one, Nat.reduceEqDiff] <;>
          exact starSpineVert_lt hvN (by simp only [starSpineStride_def]; omega)
      simp [starDepth_def, hsp0]
    | succ r ih =>
      intro hr
      have hstep := starDepth_adj_le hd (hP_step_Q v m r hr).1.symm
      have hih := ih (by omega)
      omega
  -- Step 5A: Identify ALL `3 * N` leg rays (`m ∈ {1, 3, 5}`)!
  have hcolP_leg : ∀ (v : Fin N) (i : Fin 3) (t : ℕ) (ht : t < d),
      colP v ⟨2 * i.1 + 1, by omega⟩ t = starRayImg k d v.1 (2 * i.1 + 1) t := by
    intro v i
    -- Look at the unique core edge in `S` representing `(leg(v, i, d-2), mid(v, i))`.
    let mIdx : Fin 6 := ⟨2 * i.1 + 1, by omega⟩
    have huC : starCoreVert rays v.1 mIdx.1 (d - 2) ∈ C :=
      starWitness_mem_coreVerts.mpr ⟨v.1, v.2, mIdx.1, mIdx.2, d - 2, by omega, rfl⟩
    have hvC : starCoreVert rays v.1 mIdx.1 (d - 1) ∈ C :=
      starWitness_mem_coreVerts.mpr ⟨v.1, v.2, mIdx.1, mIdx.2, d - 1, by omega, rfl⟩
    have huv : T.toSimpleGraph.Adj (starCoreVert rays v.1 mIdx.1 (d - 2))
        (starCoreVert rays v.1 mIdx.1 (d - 1)) := by
      have h := starWitness_adj_step hT hw v.2 mIdx.2 (t := d - 2) (by omega)
      simpa [show d - 2 + 1 = d - 1 by omega] using h
    have hsp := rainbow_coreEndpt_spec hspec hIso hRain huC hvC huv
    set g1 := rainbow_coreEndpt hspec hIso hRain huC hvC huv
    set g2 := rainbow_coreEndpt hspec hIso hRain hvC huC huv.symm
    rcases hsp.2.2 with ⟨hp1, hp2, hSadj⟩
    let u1 : S.verts := ⟨⟨2 * g1.1, hp1⟩, S.edge_vert hSadj⟩
    let u2 : S.verts := ⟨⟨2 * g2.1, hp2⟩, S.edge_vert hSadj.symm⟩
    obtain ⟨v', m', t2, hu2e⟩ := hP_surj_even u2 (by change (2 * g2.1) % 2 = 0; omega)
    have hcol_u2 : colP v' m' t2.1 = starMidVertNat k d v.1 i.1 := by
      have hc2 : lookupCol x.host x.colList g2.1 =
        coreVal coreMap (starCoreVert rays v.1 mIdx.1 (d - 1)) :=
        (rainbow_coreEndpt_spec hspec hIso hRain hvC huC huv.symm).1
      rw [starWitness_coreVal hT hw v.2 mIdx.2 (by omega)] at hc2
      have hmid_img : starRayImg k d v.1 mIdx.1 (d - 1) = starMidVertNat k d v.1 i.1 := by
        have hi3 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
        rcases hi3 with h | h | h <;>
          simp [mIdx, h, starRayImg_def, show d - 1 ≠ 0 by omega, show ¬(d - 1 + 1 < d) by omega]
      dsimp only [colP]
      rw [← hu2e]
      change lookupCol x.host x.colList ((2 * g2.1) / 2) = _
      rw [Nat.mul_div_right _ (by omega), hc2, hmid_img]
    have ht2_eq : t2.1 = d - 1 := by
      have hdep := hcolP_depth v' m' t2.1 t2.2
      rw [hcol_u2, starDepth_mid] at hdep
      omega
    have hu1_adj : S.coe.Adj (P v' m' (t2.1 + 1)) u1 := by rw [← hu2e]; exact hSadj.symm
    rcases hP_adj_only v' m' t2 u1 (by change (2 * g1.1) % 2 = 0; omega) hu1_adj with
      ⟨hlt, _⟩ | ⟨_, hu1e⟩
    · omega
    have hcol_u1 : colP v' m' (d - 2) = starLegVert k d v.1 i.1 (d - 2) := by
      have hc1 := hsp.1
      rw [starWitness_coreVal hT hw v.2 mIdx.2 (by omega)] at hc1
      have hleg_img : starRayImg k d v.1 mIdx.1 (d - 2) = starLegVert k d v.1 i.1 (d - 2) := by
        have hi3 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
        rcases hi3 with h | h | h <;>
          simp [mIdx, h, starRayImg_def, show d - 2 ≠ 0 by omega, show d - 2 + 1 < d by omega]
      dsimp only [colP]
      have hu1e' : P v' m' (d - 2 + 1) = u1 := by rw [show d - 2 + 1 = t2.1 by omega, ← hu1e]
      rw [hu1e']
      change lookupCol x.host x.colList ((2 * g1.1) / 2) = _
      rw [Nat.mul_div_right _ (by omega), hc1, hleg_img]
    -- Downward induction along `P v' m'` from `d - 2` down to `1`!
    have hdown : ∀ r, r ≤ d - 2 →
        colP v' m' (d - 2 - r) =
          if d - 2 - r = 0 then starSpineVert d v.1 (i.1 * (d - 1) + 1)
          else starLegVert k d v.1 i.1 (d - 2 - r) := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [Nat.sub_zero, show d - 2 ≠ 0 by omega, ↓reduceIte]
        exact hcol_u1
      | succ r' ih =>
        intro hr'
        have hprev := ih (by omega)
        have hpos : d - 2 - r' ≠ 0 := by omega
        simp only [hpos, ↓reduceIte] at hprev
        set tcur := d - 2 - r'
        have hcur_eq : tcur - 1 = d - 2 - (r' + 1) := by omega
        have hadj_q : (starQ k d).toSimpleGraph.Adj (starLegVert k d v.1 i.1 tcur)
            (colP v' m' (tcur - 1)) := by
          rw [← hprev]
          have hs := (hP_step_Q v' m' (tcur - 1) (by omega)).1.symm
          simpa [show tcur - 1 + 1 = tcur by omega] using hs
        have hdep_prev : starDepth k d (colP v' m' (tcur - 1)) < tcur := by
          have := hcolP_depth v' m' (tcur - 1) (by omega); omega
        have hres := starQ_adj_leg_down hd v.2 i.2 (by omega) (by omega) hadj_q hdep_prev
        by_cases ht1 : tcur = 1
        · simp only [ht1, ↓reduceIte] at hres
          rw [← hcur_eq, ht1]; simpa using hres
        · simp only [ht1, ↓reduceIte] at hres
          rw [← hcur_eq]
          simp only [show tcur - 1 ≠ 0 by omega, ↓reduceIte]
          exact hres
    -- Evaluate at `r = d - 2` to identify `v' = v` and `m' = 2 * i + 1`!
    have h0 := hdown (d - 2) le_rfl
    simp only [Nat.sub_self, ↓reduceIte] at h0
    have h0_img : starSpineVert d v.1 (i.1 * (d - 1) + 1) = starRayImg k d v.1 mIdx.1 0 := by
      have hi3 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
      rcases hi3 with h | h | h
      · simp [mIdx, h, starRayImg_def]
      · simp only [mIdx, h, starRayImg_def, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, one_mul]
        congr 1; omega
      · simp [mIdx, h, starRayImg_def]
    rw [hcolP0, h0_img] at h0
    obtain ⟨hv_eq, hm_eq⟩ := starRayImg_zero_inj hd m'.2 mIdx.2 h0
    have hv'e : v' = v := Fin.ext hv_eq
    have hm'e : m' = mIdx := Fin.ext hm_eq
    rw [hv'e, hm'e] at hcol_u2 hdown
    intro t ht
    by_cases hlast : t = d - 1
    · subst hlast
      have hmid_img : starRayImg k d v.1 mIdx.1 (d - 1) = starMidVertNat k d v.1 i.1 := by
        have hi3 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
        rcases hi3 with h | h | h <;>
          simp [mIdx, h, starRayImg_def, show d - 1 ≠ 0 by omega, show ¬(d - 1 + 1 < d) by omega]
      rw [hmid_img, ← ht2_eq]; exact hcol_u2
    · have hres := hdown (d - 2 - t) (by omega)
      have htsub : d - 2 - (d - 2 - t) = t := by omega
      rw [htsub] at hres
      rw [hres]
      have hi3 : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
      by_cases ht0 : t = 0
      · subst ht0
        simp only [↓reduceIte]
        rcases hi3 with h | h | h
        · simp [h, starRayImg_def]
        · simp only [h, starRayImg_def, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, one_mul]
          congr 1; omega
        · simp [h, starRayImg_def]
      · simp only [ht0, ↓reduceIte]
        rcases hi3 with h | h | h <;> simp [h, starRayImg_def, ht0, show t + 1 < d by omega]
  -- Helper: match any `S`-edge `(P v m (t+1), P v m (t+2))` against `rainbow_coreEndpt`.
  have hcoreEq_of_P : ∀ {u w : ℕ} (huC : u ∈ C) (hwC : w ∈ C) (huw : T.toSimpleGraph.Adj u w)
      (v : Fin N) (m : Fin 6) (t : ℕ) (ht : t + 1 < d),
      colP v m t = coreVal coreMap u → colP v m (t + 1) = coreVal coreMap w →
      (P v m (t + 1)).1.1 / 2 = (rainbow_coreEndpt hspec hIso hRain huC hwC huw).1 ∧
      (P v m (t + 2)).1.1 / 2 = (rainbow_coreEndpt hspec hIso hRain hwC huC huw.symm).1 := by
    intro u w huC hwC huw v m t ht hcu hcw
    have hQ := hP_step_Q v m t ht
    have he1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hP_even v m t (by omega)))
    have he2 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hP_even v m (t + 1) ht))
    have hpair := rainbow_coreEndpt_eq_of_adj hspec hIso hRain huC hwC huw
      (g₁ := ⟨(P v m (t + 1)).1.1 / 2, hQ.2.2.1⟩)
      (g₂ := ⟨(P v m (t + 2)).1.1 / 2, hQ.2.2.2⟩)
      hcu hcw hQ.2.1 (hp1 := by rw [he1]; exact (P v m (t + 1)).1.2)
      (hp2 := by rw [he2]; exact (P v m (t + 2)).1.2)
      (by
        have h1 : (⟨2 * ((P v m (t + 1)).1.1 / 2), by rw [he1]; exact (P v m (t + 1)).1.2⟩ :
            {z // z ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices}) =
            (P v m (t + 1)).1 := Subtype.ext he1
        have h2 : (⟨2 * ((P v m (t + 2)).1.1 / 2), by rw [he2]; exact (P v m (t + 2)).1.2⟩ :
            {z // z ∈ (quotientHost ((T, coreMap), x)).2.toGraph.vertices}) =
            (P v m (t + 2)).1 := Subtype.ext he2
        simpa [h1, h2] using hP_adj v m (t + 1) (by omega))
    exact ⟨congrArg Subtype.val hpair.1, congrArg Subtype.val hpair.2⟩
  -- Helper: if two `S`-edges on rays `(v₁, m₁, t₁)` and `(v₂, m₂, t₂)` have the SAME `Q`-edge
  -- colour `ordPair`, then `(v₁, m₁, t₁) = (v₂, m₂, t₂)` (by rainbow edge uniqueness)!
  have hP_edge_col_inj : ∀ (v₁ : Fin N) (m₁ : Fin 6) (t₁ : ℕ) (ht₁ : t₁ + 1 < d)
      (v₂ : Fin N) (m₂ : Fin 6) (t₂ : ℕ) (ht₂ : t₂ + 1 < d),
      ordPair (colP v₁ m₁ t₁) (colP v₁ m₁ (t₁ + 1)) =
        ordPair (colP v₂ m₂ t₂) (colP v₂ m₂ (t₂ + 1)) →
      v₁ = v₂ ∧ m₁ = m₂ ∧ t₁ = t₂ := by
    intro v₁ m₁ t₁ ht₁ v₂ m₂ t₂ ht₂ hord
    have hQ1 := hP_step_Q v₁ m₁ t₁ ht₁
    have hq1_mem : colP v₁ m₁ t₁ ∈ (starQ k d).vertices :=
      hpat ▸ (hx.1 _ hQ1.2.2.1)
    have hq2_mem : colP v₁ m₁ (t₁ + 1) ∈ (starQ k d).vertices :=
      hpat ▸ (hx.1 _ hQ1.2.2.2)
    obtain ⟨u, w, huC, hwC, huw, hcu, hcw⟩ :=
      hspec.edge_surj (colP v₁ m₁ t₁) (colP v₁ m₁ (t₁ + 1)) hq1_mem hq2_mem hQ1.1
    have hpair1 := hcoreEq_of_P huC hwC huw v₁ m₁ t₁ ht₁ hcu.symm hcw.symm
    rcases ordPair_eq_iff.mp hord with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hpair2 := hcoreEq_of_P huC hwC huw v₂ m₂ t₂ ht₂
        (ha.symm.trans hcu.symm) (hb.symm.trans hcw.symm)
      have heq_g := hpair1.1.trans hpair2.1.symm
      have hev1 := hP_even v₁ m₁ t₁ (by omega)
      have hev2 := hP_even v₂ m₂ t₂ (by omega)
      exact hP_inj v₁ m₁ t₁ v₂ m₂ t₂ (by omega) (by omega) (Subtype.ext (Subtype.ext (by omega)))
    · have hpair2 := hcoreEq_of_P hwC huC huw.symm v₂ m₂ t₂ ht₂
        (hb.symm.trans hcw.symm) (ha.symm.trans hcu.symm)
      have heq_g1 := hpair1.1.trans hpair2.2.symm
      have heq_g2 := hpair1.2.trans hpair2.1.symm
      have hev1 := hP_even v₁ m₁ t₁ (by omega)
      have hev1' : (P v₁ m₁ (t₁ + 2)).1.1 % 2 = 0 := by
        have := hP_even v₁ m₁ (t₁ + 1) ht₁; rwa [show t₁ + 1 + 1 = t₁ + 2 by omega] at this
      have hev2 := hP_even v₂ m₂ t₂ (by omega)
      have hev2' : (P v₂ m₂ (t₂ + 2)).1.1 % 2 = 0 := by
        have := hP_even v₂ m₂ (t₂ + 1) ht₂; rwa [show t₂ + 1 + 1 = t₂ + 2 by omega] at this
      have h1 := hP_inj v₁ m₁ t₁ v₂ m₂ (t₂ + 1) (by omega) ht₂
        (Subtype.ext (Subtype.ext (by rw [show t₂ + 1 + 1 = t₂ + 2 by omega]; omega)))
      have h2 := hP_inj v₁ m₁ (t₁ + 1) v₂ m₂ t₂ ht₁ (by omega)
        (Subtype.ext (Subtype.ext (by rw [show t₁ + 1 + 1 = t₁ + 2 by omega]; omega)))
      omega
  -- Step 5B: On any spine ray `m ∈ {0, 2, 4}`, EVERY vertex has a spine colour `< N * stride`!
  have hcolP_spine_stays : ∀ (v : Fin N) (m : Fin 6), (m.1 = 0 ∨ m.1 = 2 ∨ m.1 = 4) →
      ∀ t, t < d → colP v m t < N * starSpineStride d := by
    intro v m hm t
    induction t with
    | zero =>
      intro _; rw [hcolP0]
      rcases hm with h | h | h <;>
        simp only [h, starRayImg_def, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
          Nat.reduceEqDiff] <;>
        exact starSpineVert_lt v.2 (by simp only [starSpineStride_def]; omega)
    | succ r ih =>
      intro hr
      have hr_sp := ih (by omega)
      by_contra hnot
      rw [hN_def] at hnot hr_sp
      -- Edge `(colP v m r, colP v m (r+1))` goes from spine to non-spine, so it MUST be a
      -- spine-to-leg1 edge `(starSpineVert d v' (i*(d-1)+1), starLegVert k d v' i 1)`!
      have hadj := (hP_step_Q v m r hr).1
      rw [Graph.toSimpleGraph_adj] at hadj
      have hleg_edge : ∃ (v' : Fin N) (i' : Fin 3),
          colP v m r = starRayImg k d v'.1 (2 * i'.1 + 1) 0 ∧
          colP v m (r + 1) = starRayImg k d v'.1 (2 * i'.1 + 1) 1 := by
        rcases hadj.2 with hmem | hmem <;> rw [starQ_mem_edges_iff hd] at hmem
        · rcases hmem with ⟨v', hv', s', hs', _, hb⟩ | ⟨v', hv', i', hi', he⟩
          · rw [hb] at hnot
            exact absurd (starSpineVert_lt (k := k) (d := d) hv' (t := s' + 1)
              (by simp only [starSpineStride_def]; omega)) hnot
          · rcases he with ⟨ha, hb⟩ | ⟨s', hs1, hs2, ha, _⟩ | ⟨ha, _⟩
            · refine ⟨⟨v', hv'⟩, ⟨i', hi'⟩, ?_, ?_⟩
              · have hi3 : i' = 0 ∨ i' = 1 ∨ i' = 2 := by omega
                rw [ha]
                rcases hi3 with rfl | rfl | rfl
                · simp [starRayImg_def]
                · simp only [starRayImg_def, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, one_mul]
                  congr 1; omega
                · simp [starRayImg_def]
              · have hi3 : i' = 0 ∨ i' = 1 ∨ i' = 2 := by omega
                rw [hb]; rcases hi3 with rfl | rfl | rfl <;>
                  simp [starRayImg_def, show 1 + 1 < d by omega]
            · have := (starLegVert_bounds hd hv' hi' hs1 (by omega)).1; omega
            · have := (starLegVert_bounds hd hv' hi' (by omega) le_rfl).1; omega
        · rcases hmem with ⟨v', hv', s', hs', ha, _⟩ | ⟨v', hv', i', hi', he⟩
          · rw [ha] at hnot
            exact absurd (starSpineVert_lt (k := k) (d := d) hv' (t := s')
              (by simp only [starSpineStride_def]; omega)) hnot
          · rcases he with ⟨_, hb⟩ | ⟨s', hs1, hs2, _, hb⟩ | ⟨_, hb⟩
            · have := (starLegVert_bounds hd hv' hi' le_rfl (by omega)).1; omega
            · have := (starLegVert_bounds hd hv' hi' (by omega) hs2).1; omega
            · have := starMidVertNat_ge k d v' i'; omega
      rcases hleg_edge with ⟨v', i', ha, hb⟩
      have hord : ordPair (colP v m r) (colP v m (r + 1)) =
          ordPair (colP v' ⟨2 * i'.1 + 1, by omega⟩ 0) (colP v' ⟨2 * i'.1 + 1, by omega⟩ 1) := by
        rw [hcolP_leg v' i' 0 (by omega), hcolP_leg v' i' 1 (by omega), ha, hb]
      have hmeq := (hP_edge_col_inj v m r hr v' ⟨2 * i'.1 + 1, by omega⟩ 0 (by omega) hord).2.1
      have hval := congrArg Fin.val hmeq
      dsimp only at hval
      rcases hm with h | h | h <;> omega
  -- Step 5C: Identify ALL `3 * N` spine rays (`m = 0`, then `m = 2`, then `m = 4`)!
  have hcolP_m0 : ∀ (v : Fin N) (t : ℕ) (ht : t < d),
      colP v ⟨0, by omega⟩ t = starSpineVert d v.1 t := by
    intro v t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      by_cases ht0 : t = 0
      · subst ht0; rw [hcolP0]; simp [starRayImg_def]
      · set r := t - 1
        have htr : t = r + 1 := by omega
        rw [htr]
        have hr_eq := ih r (by omega) (by omega)
        have hadj := (hP_step_Q v ⟨0, by omega⟩ r (by omega)).1
        rw [hr_eq] at hadj
        have hsp := hcolP_spine_stays v ⟨0, by omega⟩ (Or.inl rfl) (r + 1) (by omega)
        rcases starQ_adj_spine_spine hd v.2
            (by simp only [starSpineStride_def]; omega) hadj hsp with
          ⟨_, heq⟩ | ⟨hr1, heq⟩
        · exact heq
        · have hprev := ih (r - 1) (by omega) (by omega)
          have hord : ordPair (colP v ⟨0, by omega⟩ r) (colP v ⟨0, by omega⟩ (r + 1)) =
              ordPair (colP v ⟨0, by omega⟩ (r - 1)) (colP v ⟨0, by omega⟩ (r - 1 + 1)) := by
            rw [hr_eq, heq, hprev, show r - 1 + 1 = r by omega, hr_eq, ordPair_comm]
          have := (hP_edge_col_inj v ⟨0, by omega⟩ r (by omega)
            v ⟨0, by omega⟩ (r - 1) (by omega) hord).2.2
          omega
  have hcolP_m2 : ∀ (v : Fin N) (t : ℕ) (ht : t < d),
      colP v ⟨2, by omega⟩ t = starSpineVert d v.1 (d - 1 + t) := by
    intro v t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      by_cases ht0 : t = 0
      · subst ht0; rw [hcolP0]; simp [starRayImg_def]
      · set r := t - 1
        have htr : t = r + 1 := by omega
        rw [htr]
        have hr_eq := ih r (by omega) (by omega)
        have hadj := (hP_step_Q v ⟨2, by omega⟩ r (by omega)).1
        rw [hr_eq] at hadj
        have hsp := hcolP_spine_stays v ⟨2, by omega⟩ (Or.inr (Or.inl rfl)) (r + 1) (by omega)
        rcases starQ_adj_spine_spine hd v.2
            (by simp only [starSpineStride_def]; omega) hadj hsp with
          ⟨_, heq⟩ | ⟨_, heq⟩
        · rw [heq]; congr 1
        · by_cases hr0 : r = 0
          · have hr_eq0 : colP v ⟨2, by omega⟩ 0 = starSpineVert d v.1 (d - 1 + 0) :=
              by simpa [hr0] using hr_eq
            have heq0 : colP v ⟨2, by omega⟩ 1 = starSpineVert d v.1 (d - 1 + 0 - 1) :=
              by simpa [hr0] using heq
            have hord : ordPair (colP v ⟨2, by omega⟩ 0) (colP v ⟨2, by omega⟩ 1) =
                ordPair (colP v ⟨0, by omega⟩ (d - 2)) (colP v ⟨0, by omega⟩ (d - 2 + 1)) := by
              rw [hr_eq0, heq0, hcolP_m0 v (d - 2) (by omega), hcolP_m0 v (d - 2 + 1) (by omega),
                show d - 2 + 1 = d - 1 by omega, show d - 1 + 0 - 1 = d - 2 by omega,
                Nat.add_zero, ordPair_comm]
            have hm := (hP_edge_col_inj v ⟨2, by omega⟩ 0 (by omega)
              v ⟨0, by omega⟩ (d - 2) (by omega) hord).2.1
            have := congrArg Fin.val hm; dsimp only at this; omega
          · have hprev := ih (r - 1) (by omega) (by omega)
            have hord : ordPair (colP v ⟨2, by omega⟩ r) (colP v ⟨2, by omega⟩ (r + 1)) =
                ordPair (colP v ⟨2, by omega⟩ (r - 1)) (colP v ⟨2, by omega⟩ (r - 1 + 1)) := by
              rw [hr_eq, heq, hprev, show r - 1 + 1 = r by omega, hr_eq,
                show d - 1 + r - 1 = d - 1 + (r - 1) by omega, ordPair_comm]
            have := (hP_edge_col_inj v ⟨2, by omega⟩ r (by omega)
              v ⟨2, by omega⟩ (r - 1) (by omega) hord).2.2
            omega
  have hcolP_m4 : ∀ (v : Fin N) (t : ℕ) (ht : t < d),
      colP v ⟨4, by omega⟩ t = starSpineVert d v.1 (2 * (d - 1) + t) := by
    intro v t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      by_cases ht0 : t = 0
      · subst ht0; rw [hcolP0]; simp [starRayImg_def]
      · set r := t - 1
        have htr : t = r + 1 := by omega
        rw [htr]
        have hr_eq := ih r (by omega) (by omega)
        have hadj := (hP_step_Q v ⟨4, by omega⟩ r (by omega)).1
        rw [hr_eq] at hadj
        have hsp := hcolP_spine_stays v ⟨4, by omega⟩ (Or.inr (Or.inr rfl)) (r + 1) (by omega)
        rcases starQ_adj_spine_spine hd v.2
            (by simp only [starSpineStride_def]; omega) hadj hsp with
          ⟨_, heq⟩ | ⟨_, heq⟩
        · rw [heq]; congr 1
        · by_cases hr0 : r = 0
          · have hr_eq0 : colP v ⟨4, by omega⟩ 0 = starSpineVert d v.1 (2 * (d - 1) + 0) :=
              by simpa [hr0] using hr_eq
            have heq0 : colP v ⟨4, by omega⟩ 1 = starSpineVert d v.1 (2 * (d - 1) + 0 - 1) :=
              by simpa [hr0] using heq
            have hord : ordPair (colP v ⟨4, by omega⟩ 0) (colP v ⟨4, by omega⟩ 1) =
                ordPair (colP v ⟨2, by omega⟩ (d - 2)) (colP v ⟨2, by omega⟩ (d - 2 + 1)) := by
              rw [hr_eq0, heq0, hcolP_m2 v (d - 2) (by omega), hcolP_m2 v (d - 2 + 1) (by omega),
                show d - 1 + (d - 2) = 2 * (d - 1) + 0 - 1 by omega,
                show d - 1 + (d - 2 + 1) = 2 * (d - 1) + 0 by omega, ordPair_comm]
            have hm := (hP_edge_col_inj v ⟨4, by omega⟩ 0 (by omega)
              v ⟨2, by omega⟩ (d - 2) (by omega) hord).2.1
            have := congrArg Fin.val hm; dsimp only at this; omega
          · have hprev := ih (r - 1) (by omega) (by omega)
            have hord : ordPair (colP v ⟨4, by omega⟩ r) (colP v ⟨4, by omega⟩ (r + 1)) =
                ordPair (colP v ⟨4, by omega⟩ (r - 1)) (colP v ⟨4, by omega⟩ (r - 1 + 1)) := by
              rw [hr_eq, heq, hprev, show r - 1 + 1 = r by omega, hr_eq,
                show 2 * (d - 1) + r - 1 = 2 * (d - 1) + (r - 1) by omega, ordPair_comm]
            have := (hP_edge_col_inj v ⟨4, by omega⟩ r (by omega)
              v ⟨4, by omega⟩ (r - 1) (by omega) hord).2.2
            omega
  -- Combine Step 5A + Step 5C: for EVERY `(v, m, t)`, `colP v m t = starRayImg k d v m t`!
  have hcolP_all : ∀ (v : Fin N) (m : Fin 6) (t : ℕ) (ht : t < d),
      colP v m t = starRayImg k d v.1 m.1 t := by
    intro v m t ht
    have hm6 : m.1 = 0 ∨ m.1 = 1 ∨ m.1 = 2 ∨ m.1 = 3 ∨ m.1 = 4 ∨ m.1 = 5 := by omega
    rcases hm6 with h | h | h | h | h | h
    · have hm' : m = ⟨0, by omega⟩ := Fin.ext h; rw [hm', hcolP_m0 v t ht]; simp [starRayImg_def]
    · have hm' : m = ⟨2 * 0 + 1, by omega⟩ := Fin.ext h
      rw [hm']; exact hcolP_leg v ⟨0, by omega⟩ t ht
    · have hm' : m = ⟨2, by omega⟩ := Fin.ext h; rw [hm', hcolP_m2 v t ht]; simp [starRayImg_def]
    · have hm' : m = ⟨2 * 1 + 1, by omega⟩ := Fin.ext h
      rw [hm']; exact hcolP_leg v ⟨1, by omega⟩ t ht
    · have hm' : m = ⟨4, by omega⟩ := Fin.ext h; rw [hm', hcolP_m4 v t ht]; simp [starRayImg_def]
    · have hm' : m = ⟨2 * 2 + 1, by omega⟩ := Fin.ext h
      rw [hm']; exact hcolP_leg v ⟨2, by omega⟩ t ht
  -- Step 6: Compute `rainbow_coreEndpt` explicitly: for ANY core edge `(u, w)` with
  -- `u = starCoreVert rays v m t`, `(rainbow_coreEndpt ... u w).1 = (P v m (t + 1)).1.1 / 2`!
  have hcoreEndpt_eq : ∀ {u w : ℕ} (hu : u ∈ C) (hwC : w ∈ C) (huw : T.toSimpleGraph.Adj u w)
      (v : Fin N) (m : Fin 6) (t : Fin d),
      u = starCoreVert rays v.1 m.1 t.1 →
      (rainbow_coreEndpt hspec hIso hRain hu hwC huw).1 = (P v m (t.1 + 1)).1.1 / 2 := by
    intro u w hu hwC huw v m t hu_eq
    -- First show `w = starCoreVert rays v m (t + 1)` or `starCoreVert rays v m (t - 1)`.
    rcases starWitness_mem_coreVerts.mp hwC with ⟨v₂, hv₂, m₂, hm₂, t₂, ht₂, hw_eq⟩
    have hadj_q : (starQ k d).toSimpleGraph.Adj (coreVal coreMap u) (coreVal coreMap w) :=
      hspec.edge_maps u w hu hwC huw
    -- Actually `u` and `w` must be consecutive on the same ray `(v, m)` because `T` is a tree!
    have hconsec : v₂ = v.1 ∧ m₂ = m.1 ∧ (t₂ = t.1 + 1 ∨ t.1 = t₂ + 1) := by
      have hu_ray := starWitness_ray_at hw v.2 m.2
      have hw_ray := starWitness_ray_at hw hv₂ hm₂
      obtain ⟨hl₁, w₁, hw₁, hr₁⟩ := hu_ray
      obtain ⟨hl₂, w₂, hw₂, hr₂⟩ := hw_ray
      have hp₁ := rayEndLen_eq_some_props hT hw.hs hw₁ hr₁
      have hp₂ := rayEndLen_eq_some_props hT hw.hs hw₂ hr₂
      rw [hu_eq, hw_eq] at huw
      simp only [starCoreVert_def] at huw
      have hget1 := List.getD_eq_getElem (rays.getD (6 * v.1 + m.1) []) 0 (n := t.1 + 1) (by omega)
      have hget2 := List.getD_eq_getElem (rays.getD (6 * v₂ + m₂) []) 0 (n := t₂ + 1) (by omega)
      rw [hget1, hget2] at huw
      by_cases hweq : w₁ = w₂
      · have hj₁ : 6 * v.1 + m.1 < rays.length := by have := hw.hlen; omega
        have hj₂ : 6 * v₂ + m₂ < rays.length := by have := hw.hlen; omega
        have hw1_eq : (rays[6 * v.1 + m.1]'hj₁).getD 1 0 = w₁ := by
          rw [← List.getD_eq_getElem rays [] hj₁, List.getD_eq_getElem _ _ (by omega),
            ← Option.some.injEq, ← List.getElem?_eq_getElem (by omega)]
          exact hp₁.2.2.2.2.2.1
        have hw2_eq : (rays[6 * v₂ + m₂]'hj₂).getD 1 0 = w₂ := by
          rw [← List.getD_eq_getElem rays [] hj₂, List.getD_eq_getElem _ _ (by omega),
            ← Option.some.injEq, ← List.getElem?_eq_getElem (by omega)]
          exact hp₂.2.2.2.2.2.1
        have hjeq : 6 * v.1 + m.1 = 6 * v₂ + m₂ :=
          (hw.hfirst_nd.getElem_inj_iff (i := 6 * v.1 + m.1) (j := 6 * v₂ + m₂)
            (hi := by simp [hj₁]) (hj := by simp [hj₂])).mp
            (by simpa [hj₁, hj₂] using hw1_eq.trans (hweq.trans hw2_eq.symm))
        have hvm : v₂ = v.1 ∧ m₂ = m.1 := ⟨by omega, by omega⟩
        rcases hvm with ⟨rfl, rfl⟩
        refine ⟨rfl, rfl, ?_⟩
        set r := rays.getD (6 * v.1 + m.1) []
        have hne_t : t.1 ≠ t₂ := fun h => T.toSimpleGraph.ne_of_adj huw (by subst h; rfl)
        by_cases hc : t₂ = t.1 + 1 ∨ t.1 = t₂ + 1
        · exact hc
        · have hnbr_deg2 : ∀ j (hj1 : 0 < j) (hj2 : j + 1 < r.length) z,
              z ∈ T.vertices → T.toSimpleGraph.Adj (r[j]'(by omega)) z →
              z = r[j - 1]'(by omega) ∨ z = r[j + 1]'hj2 := by
            intro j hj1 hj2 z hz hadjz
            have hdeg := hp₁.2.2.2.2.2.2.2.1 j hj1 hj2
            have hprev : T.toSimpleGraph.Adj (r[j - 1]'(by omega)) (r[j]'(by omega)) := by
              simpa [show j - 1 + 1 = j by omega] using hp₁.2.2.2.2.2.2.1 (j - 1) (by omega)
            have hm_p : r[j - 1]'(by omega) ∈ treeNbrs T (r[j]'(by omega)) :=
              (mem_treeNbrs_iff T _ _).mpr ⟨hp₁.2.2.2.1 _ (List.getElem_mem _), hprev.symm⟩
            have hm_n : r[j + 1]'hj2 ∈ treeNbrs T (r[j]'(by omega)) :=
              (mem_treeNbrs_iff T _ _).mpr ⟨hp₁.2.2.2.1 _ (List.getElem_mem _),
                hp₁.2.2.2.2.2.2.1 j hj2⟩
            have hm_z : z ∈ treeNbrs T (r[j]'(by omega)) :=
              (mem_treeNbrs_iff T _ _).mpr ⟨hz, hadjz⟩
            have hne_pn : r[j - 1]'(by omega) ≠ r[j + 1]'hj2 := fun h => by
              have := hp₁.2.2.1.getElem_inj_iff.mp h; omega
            rcases List.length_eq_two.mp hdeg with ⟨a1, a2, heql⟩
            rw [heql] at hm_p hm_n hm_z
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_p hm_n hm_z
            rcases hm_p with rfl | rfl <;> rcases hm_n with h | h
            · exact absurd h.symm hne_pn
            · subst h; exact hm_z
            · subst h; exact hm_z.symm
            · exact absurd h.symm hne_pn
          rcases lt_or_gt_of_ne hne_t with hlt | hgt
          · have hz := hnbr_deg2 (t.1 + 1) (by omega) (by omega) (r[t₂ + 1]'(by omega))
              (hp₁.2.2.2.1 _ (List.getElem_mem _)) huw
            rcases hz with h | h <;> have := hp₁.2.2.1.getElem_inj_iff.mp h <;> omega
          · have hz := hnbr_deg2 (t₂ + 1) (by omega) (by omega) (r[t.1 + 1]'(by omega))
              (hp₁.2.2.2.1 _ (List.getElem_mem _)) huw.symm
            rcases hz with h | h <;> have := hp₁.2.2.1.getElem_inj_iff.mp h <;> omega
      · exact absurd huw ((rayEndLen_tails_disjoint_and_no_edge hT hw.hs hw₁ hw₂ hweq hr₁ hr₂).2
          (t.1 + 1) (t₂ + 1) (by omega) (by omega) (by omega) (by omega))
    rcases hconsec with ⟨rfl, rfl, rfl | ht_eq⟩
    · exact (hcoreEq_of_P hu hwC huw v m t.1 ht₂
        (by rw [hu_eq, starWitness_coreVal hT hw v.2 m.2 t.2]; exact hcolP_all v m t.1 t.2)
        (by rw [hw_eq, starWitness_coreVal hT hw v.2 m.2 ht₂]
            exact hcolP_all v m (t.1 + 1) ht₂)).1.symm
    · have hres := (hcoreEq_of_P hwC hu huw.symm v m t₂ (by omega)
        (by rw [hw_eq, starWitness_coreVal hT hw v.2 m.2 ht₂]; exact hcolP_all v m t₂ ht₂)
        (by rw [hu_eq, starWitness_coreVal hT hw v.2 m.2 t.2, ht_eq]
            exact hcolP_all v m (t₂ + 1) (by omega))).2.symm
      rw [show t₂ + 2 = t.1 + 1 by omega] at hres
      exact hres
  -- Final assembly: both fracture equality AND cross-target equality!
  refine ⟨(rainbow_inducedFracture_eq_coreFracture_iff hspec hIso hRain).mpr ?_, ?_⟩
  · intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2 _
    rcases starWitness_mem_coreVerts.mp hu₁ with ⟨a₁, ha₁, m₁, hm₁, t₁, ht₁, hu₁e⟩
    rcases starWitness_mem_coreVerts.mp hu₂ with ⟨a₂, ha₂, m₂, hm₂, t₂, ht₂, hu₂e⟩
    have he1 := hcoreEndpt_eq hu₁ hv₁ h1 ⟨a₁, ha₁⟩ ⟨m₁, hm₁⟩ ⟨t₁, ht₁⟩ hu₁e
    have he2 := hcoreEndpt_eq hu₂ hv₂ h2 ⟨a₂, ha₂⟩ ⟨m₂, hm₂⟩ ⟨t₂, ht₂⟩ hu₂e
    constructor
    · intro heq
      have hg : (P ⟨a₁, ha₁⟩ ⟨m₁, hm₁⟩ (t₁ + 1)).1.1 / 2 =
          (P ⟨a₂, ha₂⟩ ⟨m₂, hm₂⟩ (t₂ + 1)).1.1 / 2 := by
        rw [← he1, ← he2, heq]
      have hev1 := hP_even ⟨a₁, ha₁⟩ ⟨m₁, hm₁⟩ t₁ ht₁
      have hev2 := hP_even ⟨a₂, ha₂⟩ ⟨m₂, hm₂⟩ t₂ ht₂
      have hPe : P ⟨a₁, ha₁⟩ ⟨m₁, hm₁⟩ (t₁ + 1) = P ⟨a₂, ha₂⟩ ⟨m₂, hm₂⟩ (t₂ + 1) :=
        Subtype.ext (Subtype.ext (by omega))
      obtain ⟨ha, hm, ht⟩ := hP_inj ⟨a₁, ha₁⟩ ⟨m₁, hm₁⟩ t₁ ⟨a₂, ha₂⟩ ⟨m₂, hm₂⟩ t₂ ht₁ ht₂ hPe
      have h1 : a₁ = a₂ := congrArg Fin.val ha
      have h2 : m₁ = m₂ := congrArg Fin.val hm
      rw [hu₁e, hu₂e, h1, h2, ht]
    · intro hu_eq
      rw [hu₁e, hu₂e] at hu_eq
      obtain ⟨ha, hm, ht⟩ := starWitness_coord_inj hT hw ha₁ hm₁ ht₁ ha₂ hm₂ ht₂ hu_eq
      apply Subtype.ext
      rw [he1, he2]
      have ha' : (⟨a₁, ha₁⟩ : Fin N) = ⟨a₂, ha₂⟩ := Fin.ext ha
      have hm' : (⟨m₁, hm₁⟩ : Fin 6) = ⟨m₂, hm₂⟩ := Fin.ext hm
      rw [ha', hm']
      simp only [ht]
  · intro z y y' hz hzn hy hy' hzy hyy'
    obtain ⟨rfl, v, hv, m, hm, hyeq⟩ := starWitness_cross_eq hT hw hz hzn hy hzy
    apply Subtype.ext
    rw [hcoreEndpt_eq hy hy' hyy' ⟨v, hv⟩ ⟨m, hm⟩ ⟨0, by omega⟩ hyeq, hP1]
    change (rainbow_crossTarget hspec hIso hRain hz hzn hy hzy).1 =
      (2 * (aVM v m hv hm).1) / 2
    rw [Nat.mul_div_right _ (by omega)]
    have hct : rainbow_crossTarget hspec hIso hRain hz hzn hy hzy = aVM v m hv hm := by
      dsimp only [aVM]
      subst hyeq; rfl
    exact congrArg Subtype.val hct

/-- **Lemma `lem:unique_fracture_caseStar`** (`arXiv:2301.01696`, Section 4.2, `main.tex:1435`):
Every rainbow `T`-copy `S` in `quotientHost ((T, starCoreMap k d rays), x)` induces the target
fracture `coreFracture hspec`. -/
theorem lem_unique_fracture_caseStar {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays)
    (hspec : QuotientCoreSpec T (starQ k d) (starCoreMap k d rays))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = starQ k d)
    {S : (quotientHost ((T, starCoreMap k d rays), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, starCoreMap k d rays), x)).2.IsRainbow S) :
    rainbow_inducedFracture hspec hIso hRain = coreFracture hspec :=
  (star_rainbow_rigid hT hw hspec hx hpat hIso hRain).1

/-- **Lemma `lem:success_stars`** (`arXiv:2301.01696`, Section 4.2, `main.tex:1472`):
Exact bijection (hence mod-2 parity equality) between rainbow `T`-copies in `quotientHost` and
colour-preserving embeddings `(Q_star ♯ τ, c_τ) → (G, c)`. -/
theorem lem_success_stars {T : Graph} (hT : T.induced.IsTree)
    {k d s : ℕ} {rays : List (List ℕ)} (hw : StarWitness T k d s rays)
    (hspec : QuotientCoreSpec T (starQ k d) (starCoreMap k d rays))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = starQ k d) :
    Nat.card {S : (quotientHost ((T, starCoreMap k d rays), x)).2.toGraph.induced.Subgraph //
        Nonempty (S.coe ≃g T.induced) ∧
        (quotientHost ((T, starCoreMap k d rays), x)).2.IsRainbow S} =
      colEmbCount (canonicalCol (starQ k d).induced (coreFracture hspec))
        (hpat ▸ x.toQColoured hx :
          QColouredGraph (starQ k d).induced {v // v ∈ x.host.vertices}) :=
  quotientHost_rainbow_card_eq hspec hx hpat fun S =>
    star_rainbow_rigid hT hw hspec hx hpat S.2.1 S.2.2

end StarUniqueFracture

/-! ### 4. `⊕W[1]`-Hardness for Unbounded Star Number (`lem:TreeHardnessCaseStar`) -/

section StarHardness

/-- **Lemma `lem:TreeHardnessCaseStar`** (`arXiv:2301.01696`, Section 4.2, `main.tex:1481`):
For every recursively enumerable class `𝒯` of trees of unbounded star number, `ParitySub 𝒯` is
`⊕W[1]`-hard (unconditionally under standard Lean axioms). -/
theorem lem_TreeHardnessCaseStar {𝒯 : Set Graph}
    (hRE : IsRecursivelyEnumerable 𝒯)
    (hTree : ∀ T ∈ 𝒯, T.induced.IsTree)
    (hUnb : UnboundedStarNumber 𝒯) :
    ParityW1Hard (encSubInstanceOn 𝒯) (paramSub 𝒯) (ParitySub 𝒯) := by
  classical
  refine parityW1Hard_paritySub_of_computableQuotientCheck hRE none computable_findCaseStar
    (fun k hk => ?_) (fun k _ T hT c coreMap hfind => ?_)
  · obtain ⟨c, _, T, hT, hstar⟩ := hUnb (6 * (2 * k * (2 * k))) (by nlinarith)
    obtain ⟨out, hout⟩ := findCaseStar_complete (hTree T hT) hk hstar
    exact ⟨T, hT, by simp [hout]⟩
  · obtain ⟨d, s, rays, hw, rfl, rfl⟩ := findCaseStar_sound (hTree T hT) hfind
    obtain ⟨hspec, hblk⟩ := starCoreSpec_and_blocks (hTree T hT) hw
    refine ⟨starQCert_valid hw.hk hw.hd, rfl, starQ_noIso hw.hk hw.hd, hspec, hblk, ?_⟩
    intro x hx hpat
    simp only [applyPadMode_def]
    rw [lem_success_stars (hTree T hT) hw hspec hx hpat]
    rfl

end StarHardness

end Papers.arxiv_2301_01696
