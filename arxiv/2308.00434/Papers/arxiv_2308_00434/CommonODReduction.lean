module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cominetti, Valerio Dose, Marco
   Scarsini, "Monotonicity of Equilibria in Nonatomic Congestion Games", arXiv:2308.00434 (v2),
   https://arxiv.org/abs/2308.00434, DOI: https://doi.org/10.1016/j.ejor.2024.01.050. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00434.ProductUnionRouting

/-!
# Common-OD Reduction and Parallel-Link Subnetwork Characterization (Section 5)

This module formalizes the super-source/super-sink common-OD reduction for constrained routing
games and the parallel-link subnetwork characterization from Section 5 of Roberto Cominetti,
Valerio Dose, and Marco Scarsini, *"Monotonicity of Equilibria in Nonatomic Congestion Games"*
(`arXiv:2308.00434v2`).

## Main declarations

- `Papers.arxiv_2308_00434.superO`, `Papers.arxiv_2308_00434.superD`,
  `Papers.arxiv_2308_00434.ConstrainedRoutingGame.toCommonOD`,
  `Papers.arxiv_2308_00434.ConstrainedRoutingGame.toCommonOD_isCommonOD`,
  `Papers.arxiv_2308_00434.ConstrainedRoutingGame.toCommonODEquiv`: super-source/super-sink
  reduction turning any constrained routing game into an equivalent common-OD routing game.
- `Papers.arxiv_2308_00434.ConstrainedRoutingGame.HasParallelLinkSubnetwork`,
  and the two parallel-link subnetwork equivalences (`..._iff_hasParallelLinkSubnetwork`,
  `hasParallelLinkSubnetwork_iff_...`): characterization between fixed vertex sequences plus
  exchange/splicing closure and parallel-link subnetworks over series-parallel graphs.

## Source correspondence

- Section 5 (`MonoFlows20240107.tex:1479–1490, 1789–1797`): super-source/super-sink common-OD
  construction and parallel-link subnetwork characterization.
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators
open CongestionGame
attribute [local instance] Classical.propDecidable

/-! ### Super-Source and Super-Sink Common-OD Reduction (Section 5) -/

/-- Super-source vertex `none` in `Option (Option V)` adjoined in the common-OD reduction. -/
def superO {V : Type*} : Option (Option V) := none

theorem superO_def {V : Type*} : superO (V := V) = none := by rfl

/-- Super-sink vertex `some none` in `Option (Option V)` adjoined in the common-OD reduction. -/
def superD {V : Type*} : Option (Option V) := some none

theorem superD_def {V : Type*} : superD (V := V) = some none := by rfl

namespace ConstrainedRoutingGame

private def liftVertex {V : Type*} (v : V) : Option (Option V) := some (some v)

private def commonODGraph {V E H : Type*} [DecidableEq E] (R : ConstrainedRoutingGame V E H) :
    DirectedMultigraph (Option (Option V)) (E ⊕ (H ⊕ H)) where
  src := Sum.elim (liftVertex ∘ R.graph.src)
    (Sum.elim (fun _ ↦ superO) (liftVertex ∘ R.destination))
  tgt := Sum.elim (liftVertex ∘ R.graph.tgt)
    (Sum.elim (liftVertex ∘ R.origin) (fun _ ↦ superD))

private def commonODRoute {E H : Type*} (h : H) (p : List E) : List (E ⊕ (H ⊕ H)) :=
  Sum.inr (Sum.inl h) :: (p.map Sum.inl ++ [Sum.inr (Sum.inr h)])

private def commonODStrat {E H : Type*} [DecidableEq E] [DecidableEq H]
    (h : H) (s : Finset E) : Finset (E ⊕ (H ⊕ H)) :=
  insert (Sum.inr (Sum.inl h)) (insert (Sum.inr (Sum.inr h)) (s.map ⟨Sum.inl, Sum.inl_injective⟩))

private theorem toFinset_commonODRoute {E H : Type*} [DecidableEq E] [DecidableEq H]
    (h : H) (p : List E) : (commonODRoute h p).toFinset = commonODStrat h p.toFinset := by
  ext (e | (h₁ | h₂)) <;> simp [commonODRoute, commonODStrat]

private theorem commonODStrat_injective {E H : Type*} [DecidableEq E] [DecidableEq H] (h : H) :
    Function.Injective (commonODStrat (E := E) h) := fun s₁ s₂ hs ↦ by
  ext e; have hm : ∀ s, Sum.inl e ∈ commonODStrat h s ↔ e ∈ s := fun s ↦ by simp [commonODStrat]
  rw [← hm s₁, ← hm s₂, hs]

/-- Common-OD constrained routing game obtained from `R` by adding a super-source `superO`,
a super-sink `superD`, zero-cost origin connectors `superO → R.origin h`, and zero-cost
destination connectors `R.destination h → superD` for each commodity `h`. -/
def toCommonOD {V E H : Type*} [DecidableEq E] [DecidableEq H]
    (R : ConstrainedRoutingGame V E H) :
    ConstrainedRoutingGame (Option (Option V)) (E ⊕ (H ⊕ H)) H where
  graph := commonODGraph R
  cost | Sum.inl e => R.cost e | Sum.inr _ => fun _ ↦ 0
  cost_continuousOn | Sum.inl e => R.cost_continuousOn e | Sum.inr _ => continuousOn_const
  cost_monotoneOn | Sum.inl e => R.cost_monotoneOn e | Sum.inr _ => monotoneOn_const
  cost_nonneg | Sum.inl e => fun _ hx ↦ R.cost_nonneg e hx | Sum.inr _ => fun _ _ ↦ le_rfl
  origin _ := superO; destination _ := superD
  routes h := (R.routes h).image (commonODRoute h)
  routes_nonempty h := (R.routes_nonempty h).image (commonODRoute h)
  routes_isDirectedPath h q hq := by
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hdp := R.routes_isDirectedPath h p hp
    rw [isDirectedPath_def] at hdp ⊢
    rcases hdp with ⟨hw, hnd⟩
    refine ⟨IsDirectedWalk.cons _ _ rfl rfl ((hw.map liftVertex Sum.inl
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).append
      (IsDirectedWalk.cons _ [] rfl rfl (IsDirectedWalk.nil superD))), ?_⟩
    have hnd_map : (p.map (liftVertex ∘ R.graph.tgt)).Nodup := by
      rw [walkVertices_def, List.nodup_cons] at hnd
      rw [← List.map_map]
      exact hnd.2.map fun _ _ h ↦ Option.some.inj (Option.some.inj h)
    rw [commonODRoute, walkVertices_def, List.map_cons, List.map_append, List.map_map,
      List.map_singleton]
    change (superO :: liftVertex (R.origin h) ::
      (p.map (liftVertex ∘ R.graph.tgt) ++ [superD])).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨by simp [superO, liftVertex, superD],
      ⟨fun hmem ↦ ?_, hnd_map.append (List.nodup_singleton _) fun x hx₁ hx₂ ↦ ?_⟩⟩
    · rcases List.mem_append.mp hmem with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨e, he, heq⟩
        have hinj : liftVertex (R.graph.tgt e) = liftVertex (R.origin h) := heq
        have htg : R.graph.tgt e = R.origin h := Option.some.inj (Option.some.inj hinj)
        rw [walkVertices_def, List.nodup_cons] at hnd
        exact hnd.1 (htg ▸ List.mem_map_of_mem he)
      · simp [liftVertex, superD] at h2
    · simp only [List.mem_singleton] at hx₂; subst hx₂
      rcases List.mem_map.mp hx₁ with ⟨_, _, h⟩; simp [liftVertex, superD] at h
  routes_ne_nil h q hq := by
    rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
    simp [commonODRoute]
  routes_toFinset_injOn h q₁ hq₁ q₂ hq₂ hfin := by
    rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
    rw [R.routes_toFinset_injOn h hp₁ hp₂ (Finset.ext fun e ↦ by
      have hm : ∀ p, Sum.inl e ∈ (commonODRoute h p).toFinset ↔ e ∈ p :=
        fun p ↦ by simp [commonODRoute]
      rw [List.mem_toFinset, List.mem_toFinset, ← hm p₁, ← hm p₂, hfin])]

/-- The super-source/super-sink reduction `R.toCommonOD` is a common-OD constrained routing game
with origin `superO` and destination `superD`. -/
theorem toCommonOD_isCommonOD {V E H : Type*} [DecidableEq E] [DecidableEq H]
    (R : ConstrainedRoutingGame V E H) : R.toCommonOD.IsCommonOD superO superD :=
  (isCommonOD_def _ _ _).mpr fun _ ↦ ⟨rfl, rfl⟩

/-- Explicit congestion-game equivalence between `R.toCongestionGame` and
`R.toCommonOD.toCongestionGame`. -/
noncomputable def toCommonODEquiv {V E H : Type*} [Fintype H] [DecidableEq E] [DecidableEq H]
    (R : ConstrainedRoutingGame V E H) :
    GameEquiv R.toCongestionGame R.toCommonOD.toCongestionGame := by
  have hstr : ∀ h : H, R.toCommonOD.toCongestionGame.strategies h =
      (R.toCongestionGame.strategies h).image (commonODStrat h) := fun h ↦ by
    ext s'; simp only [toCongestionGame_strategies, toCommonOD, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hq⟩ ↦
        ⟨p.toFinset, ⟨p, hp, rfl⟩, hq ▸ (toFinset_commonODRoute h p).symm⟩,
      fun ⟨_, ⟨p, hp, rfl⟩, hs⟩ ↦
        ⟨commonODRoute h p, ⟨p, hp, rfl⟩, hs ▸ toFinset_commonODRoute h p⟩⟩
  let eS : (h : H) → {s // s ∈ R.toCongestionGame.strategies h} ≃
      {s' // s' ∈ R.toCommonOD.toCongestionGame.strategies (Equiv.refl H h)} := fun h ↦
    Equiv.ofBijective (fun s ↦ ⟨commonODStrat h s.1, by
        change commonODStrat h s.1 ∈ R.toCommonOD.toCongestionGame.strategies h
        rw [hstr h]; exact Finset.mem_image_of_mem _ s.2⟩)
      ⟨fun _ _ h12 ↦ Subtype.ext (commonODStrat_injective h (congrArg Subtype.val h12)),
       fun ⟨s', hs'⟩ ↦ by
         change s' ∈ R.toCommonOD.toCongestionGame.strategies h at hs'
         rw [hstr h, Finset.mem_image] at hs'; rcases hs' with ⟨s, hs, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩⟩
  refine ⟨Equiv.refl H, eS, fun {μ f} _ h s ↦ ?_⟩
  have hload : ∀ e : E, R.toCommonOD.toCongestionGame.flowLoad (transferFlow (Equiv.refl H) eS f)
      (Sum.inl e) = R.toCongestionGame.flowLoad f e := fun e ↦ by
    rw [CongestionGame.flowLoad_def, CongestionGame.flowLoad_def]
    refine Finset.sum_congr rfl fun h' _ ↦ ?_
    rw [hstr h', Finset.sum_image (fun _ _ _ _ h12 ↦ commonODStrat_injective h' h12)]
    refine Finset.sum_congr rfl fun s' hs' ↦ ?_
    have htf := transferFlow_apply (Equiv.refl H) eS f h' ⟨s', hs'⟩
    change transferFlow (Equiv.refl H) eS f h' (commonODStrat h' s') = f h' s' at htf
    rw [htf]; simp [commonODStrat]
  change R.toCommonOD.toCongestionGame.strategyCost (transferFlow (Equiv.refl H) eS f)
      (commonODStrat h s.1) = R.toCongestionGame.strategyCost f s.1
  rw [CongestionGame.strategyCost_def, CongestionGame.strategyCost_def, commonODStrat,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_map]
  have hz : ∀ (x : H ⊕ H) (y : ℝ), R.toCommonOD.toCongestionGame.cost (Sum.inr x) y = 0 :=
    fun _ _ ↦ by rw [toCongestionGame_cost]; rfl
  have hc : ∀ (e : E) (y : ℝ), R.toCommonOD.toCongestionGame.cost (Sum.inl e) y = R.cost e y :=
    fun _ _ ↦ by rw [toCongestionGame_cost]; rfl
  simp only [Function.Embedding.coeFn_mk, hz, hc, zero_add, toCongestionGame_cost]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [hload e]

/-! ### Parallel-Link Subnetwork Characterization -/

/-- Parallel-link subnetwork property: for each commodity `h`, there exist a path length `k`, a
duplicate-free vertex sequence `vs` from `R.origin h` to `R.destination h` of length `k + 1`, and
nonempty parallel link sets `L i` between `vs[i]` and `vs[i + 1]` such that `R.routes h` consists
precisely of all edge sequences of length `k` picking their `i`-th edge from `L i`. -/
def HasParallelLinkSubnetwork {V E H : Type*} [DecidableEq E]
    (R : ConstrainedRoutingGame V E H) : Prop :=
  ∀ h : H, ∃ (k : ℕ) (vs : List V) (hlen : vs.length = k + 1) (L : Fin k → Finset E),
    vs.Nodup ∧ vs[0]'(by omega) = R.origin h ∧ vs[k]'(by omega) = R.destination h ∧
    (∀ i : Fin k, (L i).Nonempty) ∧
    (∀ i : Fin k, ∀ e ∈ L i,
      R.graph.src e = vs[i.1]'(by omega) ∧ R.graph.tgt e = vs[i.1 + 1]'(by omega)) ∧
    ∀ p : List E, p ∈ R.routes h ↔ ∃ _ : p.length = k, ∀ i : Fin k, p[i.1]'(by omega) ∈ L i

theorem hasParallelLinkSubnetwork_def {V E H : Type*} [DecidableEq E]
    (R : ConstrainedRoutingGame V E H) : R.HasParallelLinkSubnetwork ↔
      ∀ h : H, ∃ (k : ℕ) (vs : List V) (hlen : vs.length = k + 1) (L : Fin k → Finset E),
        vs.Nodup ∧ vs[0]'(by omega) = R.origin h ∧ vs[k]'(by omega) = R.destination h ∧
        (∀ i : Fin k, (L i).Nonempty) ∧ (∀ i : Fin k, ∀ e ∈ L i,
          R.graph.src e = vs[i.1]'(by omega) ∧ R.graph.tgt e = vs[i.1 + 1]'(by omega)) ∧
        ∀ p : List E, p ∈ R.routes h ↔
          ∃ _ : p.length = k, ∀ i : Fin k, p[i.1]'(by omega) ∈ L i := by rfl

private theorem walk_elem_src_dst' {V E : Type*} {G : DirectedMultigraph V E}
    {O D : V} {p : List E} (hw : IsDirectedWalk G O D p) {i : ℕ} (hi : i < p.length) :
    G.src p[i] = (walkVertices G O p)[i]'(by simp; omega) ∧
      G.tgt p[i] = (walkVertices G O p)[i + 1]'(by simp; omega) := by
  induction hw generalizing i with
  | nil _ => simp at hi
  | cons _ _ hs hd _ ih => cases i with
    | zero => simp [hs, hd]
    | succ i' =>
      obtain ⟨hs', hd'⟩ := ih (by simpa using hi)
      simp only [List.getElem_cons_succ, getElem_walkVertices_succ, hd]; exact ⟨hs', hd'⟩

private theorem walk_last_vertex {V E : Type*} {G : DirectedMultigraph V E}
    {O D : V} {p : List E} (hw : IsDirectedWalk G O D p) :
    (walkVertices G O p)[p.length]'(by simp) = D := by
  induction hw with | nil _ => simp | cons _ _ _ hd _ ih => simpa [hd] using ih

private theorem walkVertices_eq_of_dst_eq {V E : Type*} (G : DirectedMultigraph V E)
    {k : ℕ} {vs : List V} (hlen : vs.length = k + 1) {s : V} (hv0 : vs[0]'(by omega) = s)
    {p : List E} (hp : p.length = k)
    (hdst : ∀ i : Fin k, G.tgt (p[i.1]'(by omega)) = vs[i.1 + 1]'(by omega)) :
    walkVertices G s p = vs := by
  refine List.ext_getElem (by simp [hp, hlen]) fun m hm₁ _ ↦ ?_
  cases m with
  | zero => simp [hv0]
  | succ i =>
    have hi : i < k := by simp [hp] at hm₁; omega
    rw [List.getElem_of_eq (walkVertices_def G s p) _, List.getElem_cons_succ, List.getElem_map]
    exact hdst ⟨i, hi⟩

private theorem hasFixed_and_hasExchange_of_hasParallelLink {V E H : Type*} [DecidableEq E]
    {R : ConstrainedRoutingGame V E H} (hPL : R.HasParallelLinkSubnetwork) :
    R.HasFixedVertexSequence ∧ R.HasEdgeExchangeClosure := by
  rw [hasFixedVertexSequence_def, hasEdgeExchangeClosure_def]
  refine ⟨fun h p₁ hp₁ p₂ hp₂ ↦ ?_, fun h p₁ hp₁ p₂ hp₂ i j hsrc _ ↦ ?_⟩
  · rcases hPL h with ⟨k, vs, hlen, L, _, hv0, _, _, hLend, hroutes⟩
    rcases (hroutes p₁).mp hp₁ with ⟨l₁, m₁⟩; rcases (hroutes p₂).mp hp₂ with ⟨l₂, m₂⟩
    exact (walkVertices_eq_of_dst_eq R.graph hlen hv0 l₁ fun t ↦ (hLend t _ (m₁ t)).2).trans
      (walkVertices_eq_of_dst_eq R.graph hlen hv0 l₂ fun t ↦ (hLend t _ (m₂ t)).2).symm
  · rcases hPL h with ⟨k, vs, hlen, L, hnd, _, _, _, hLend, hroutes⟩
    rcases (hroutes p₁).mp hp₁ with ⟨l₁, m₁⟩; rcases (hroutes p₂).mp hp₂ with ⟨l₂, m₂⟩
    have hi_k : i.1 < k := l₁ ▸ i.2; have hj_k : j.1 < k := l₂ ▸ j.2
    have hij : i.1 = j.1 := hnd.getElem_inj_iff.mp <| by
      rw [← (hLend ⟨i.1, hi_k⟩ _ (m₁ ⟨i.1, hi_k⟩)).1,
        ← (hLend ⟨j.1, hj_k⟩ _ (m₂ ⟨j.1, hj_k⟩)).1]; exact hsrc
    refine (hroutes (p₁.set i.1 p₂[j])).mpr ⟨by simp [l₁], fun m ↦ ?_⟩
    by_cases hmi : m.1 = i.1
    · have hmj : m = ⟨j.1, hj_k⟩ := Fin.ext (hmi.trans hij)
      simpa [hmi, List.getElem_set_self] using hmj ▸ m₂ _
    · rw [List.getElem_set_ne (Ne.symm hmi)]; exact m₁ m

/-- On a common-OD series-parallel constrained routing game, fixed vertex sequences together with
edge-exchange closure are equivalent to the parallel-link subnetwork structure. -/
theorem hasFixedVertexSequence_and_hasEdgeExchangeClosure_iff_hasParallelLinkSubnetwork
    {V E H : Type*} [DecidableEq E] (R : ConstrainedRoutingGame V E H) {O D : V}
    (hOD : R.IsCommonOD O D) (hSP : IsSeriesParallelGraph R.graph O D) :
    R.HasFixedVertexSequence ∧ R.HasEdgeExchangeClosure ↔ R.HasParallelLinkSubnetwork := by
  rw [isSeriesParallelGraph_def] at hSP
  refine ⟨fun ⟨hii, hiii⟩ ↦ ?_, hasFixed_and_hasExchange_of_hasParallelLink⟩
  rw [hasFixedVertexSequence_def] at hii; rw [hasEdgeExchangeClosure_def] at hiii
  rw [hasParallelLinkSubnetwork_def]; intro h; obtain ⟨p₀, hp₀⟩ := R.routes_nonempty h
  let k := p₀.length; let vs := walkVertices R.graph (R.origin h) p₀
  have hO := hOD.origin_eq h; have hD := hOD.destination_eq h
  have hw₀' := (R.routes_isDirectedPath h p₀ hp₀).walk
  have hnd : vs.Nodup := by
    dsimp [vs]; rw [hO]; exact hSP.walkVertices_nodup (fun _ _ ↦ Set.mem_univ _) (hO ▸ hD ▸ hw₀')
  have hlen_eq : ∀ p ∈ R.routes h, p.length = k := fun p hp ↦ by
    simpa [k] using congrArg List.length (hii h p hp p₀ hp₀)
  let L : Fin k → Finset E := fun i ↦
    (R.routes h).attach.image (fun q ↦ q.1[i.1]'(by rw [hlen_eq q.1 q.2]; exact i.2))
  refine ⟨k, vs, length_walkVertices R.graph _ _, L, hnd, head_walkVertices _ _ _,
    walk_last_vertex hw₀',
    fun i ↦ ⟨p₀[i.1]'i.2, Finset.mem_image.mpr ⟨⟨p₀, hp₀⟩, Finset.mem_attach _ _, rfl⟩⟩,
    fun i e he ↦ ?_, fun p ↦ ⟨fun hp ↦ ⟨hlen_eq p hp, fun i ↦
      Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩, fun ⟨hp_len, hp_mem⟩ ↦ ?_⟩⟩
  · rcases Finset.mem_image.mp he with ⟨⟨q, hq⟩, _, rfl⟩
    obtain ⟨hs, hd⟩ :=
      walk_elem_src_dst' (R.routes_isDirectedPath h q hq).walk (by rw [hlen_eq q hq]; exact i.2)
    have hwv := hii h q hq p₀ hp₀
    exact ⟨hs.trans (List.getElem_of_eq hwv _), hd.trans (List.getElem_of_eq hwv _)⟩
  · have hstep : ∀ m ≤ k, p.take m ++ p₀.drop m ∈ R.routes h := fun m ↦ by
      induction m with
      | zero => intro _; simpa using hp₀
      | succ m ih =>
        intro hmk; have hm_lt : m < k := Nat.lt_of_succ_le hmk; let q := p.take m ++ p₀.drop m
        have hq : q ∈ R.routes h := ih hm_lt.le; have hq_len := hlen_eq q hq
        rcases Finset.mem_image.mp (hp_mem ⟨m, hm_lt⟩) with ⟨⟨r, hr⟩, _, hr_eq⟩
        have hr_len := hlen_eq r hr; have hwv_qr := hii h q hq r hr
        obtain ⟨hsq, hdq⟩ :=
          walk_elem_src_dst' (R.routes_isDirectedPath h q hq).walk (hq_len.symm ▸ hm_lt)
        obtain ⟨hsr, hdr⟩ :=
          walk_elem_src_dst' (R.routes_isDirectedPath h r hr).walk (hr_len.symm ▸ hm_lt)
        have hset : q.set m r[m] ∈ R.routes h := hiii h q hq r hr ⟨m, by omega⟩ ⟨m, by omega⟩
          (hsq.trans ((List.getElem_of_eq hwv_qr _).trans hsr.symm))
          (hdq.trans ((List.getElem_of_eq hwv_qr _).trans hdr.symm))
        have htk_len : (p.take m).length = m := List.length_take_of_le (by omega)
        have hset_eq : q.set m r[m] = p.take (m + 1) ++ p₀.drop (m + 1) := by
          dsimp [q]; rw [hr_eq, List.set_append_right _ _ htk_len.le, htk_len, Nat.sub_self,
            List.drop_eq_getElem_cons (by omega : m < p₀.length), List.set_cons_zero,
            List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
            List.append_assoc]; rfl
        rwa [← hset_eq]
    have hdrop : p₀.drop k = [] := List.drop_length
    simpa [List.take_of_length_le hp_len.le, hdrop] using hstep k le_rfl

/-- On a common-OD series-parallel constrained routing game, the parallel-link subnetwork
property is also equivalent to fixed vertex sequences combined with path-splicing closure. -/
theorem hasParallelLinkSubnetwork_iff_hasFixedVertexSequence_and_hasPathSplicingClosure
    {V E H : Type*} [DecidableEq E] (R : ConstrainedRoutingGame V E H) {O D : V}
    (hOD : R.IsCommonOD O D) (hSP : IsSeriesParallelGraph R.graph O D) :
    R.HasParallelLinkSubnetwork ↔ R.HasFixedVertexSequence ∧ R.HasPathSplicingClosure := by
  rw [← R.hasFixedVertexSequence_and_hasEdgeExchangeClosure_iff_hasParallelLinkSubnetwork hOD hSP]
  exact ⟨fun ⟨h₁, h₂⟩ ↦
      ⟨h₁, (R.hasPathSplicingClosure_iff_hasEdgeExchangeClosure hOD hSP h₁).mpr h₂⟩,
    fun ⟨h₁, h₂⟩ ↦
      ⟨h₁, (R.hasPathSplicingClosure_iff_hasEdgeExchangeClosure hOD hSP h₁).mp h₂⟩⟩

end ConstrainedRoutingGame

attribute [nolint defsWithUnderscore] superO superD
  ConstrainedRoutingGame.toCommonOD ConstrainedRoutingGame.toCommonODEquiv
  ConstrainedRoutingGame.HasParallelLinkSubnetwork

end Papers.arxiv_2308_00434
