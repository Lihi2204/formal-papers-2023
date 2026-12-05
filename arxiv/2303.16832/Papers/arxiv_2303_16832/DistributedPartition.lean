module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16832.RadioPrimitives

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributed `Partition(β, MIS)`, Exact Boundary Detection, and Isolated Interior BFS

This module implements the 4-stage distributed radio-network clustering protocol
`partitionWithInteriorProtocol` used in Sections 2–3 and Appendix A of Peter Davies, *Uniting
General-Graph and Geometric-Based Radio Networks via Independence Number Parametrization*
(`arXiv:2303.16832`):

1. **Stage 1 (`partitionInitProtocol`, `1` round)**: each node draws an independent truncated
   geometric shift `g ∈ Fin (T + 1)` from `geomTruncPMF β T` and a random `B`-bit self ID.
2. **Stage 2 (`partitionWaveProtocol`, `(T + 2) * R * L` rounds)**: MIS centers wake at wave
   step `T - g w` and propagate `(centerId, dist)` via `Decay`, achieving the exact arrival-time
   invariant `PartWaveInv`.
3. **Stage 3 (`boundaryDetectProtocol`, `(2 * B) * R * L` rounds)**: `bitScanCarryProtocol` marks
   boundary nodes (`∃ u ∈ N(v), centerId u ≠ centerId v`), giving exact inter-cluster isolation.
4. **Stage 4 (`interiorBFSProtocol`, `(T + 1) * R * L` rounds)**: BFS strictly inside cluster
   interiors `I(C_w)`, capturing every `HasClusterGap` ball `B(v, r)` at exact layer
   `G.dist u w` while preserving the exact `geomShiftTruncPMF M β T` marginal distribution on `M`.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section DistributedPartitionAndInteriorBFS

/-- Output record produced at each node by `partitionWithInteriorProtocol`. -/
@[ext]
structure ClusterNodeInfo (T B : ℕ) where
  /-- Whether this node was in the input center set `M`. -/
  inM : Bool
  /-- Truncated geometric shift drawn by this node in Stage 1 (`Fin (T + 1)`). -/
  shift : Fin (T + 1)
  /-- Random `B`-bit self ID drawn by this node in Stage 1. -/
  selfId : Fin B → Bool
  /-- `B`-bit ID of the winning cluster center claiming this node. -/
  centerId : Fin B → Bool
  /-- Graph distance from this node to its winning cluster center. -/
  dist : ℕ
  /-- Whether this node has a graph neighbor in a different cluster. -/
  isBoundary : Bool
  /-- Shortest-path BFS layer from the cluster center strictly inside the cluster interior
  `I(C_w)` (`none` if boundary or unreachable within `T + 1` hops inside `I(C_w)`). -/
  interiorLvl : Option ℕ
  deriving DecidableEq

/-- Intermediate wave-propagation state for distributed `Partition(β, M)`. -/
@[ext]
structure PartWaveState (T B : ℕ) where
  /-- Current wave step `s ∈ 0 .. T + 2`. -/
  step : ℕ
  /-- Whether this node is in `M`. -/
  inM : Bool
  /-- Sampled truncated geometric shift `g v ∈ Fin (T + 1)`. -/
  shift : Fin (T + 1)
  /-- Random `B`-bit self ID. -/
  selfId : Fin B → Bool
  /-- Claimed `(centerId, distToCenter)`, or `none` if unclaimed so far. -/
  claimed : Option ((Fin B → Bool) × ℕ)
  deriving DecidableEq

/-- Shortest-path neighbor predecessor lemma on connected graphs: if `G.dist v w = d + 1`, there
exists a neighbor `u` of `v` with `G.dist u w = d`. -/
theorem exists_adj_dist_pred {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {v w : V} {d : ℕ} (hdist : G.dist v w = d + 1) :
    ∃ u : V, G.Adj v u ∧ G.dist u w = d := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w
  cases p with
  | nil =>
    have h0 : G.dist v v = 0 := SimpleGraph.dist_self
    omega
  | @cons _ u _ hadj q =>
    refine ⟨u, hadj, ?_⟩
    have hq_ge : G.dist u w ≤ q.length := SimpleGraph.dist_le q
    have htri : G.dist v w ≤ G.dist v u + G.dist u w := hconn.dist_triangle
    have hvu : G.dist v u = 1 := G.dist_eq_one_iff_adj.mpr hadj
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

/-- Discrete arrival time of the clustering wave at vertex `v`:
`min_{w ∈ M} (T - g w + G.dist v w)`. -/
noncomputable def arrivalTime {V : Type*} (G : SimpleGraph V) (M : Finset V) (hM : M.Nonempty)
    (T : ℕ) (g : M → Fin (T + 1)) (v : V) : ℕ :=
  (Finset.univ : Finset M).inf' (Finset.univ_nonempty_iff.mpr hM.to_subtype)
    fun w ↦ T - (g w).1 + G.dist v w.1

theorem arrivalTime_le {V : Type*} (G : SimpleGraph V) (M : Finset V) (hM : M.Nonempty)
    (T : ℕ) (g : M → Fin (T + 1)) (v : V) (w : M) :
    arrivalTime G M hM T g v ≤ T - (g w).1 + G.dist v w.1 :=
  Finset.inf'_le _ (Finset.mem_univ w)

theorem exists_eq_arrivalTime {V : Type*} (G : SimpleGraph V) (M : Finset V) (hM : M.Nonempty)
    (T : ℕ) (g : M → Fin (T + 1)) (v : V) :
    ∃ w : M, T - (g w).1 + G.dist v w.1 = arrivalTime G M hM T g v := by
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr hM.to_subtype) (fun w : M ↦ T - (g w).1 + G.dist v w.1)
  exact ⟨w, hw.symm⟩

theorem arrivalTime_adj_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (M : Finset V) (hM : M.Nonempty) (T : ℕ) (g : M → Fin (T + 1)) {v z : V} (hvz : G.Adj v z) :
    arrivalTime G M hM T g v ≤ arrivalTime G M hM T g z + 1 := by
  obtain ⟨w, hw⟩ := exists_eq_arrivalTime G M hM T g z
  have h1 := arrivalTime_le G M hM T g v w
  have htri : G.dist v w.1 ≤ G.dist v z + G.dist z w.1 := hconn.dist_triangle
  have hvz1 : G.dist v z = 1 := G.dist_eq_one_iff_adj.mpr hvz
  omega

theorem isClusterWinner_of_arrivalTime {V : Type*} (G : SimpleGraph V) (M : Finset V)
    (hM : M.Nonempty) (T : ℕ) (g : M → Fin (T + 1)) (v : V) (w : M)
    (hw : T - (g w).1 + G.dist v w.1 = arrivalTime G M hM T g v) :
    IsClusterWinner G M v (fun u ↦ ((g u).1 : ℝ)) w := by
  rw [isClusterWinner_iff]
  intro u
  have hle : T - (g w).1 + G.dist v w.1 ≤ T - (g u).1 + G.dist v u.1 := by
    rw [hw]; exact arrivalTime_le G M hM T g v u
  have hgw : (g w).1 ≤ T := by omega
  have hgu : (g u).1 ≤ T := by omega
  have hnat : G.dist v w.1 + (g u).1 ≤ G.dist v u.1 + (g w).1 := by omega
  have hR : (G.dist v w.1 : ℝ) + ((g u).1 : ℝ) ≤ (G.dist v u.1 : ℝ) + ((g w).1 : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Stage 1 of distributed `Partition(β, M)` (`1` silent round): each node draws an independent
truncated geometric shift `g ∈ Fin (T + 1)` and random `B`-bit self ID `Fin B → Bool`. -/
noncomputable def partitionInitProtocol (β : ℝ) (T B : ℕ) :
    RadioProtocol Bool (Bool × Option (Fin (T + 1) × (Fin B → Bool)))
      (Fin (T + 1) × (Fin B → Bool)) Empty (PartWaveState T B) :=
  localSampleProtocol
    (fun _ ↦ (geomTruncPMF β T).bind fun g ↦ (uniformBitsPMF B).map fun id ↦ (g, id))
    (fun inM p ↦
      { step := 0, inM := inM, shift := p.1, selfId := p.2, claimed := none })
    (fun inM ↦
      { step := 0, inM := inM, shift := ⟨0, Nat.succ_pos T⟩, selfId := fun _ ↦ false,
        claimed := none })

/-- Local update for one wave step `s` of `Partition(β, M)`. -/
def partWaveUpdate {T B : ℕ} (st : PartWaveState T B)
    (heard : Option ((Fin B → Bool) × ℕ)) : PartWaveState T B :=
  let nextClaimed :=
    match st.claimed with
    | some p => some p
    | none =>
      if st.inM && (T - st.shift.1 ≤ st.step) then
        some (st.selfId, 0)
      else
        heard.map fun (cid, d) ↦ (cid, d + 1)
  { st with step := st.step + 1, claimed := nextClaimed }

/-- One wave step (`R * L` rounds) of `Partition(β, M)`. -/
noncomputable def partWaveStepProtocol (T B L : ℕ) :
    RadioProtocol (PartWaveState T B) (PartWaveState T B × DecayState ((Fin B → Bool) × ℕ))
      Bool ((Fin B → Bool) × ℕ) (PartWaveState T B) :=
  decayStepProtocol L (fun st ↦ st.claimed) partWaveUpdate

/-- Stage 2 of distributed `Partition(β, M)` (`(T + 2) * (R * L)` rounds): wave propagation from
MIS centers waking at step `T - shift`. -/
noncomputable def partitionWaveProtocol (T B L R : ℕ) :
    RadioProtocol (PartWaveState T B)
      ((PartWaveState T B × DecayState ((Fin B → Bool) × ℕ)) ⊕ PartWaveState T B)
      Bool ((Fin B → Bool) × ℕ) (PartWaveState T B) :=
  radioIterate (partWaveStepProtocol T B L) (R * L)

theorem partitionWaveProtocol_preserves {V : Type*} [Fintype V] (T B L R : ℕ) (hRL : 0 < R * L)
    (G : SimpleGraph V) (x : V → PartWaveState T B) (k : ℕ)
    {y : V → PartWaveState T B}
    (hy : y ∈ ((partitionWaveProtocol T B L R).run G x (k * (R * L))).support) (v : V) :
    (y v).inM = (x v).inM ∧ (y v).shift = (x v).shift ∧ (y v).selfId = (x v).selfId := by
  rw [partitionWaveProtocol, radioIterate_run_eq_iterBind _ _ hRL] at hy
  induction k generalizing y with
  | zero =>
    simp only [iterBind_zero, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rw [iterBind_succ, PMF.mem_support_bind_iff] at hy
    rcases hy with ⟨prev, hprev, hstep⟩
    rw [partWaveStepProtocol, decayStepProtocol_run, PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨heard, _, rfl⟩
    exact ih hprev

/-- Exact deterministic wave-propagation invariant after `s` wave steps. -/
def PartWaveInv {V : Type*} (G : SimpleGraph V) (M : Finset V) (hM : M.Nonempty)
    {T B : ℕ} (inM : V → Bool) (g : M → Fin (T + 1)) (ids : V → Fin B → Bool)
    (s : ℕ) (cfg : V → PartWaveState T B) : Prop :=
  ∀ v : V,
    (cfg v).step = s ∧
    (cfg v).inM = inM v ∧
    (∀ hv : v ∈ M, (cfg v).shift = g ⟨v, hv⟩) ∧
    (cfg v).selfId = ids v ∧
    (arrivalTime G M hM T g v < s →
      ∃ w : M, (cfg v).claimed = some (ids w.1, G.dist v w.1) ∧
        T - (g w).1 + G.dist v w.1 = arrivalTime G M hM T g v) ∧
    (s ≤ arrivalTime G M hM T g v → (cfg v).claimed = none)

/-- **Exact Distributed Wave Propagation Lemma**: running `partitionWaveProtocol` for `s` wave
steps preserves `PartWaveInv` with failure probability at most `s * n ^ (-c)`. -/
theorem partitionWaveProtocol_inv_whp {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {M : Finset V} (hM : M.Nonempty) (inM : V → Bool)
    (hinM : ∀ v, inM v = true ↔ v ∈ M)
    (c T B L R : ℕ) (hL : 1 ≤ L) (hRpos : 0 < R) (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    (g : M → Fin (T + 1)) (ids : V → Fin B → Bool)
    (x : V → PartWaveState T B) (hx : PartWaveInv G M hM inM g ids 0 x) (s : ℕ) :
    (((partitionWaveProtocol T B L R).run G x (s * (R * L))).toOuterMeasure
      {cfg | ¬ PartWaveInv G M hM inM g ids s cfg}).toReal ≤
      (s : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  have hRL : 0 < R * L := Nat.mul_pos hRpos (by omega)
  rw [partitionWaveProtocol, radioIterate_run_eq_iterBind _ _ hRL]
  induction s with
  | zero =>
    have h0 : (PMF.pure x).toOuterMeasure {cfg | ¬ PartWaveInv G M hM inM g ids 0 cfg} = 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.mpr fun cfg ↦ ?_
      by_cases h : cfg = x
      · subst h; simp [Set.indicator_of_notMem, hx]
      · by_cases hm : cfg ∈ ({cfg | ¬ PartWaveInv G M hM inM g ids 0 cfg} : Set _)
        · simp [Set.indicator_of_mem hm, PMF.pure_apply, h]
        · simp [Set.indicator_of_notMem hm]
    simp [iterBind_zero, h0]
  | succ s ih =>
    have h1 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (iterBind (fun y ↦ (partWaveStepProtocol T B L).run G y (R * L)) s x)
      (fun y ↦ (partWaveStepProtocol T B L).run G y (R * L))
      {cfg | PartWaveInv G M hM inM g ids s cfg}
      {cfg | ¬ PartWaveInv G M hM inM g ids (s + 1) cfg}
      (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)))
      (fun cfg _ hcfg ↦ by
        refine decayStepProtocol_failure_le G hn c L R hL hcard hR
          (fun st ↦ st.claimed) partWaveUpdate cfg (PartWaveInv G M hM inM g ids (s + 1))
          fun heard hok v ↦ ?_
        rcases hcfg v with ⟨hstepv, hinMv, hshiftv, hidsv, hltv, hgev⟩
        refine ⟨by simp [partWaveUpdate, hstepv], by simp [partWaveUpdate, hinMv],
          fun hv ↦ by simp [partWaveUpdate, hshiftv hv], by simp [partWaveUpdate, hidsv],
          fun hlt ↦ ?_, fun hge ↦ ?_⟩
        · by_cases hlt_prev : arrivalTime G M hM T g v < s
          · rcases hltv hlt_prev with ⟨w, hcl, hmin⟩
            exact ⟨w, by simp [partWaveUpdate, hcl], hmin⟩
          · have heq_s : arrivalTime G M hM T g v = s := by omega
            have hnone : (cfg v).claimed = none := hgev (by omega)
            by_cases hwake : (cfg v).inM = true ∧ T - (cfg v).shift.1 ≤ s
            · have hvM : v ∈ M := (hinM v).mp (hinMv ▸ hwake.1)
              have hle_arr := arrivalTime_le G M hM T g v ⟨v, hvM⟩
              simp only [SimpleGraph.dist_self, add_zero] at hle_arr
              have hsh : (cfg v).shift = g ⟨v, hvM⟩ := hshiftv hvM
              have hmin : T - (g ⟨v, hvM⟩).1 + G.dist v v = arrivalTime G M hM T g v := by
                simp only [SimpleGraph.dist_self, add_zero]; rw [hsh] at hwake; omega
              refine ⟨⟨v, hvM⟩, ?_, hmin⟩
              simp [partWaveUpdate, hnone, hstepv, hwake.1, hwake.2, hidsv]
            · have hcond_false :
                  ((cfg v).inM && decide (T - (cfg v).shift.1 ≤ (cfg v).step)) = false := by
                rw [hstepv]
                cases hi : (cfg v).inM with
                | false => rfl
                | true =>
                  simp only [Bool.true_and, decide_eq_false_iff_not]
                  intro hle; exact hwake ⟨hi, hle⟩
              obtain ⟨w₀, hw₀⟩ := exists_eq_arrivalTime G M hM T g v
              have hd_pos : 0 < G.dist v w₀.1 := by
                by_contra h0
                have hd0 : G.dist v w₀.1 = 0 := by omega
                have hvw0 : v = w₀.1 :=
                  (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
                    (not_not.mpr (hconn v w₀.1))
                have hvM : v ∈ M := hvw0 ▸ w₀.2
                have hsh : (cfg v).shift = g ⟨v, hvM⟩ := hshiftv hvM
                have heq_w : (⟨v, hvM⟩ : M) = w₀ := Subtype.ext hvw0
                apply hwake
                refine ⟨hinMv.trans ((hinM v).mpr hvM), ?_⟩
                rw [hsh, heq_w]; omega
              obtain ⟨u, hvu, hdu⟩ := exists_adj_dist_pred hconn
                (show G.dist v w₀.1 = (G.dist v w₀.1 - 1) + 1 by omega)
              have hu_arr : arrivalTime G M hM T g u < s := by
                have hle := arrivalTime_le G M hM T g u w₀
                omega
              rcases (hcfg u).2.2.2.2.1 hu_arr with ⟨wu, hclu, _⟩
              have hheard_some : (heard v).isSome := hok.complete ⟨u, hvu, by simp [hclu]⟩
              rcases Option.isSome_iff_exists.mp hheard_some with ⟨⟨cid, d⟩, hhv⟩
              rcases hok.sound hhv with ⟨z, hvz, hclz⟩
              have hz_lt : arrivalTime G M hM T g z < s := by
                by_contra hge_z
                have hz_none := (hcfg z).2.2.2.2.2 (by omega)
                rw [hz_none] at hclz; cases hclz
              rcases (hcfg z).2.2.2.2.1 hz_lt with ⟨w', hclz', hminz⟩
              rw [hclz'] at hclz
              have hcid : cid = ids w'.1 := congrArg Prod.fst (Option.some.inj hclz).symm
              have hd_eq : d = G.dist z w'.1 := congrArg Prod.snd (Option.some.inj hclz).symm
              have htri : G.dist v w'.1 ≤ G.dist v z + G.dist z w'.1 := hconn.dist_triangle
              have hvz1 : G.dist v z = 1 := G.dist_eq_one_iff_adj.mpr hvz
              have hle_v := arrivalTime_le G M hM T g v w'
              have hd_exact : G.dist v w'.1 = d + 1 := by omega
              have hmin_v : T - (g w').1 + G.dist v w'.1 = arrivalTime G M hM T g v := by omega
              refine ⟨w', ?_, hmin_v⟩
              simp only [partWaveUpdate, hnone, hcond_false, Bool.false_eq_true, ↓reduceIte, hhv,
                Option.map_some, hcid, hd_exact]
        · have hnone : (cfg v).claimed = none := hgev (by omega)
          have hcond_false :
              ((cfg v).inM && decide (T - (cfg v).shift.1 ≤ (cfg v).step)) = false := by
            rw [hstepv]
            cases hi : (cfg v).inM with
            | false => rfl
            | true =>
              simp only [Bool.true_and, decide_eq_false_iff_not]
              have hvM : v ∈ M := (hinM v).mp (hinMv ▸ hi)
              have hsh : (cfg v).shift = g ⟨v, hvM⟩ := hshiftv hvM
              have hle_arr := arrivalTime_le G M hM T g v ⟨v, hvM⟩
              simp only [SimpleGraph.dist_self, add_zero] at hle_arr
              rw [hsh]; omega
          have hheard_none : heard v = none := by
            cases hhv : heard v with
            | none => rfl
            | some p =>
              rcases hok.sound hhv with ⟨z, hvz, hclz⟩
              have hz_arr := arrivalTime_adj_le hconn M hM T g hvz
              have hz_none := (hcfg z).2.2.2.2.2 (by omega)
              rw [hz_none] at hclz; cases hclz
          simp only [partWaveUpdate, hnone, hcond_false, Bool.false_eq_true, ↓reduceIte,
            hheard_none, Option.map_none])
    have hcompl : ({cfg | PartWaveInv G M hM inM g ids s cfg} : Set _)ᶜ =
        {cfg | ¬ PartWaveInv G M hM inM g ids s cfg} := rfl
    rw [iterBind_succ]
    rw [hcompl] at h1
    calc _ ≤ _ + _ := h1
      _ ≤ (s : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) + (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
          linarith [ih]
      _ = ((s + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by push_cast; ring

/-- Local state for Stage 4 (`interiorBFSProtocol`): BFS strictly inside cluster interiors. -/
@[ext]
structure InteriorBFSState (T B : ℕ) where
  /-- Current BFS step `0 .. T + 1`. -/
  step : ℕ
  /-- Preserved membership in `M`. -/
  inM : Bool
  /-- Preserved truncated geometric shift. -/
  shift : Fin (T + 1)
  /-- Preserved self ID. -/
  selfId : Fin B → Bool
  /-- Preserved cluster center ID. -/
  centerId : Fin B → Bool
  /-- Preserved distance to cluster center in `G`. -/
  dist : ℕ
  /-- Exact boundary flag computed in Stage 3. -/
  isBoundary : Bool
  /-- Shortest-path BFS layer inside `I(C_w)`, or `none` if unvisited. -/
  interiorLvl : Option ℕ
  deriving DecidableEq

/-- Converts a `PartWaveState` into a `BitScanState` for Stage 3 boundary detection. -/
def partWaveToBitScan {T B : ℕ} (st : PartWaveState T B) :
    BitScanState (Bool × Fin (T + 1) × (Fin B → Bool) × ℕ) B :=
  let cid := (st.claimed.map Prod.fst).getD st.selfId
  let d := (st.claimed.map Prod.snd).getD 0
  BitScanState.init B (st.inM, st.shift, st.selfId, d) true cid

/-- Converts the output of Stage 3 (`bitScanCarryProtocol`) into the initial `InteriorBFSState`. -/
def bitScanToInteriorBFS {T B : ℕ}
    (st : BitScanState (Bool × Fin (T + 1) × (Fin B → Bool) × ℕ) B) : InteriorBFSState T B :=
  let isBnd : Bool :=
    decide (∃ k : Fin B, if st.bits k then st.sawFalse k = true else st.sawTrue k = true)
  let d := st.payload.2.2.2
  { step := 0
    inM := st.payload.1
    shift := st.payload.2.1
    selfId := st.payload.2.2.1
    centerId := st.bits
    dist := d
    isBoundary := isBnd
    interiorLvl := if !isBnd && (d == 0) then some 0 else none }

/-- Stage 3 (`(2 * B) * (R * L)` rounds): exact boundary detection via `bitScanCarryProtocol`. -/
noncomputable def boundaryDetectProtocol (T B L R : ℕ) :=
  ((bitScanCarryProtocol (Bool × Fin (T + 1) × (Fin B → Bool) × ℕ) B L R).comapInput
    (partWaveToBitScan (T := T) (B := B))).mapOutput (bitScanToInteriorBFS (T := T) (B := B))

/-- Local update for one step of Stage 4 (`interiorBFSProtocol`). -/
def interiorBFSUpdate {T B : ℕ} (st : InteriorBFSState T B) (heard : Option Unit) :
    InteriorBFSState T B :=
  let nextLvl :=
    match st.interiorLvl with
    | some d => some d
    | none =>
      if !st.isBoundary && heard.isSome then some (st.step + 1) else none
  { st with step := st.step + 1, interiorLvl := nextLvl }

/-- One BFS layer step (`R * L` rounds) inside cluster interiors. -/
noncomputable def interiorBFSStepProtocol (T B L : ℕ) :
    RadioProtocol (InteriorBFSState T B) (InteriorBFSState T B × DecayState Unit)
      Bool Unit (InteriorBFSState T B) :=
  decayStepProtocol L
    (fun st ↦ if !st.isBoundary && (st.interiorLvl == some st.step) then some () else none)
    interiorBFSUpdate

/-- Stage 4 (`(T + 1) * (R * L)` rounds): BFS strictly inside cluster interiors `I(C_w)`. -/
noncomputable def interiorBFSProtocol (T B L R : ℕ) :=
  (radioIterate (interiorBFSStepProtocol T B L) (R * L)).mapOutput fun st ↦
    ({ inM := st.inM, shift := st.shift, selfId := st.selfId, centerId := st.centerId,
       dist := st.dist, isBoundary := st.isBoundary, interiorLvl := st.interiorLvl } :
      ClusterNodeInfo T B)

/-- `k`-hop reachability from an interior center strictly within non-boundary nodes. -/
def InteriorReach {V : Type*} (G : SimpleGraph V) (isBoundary isCenter : V → Bool) :
    ℕ → V → Prop
  | 0, v => isBoundary v = false ∧ isCenter v = true
  | k + 1, v =>
      InteriorReach G isBoundary isCenter k v ∨
      (isBoundary v = false ∧ ∃ u, G.Adj v u ∧ InteriorReach G isBoundary isCenter k u)

theorem interiorReach_mono {V : Type*} {G : SimpleGraph V} {isBoundary isCenter : V → Bool}
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {v : V} (hv : InteriorReach G isBoundary isCenter k₁ v) :
    InteriorReach G isBoundary isCenter k₂ v := by
  induction h with
  | refl => exact hv
  | @step m _ ih => exact Or.inl ih

theorem interiorReach_isBoundary_false {V : Type*} {G : SimpleGraph V}
    {isBoundary isCenter : V → Bool} {k : ℕ} {v : V}
    (hv : InteriorReach G isBoundary isCenter k v) : isBoundary v = false := by
  induction k generalizing v with
  | zero => exact hv.1
  | succ k ih =>
    rcases hv with h | ⟨hb, _⟩
    · exact ih h
    · exact hb

/-- Exact BFS invariant after `s` steps of `interiorBFSProtocol`. -/
def InteriorBFSInv {V : Type*} (G : SimpleGraph V) {T B : ℕ}
    (base : V → InteriorBFSState T B) (s : ℕ) (cfg : V → InteriorBFSState T B) : Prop :=
  let isBnd := fun v ↦ (base v).isBoundary
  let isCtr := fun v ↦ ((base v).dist == 0)
  ∀ v : V,
    (cfg v).step = s ∧
    (cfg v).inM = (base v).inM ∧
    (cfg v).shift = (base v).shift ∧
    (cfg v).selfId = (base v).selfId ∧
    (cfg v).centerId = (base v).centerId ∧
    (cfg v).dist = (base v).dist ∧
    (cfg v).isBoundary = (base v).isBoundary ∧
    (∀ d : ℕ, (cfg v).interiorLvl = some d ↔
      d ≤ s ∧ InteriorReach G isBnd isCtr d v ∧
        ∀ d' < d, ¬ InteriorReach G isBnd isCtr d' v) ∧
    ((cfg v).interiorLvl = none ↔ ¬ InteriorReach G isBnd isCtr s v)

/-- **Exact Interior BFS Lemma**: `s` steps of `interiorBFSStepProtocol` maintain `InteriorBFSInv`
with failure probability at most `s * n ^ (-c)`. -/
theorem interiorBFS_inv_whp {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (c T B L R : ℕ)
    (hL : 1 ≤ L) (hRpos : 0 < R) (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ))
    (base : V → InteriorBFSState T B)
    (hbase0 : ∀ v, (base v).step = 0 ∧
      (base v).interiorLvl = if !(base v).isBoundary && ((base v).dist == 0) then some 0 else none)
    (s : ℕ) :
    (((radioIterate (interiorBFSStepProtocol T B L)
      (R * L)).run G base (s * (R * L))).toOuterMeasure
      {cfg | ¬ InteriorBFSInv G base s cfg}).toReal ≤
      (s : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  have hRL : 0 < R * L := Nat.mul_pos hRpos (by omega)
  rw [radioIterate_run_eq_iterBind _ _ hRL]
  have hinit : InteriorBFSInv G base 0 base := by
    intro v
    rcases hbase0 v with ⟨hstep, hlvl⟩
    refine ⟨hstep, rfl, rfl, rfl, rfl, rfl, rfl, fun d ↦ ?_, ?_⟩
    · rw [hlvl]
      constructor
      · intro h
        by_cases hc : (!(base v).isBoundary && ((base v).dist == 0)) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact ⟨le_rfl, ⟨hc.1, hc.2⟩, fun d' hd' ↦ by omega⟩
        · have hcf : (!(base v).isBoundary && ((base v).dist == 0)) = false := by
            cases h' : (!(base v).isBoundary && ((base v).dist == 0)) <;> simp_all
          simp [hcf] at h
      · rintro ⟨hd0, hr, _⟩
        have hd : d = 0 := by omega
        subst hd
        simp [InteriorReach] at hr
        simp [hr.1, hr.2]
    · rw [hlvl]
      simp only [InteriorReach, not_and]
      cases hb : (base v).isBoundary <;> cases hd : ((base v).dist == 0) <;> simp
  induction s with
  | zero =>
    have h0 : (PMF.pure base).toOuterMeasure {cfg | ¬ InteriorBFSInv G base 0 cfg} = 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.mpr fun cfg ↦ ?_
      by_cases h : cfg = base
      · subst h; simp [Set.indicator_of_notMem, hinit]
      · by_cases hm : cfg ∈ ({cfg | ¬ InteriorBFSInv G base 0 cfg} : Set _)
        · simp [Set.indicator_of_mem hm, PMF.pure_apply, h]
        · simp [Set.indicator_of_notMem hm]
    simp [iterBind_zero, h0]
  | succ s ih =>
    have h1 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (iterBind (fun y ↦ (interiorBFSStepProtocol T B L).run G y (R * L)) s base)
      (fun y ↦ (interiorBFSStepProtocol T B L).run G y (R * L))
      {cfg | InteriorBFSInv G base s cfg}
      {cfg | ¬ InteriorBFSInv G base (s + 1) cfg}
      (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-(c : ℝ)))
      (fun cfg _ hcfg ↦ by
        refine decayStepProtocol_failure_le G hn c L R hL hcard hR _ interiorBFSUpdate
          cfg (InteriorBFSInv G base (s + 1)) fun heard hok v ↦ ?_
        rcases hcfg v with ⟨hstepv, hinMv, hshv, hselfv, hcidv, hdv, hbndv, hsomev, hnonev⟩
        let isBnd := fun u ↦ (base u).isBoundary
        let isCtr := fun u ↦ ((base u).dist == 0)
        have hact_iff : ∀ u : V,
            (if !(cfg u).isBoundary && ((cfg u).interiorLvl == some (cfg u).step) then some ()
              else none).isSome ↔ (cfg u).interiorLvl = some s := fun u ↦ by
          rcases hcfg u with ⟨hsu, _, _, _, _, _, hbu, hsomeu, _⟩
          rw [hsu]
          constructor
          · intro h
            split_ifs at h with hc
            · simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
            · simp at h
          · intro hl
            have hrf := (hsomeu s).mp hl
            have hbf : (cfg u).isBoundary = false :=
              hbu.trans (@interiorReach_isBoundary_false V G isBnd isCtr s u hrf.2.1)
            simp [hbf, hl]
        have hheard_iff : (heard v).isSome ↔
            ∃ u, G.Adj v u ∧ (cfg u).interiorLvl = some s := by
          constructor
          · intro hh
            rcases Option.isSome_iff_exists.mp hh with ⟨m, hm⟩
            rcases hok.sound hm with ⟨u, hvu, hu⟩
            exact ⟨u, hvu, (hact_iff u).mp (by rw [hu]; rfl)⟩
          · rintro ⟨u, hvu, hlu⟩
            exact hok.complete ⟨u, hvu, (hact_iff u).mpr hlu⟩
        have hreach_succ : ¬ InteriorReach G isBnd isCtr s v →
            (InteriorReach G isBnd isCtr (s + 1) v ↔
              isBnd v = false ∧ (heard v).isSome) := fun hnr ↦ by
          constructor
          · intro hr
            rcases hr with hs' | ⟨hb, u, hvu, hru⟩
            · exact (hnr hs').elim
            · refine ⟨hb, hheard_iff.mpr ⟨u, hvu, ?_⟩⟩
              refine ((hcfg u).2.2.2.2.2.2.2.1 s).mpr ⟨le_rfl, hru, fun d' hd' hru' ↦ ?_⟩
              have hrv' : InteriorReach G isBnd isCtr (d' + 1) v := Or.inr ⟨hb, u, hvu, hru'⟩
              exact hnr (interiorReach_mono (by omega) hrv')
          · rintro ⟨hb, hh⟩
            rcases hheard_iff.mp hh with ⟨u, hvu, hlu⟩
            have hru := ((hcfg u).2.2.2.2.2.2.2.1 s).mp hlu
            exact Or.inr ⟨hb, u, hvu, hru.2.1⟩
        refine ⟨by simp [interiorBFSUpdate, hstepv], by simp [interiorBFSUpdate, hinMv],
          by simp [interiorBFSUpdate, hshv], by simp [interiorBFSUpdate, hselfv],
          by simp [interiorBFSUpdate, hcidv], by simp [interiorBFSUpdate, hdv],
          by simp [interiorBFSUpdate, hbndv], fun d ↦ ?_, ?_⟩
        · cases hlv : (cfg v).interiorLvl with
          | some d0 =>
            have hd0 := (hsomev d0).mp hlv
            simp only [interiorBFSUpdate, hlv, Option.some.injEq]
            constructor
            · rintro rfl; exact ⟨by omega, hd0.2.1, hd0.2.2⟩
            · rintro ⟨_, hr, hmin⟩
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hmin d0 hlt hd0.2.1
              · exact hd0.2.2 d hgt hr
          | none =>
            have hnr : ¬ InteriorReach G isBnd isCtr s v := hnonev.mp hlv
            simp only [interiorBFSUpdate, hlv, hstepv, hbndv]
            constructor
            · intro h
              by_cases hc : (!isBnd v && (heard v).isSome) = true
              · simp only [isBnd] at hc
                simp only [hc, ↓reduceIte, Option.some.injEq] at h
                subst h
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
                refine ⟨le_rfl, (hreach_succ hnr).mpr hc, fun d' hd' h' ↦
                  hnr (interiorReach_mono (by omega) h')⟩
              · simp only [isBnd] at hc
                have hcf : (!(base v).isBoundary && (heard v).isSome) = false := by
                  cases h' : (!(base v).isBoundary && (heard v).isSome) <;> simp_all
                simp [hcf] at h
            · rintro ⟨hdle, hr, hmin⟩
              have hds : d = s + 1 := by
                by_contra hne
                exact hnr (interiorReach_mono (by omega) hr)
              subst hds
              rcases (hreach_succ hnr).mp hr with ⟨hb, hh⟩
              simp [isBnd] at hb
              simp [hb, hh]
        · cases hlv : (cfg v).interiorLvl with
          | some d0 =>
            have hd0 := (hsomev d0).mp hlv
            simp only [interiorBFSUpdate, hlv, reduceCtorEq, false_iff, not_not]
            exact interiorReach_mono (by omega) hd0.2.1
          | none =>
            have hnr : ¬ InteriorReach G isBnd isCtr s v := hnonev.mp hlv
            simp only [interiorBFSUpdate, hlv, hbndv]
            rw [hreach_succ hnr]
            cases hb : (base v).isBoundary <;> cases hh : (heard v).isSome <;> simp [isBnd, hb])
    have hcompl : ({cfg | InteriorBFSInv G base s cfg} : Set _)ᶜ =
        {cfg | ¬ InteriorBFSInv G base s cfg} := rfl
    rw [iterBind_succ]
    rw [hcompl] at h1
    calc _ ≤ _ + _ := h1
      _ ≤ (s : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) + (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
          linarith [ih]
      _ = ((s + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by push_cast; ring

/-- Total synchronous radio rounds of `partitionWithInteriorProtocol β T B L R`:
`1 + (T + 2) * (R * L) + (2 * B) * (R * L) + (T + 1) * (R * L) = O((T + B) log^2 n)`. -/
def partitionWithInteriorRounds (T B L R : ℕ) : ℕ :=
  ((1 + (T + 2) * (R * L)) + (2 * B) * (R * L)) + (T + 1) * (R * L)

theorem partitionWithInteriorRounds_eq (T B L R : ℕ) :
    partitionWithInteriorRounds T B L R =
      ((1 + (T + 2) * (R * L)) + (2 * B) * (R * L)) + (T + 1) * (R * L) := by
  rfl

/-- Full 4-stage distributed `Partition(β, M)` + exact boundary detection + isolated interior BFS
radio network protocol. -/
noncomputable def partitionWithInteriorProtocol (β : ℝ) (T B L R : ℕ) :=
  (((partitionInitProtocol β T B).seq 1 (partitionWaveProtocol T B L R)).seq
      (1 + (T + 2) * (R * L)) (boundaryDetectProtocol T B L R)).seq
    ((1 + (T + 2) * (R * L)) + (2 * B) * (R * L)) (interiorBFSProtocol T B L R)

/-- Exact correctness bundle for the output `out : V → ClusterNodeInfo T B` of
`partitionWithInteriorProtocol` on an MIS `M`. -/
structure PartitionGood {V : Type*} (G : SimpleGraph V) (M : Finset V) (T B : ℕ)
    (out : V → ClusterNodeInfo T B) : Prop where
  /-- All nodes have pairwise-distinct `B`-bit self IDs. -/
  ids_injective : Function.Injective (fun v ↦ (out v).selfId)
  /-- Every node is claimed by an exact `IsClusterWinner` center `w ∈ M` at exact distance
  `G.dist v w.1 ≤ T + 1`. -/
  claimed_winner : ∀ v : V, ∃ w : M,
    (out v).centerId = (out w.1).selfId ∧
    (out v).dist = G.dist v w.1 ∧
    IsClusterWinner G M v (fun u ↦ ((out u.1).shift.1 : ℝ)) w ∧
    G.dist v w.1 ≤ T + 1
  /-- Exact boundary characterization: `isBoundary = false` iff every neighbor shares `centerId`. -/
  isBoundary_false_iff : ∀ v : V,
    (out v).isBoundary = false ↔ ∀ u, G.Adj v u → (out u).centerId = (out v).centerId
  /-- Interior BFS nodes are non-boundary and have depth at most `T + 1`. -/
  interior_nonBoundary : ∀ v d, (out v).interiorLvl = some d →
    (out v).isBoundary = false ∧ d ≤ T + 1
  /-- Layer `0` consists exactly of non-boundary cluster centers. -/
  interior_layer_zero_iff : ∀ v,
    (out v).interiorLvl = some 0 ↔ (out v).isBoundary = false ∧ (out v).dist = 0
  /-- Every node at interior layer `d + 1` has a same-cluster neighbor at interior layer `d`. -/
  interior_pred : ∀ v d, (out v).interiorLvl = some (d + 1) →
    ∃ u, G.Adj v u ∧ (out u).interiorLvl = some d ∧ (out u).centerId = (out v).centerId
  /-- Adjacent interior nodes belong to the same cluster and differ by at most `1` in layer. -/
  interior_adj : ∀ x y dx dy, G.Adj x y →
    (out x).interiorLvl = some dx → (out y).interiorLvl = some dy →
    (out x).centerId = (out y).centerId ∧ dx ≤ dy + 1 ∧ dy ≤ dx + 1
  /-- Whenever `HasClusterGap` holds for ball `B(v, r)` under the realized shifts, the entire
  ball `B(v, r)` lies inside the winning center's isolated interior BFS tree at exact layer
  `G.dist u w.1`. -/
  hasGap_interior : ∀ v r,
    HasClusterGap G M (fun u ↦ (out u.1).shift.1) v r →
    ∃ w : M, (out w.1).interiorLvl = some 0 ∧
      ∀ u, G.dist v u ≤ r →
        (out u).centerId = (out w.1).selfId ∧
        (out u).isBoundary = false ∧
        (out u).interiorLvl = some (G.dist u w.1)

/-- The realized shifts on `M` inside the output of `partitionWithInteriorProtocol` have the
**exact** marginal distribution `geomShiftTruncPMF M β T`. -/
theorem partitionWithInteriorProtocol_marginal_shift {V : Type*} [Fintype V]
    (G : SimpleGraph V) (β : ℝ) (T B L R : ℕ) (hRL : 0 < R * L)
    (M : Finset V) (inM : V → Bool) :
    ((partitionWithInteriorProtocol β T B L R).run G inM (partitionWithInteriorRounds T B L R)).map
      (fun out (w : M) ↦ (out w.1).shift) = geomShiftTruncPMF M β T := by
  have h1 := RadioProtocol.seq_run
    (((partitionInitProtocol β T B).seq 1 (partitionWaveProtocol T B L R)).seq
      (1 + (T + 2) * (R * L)) (boundaryDetectProtocol T B L R))
    ((1 + (T + 2) * (R * L)) + (2 * B) * (R * L))
    (interiorBFSProtocol T B L R) G inM ((T + 1) * (R * L))
  have h2 := RadioProtocol.seq_run
    ((partitionInitProtocol β T B).seq 1 (partitionWaveProtocol T B L R))
    (1 + (T + 2) * (R * L)) (boundaryDetectProtocol T B L R) G inM ((2 * B) * (R * L))
  have h3 := RadioProtocol.seq_run
    (partitionInitProtocol β T B) 1 (partitionWaveProtocol T B L R) G inM ((T + 2) * (R * L))
  rw [partitionWithInteriorProtocol, partitionWithInteriorRounds, h1]
  have h4pres : ∀ a : V → InteriorBFSState T B, ∀ b ∈
      ((interiorBFSProtocol T B L R).run G a ((T + 1) * (R * L))).support,
      (fun w : M ↦ (b w.1).shift) = fun w : M ↦ (a w.1).shift := by
    intro a b hb
    rw [interiorBFSProtocol, RadioProtocol.mapOutput_run, PMF.mem_support_map_iff] at hb
    rcases hb with ⟨st, hst, rfl⟩
    rw [radioIterate_run_eq_iterBind _ _ hRL] at hst
    have hps : ∀ k (y : V → InteriorBFSState T B),
        y ∈ (iterBind (fun z ↦ (interiorBFSStepProtocol T B L).run G z (R * L)) k a).support →
        ∀ v, (y v).shift = (a v).shift := by
      intro k
      induction k with
      | zero =>
        intro y hy v
        simp only [iterBind_zero, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy; rfl
      | succ k ih =>
        intro y hy v
        rw [iterBind_succ, PMF.mem_support_bind_iff] at hy
        rcases hy with ⟨prev, hprev, hst'⟩
        rw [interiorBFSStepProtocol, decayStepProtocol_run, PMF.mem_support_map_iff] at hst'
        rcases hst' with ⟨heard, _, rfl⟩
        exact ih prev hprev v
    funext w; exact hps (T + 1) st hst w.1
  rw [pmf_bind_map_eq_of_preserved _ _ (fun a (w : M) ↦ (a w.1).shift)
    (fun b (w : M) ↦ (b w.1).shift) (fun a _ b hb ↦ h4pres a b hb), h2]
  have h3pres : ∀ a : V → PartWaveState T B, ∀ b ∈
      ((boundaryDetectProtocol T B L R).run G a ((2 * B) * (R * L))).support,
      (fun w : M ↦ (b w.1).shift) = fun w : M ↦ (a w.1).shift := by
    intro a b hb
    rw [boundaryDetectProtocol, RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run,
      PMF.mem_support_map_iff] at hb
    rcases hb with ⟨st, hst, rfl⟩
    funext w
    have hp := (bitScanCarryProtocol_preserves B L R hRL G _ (2 * B) hst w.1).1
    simp [bitScanToInteriorBFS, hp, partWaveToBitScan]
  rw [pmf_bind_map_eq_of_preserved _ _ (fun a (w : M) ↦ (a w.1).shift)
    (fun b (w : M) ↦ (b w.1).shift) (fun a _ b hb ↦ h3pres a b hb), h3]
  rw [pmf_bind_map_eq_of_preserved _ _ (fun a : V → PartWaveState T B ↦ fun w : M ↦ (a w.1).shift)
    (fun b : V → PartWaveState T B ↦ fun w : M ↦ (b w.1).shift) (fun a _ b hb ↦ by
      funext w; exact (partitionWaveProtocol_preserves T B L R hRL G a (T + 2) hb w.1).2.1)]
  rw [partitionInitProtocol, localSampleProtocol_run, PMF.map_comp]
  have hcomp :
      ((fun a (w : M) ↦ (a w.1).shift) ∘
        fun (r : V → Fin (T + 1) × (Fin B → Bool)) v ↦
          ({ step := 0, inM := inM v, shift := (r v).1, selfId := (r v).2, claimed := none } :
            PartWaveState T B)) =
      (fun (f : V → Fin (T + 1)) (w : M) ↦ f w.1) ∘ (fun r v ↦ (r v).1) := rfl
  rw [hcomp, ← PMF.map_comp]
  have hpi_fst :
      (Cslib.Probability.PMF.pi fun _ : V ↦
        (geomTruncPMF β T).bind fun g ↦ (uniformBitsPMF B).map fun id ↦ (g, id)).map
        (fun r v ↦ (r v).1) =
      Cslib.Probability.PMF.pi fun _ : V ↦ geomTruncPMF β T := by
    rw [← Cslib.Probability.PMF.pi_map
      (fun _ : V ↦ (geomTruncPMF β T).bind fun g ↦ (uniformBitsPMF B).map fun id ↦ (g, id))
      (fun _ : V ↦ Prod.fst)]
    congr 1; funext _
    rw [PMF.map_bind]
    have h1' : (fun g : Fin (T + 1) ↦ ((uniformBitsPMF B).map fun id ↦ (g, id)).map Prod.fst) =
        fun g ↦ PMF.pure g := by
      funext g
      rw [PMF.map_comp]
      have : (Prod.fst ∘ fun id : Fin B → Bool ↦ (g, id)) = fun _ ↦ g := rfl
      rw [this]
      ext x
      rw [PMF.map_apply, PMF.pure_apply]
      by_cases hxg : x = g
      · subst hxg
        have hts := (uniformBitsPMF B).tsum_coe
        rw [tsum_fintype] at hts
        simp [hts]
      · simp [hxg]
    rw [h1', PMF.bind_pure]
  rw [hpi_fst, pi_map_restrict_finset, geomShiftTruncPMF_eq_pi]

/-- **Main Distributed Partition Correctness Theorem**: when `M` is a maximal independent set of a
connected graph `G`, `partitionWithInteriorProtocol β T B L R` produces a `PartitionGood` output
in `O((T + B) log^2 n)` rounds with failure probability at most
`n ^ 2 * 2 ^ (-B) + (2 * T + 2 * B + 3) * n ^ (-c)`. -/
theorem partitionWithInteriorProtocol_correct_whp {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V)) (inM : V → Bool)
    (hinM : ∀ v, inM v = true ↔ v ∈ M)
    (β : ℝ) (c T B L R : ℕ) (hL : 1 ≤ L) (hRpos : 0 < R) (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R : ℝ)) :
    (((partitionWithInteriorProtocol β T B L R).run G inM
      (partitionWithInteriorRounds T B L R)).toOuterMeasure
      {out | ¬ PartitionGood G M T B out}).toReal ≤
      (Fintype.card V : ℝ) ^ 2 * (2 : ℝ) ^ (-(B : ℝ)) +
        ((2 * T + 2 * B + 3 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  have : Nonempty V := hconn.nonempty
  have hMne : M.Nonempty := nonempty_of_maximal_isIndepSet hM
  have hRL : 0 < R * L := Nat.mul_pos hRpos (by omega)
  have hseq1 := RadioProtocol.seq_run
    (((partitionInitProtocol β T B).seq 1 (partitionWaveProtocol T B L R)).seq
      (1 + (T + 2) * (R * L)) (boundaryDetectProtocol T B L R))
    ((1 + (T + 2) * (R * L)) + (2 * B) * (R * L))
    (interiorBFSProtocol T B L R) G inM ((T + 1) * (R * L))
  have hseq2 := RadioProtocol.seq_run
    ((partitionInitProtocol β T B).seq 1 (partitionWaveProtocol T B L R))
    (1 + (T + 2) * (R * L)) (boundaryDetectProtocol T B L R) G inM ((2 * B) * (R * L))
  have hseq3 := RadioProtocol.seq_run
    (partitionInitProtocol β T B) 1 (partitionWaveProtocol T B L R) G inM ((T + 2) * (R * L))
  let good1 (s1 : V → PartWaveState T B) : Prop :=
    Function.Injective (fun v ↦ (s1 v).selfId) ∧
    PartWaveInv G M hMne inM (fun w ↦ (s1 w.1).shift) (fun v ↦ (s1 v).selfId) 0 s1
  let good2 (s2 : V → PartWaveState T B) : Prop :=
    Function.Injective (fun v ↦ (s2 v).selfId) ∧
    PartWaveInv G M hMne inM (fun w ↦ (s2 w.1).shift) (fun v ↦ (s2 v).selfId) (T + 2) s2
  let good3 (s3 : V → InteriorBFSState T B) : Prop :=
    Function.Injective (fun v ↦ (s3 v).selfId) ∧
    (∀ v, (s3 v).step = 0 ∧
      (s3 v).interiorLvl = if !(s3 v).isBoundary && ((s3 v).dist == 0) then some 0 else none) ∧
    (∀ v, ∃ w : M,
      (s3 v).centerId = (s3 w.1).selfId ∧
      (s3 v).dist = G.dist v w.1 ∧
      T - (s3 w.1).shift.1 + G.dist v w.1 =
        arrivalTime G M hMne T (fun u ↦ (s3 u.1).shift) v ∧
      G.dist v w.1 ≤ T + 1) ∧
    (∀ v, (s3 v).isBoundary = false ↔ ∀ u, G.Adj v u → (s3 u).centerId = (s3 v).centerId)
  -- Stage 1 failure probability: only ID collisions.
  have hfail1 :
      (((partitionInitProtocol β T B).run G inM 1).toOuterMeasure {s1 | ¬ good1 s1}).toReal ≤
      (Fintype.card V : ℝ) ^ 2 * (2 : ℝ) ^ (-(B : ℝ)) := by
    rw [partitionInitProtocol, localSampleProtocol_run, PMF.toOuterMeasure_map_apply]
    let μ1 : PMF (V → Fin (T + 1) × (Fin B → Bool)) :=
      Cslib.Probability.PMF.pi fun _ : V ↦
        (geomTruncPMF β T).bind fun g ↦ (uniformBitsPMF B).map fun id ↦ (g, id)
    have hsub : (fun (r : V → Fin (T + 1) × (Fin B → Bool)) v ↦
        ({ step := 0, inM := inM v, shift := (r v).1, selfId := (r v).2, claimed := none } :
          PartWaveState T B)) ⁻¹' {s1 | ¬ good1 s1} ⊆
        {r | ¬ Function.Injective (fun v ↦ (r v).2)} := by
      intro r hnot hinj
      apply hnot
      refine ⟨hinj, fun v ↦ ⟨rfl, rfl, fun _ ↦ rfl, rfl, fun h ↦ by omega, fun _ ↦ rfl⟩⟩
    have hmono :
        (μ1.toOuterMeasure ((fun (r : V → Fin (T + 1) × (Fin B → Bool)) v ↦
          ({ step := 0, inM := inM v, shift := (r v).1, selfId := (r v).2, claimed := none } :
            PartWaveState T B)) ⁻¹' {s1 | ¬ good1 s1})).toReal ≤
        (μ1.toOuterMeasure {r | ¬ Function.Injective (fun v ↦ (r v).2)}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ1 _)
        (MeasureTheory.OuterMeasure.mono μ1.toOuterMeasure hsub)
    have hsnd :
        μ1.map (fun r v ↦ (r v).2) = Cslib.Probability.PMF.pi fun _ : V ↦ uniformBitsPMF B := by
      dsimp only [μ1]
      rw [← Cslib.Probability.PMF.pi_map
        (fun _ : V ↦ (geomTruncPMF β T).bind fun g ↦ (uniformBitsPMF B).map fun id ↦ (g, id))
        (fun _ : V ↦ Prod.snd)]
      congr 1; funext _
      rw [PMF.map_bind]
      have hconst : (fun g : Fin (T + 1) ↦ ((uniformBitsPMF B).map fun id ↦ (g, id)).map Prod.snd) =
          fun _ ↦ uniformBitsPMF B := by
        funext g; rw [PMF.map_comp]; exact PMF.map_id _
      rw [hconst, PMF.bind_const]
    have heq :
        (μ1.toOuterMeasure {r | ¬ Function.Injective (fun v ↦ (r v).2)}).toReal =
        ((Cslib.Probability.PMF.pi fun _ : V ↦ uniformBitsPMF B).toOuterMeasure
          {ids | ¬ Function.Injective ids}).toReal := by
      rw [← hsnd, PMF.toOuterMeasure_map_apply]; rfl
    exact hmono.trans (heq.le.trans (uniformBits_injective_whp B))
  -- Stage 2 conditional failure probability.
  have hfail2 : ∀ s1, good1 s1 →
      (((partitionWaveProtocol T B L R).run G s1 ((T + 2) * (R * L))).toOuterMeasure
        {s2 | ¬ good2 s2}).toReal ≤ ((T + 2 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro s1 ⟨hinj1, hinv1⟩
    let μ2 := (partitionWaveProtocol T B L R).run G s1 ((T + 2) * (R * L))
    have hsub : {s2 | ¬ good2 s2} ∩ μ2.support ⊆
        {s2 | ¬ PartWaveInv G M hMne inM (fun w ↦ (s1 w.1).shift) (fun v ↦ (s1 v).selfId) (T +
          2) s2} := by
      intro s2 ⟨hnot, hsupp⟩ hinv2
      apply hnot
      have hsh : (fun w : M ↦ (s2 w.1).shift) = fun w : M ↦ (s1 w.1).shift := by
        funext w; exact (partitionWaveProtocol_preserves T B L R hRL G s1 (T + 2) hsupp w.1).2.1
      have hid : (fun v : V ↦ (s2 v).selfId) = fun v : V ↦ (s1 v).selfId := by
        funext v; exact (partitionWaveProtocol_preserves T B L R hRL G s1 (T + 2) hsupp v).2.2
      dsimp only [good2]
      rw [hsh, hid]
      exact ⟨hinj1, hinv2⟩
    have hle : (μ2.toOuterMeasure {s2 | ¬ good2 s2}).toReal ≤
        (μ2.toOuterMeasure
          {s2 | ¬ PartWaveInv G M hMne inM (fun w ↦ (s1 w.1).shift) (fun v ↦ (s1 v).selfId)
            (T + 2) s2}).toReal := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (by
        rw [← PMF.toOuterMeasure_apply]
        exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _) ENNReal.one_lt_top))
        (tsum_le_tsum fun s2 ↦ ?_)
      by_cases hs : s2 ∈ μ2.support
      · by_cases hbad : s2 ∈ ({s2 | ¬ good2 s2} : Set _)
        · have hbad' : s2 ∈ {s2 | ¬ PartWaveInv G M hMne inM (fun w ↦ (s1 w.1).shift)
              (fun v ↦ (s1 v).selfId) (T + 2) s2} := hsub ⟨hbad, hs⟩
          rw [Set.indicator_of_mem hbad, Set.indicator_of_mem hbad']
        · rw [Set.indicator_of_notMem hbad]; exact zero_le
      · have hz : μ2 s2 = 0 := by simpa [PMF.mem_support_iff] using hs
        simp [Set.indicator, hz]
    exact hle.trans (partitionWaveProtocol_inv_whp hconn hn hMne inM hinM c T B L R hL hRpos
      hcard hR _ _ s1 hinv1 (T + 2))
  -- Stage 3 conditional failure probability.
  have hfail3 : ∀ s2, good2 s2 →
      (((boundaryDetectProtocol T B L R).run G s2 ((2 * B) * (R * L))).toOuterMeasure
        {s3 | ¬ good3 s3}).toReal ≤ ((2 * B : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro s2 ⟨hinj2, hinv2⟩
    rw [boundaryDetectProtocol, RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run,
      PMF.toOuterMeasure_map_apply]
    let initCfg := fun v ↦ partWaveToBitScan (s2 v)
    have hclaimed : ∀ v : V, ∃ w : M,
        (s2 v).claimed = some ((s2 w.1).selfId, G.dist v w.1) ∧
        T - (s2 w.1).shift.1 + G.dist v w.1 =
          arrivalTime G M hMne T (fun u ↦ (s2 u.1).shift) v ∧
        G.dist v w.1 ≤ T + 1 := fun v ↦ by
      rcases exists_mem_mis_dist_le_one hM v with ⟨u₀, hu₀⟩
      have harr_le : arrivalTime G M hMne T (fun u ↦ (s2 u.1).shift) v ≤ T + 1 := by
        have hle := arrivalTime_le G M hMne T (fun u ↦ (s2 u.1).shift) v u₀
        omega
      rcases (hinv2 v).2.2.2.2.1 (by omega) with ⟨w, hcl, hmin⟩
      exact ⟨w, hcl, hmin, by omega⟩
    have hsub : (fun bs v ↦ bitScanToInteriorBFS (bs v)) ⁻¹' {s3 | ¬ good3 s3} ⊆
        {bs | ¬ BitScanCorrect G initCfg bs} := by
      intro bs hnot hcor
      apply hnot
      have hbits_eq : ∀ v, (bs v).bits = (initCfg v).bits := fun v ↦ hcor.bits_eq v
      have hpay_eq : ∀ v, (bs v).payload = (initCfg v).payload := fun v ↦ hcor.payload_eq v
      refine ⟨?_, fun v ↦ ⟨rfl, rfl⟩, fun v ↦ ?_, fun v ↦ ?_⟩
      · intro u₁ u₂ heq
        have h1 : (s2 u₁).selfId = (s2 u₂).selfId := by
          simpa [bitScanToInteriorBFS, hpay_eq, initCfg, partWaveToBitScan] using heq
        exact hinj2 h1
      · rcases hclaimed v with ⟨w, hcl, hmin, hdle⟩
        refine ⟨w, ?_, ?_, ?_, hdle⟩
        · simp [bitScanToInteriorBFS, hbits_eq, hpay_eq, initCfg, partWaveToBitScan, hcl]
        · simp [bitScanToInteriorBFS, hpay_eq, initCfg, partWaveToBitScan, hcl]
        · simpa [bitScanToInteriorBFS, hpay_eq, initCfg, partWaveToBitScan] using hmin
      · have hdiff := bitScan_diffBits_iff hcor (fun _ ↦ by simp [initCfg, partWaveToBitScan]) v
        have hbnd_eq : (bitScanToInteriorBFS (bs v)).isBoundary = true ↔
            ∃ k : Fin B,
              if (bs v).bits k then (bs v).sawFalse k = true else (bs v).sawTrue k = true := by
          simp [bitScanToInteriorBFS]
        constructor
        · intro hbf u hvu
          by_contra hne
          have hne' : (initCfg u).bits ≠ (initCfg v).bits := by
            simpa [bitScanToInteriorBFS, hbits_eq] using hne
          have hbt := hbnd_eq.mpr (hdiff.mpr ⟨u, hvu, hne'⟩)
          rw [hbf] at hbt; cases hbt
        · intro hall
          cases hb : (bitScanToInteriorBFS (bs v)).isBoundary with
          | false => rfl
          | true =>
            rcases hdiff.mp (hbnd_eq.mp hb) with ⟨u, hvu, hne⟩
            exfalso; apply hne
            simpa [bitScanToInteriorBFS, hbits_eq] using hall u hvu
    let μ3 := (bitScanCarryProtocol (Bool × Fin (T + 1) × (Fin B → Bool) × ℕ) B L R).run G
      initCfg ((2 * B) * (R * L))
    have hmono : (μ3.toOuterMeasure ((fun bs v ↦ bitScanToInteriorBFS (bs v)) ⁻¹'
        {s3 | ¬ good3 s3})).toReal ≤
          (μ3.toOuterMeasure {bs | ¬ BitScanCorrect G initCfg bs}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ3 _)
        (MeasureTheory.OuterMeasure.mono μ3.toOuterMeasure hsub)
    have hcor_whp := bitScanCarryProtocol_correct_whp G hn c B L R hL hRpos hcard hR
      (fun v ↦ (initCfg v).payload) (fun _ ↦ true) (fun v ↦ (initCfg v).bits)
    have hinit_eq : (fun v ↦ BitScanState.init B (initCfg v).payload true (initCfg v).bits) =
        initCfg := by funext v; simp [initCfg, partWaveToBitScan]
    rw [hinit_eq] at hcor_whp
    exact hmono.trans hcor_whp
  -- Stage 4 conditional failure probability + extraction of `PartitionGood`.
  have hfail4 : ∀ s3, good3 s3 →
      (((interiorBFSProtocol T B L R).run G s3 ((T + 1) * (R * L))).toOuterMeasure
        {out | ¬ PartitionGood G M T B out}).toReal ≤
      ((T + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    intro s3 ⟨hinj3, hstep3, hcl3, hbnd3⟩
    rw [interiorBFSProtocol, RadioProtocol.mapOutput_run, PMF.toOuterMeasure_map_apply]
    have hsub : (fun cfg v ↦
        ({ inM := (cfg v).inM, shift := (cfg v).shift, selfId := (cfg v).selfId,
           centerId := (cfg v).centerId, dist := (cfg v).dist, isBoundary := (cfg v).isBoundary,
           interiorLvl := (cfg v).interiorLvl } : ClusterNodeInfo T B)) ⁻¹'
        {out | ¬ PartitionGood G M T B out} ⊆
        {cfg | ¬ InteriorBFSInv G s3 (T + 1) cfg} := by
      intro cfg hnot hinv4
      apply hnot
      let out : V → ClusterNodeInfo T B := fun v ↦
        { inM := (cfg v).inM, shift := (cfg v).shift, selfId := (cfg v).selfId,
          centerId := (cfg v).centerId, dist := (cfg v).dist, isBoundary := (cfg v).isBoundary,
          interiorLvl := (cfg v).interiorLvl }
      have hpres : ∀ v, (out v).shift = (s3 v).shift ∧ (out v).selfId = (s3 v).selfId ∧
          (out v).centerId = (s3 v).centerId ∧ (out v).dist = (s3 v).dist ∧
          (out v).isBoundary = (s3 v).isBoundary := fun v ↦ by
        rcases hinv4 v with ⟨_, _, hsh, hse, hci, hd, hb, _, _⟩
        exact ⟨hsh, hse, hci, hd, hb⟩
      let isBnd := fun v ↦ (s3 v).isBoundary
      let isCtr := fun v ↦ ((s3 v).dist == 0)
      have hreach_same_center : ∀ k v, InteriorReach G isBnd isCtr k v →
          ∃ w : M, (s3 v).centerId = (s3 w.1).selfId ∧ G.dist v w.1 ≤ k := by
        intro k
        induction k with
        | zero =>
          intro v ⟨_, hctr⟩
          rcases hcl3 v with ⟨w, hcid, hdist, _, _⟩
          have hd0 : G.dist v w.1 = 0 := by
            have : (s3 v).dist = 0 := by simpa [isCtr] using hctr
            omega
          exact ⟨w, hcid, by omega⟩
        | succ k ih =>
          intro v hr
          rcases hr with hrk | ⟨hb, u, hvu, hru⟩
          · rcases ih v hrk with ⟨w, hcid, hd⟩
            exact ⟨w, hcid, by omega⟩
          · rcases ih u hru with ⟨w, hcid, hd⟩
            have hsame : (s3 u).centerId = (s3 v).centerId := (hbnd3 v).mp hb u hvu
            have htri : G.dist v w.1 ≤ G.dist v u + G.dist u w.1 := hconn.dist_triangle
            have hvu1 : G.dist v u = 1 := G.dist_eq_one_iff_adj.mpr hvu
            exact ⟨w, hsame.symm.trans hcid, by omega⟩
      refine
        { ids_injective := fun u₁ u₂ h ↦
            hinj3 ((hpres u₁).2.1.symm.trans (h.trans (hpres u₂).2.1))
          claimed_winner := fun v ↦ by
            rcases hcl3 v with ⟨w, hcid, hdist, hmin, hdle⟩
            refine ⟨w, ?_, ?_, ?_, hdle⟩
            · rw [(hpres v).2.2.1, (hpres w.1).2.1]; exact hcid
            · rw [(hpres v).2.2.2.1]; exact hdist
            · rw [show (fun u : M ↦ ((out u.1).shift.1 : ℝ)) =
                  (fun u : M ↦ ((s3 u.1).shift.1 : ℝ)) by funext u; rw [(hpres u.1).1]]
              exact isClusterWinner_of_arrivalTime G M hMne T (fun u ↦ (s3 u.1).shift) v w hmin
          isBoundary_false_iff := fun v ↦ by
            rw [(hpres v).2.2.2.2, hbnd3 v]
            exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ by
              rw [(hpres u).2.2.1, (hpres v).2.2.1]
          interior_nonBoundary := fun v d hd ↦ by
            have h1 := ((hinv4 v).2.2.2.2.2.2.2.1 d).mp hd
            exact ⟨(hpres v).2.2.2.2.trans
              (@interiorReach_isBoundary_false V G isBnd isCtr d v h1.2.1), h1.1⟩
          interior_layer_zero_iff := fun v ↦ by
            have h1 := (hinv4 v).2.2.2.2.2.2.2.1 0
            change (cfg v).interiorLvl = some 0 ↔ _
            rw [h1, (hpres v).2.2.2.2, (hpres v).2.2.2.1]
            simp [InteriorReach]
          interior_pred := fun v d hd ↦ by
            have h1 := ((hinv4 v).2.2.2.2.2.2.2.1 (d + 1)).mp hd
            rcases h1.2.1 with hprev | ⟨hb, u, hvu, hru⟩
            · exact (h1.2.2 d (Nat.lt_succ_self d) hprev).elim
            · refine ⟨u, hvu, ?_, ?_⟩
              · exact ((hinv4 u).2.2.2.2.2.2.2.1 d).mpr
                  ⟨by omega, hru, fun d' hd' hru' ↦
                    h1.2.2 (d' + 1) (by omega) (Or.inr ⟨hb, u, hvu, hru'⟩)⟩
              · rw [(hpres u).2.2.1, (hpres v).2.2.1]
                exact (hbnd3 v).mp hb u hvu
          interior_adj := fun x y dx dy hxy hdx hdy ↦ by
            have hx := ((hinv4 x).2.2.2.2.2.2.2.1 dx).mp hdx
            have hy := ((hinv4 y).2.2.2.2.2.2.2.1 dy).mp hdy
            have hbx : isBnd x = false :=
              @interiorReach_isBoundary_false V G isBnd isCtr dx x hx.2.1
            have hby : isBnd y = false :=
              @interiorReach_isBoundary_false V G isBnd isCtr dy y hy.2.1
            have hsame : (out x).centerId = (out y).centerId := by
              rw [(hpres x).2.2.1, (hpres y).2.2.1]; exact ((hbnd3 x).mp hbx y hxy).symm
            have hdy_le : dy ≤ dx + 1 := by
              by_contra hgt
              exact hy.2.2 (dx + 1) (by omega) (Or.inr ⟨hby, x, hxy.symm, hx.2.1⟩)
            have hdx_le : dx ≤ dy + 1 := by
              by_contra hgt
              exact hx.2.2 (dy + 1) (by omega) (Or.inr ⟨hbx, y, hxy, hy.2.1⟩)
            exact ⟨hsame, hdx_le, hdy_le⟩
          hasGap_interior := fun v r hgap ↦ by
            rcases (hasClusterGap_iff G M _ v r).mp hgap with ⟨w, hwgap⟩
            have hwgap' : ∀ w' : M, w' ≠ w →
                ((s3 w'.1).shift.1 : ℤ) - (G.dist v w'.1 : ℤ) + (2 * (r : ℤ) + 2) <
                  ((s3 w.1).shift.1 : ℤ) - (G.dist v w.1 : ℤ) := fun w' hne ↦ by
              have h := hwgap w' hne
              rwa [(hpres w'.1).1, (hpres w.1).1] at h
            have hstrict_cid : ∀ y : V,
                (∀ w' : M, w' ≠ w →
                  ((s3 w'.1).shift.1 : ℤ) - (G.dist y w'.1 : ℤ) <
                    ((s3 w.1).shift.1 : ℤ) - (G.dist y w.1 : ℤ)) →
                (s3 y).centerId = (s3 w.1).selfId ∧ (s3 y).dist = G.dist y w.1 ∧
                  G.dist y w.1 ≤ T + 1 := fun y hstr ↦ by
              rcases hcl3 y with ⟨w', hcid, hdist, hmin, hdle⟩
              have hw'_eq : w' = w := by
                by_contra hne
                have hlt := hstr w' hne
                have hle := arrivalTime_le G M hMne T (fun u ↦ (s3 u.1).shift) y w
                have hgw := (s3 w.1).shift.2
                have hgw' := (s3 w'.1).shift.2
                omega
              subst hw'_eq; exact ⟨hcid, hdist, hdle⟩
            have hsp_node : ∀ u x : V, G.dist v u ≤ r →
                G.dist u x + G.dist x w.1 = G.dist u w.1 →
                (s3 x).centerId = (s3 w.1).selfId ∧ (s3 x).dist = G.dist x w.1 ∧
                  (s3 x).isBoundary = false ∧ G.dist x w.1 ≤ T + 1 := fun u x hvu hsp ↦ by
              have hx0 := hstrict_cid x
                (interior_ball_closure hconn M (fun a ↦ (s3 a.1).shift.1) hwgap' hvu hsp (by simp))
              have hxb : (s3 x).isBoundary = false := (hbnd3 x).mpr fun y hxy ↦ by
                have hy0 := hstrict_cid y
                  (interior_ball_closure hconn M (fun a ↦ (s3 a.1).shift.1) hwgap' hvu hsp
                    (by rw [G.dist_eq_one_iff_adj.mpr hxy]))
                exact hy0.1.trans hx0.1.symm
              exact ⟨hx0.1, hx0.2.1, hxb, hx0.2.2⟩
            have hreach_sp : ∀ d : ℕ, ∀ u x : V, G.dist v u ≤ r →
                G.dist u x + G.dist x w.1 = G.dist u w.1 → G.dist x w.1 = d →
                InteriorReach G isBnd isCtr d x := by
              intro d
              induction d with
              | zero =>
                intro u x hvu hsp hd0
                rcases hsp_node u x hvu hsp with ⟨_, hdx, hbx, _⟩
                exact ⟨hbx, by simp [isCtr, hdx, hd0]⟩
              | succ d ih =>
                intro u x hvu hsp hdx
                rcases hsp_node u x hvu hsp with ⟨_, _, hbx, _⟩
                obtain ⟨z, hxz, hdz⟩ := exists_adj_dist_pred hconn hdx
                have hsp_z : G.dist u z + G.dist z w.1 = G.dist u w.1 := by
                  have h1 : G.dist u z ≤ G.dist u x + G.dist x z := hconn.dist_triangle
                  have h2 : G.dist u w.1 ≤ G.dist u z + G.dist z w.1 := hconn.dist_triangle
                  have hxz1 : G.dist x z = 1 := G.dist_eq_one_iff_adj.mpr hxz
                  omega
                exact Or.inr ⟨hbx, z, hxz, ih u z hvu hsp_z hdz⟩
            have hw_sp := hsp_node v w.1 (by simp) (by simp)
            have hw_lvl0 : (out w.1).interiorLvl = some 0 :=
              ((hinv4 w.1).2.2.2.2.2.2.2.1 0).mpr
                ⟨Nat.zero_le _, ⟨hw_sp.2.2.1, by simp [hw_sp.2.1]⟩,
                  fun d' hd' ↦ by omega⟩
            refine ⟨w, hw_lvl0, fun u hvu ↦ ?_⟩
            have hsp_u := hsp_node u u hvu (by simp)
            have hru : InteriorReach G isBnd isCtr (G.dist u w.1) u :=
              hreach_sp (G.dist u w.1) u u hvu (by simp) rfl
            have hmin_u : ∀ d' < G.dist u w.1, ¬ InteriorReach G isBnd isCtr d' u :=
              fun d' hd' hr' ↦ by
              rcases hreach_same_center d' u hr' with ⟨w', hcid', hdu'⟩
              have hweq : w' = w := Subtype.ext (hinj3 (hcid'.symm.trans hsp_u.1))
              subst hweq; omega
            have hlvl_u : (out u).interiorLvl = some (G.dist u w.1) :=
              ((hinv4 u).2.2.2.2.2.2.2.1 (G.dist u w.1)).mpr ⟨hsp_u.2.2.2, hru, hmin_u⟩
            exact ⟨(hpres u).2.2.1.trans (hsp_u.1.trans (hpres w.1).2.1.symm),
              (hpres u).2.2.2.2.trans hsp_u.2.2.1, hlvl_u⟩ }
    let μ4 := (radioIterate (interiorBFSStepProtocol T B L) (R * L)).run G s3 ((T + 1) * (R * L))
    have hmono : (μ4.toOuterMeasure ((fun cfg v ↦
        ({ inM := (cfg v).inM, shift := (cfg v).shift, selfId := (cfg v).selfId,
           centerId := (cfg v).centerId, dist := (cfg v).dist, isBoundary := (cfg v).isBoundary,
           interiorLvl := (cfg v).interiorLvl } : ClusterNodeInfo T B)) ⁻¹'
        {out | ¬ PartitionGood G M T B out})).toReal ≤
        (μ4.toOuterMeasure {cfg | ¬ InteriorBFSInv G s3 (T + 1) cfg}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ4 _)
        (MeasureTheory.OuterMeasure.mono μ4.toOuterMeasure hsub)
    exact hmono.trans (interiorBFS_inv_whp G hn c T B L R hL hRpos hcard hR s3 hstep3 (T + 1))
  -- Combine all 4 stages via `toOuterMeasure_bind_failure_toReal_le`.
  rw [partitionWithInteriorProtocol, partitionWithInteriorRounds, hseq1, hseq2, hseq3]
  have hb4 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    ((((partitionInitProtocol β T B).run G inM 1).bind
        fun y ↦ (partitionWaveProtocol T B L R).run G y ((T + 2) * (R * L))).bind
      fun y ↦ (boundaryDetectProtocol T B L R).run G y ((2 * B) * (R * L)))
    (fun s3 ↦ (interiorBFSProtocol T B L R).run G s3 ((T + 1) * (R * L)))
    {s3 | good3 s3} {out | ¬ PartitionGood G M T B out}
    (by positivity : (0 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)))
    (fun s3 _ hs3 ↦ hfail4 s3 hs3)
  rw [show ({s3 | good3 s3} : Set _)ᶜ = {s3 | ¬ good3 s3} from rfl] at hb4
  have hb3 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (((partitionInitProtocol β T B).run G inM 1).bind
      fun y ↦ (partitionWaveProtocol T B L R).run G y ((T + 2) * (R * L)))
    (fun s2 ↦ (boundaryDetectProtocol T B L R).run G s2 ((2 * B) * (R * L)))
    {s2 | good2 s2} {s3 | ¬ good3 s3}
    (by positivity : (0 : ℝ) ≤ ((2 * B : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)))
    (fun s2 _ hs2 ↦ hfail3 s2 hs2)
  rw [show ({s2 | good2 s2} : Set _)ᶜ = {s2 | ¬ good2 s2} from rfl] at hb3
  have hb2 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    ((partitionInitProtocol β T B).run G inM 1)
    (fun s1 ↦ (partitionWaveProtocol T B L R).run G s1 ((T + 2) * (R * L)))
    {s1 | good1 s1} {s2 | ¬ good2 s2}
    (by positivity : (0 : ℝ) ≤ ((T + 2 : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)))
    (fun s1 _ hs1 ↦ hfail2 s1 hs1)
  rw [show ({s1 | good1 s1} : Set _)ᶜ = {s1 | ¬ good1 s1} from rfl] at hb2
  have hcast : ((2 * T + 2 * B + 3 : ℕ) : ℝ) =
      ((T + 2 : ℕ) : ℝ) + ((2 * B : ℕ) : ℝ) + ((T + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  linarith

end DistributedPartitionAndInteriorBFS

end Papers.arxiv_2303_16832
