module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsvi Kopelowitz, Ariel Korin, Liam Roditty,
   "On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch", arXiv:2310.12239,
   https://arxiv.org/abs/2310.12239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12239.TreeEdgeSplit
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Lower-Bound Reduction Infrastructure

Graph isomorphism transport, exact-size connected star-degree padding (`padToTargetGraph`),
balanced mixed-radix decomposition (`exists_balanced_radices`), elementary polylogarithmic growth
bounds, and the window-covering reduction (`polylog_omega_sq_of_window_reduction`) shared by
Lemma 1.7, Theorem 1.5, and Theorem 1.6 of `arXiv:2310.12239`.
-/

public section

namespace Papers.arxiv_2310_12239

open SimpleGraph Finset Cslib.CellProbe

/-! ### Graph transport and exact-size connected star-degree padding -/

/-- Transport a `SimpleGraph` along a vertex equivalence `e : V ≃ Fin m`. -/
def transportGraph {V : Type*} {m : ℕ} (e : V ≃ Fin m) (G : SimpleGraph V) :
    SimpleGraph (Fin m) where
  Adj u v := G.Adj (e.symm u) (e.symm v)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

theorem transportGraph_connected {V : Type*} {m : ℕ} (e : V ≃ Fin m) {G : SimpleGraph V}
    (hG : G.Connected) : (transportGraph e G).Connected := by
  let f : G →g transportGraph e G := ⟨e, fun {a b} h => by simpa [transportGraph] using h⟩
  have : Nonempty (Fin m) := ⟨e hG.nonempty.some⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := hG (e.symm u) (e.symm v)
  have hr : (transportGraph e G).Reachable (e (e.symm u)) (e (e.symm v)) := ⟨p.map f⟩
  simpa using hr

theorem transportGraph_edist {V : Type*} {m : ℕ} (e : V ≃ Fin m) (G : SimpleGraph V)
    (u v : V) : (transportGraph e G).edist (e u) (e v) = G.edist u v := by
  let f : G →g transportGraph e G := ⟨e, fun {a b} h => by simpa [transportGraph] using h⟩
  let g : transportGraph e G →g G := ⟨e.symm, fun {a b} h => h⟩
  apply le_antisymm
  · by_cases hr : G.Reachable u v
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      calc (transportGraph e G).edist (e u) (e v)
          ≤ ((p.map f).length : ℕ∞) := SimpleGraph.edist_le (p.map f)
        _ = (p.length : ℕ∞) := by simp
        _ = (G.dist u v : ℕ∞) := by rw [hp]
        _ = G.edist u v := hr.coe_dist_eq_edist
    · rw [G.edist_eq_top_of_not_reachable hr]; exact le_top
  · by_cases hr : (transportGraph e G).Reachable (e u) (e v)
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      have hmap : G.edist (e.symm (e u)) (e.symm (e v)) ≤ ((p.map g).length : ℕ∞) :=
        SimpleGraph.edist_le (p.map g)
      simp only [Equiv.symm_apply_apply, SimpleGraph.Walk.length_map] at hmap
      calc G.edist u v ≤ (p.length : ℕ∞) := hmap
        _ = ((transportGraph e G).dist (e u) (e v) : ℕ∞) := by rw [hp]
        _ = (transportGraph e G).edist (e u) (e v) := hr.coe_dist_eq_edist
    · rw [(transportGraph e G).edist_eq_top_of_not_reachable hr]; exact le_top

theorem transportGraph_degree {V : Type*} [Fintype V] {m : ℕ} (e : V ≃ Fin m)
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (transportGraph e G).Adj] (v : V) :
    (transportGraph e G).degree (e v) = G.degree v := by
  rw [← (transportGraph e G).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    simpa [transportGraph] using hw
  · intro w₁ _ w₂ _ h; exact e.symm.injective h
  · intro w hw
    refine ⟨e w, ?_, e.symm_apply_apply w⟩
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    simpa [transportGraph] using hw

theorem transportGraph_maxDegree {V : Type*} [Fintype V] {m : ℕ} (e : V ≃ Fin m)
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (transportGraph e G).Adj] :
    (transportGraph e G).maxDegree = G.maxDegree := by
  apply le_antisymm
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u => ?_
    have h1 : (transportGraph e G).degree u = G.degree (e.symm u) := by
      have := transportGraph_degree e G (e.symm u)
      rwa [e.apply_symm_apply] at this
    rw [h1]
    exact G.degree_le_maxDegree (e.symm u)
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
    rw [← transportGraph_degree e G v]
    exact (transportGraph e G).degree_le_maxDegree (e v)

/-- Package any base graph `H` on a finite type `V` into a connected graph on `Fin m` via
`padConnectedWithStar`, with vertex placement independent of `H`. -/
noncomputable def padToTargetEquiv (V : Type*) [Fintype V] (m L ΔStar : ℕ)
    (hΔ : 1 ≤ ΔStar) (hFit : Fintype.card V * (L + 1) + ΔStar ≤ m) :
    PadVert (Fintype.card V) L ΔStar (m - (Fintype.card V * (L + 1) + ΔStar)) ≃ Fin m :=
  (Fintype.equivFin _).trans (finCongr (by rw [card_padVert hΔ]; omega))

/-- Image of a base vertex `v : V` inside `Fin m` under `padToTargetEquiv`, independent of `H`. -/
noncomputable def padToTargetVertex {V : Type*} [Fintype V] {m L ΔStar : ℕ}
    (hΔ : 1 ≤ ΔStar) (hFit : Fintype.card V * (L + 1) + ΔStar ≤ m) (v : V) : Fin m :=
  padToTargetEquiv V m L ΔStar hΔ hFit (.base (Fintype.equivFin V v))

/-- Connected `m`-vertex graph on `Fin m` obtained by padding `H` via `padConnectedWithStar` and
transporting along `padToTargetEquiv`. -/
noncomputable def padToTargetGraph {V : Type*} [Fintype V] {m L ΔStar : ℕ}
    (hΔ : 1 ≤ ΔStar) (hFit : Fintype.card V * (L + 1) + ΔStar ≤ m) (H : SimpleGraph V) :
    SimpleGraph (Fin m) :=
  let Hfin : SimpleGraph (Fin (Fintype.card V)) := transportGraph (Fintype.equivFin V) H
  let P := padConnectedWithStar (L := L) (ΔStar := ΔStar)
    (tailLen := m - (Fintype.card V * (L + 1) + ΔStar)) Hfin
  transportGraph (padToTargetEquiv V m L ΔStar hΔ hFit) P

theorem padToTargetGraph_connected {V : Type*} [Fintype V] {m L ΔStar : ℕ}
    (hV : 1 ≤ Fintype.card V) (hL : 1 ≤ L) (hΔ : 1 ≤ ΔStar)
    (hFit : Fintype.card V * (L + 1) + ΔStar ≤ m) (H : SimpleGraph V) :
    (padToTargetGraph hΔ hFit H).Connected :=
  transportGraph_connected _ (padConnectedWithStar_connected hV hL _)

theorem padToTargetGraph_le_maxDegree {V : Type*} [Fintype V] {m L ΔStar : ℕ}
    (hV : 1 ≤ Fintype.card V) (hL : 1 ≤ L) (hΔ : 1 ≤ ΔStar)
    (hFit : Fintype.card V * (L + 1) + ΔStar ≤ m) (H : SimpleGraph V)
    [instG : DecidableRel (padToTargetGraph hΔ hFit H).Adj] :
    ΔStar ≤ (padToTargetGraph hΔ hFit H).maxDegree := by
  let Hfin := transportGraph (Fintype.equivFin V) H
  let P := padConnectedWithStar (L := L) (ΔStar := ΔStar)
    (tailLen := m - (Fintype.card V * (L + 1) + ΔStar)) Hfin
  let eP := padToTargetEquiv V m L ΔStar hΔ hFit
  let instP : DecidableRel P.Adj := Classical.decRel _
  have hEq : (padToTargetGraph hΔ hFit H).maxDegree = @SimpleGraph.maxDegree _ P _ instP :=
    @transportGraph_maxDegree _ _ _ eP P instP instG
  rw [hEq]
  exact @padConnectedWithStar_le_maxDegree _ _ _ _ hV hL hΔ Hfin instP

theorem padToTargetGraph_maxDegree_le {V : Type*} [Fintype V] {m L ΔStar : ℕ}
    (hV : 1 ≤ Fintype.card V) (hL : 1 ≤ L) (hΔ : 1 ≤ ΔStar)
    (hFit : Fintype.card V * (L + 1) + ΔStar ≤ m) (H : SimpleGraph V)
    [instH : DecidableRel H.Adj] [instG : DecidableRel (padToTargetGraph hΔ hFit H).Adj] :
    (padToTargetGraph hΔ hFit H).maxDegree ≤ max (H.maxDegree + 1) (max 3 ΔStar) := by
  let Hfin := transportGraph (Fintype.equivFin V) H
  let P := padConnectedWithStar (L := L) (ΔStar := ΔStar)
    (tailLen := m - (Fintype.card V * (L + 1) + ΔStar)) Hfin
  let eP := padToTargetEquiv V m L ΔStar hΔ hFit
  let instHfin : DecidableRel Hfin.Adj := Classical.decRel _
  let instP : DecidableRel P.Adj := Classical.decRel _
  have h1 : (padToTargetGraph hΔ hFit H).maxDegree = @SimpleGraph.maxDegree _ P _ instP :=
    @transportGraph_maxDegree _ _ _ eP P instP instG
  have h2 : @SimpleGraph.maxDegree _ Hfin _ instHfin = H.maxDegree :=
    @transportGraph_maxDegree _ _ _ (Fintype.equivFin V) H instH instHfin
  rw [h1, ← h2]
  exact @padConnectedWithStar_maxDegree_le _ _ _ _ hV hL hΔ Hfin instHfin instP

theorem padToTargetGraph_edist_le {V : Type*} [Fintype V] {m L ΔStar : ℕ}
    (hΔ : 1 ≤ ΔStar) (hFit : Fintype.card V * (L + 1) + ΔStar ≤ m) (H : SimpleGraph V)
    (u v : V) :
    (padToTargetGraph hΔ hFit H).edist
      (padToTargetVertex hΔ hFit u) (padToTargetVertex hΔ hFit v) ≤ H.edist u v := by
  unfold padToTargetGraph padToTargetVertex
  rw [transportGraph_edist]
  exact (padConnectedWithStar_edist_le _ _ _).trans (by rw [transportGraph_edist])

theorem padToTargetGraph_edist_ge {V : Type*} [Fintype V] {m L ΔStar : ℕ}
    (hL : 1 ≤ L) (hΔ : 1 ≤ ΔStar) (hFit : Fintype.card V * (L + 1) + ΔStar ≤ m)
    (H : SimpleGraph V) {u v : V} {b : ℕ} (hb : b ≤ 2 * L + 1)
    (hdist : (b : ℕ∞) ≤ H.edist u v) :
    (b : ℕ∞) ≤ (padToTargetGraph hΔ hFit H).edist
      (padToTargetVertex hΔ hFit u) (padToTargetVertex hΔ hFit v) := by
  unfold padToTargetGraph padToTargetVertex
  rw [transportGraph_edist]
  refine padConnectedWithStar_edist_ge hL _ hb ?_
  rwa [transportGraph_edist]

/-! ### Arithmetic, balanced mixed radices, and interval-covering reduction -/

private def StaticCellProbeDS.widenTime {I Q : Type*} {A : Type} {S w T T' : ℕ}
    (ds : StaticCellProbeDS I Q A S w T) (hT : T ≤ T') : StaticCellProbeDS I Q A S w T' where
  preprocess := ds.preprocess
  query := ds.query
  depth_le q := (ds.depth_le q).trans hT

private theorem StaticCellProbeDS.eval_widenTime {I Q : Type*} {A : Type} {S w T T' : ℕ}
    (ds : StaticCellProbeDS I Q A S w T) (hT : T ≤ T') (x : I) (q : Q) :
    (ds.widenTime hT).eval x q = ds.eval x q := by
  rw [StaticCellProbeDS.eval_eq, StaticCellProbeDS.eval_eq]
  rfl

private def StaticCellProbeDS.castSpaceWord {I Q : Type*} {A : Type} {S S' w w' T : ℕ}
    (hS : S = S') (hW : w = w') (ds : StaticCellProbeDS I Q A S w T) :
    StaticCellProbeDS I Q A S' w' T :=
  hS ▸ hW ▸ ds

private theorem StaticCellProbeDS.eval_castSpaceWord {I Q : Type*} {A : Type} {S S' w w' T : ℕ}
    (hS : S = S') (hW : w = w') (ds : StaticCellProbeDS I Q A S w T) (x : I) (q : Q) :
    (ds.castSpaceWord hS hW).eval x q = ds.eval x q := by
  subst hS; subst hW; rfl

/-- Trivial `1`-probe lookup table solving Set Intersection for small `N`. -/
private noncomputable def trivialSetIntersectionDS (N X T : ℕ) (hT : 1 ≤ T) :
    StaticCellProbeDS (SetIntersectionInstance N X) (Fin N × Fin N) Bool (N * N) 1 T where
  preprocess inst c := by
    classical
    have hN : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      subst hN0; exact Fin.elim0 c
    have hi : c.1 / N < N := Nat.div_lt_of_lt_mul c.2
    have hj : c.1 % N < N := Nat.mod_lt c.1 hN
    exact if (inst ⟨c.1 / N, hi⟩ ∩ inst ⟨c.1 % N, hj⟩).Nonempty then ⟨1, by decide⟩
      else ⟨0, by decide⟩
  query q :=
    (fun v : Fin (2 ^ 1) => v.1 == 1) <$>
      ProbeTree.read (S := N * N) (w := 1) ⟨q.1.1 * N + q.2.1, by nlinarith [q.1.2, q.2.2]⟩
  depth_le q := by
    rw [ProbeTree.depth_map]
    change (Finset.univ.sup fun _ : Fin (2 ^ 1) => (0 : ℕ)) + 1 ≤ T
    have h0 : (Finset.univ.sup fun _ : Fin (2 ^ 1) => (0 : ℕ)) ≤ 0 :=
      Finset.sup_le fun _ _ => le_rfl
    omega

private theorem trivialSetIntersectionDS_solves (N X T : ℕ) (hT : 1 ≤ T) :
    SolvesSetIntersection (trivialSetIntersectionDS N X T hT) := by
  classical
  rw [solvesSetIntersection_iff]
  intro inst i j
  rw [StaticCellProbeDS.eval_eq]
  set m := (trivialSetIntersectionDS N X T hT).preprocess inst
  have hev : ((trivialSetIntersectionDS N X T hT).query (i, j)).eval m =
      ((m ⟨i.1 * N + j.1, by nlinarith [i.2, j.2]⟩).1 == 1) := by
    dsimp only [trivialSetIntersectionDS]
    simp only [ProbeTree.eval, ProbeTree.run_map]
    rfl
  rw [hev]
  dsimp only [m, trivialSetIntersectionDS]
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hdiv : (i.1 * N + j.1) / N = i.1 := by
    rw [mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt j.2, add_zero]
  have hmod : (i.1 * N + j.1) % N = j.1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have hi_eq : (⟨(i.1 * N + j.1) / N, Nat.div_lt_of_lt_mul (by nlinarith [i.2, j.2])⟩ : Fin N) =
      i := Fin.ext hdiv
  have hj_eq : (⟨(i.1 * N + j.1) % N, Nat.mod_lt _ hN⟩ : Fin N) = j := Fin.ext hmod
  rw [hi_eq, hj_eq]
  by_cases hne : (inst i ∩ inst j).Nonempty <;> simp [hne]

/-- Balanced mixed-radix decomposition: for any `k ≥ 1` and `M ≥ 1`, there exist radices
`d : Fin k → ℕ` with `∀ i, 1 ≤ d i`, `M ≤ ∏ i, d i ≤ 2 * M`, and
`∀ i, (d i : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / k)`. -/
theorem exists_balanced_radices {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) :
    ∃ d : Fin k → ℕ, (∀ i, 1 ≤ d i) ∧ M ≤ ∏ i : Fin k, d i ∧
      ∏ i : Fin k, d i ≤ 2 * M ∧
      ∀ i, (d i : ℝ) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  classical
  have hexB : ∃ b : ℕ, M < b ^ k := by
    refine ⟨M + 1, ?_⟩
    have h1 : M + 1 ≤ (M + 1) ^ k := Nat.le_self_pow (by omega) (M + 1)
    omega
  set B1 := Nat.find hexB
  have hB1_gt : M < B1 ^ k := Nat.find_spec hexB
  have hB1_ge2 : 2 ≤ B1 := by
    by_contra hlt
    interval_cases B1
    · rw [zero_pow (by omega)] at hB1_gt; omega
    · rw [one_pow] at hB1_gt; omega
  set B := B1 - 1
  have hB_ge1 : 1 ≤ B := by omega
  have hB_succ : B + 1 = B1 := by omega
  have hBk_le : B ^ k ≤ M := by
    by_contra hgt
    have := Nat.find_min hexB (by omega : B < B1)
    exact this (by omega)
  have hexR : ∃ r : ℕ, M ≤ (B + 1) ^ r * B ^ (k - r) :=
    ⟨k, by rw [Nat.sub_self, pow_zero, mul_one, hB_succ]; omega⟩
  set r := Nat.find hexR
  have hr_spec : M ≤ (B + 1) ^ r * B ^ (k - r) := Nat.find_spec hexR
  have hr_le : r ≤ k := Nat.find_min' hexR (by rw [Nat.sub_self, pow_zero, mul_one, hB_succ]; omega)
  let d : Fin k → ℕ := fun i => if i.1 < r then B + 1 else B
  have hprod : ∏ i : Fin k, d i = (B + 1) ^ r * B ^ (k - r) := by
    let S := (Finset.univ : Finset (Fin k)).filter fun i => i.1 < r
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => i.1 < r)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r), d i = (B + 1) ^ r := by
      have hcard : (Finset.univ.filter (fun i : Fin k => i.1 < r)).card = r := by
        have hbij : (Finset.univ.filter (fun i : Fin k => i.1 < r)).card =
            (Finset.univ : Finset (Fin r)).card := by
          refine Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin r))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin r => x.1) h)) ?_
          intro j _
          exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        simpa using hbij
      calc ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r), d i
          = ∏ _i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r), (B + 1) :=
              Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2
        _ = (B + 1) ^ (Finset.univ.filter (fun i : Fin k => i.1 < r)).card := Finset.prod_const _
        _ = (B + 1) ^ r := by rw [hcard]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < r), d i = B ^ (k - r) := by
      have hcard : (Finset.univ.filter (fun i : Fin k => ¬ i.1 < r)).card = k - r := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
          (p := fun i : Fin k => i.1 < r)
        have h1c : (Finset.univ.filter (fun i : Fin k => i.1 < r)).card = r := by
          have hbij : (Finset.univ.filter (fun i : Fin k => i.1 < r)).card =
              (Finset.univ : Finset (Fin r)).card := by
            refine Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin r))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin r => x.1) h)) ?_
            intro j _
            exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
          simpa using hbij
        simp only [Finset.card_univ, Fintype.card_fin] at htot
        omega
      calc ∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < r), d i
          = ∏ _i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < r), B :=
              Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2
        _ = B ^ (Finset.univ.filter (fun i : Fin k => ¬ i.1 < r)).card := Finset.prod_const _
        _ = B ^ (k - r) := by rw [hcard]
    rw [h1, h2]
  have hprod_le : (B + 1) ^ r * B ^ (k - r) ≤ 2 * M := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · rw [hr0, pow_zero, one_mul, Nat.sub_zero]; omega
    · have hlt : (B + 1) ^ (r - 1) * B ^ (k - (r - 1)) < M :=
        Nat.lt_of_not_ge (Nat.find_min hexR (by omega : r - 1 < r))
      have hmul_eq : B * ((B + 1) ^ r * B ^ (k - r)) =
          (B + 1) * ((B + 1) ^ (r - 1) * B ^ (k - (r - 1))) := by
        have h1 : (B + 1) ^ r = (B + 1) * (B + 1) ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
        have h2 : B ^ (k - (r - 1)) = B * B ^ (k - r) := by
          conv_lhs => rw [show k - (r - 1) = (k - r) + 1 by omega, pow_succ, mul_comm]
        rw [h1, h2]; ring
      have hle2B : B * ((B + 1) ^ r * B ^ (k - r)) ≤ B * (2 * M) := by
        rw [hmul_eq]
        have hstep : (B + 1) * ((B + 1) ^ (r - 1) * B ^ (k - (r - 1))) ≤ (B + 1) * M :=
          Nat.mul_le_mul_left _ hlt.le
        have hB2 : B + 1 ≤ 2 * B := by omega
        calc (B + 1) * ((B + 1) ^ (r - 1) * B ^ (k - (r - 1)))
            ≤ (B + 1) * M := hstep
          _ ≤ (2 * B) * M := Nat.mul_le_mul_right _ hB2
          _ = B * (2 * M) := by ring
      exact Nat.le_of_mul_le_mul_left hle2B (by omega)
  have hB_real : (B : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hpow : ((B : ℝ) ^ (k : ℝ)) ≤ (M : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hBk_le
    calc (B : ℝ) = ((B : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      _ ≤ (M : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_le_rpow (by positivity) hpow (by positivity)
  refine ⟨d, fun i => by dsimp only [d]; split_ifs <;> omega, by rw [hprod]; exact hr_spec,
    by rw [hprod]; exact hprod_le, fun i => ?_⟩
  have hdi : d i ≤ 2 * B := by dsimp only [d]; split_ifs <;> omega
  calc (d i : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by exact_mod_cast hdi
    _ = 2 * (B : ℝ) := by push_cast; ring
    _ ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by gcongr

/-- Elementary Bernoulli step bound: if `2 * E ≤ a` and `1 ≤ a`, then `(a + 1) ^ E ≤ 2 * a ^ E`. -/
theorem polylog_step_le_two {E a : ℕ} (ha1 : 1 ≤ a) (ha : 2 * E ≤ a) :
    (a + 1) ^ E ≤ 2 * a ^ E := by
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · simp
  have hreal : ((a + 1 : ℝ) / (a : ℝ)) ^ E ≤ 2 := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hE_pos : (0 : ℝ) < (E : ℝ) := by positivity
    have h2E : (2 : ℝ) * (E : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hind : ∀ j ≤ E, ((a + 1 : ℝ) / (a : ℝ)) ^ j ≤ 1 + (j : ℝ) / (E : ℝ) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hstep : (a + 1 : ℝ) / (a : ℝ) ≤ 1 + 1 / (2 * (E : ℝ)) := by
          rw [add_div, div_self ha_pos.ne']
          have : 1 / (a : ℝ) ≤ 1 / (2 * (E : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) h2E
          linarith
        have hjE : (j : ℝ) / (E : ℝ) ≤ 1 := by
          rw [div_le_one hE_pos]; exact_mod_cast (by omega : j ≤ E)
        calc ((a + 1 : ℝ) / (a : ℝ)) ^ (j + 1)
            = ((a + 1 : ℝ) / (a : ℝ)) ^ j * ((a + 1 : ℝ) / (a : ℝ)) := pow_succ _ _
          _ ≤ (1 + (j : ℝ) / (E : ℝ)) * (1 + 1 / (2 * (E : ℝ))) :=
              mul_le_mul hprev hstep (by positivity) (by positivity)
          _ = 1 + (j : ℝ) / (E : ℝ) + (1 + (j : ℝ) / (E : ℝ)) / (2 * (E : ℝ)) := by ring
          _ ≤ 1 + (j : ℝ) / (E : ℝ) + 2 / (2 * (E : ℝ)) := by gcongr; linarith
          _ = 1 + ((j + 1 : ℕ) : ℝ) / (E : ℝ) := by push_cast; field_simp; ring
    have := hind E le_rfl
    rwa [div_self hE_pos.ne', one_add_one_eq_two] at this
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hmul : ((a + 1 : ℝ) ^ E) ≤ 2 * (a : ℝ) ^ E := by
    rw [div_pow, div_le_iff₀ (pow_pos ha_pos E)] at hreal
    exact hreal
  exact_mod_cast hmul

/-- For any constants `C, E : ℕ`, `C * (m + 1) ^ E ≤ 2 ^ m` for all sufficiently large `m`. -/
theorem exists_poly_le_two_pow (C E : ℕ) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, C * (m + 1) ^ E ≤ 2 ^ m := by
  let A := 2 * E + 2
  let K := (A + 1) ^ (E + 1)
  have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have hbase : ∀ d : ℕ, (A + d + 1) ^ (E + 1) ≤ K * 2 ^ (A + d) := by
    intro d
    induction d with
    | zero =>
      simp only [add_zero, K]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos A)
    | succ d ih =>
      have hstep : (A + (d + 1) + 1) ^ (E + 1) ≤ 2 * (A + d + 1) ^ (E + 1) := by
        have hEq : A + (d + 1) + 1 = (A + d + 1) + 1 := by omega
        rw [hEq]
        exact polylog_step_le_two (by omega) (by omega)
      calc (A + (d + 1) + 1) ^ (E + 1)
          ≤ 2 * (A + d + 1) ^ (E + 1) := hstep
        _ ≤ 2 * (K * 2 ^ (A + d)) := Nat.mul_le_mul_left 2 ih
        _ = K * 2 ^ (A + (d + 1)) := by rw [← add_assoc, pow_succ]; ring
  refine ⟨max A (C * K), fun m hm => ?_⟩
  have hmA : A ≤ m := le_trans (le_max_left _ _) hm
  have hmCK : C * K ≤ m := le_trans (le_max_right _ _) hm
  have h1 : (m + 1) ^ (E + 1) ≤ K * 2 ^ m := by
    have := hbase (m - A)
    rwa [Nat.add_sub_of_le hmA] at this
  have h2 : K * (C * (m + 1) ^ E) ≤ K * 2 ^ m := by
    calc K * (C * (m + 1) ^ E) = (C * K) * (m + 1) ^ E := by ring
      _ ≤ (m + 1) * (m + 1) ^ E := Nat.mul_le_mul_right _ (by omega)
      _ = (m + 1) ^ (E + 1) := by rw [pow_succ, mul_comm]
      _ ≤ K * 2 ^ m := h1
  exact Nat.le_of_mul_le_mul_left h2 hK_pos

/-- For any constants `C, E : ℕ`, `C * (Nat.log 2 N + 2) ^ E ≤ N` for all sufficiently large `N`. -/
theorem exists_polylog_le_self (C E : ℕ) :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ N ≥ N₁, C * (Nat.log 2 N + 2) ^ E ≤ N := by
  obtain ⟨M₀, hM₀⟩ := exists_poly_le_two_pow (C * 2 ^ E) E
  refine ⟨max 2 (2 ^ M₀), le_max_left _ _, fun N hN => ?_⟩
  have hNge : 2 ^ M₀ ≤ N := le_trans (le_max_right _ _) hN
  have hlog : M₀ ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hNge
  have h2 : Nat.log 2 N + 2 ≤ 2 * (Nat.log 2 N + 1) := by omega
  calc C * (Nat.log 2 N + 2) ^ E
      ≤ C * (2 * (Nat.log 2 N + 1)) ^ E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 E)
    _ = C * 2 ^ E * (Nat.log 2 N + 1) ^ E := by rw [mul_pow]; ring
    _ ≤ 2 ^ Nat.log 2 N := hM₀ (Nat.log 2 N) hlog
    _ ≤ N := Nat.pow_log_le_self 2 (by omega)

/-- Upper bound `setIntersectionUniverse c N ≤ (Nat.log 2 N + 2) ^ c` for `c ≥ 1, N ≥ 1`. -/
theorem setIntersectionUniverse_le_log_pow {c N : ℕ} (_hc : 1 ≤ c) (hN : 1 ≤ N) :
    setIntersectionUniverse c N ≤ (Nat.log 2 N + 2) ^ c := by
  rw [setIntersectionUniverse_eq]
  refine max_le (Nat.one_le_pow _ _ (by omega)) ?_
  have hlog_lt : Real.logb 2 (N : ℝ) < (Nat.log 2 N + 1 : ℕ) := by
    have hlt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact hlt
  have hlog_nonneg : 0 ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)
  have hpow : (Real.logb 2 (N : ℝ)) ^ c ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ c :=
    pow_le_pow_left₀ hlog_nonneg hlog_lt.le c
  have hceil : Nat.ceil ((Real.logb 2 (N : ℝ)) ^ c) ≤ (Nat.log 2 N + 1) ^ c := by
    exact Nat.ceil_le.mpr (by simpa using hpow)
  exact hceil.trans (Nat.pow_le_pow_left (by omega) c)

/-- Master window-covering reduction: if for every `N ≥ N_cut` and every `m ∈ [L(N), 4 * L(N)]`
(where `L(N) = C_L * (Nat.log 2 N + 2) ^ E * N`), the oracle at size `m` can solve Set Intersection
at size `N`, then `IsPolylogOmegaSq oracleSpace`. -/
theorem polylog_omega_sq_of_window_reduction
    {c C_L E N_cut : ℕ} (hCL : 1 ≤ C_L) (_hE : 1 ≤ E)
    (hSIH : SetIntersectionHypothesisAt c)
    (oracleSpace oracleWordBits : ℕ → ℕ) (oracleQueryTime : ℕ)
    (hwb : ∃ Cw : ℕ, ∀ n, oracleWordBits n ≤ Cw * (Nat.log 2 n + 1))
    (hred : ∀ N ≥ N_cut, ∀ m,
      C_L * (Nat.log 2 N + 2) ^ E * N ≤ m →
      m ≤ 4 * (C_L * (Nat.log 2 N + 2) ^ E * N) →
      ∃ ds : StaticCellProbeDS (SetIntersectionInstance N (setIntersectionUniverse c N))
          (Fin N × Fin N) Bool (oracleSpace m) (oracleWordBits m) oracleQueryTime,
        SolvesSetIntersection ds) :
    IsPolylogOmegaSq oracleSpace := by
  classical
  let L : ℕ → ℕ := fun N => C_L * (Nat.log 2 N + 2) ^ E * N
  have hL_ge : ∀ N, N ≤ L N := fun N => by
    have h1 : 1 ≤ C_L * (Nat.log 2 N + 2) ^ E :=
      Nat.mul_pos hCL (Nat.pow_pos (by omega))
    simpa [L] using Nat.le_mul_of_pos_left N h1
  obtain ⟨Nsq, _, hNsq⟩ := exists_polylog_le_self (4 * C_L) E
  let N_big := max N_cut (max Nsq (max 2 (2 ^ (2 * E + 2))))
  -- For each `N ≥ N_big`, pick `m(N) ∈ [L N, 4 * L N]` minimizing `oracleSpace`.
  have hexMin : ∀ N, ∃ m ∈ Finset.Icc (L N) (4 * L N),
      ∀ m' ∈ Finset.Icc (L N) (4 * L N), oracleSpace m ≤ oracleSpace m' := fun N =>
    Finset.exists_min_image (Finset.Icc (L N) (4 * L N)) oracleSpace
      ⟨L N, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let mOpt : ℕ → ℕ := fun N => (hexMin N).choose
  have hmOpt_mem : ∀ N, L N ≤ mOpt N ∧ mOpt N ≤ 4 * L N := fun N =>
    Finset.mem_Icc.mp (hexMin N).choose_spec.1
  have hmOpt_min : ∀ N m', L N ≤ m' → m' ≤ 4 * L N → oracleSpace (mOpt N) ≤ oracleSpace m' :=
    fun N m' h1 h2 => (hexMin N).choose_spec.2 m' (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  -- Build a uniform `SetIntersectionFamily` using `mOpt N` for `N ≥ N_big`.
  let T := max 1 oracleQueryTime
  let F : SetIntersectionFamily (setIntersectionUniverse c) := {
    space := fun N => if N_big ≤ N then oracleSpace (mOpt N) else N * N
    wordBits := fun N => if N_big ≤ N then oracleWordBits (mOpt N) else 1
    queryTime := T
    wordBits_bound := by
      obtain ⟨Cw, hCw⟩ := hwb
      refine ⟨max 1 (2 * Cw), fun N => ?_⟩
      split_ifs with hN
      · have hle : mOpt N ≤ N * N := by
          have h1 := (hmOpt_mem N).2
          have h2 : 4 * C_L * (Nat.log 2 N + 2) ^ E ≤ N :=
            hNsq N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
          calc mOpt N ≤ 4 * (C_L * (Nat.log 2 N + 2) ^ E * N) := h1
            _ = (4 * C_L * (Nat.log 2 N + 2) ^ E) * N := by ring
            _ ≤ N * N := Nat.mul_le_mul_right N h2
        have hN2 : 2 ≤ N :=
          le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
        have hlogm : Nat.log 2 (mOpt N) ≤ 2 * Nat.log 2 N + 1 := by
          have hlt : N * N < 2 ^ (2 * Nat.log 2 N + 2) := by
            have hlt1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
            calc N * N < 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) :=
                  Nat.mul_lt_mul'' hlt1 hlt1
              _ = 2 ^ (2 * Nat.log 2 N + 2) := by rw [← pow_add]; congr 1; omega
          have hltm : mOpt N < 2 ^ (2 * Nat.log 2 N + 2) := lt_of_le_of_lt hle hlt
          have hne0 : mOpt N ≠ 0 := by have := hL_ge N; have := (hmOpt_mem N).1; omega
          have hltlog := Nat.log_lt_of_lt_pow hne0 hltm
          omega
        calc oracleWordBits (mOpt N)
            ≤ Cw * (Nat.log 2 (mOpt N) + 1) := hCw (mOpt N)
          _ ≤ Cw * (2 * Nat.log 2 N + 2) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * Cw * (Nat.log 2 N + 1) := by ring
          _ ≤ max 1 (2 * Cw) * (Nat.log 2 N + 1) := Nat.mul_le_mul_right _ (le_max_right _ _)
      · calc 1 = 1 * 1 := by ring
          _ ≤ max 1 (2 * Cw) * (Nat.log 2 N + 1) :=
              Nat.mul_le_mul (le_max_left _ _) (by omega)
    ds := fun N =>
      if hN : N_big ≤ N then
        have hredN := hred N (le_trans (le_max_left _ _) hN) (mOpt N)
          (hmOpt_mem N).1 (hmOpt_mem N).2
        (hredN.choose.widenTime (le_max_right 1 oracleQueryTime)).castSpaceWord
          (ite_eq_left hN).symm (ite_eq_left hN).symm
      else
        (trivialSetIntersectionDS N (setIntersectionUniverse c N) T
          (le_max_left _ _)).castSpaceWord
          (ite_eq_right hN).symm (ite_eq_right hN).symm
    correct := fun N => by
      dsimp only
      split_ifs with hN
      · rw [solvesSetIntersection_iff]
        intro inst i j
        rw [StaticCellProbeDS.eval_castSpaceWord, StaticCellProbeDS.eval_widenTime]
        exact (solvesSetIntersection_iff _).mp
          (hred N (le_trans (le_max_left _ _) hN) (mOpt N)
            (hmOpt_mem N).1 (hmOpt_mem N).2).choose_spec inst i j
      · rw [solvesSetIntersection_iff]
        intro inst i j
        rw [StaticCellProbeDS.eval_castSpaceWord]
        exact (solvesSetIntersection_iff _).mp
          (trivialSetIntersectionDS_solves N (setIntersectionUniverse c N) T
            (le_max_left _ _)) inst i j }
  -- Apply `hSIH` to `F`, then transfer to all `n ≥ L(max N_big N₀)` via window covering.
  obtain ⟨C, hCpos, d, N₀, hFspace⟩ :=
    (isPolylogOmegaSq_iff F.space).mp ((setIntersectionHypothesisAt_iff c).mp hSIH F)
  let N_start := max N_big N₀
  have hL_step : ∀ N ≥ N_start, L (N + 1) ≤ 4 * L N := by
    intro N hN
    have hNbig : N_big ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : 2 ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hNbig
    have hNpow : 2 ^ (2 * E + 2) ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hNbig
    have hlog_ge : 2 * E + 2 ≤ Nat.log 2 N :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hNpow
    have hlog_succ : Nat.log 2 (N + 1) ≤ Nat.log 2 N + 1 := by
      have hlt : N + 1 < 2 ^ (Nat.log 2 N + 2) := by
        have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
        rw [pow_succ]; omega
      have := Nat.log_lt_of_lt_pow (by omega : N + 1 ≠ 0) hlt
      omega
    have hpow_step : (Nat.log 2 (N + 1) + 2) ^ E ≤ 2 * (Nat.log 2 N + 2) ^ E :=
      (Nat.pow_le_pow_left (by omega) E).trans (polylog_step_le_two (by omega) (by omega))
    calc L (N + 1)
        = C_L * (Nat.log 2 (N + 1) + 2) ^ E * (N + 1) := rfl
      _ ≤ C_L * (2 * (Nat.log 2 N + 2) ^ E) * (2 * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow_step) (by omega)
      _ = 4 * L N := by dsimp only [L]; ring
  let Kconst : ℝ := (4 * C_L * 2 ^ E : ℕ)
  have hKpos : 0 < Kconst := by
    dsimp only [Kconst]
    have : 1 ≤ 4 * C_L * 2 ^ E := Nat.mul_pos (by omega) (Nat.two_pow_pos E)
    exact_mod_cast this
  rw [isPolylogOmegaSq_iff]
  refine ⟨C / Kconst ^ 2, by positivity, d + 2 * E, L N_start, fun n hn => ?_⟩
  let S := (Finset.range (n + 1)).filter fun k => L k ≤ n
  have hmemStart : N_start ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hL_ge N_start; omega), hn⟩
  have hSne : S.Nonempty := ⟨N_start, hmemStart⟩
  let N := S.max' hSne
  have hN_ge_start : N_start ≤ N := Finset.le_max' S N_start hmemStart
  have hLN_le : L N ≤ n := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hn_lt_succ : n < L (N + 1) := by
    by_contra hle
    push Not at hle
    have hmem1 : N + 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hL_ge (N + 1); omega), hle⟩
    have := Finset.le_max' S (N + 1) hmem1
    omega
  have hn_le_4L : n ≤ 4 * L N := (Nat.le_of_lt hn_lt_succ).trans (hL_step N hN_ge_start)
  have hNbig : N_big ≤ N := le_trans (le_max_left _ _) hN_ge_start
  have hN0 : N₀ ≤ N := le_trans (le_max_right _ _) hN_ge_start
  have hN2 : 2 ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hNbig
  have hN_le_n : N ≤ n := (hL_ge N).trans hLN_le
  have hspace_min : oracleSpace (mOpt N) ≤ oracleSpace n := hmOpt_min N n hLN_le hn_le_4L
  have hF_eq : F.space N = oracleSpace (mOpt N) := ite_eq_left hNbig
  have hFN := hFspace N hN0
  rw [hF_eq] at hFN
  have hlog_mono : Real.logb 2 (N : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hN_le_n)
  have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hnatlog_le : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpow : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h1 : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      exact hpow
    exact h1.trans hlog_mono
  have hn_bound : (n : ℝ) ≤ Kconst * (Real.logb 2 (n : ℝ) + 1) ^ E * (N : ℝ) := by
    have h1 : (n : ℝ) ≤ ((4 * (C_L * (Nat.log 2 N + 2) ^ E * N) : ℕ) : ℝ) := by
      exact_mod_cast hn_le_4L
    have h2 : (Nat.log 2 N + 2 : ℝ) ≤ 2 * (Real.logb 2 (n : ℝ) + 1) := by linarith
    calc (n : ℝ)
        ≤ 4 * (C_L : ℝ) * (Nat.log 2 N + 2 : ℝ) ^ E * (N : ℝ) := by
            push_cast at h1; linarith
      _ ≤ 4 * (C_L : ℝ) * (2 * (Real.logb 2 (n : ℝ) + 1)) ^ E * (N : ℝ) := by gcongr
      _ = Kconst * (Real.logb 2 (n : ℝ) + 1) ^ E * (N : ℝ) := by
            dsimp only [Kconst]; push_cast; rw [mul_pow]; ring
  have hn_sq : (n : ℝ) ^ 2 ≤ Kconst ^ 2 * (Real.logb 2 (n : ℝ) + 1) ^ (2 * E) * (N : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hn_bound 2
    calc (n : ℝ) ^ 2
        ≤ (Kconst * (Real.logb 2 (n : ℝ) + 1) ^ E * (N : ℝ)) ^ 2 := hsq
      _ = Kconst ^ 2 * (Real.logb 2 (n : ℝ) + 1) ^ (2 * E) * (N : ℝ) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm E 2]
  have hlogN1_le : Real.logb 2 (N : ℝ) + 1 ≤ Real.logb 2 (n : ℝ) + 1 := by linarith
  have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N))
  have hFN' : C * (N : ℝ) ^ 2 ≤ (oracleSpace n : ℝ) * (Real.logb 2 (n : ℝ) + 1) ^ d := by
    calc C * (N : ℝ) ^ 2
        ≤ (oracleSpace (mOpt N) : ℝ) * (Real.logb 2 (N : ℝ) + 1) ^ d := hFN
      _ ≤ (oracleSpace n : ℝ) * (Real.logb 2 (n : ℝ) + 1) ^ d := by
            refine mul_le_mul (by exact_mod_cast hspace_min)
              (pow_le_pow_left₀ (by linarith) hlogN1_le d) (by positivity) (by positivity)
  calc C / Kconst ^ 2 * (n : ℝ) ^ 2
      ≤ C / Kconst ^ 2 * (Kconst ^ 2 * (Real.logb 2 (n : ℝ) + 1) ^ (2 * E) * (N : ℝ) ^ 2) := by
          gcongr
    _ = (Real.logb 2 (n : ℝ) + 1) ^ (2 * E) * (C * (N : ℝ) ^ 2) := by
          field_simp [hKpos.ne']
    _ ≤ (Real.logb 2 (n : ℝ) + 1) ^ (2 * E) *
          ((oracleSpace n : ℝ) * (Real.logb 2 (n : ℝ) + 1) ^ d) := by gcongr
    _ = (oracleSpace n : ℝ) * (Real.logb 2 (n : ℝ) + 1) ^ (d + 2 * E) := by
          rw [pow_add]; ring

/-! ### Fixed-window reduction for Lemma 1.7 across all 3 regimes of `k ∈ [2, log₂ m]` -/

/-- Helper embedding `Fin N ↪ MixedRadixLabel d` whenever `N ≤ ∏ i, d i`. -/
noncomputable def embedFinMixedRadix {N k : ℕ} {d : Fin k → ℕ}
    (hN : N ≤ ∏ i : Fin k, d i) : Fin N ↪ MixedRadixLabel d :=
  (Fin.castLEEmb hN).trans
    ((finCongr (card_mixedRadixLabel d).symm).toEmbedding.trans
      (Fintype.equivFin (MixedRadixLabel d)).symm.toEmbedding)

/-- Helper embedding `Fin N ↪ Label2 k` whenever `N ≤ 2 ^ k`. -/
noncomputable def embedFinLabel2 {N k : ℕ} (hN : N ≤ 2 ^ k) : Fin N ↪ Label2 k :=
  (Fin.castLEEmb hN).trans
    ((finCongr (card_label2 k).symm).toEmbedding.trans
      (Fintype.equivFin (Label2 k)).symm.toEmbedding)


end Papers.arxiv_2310_12239
