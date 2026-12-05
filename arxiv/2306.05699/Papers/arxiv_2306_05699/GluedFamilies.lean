module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaser Alizadeh, Sandi Klavžar, Zohre
   Molaee, "Generalized stepwise transmission irregular graphs", arXiv:2306.05699,
   https://arxiv.org/abs/2306.05699. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05699.Basic
public import PaperLib.Combinatorics.SimpleGraph.OnePointUnion.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle

/-!
# Glued Constructions of Generalized Stepwise Transmission Irregular Graphs

This module formalizes two infinite families of generalized stepwise transmission irregular
($k$-STI) graphs from Section 4 of `arXiv:2306.05699`, all proved under standard Lean axioms:

1. **Transmission-regular graphs and one-point powers $rG(u)$**: `IsTransmissionRegular`,
   `isTransmissionRegular_cycleGraph`, exact distances and transmissions on
   `SimpleGraph.onePointUnionPower r G u`, `isKSTI_onePointUnionPower` showing $rG(u)$ is
   $((r - 1)(n - 1))$-STI for connected bipartite transmission-regular $G$, specialization to
   $rC_{2q}(u)$, and the $3$-STI cut-vertex and diameter witness $2C_4(0)$.
2. **The family $G_{n,r}$**: `gnrGraph n r` on `Fin n` and `isKSTI_gnrGraph` proving $(r - 1)$-STI
   for $n \ge 5$, $2 \le r \le n - 1$, and $n \equiv r - 1 \pmod{2}$.

## Main declarations

* `IsTransmissionRegular`, `isTransmissionRegular_def`, `isTransmissionRegular_cycleGraph`
* `dist_onePointUnionPower_mk_same`, `dist_onePointUnionPower_mk_ne`,
  `transmission_onePointUnionPower_mk`, `isKSTI_onePointUnionPower`,
  `isKSTI_onePointUnionPower_cycleGraph`, `isKSTI_two_cycleGraph_four`,
  `two_cycleGraph_four_card_and_diam`
* `gnrGraph`, `gnrGraph_adj`, `instDecidableRelGnrGraphAdj`, `isKSTI_gnrGraph`

## Source correspondence

* Section 4, Proposition 4.1, Figure 2, and the $2C_4(0)$ remarks in Sections 2–3:
  `isKSTI_onePointUnionPower`, `isKSTI_onePointUnionPower_cycleGraph`,
  `isKSTI_two_cycleGraph_four`, `two_cycleGraph_four_card_and_diam`.
* Section 4, Figure 5 and Proposition 4.4: `gnrGraph` and `isKSTI_gnrGraph`
  (with index bound `r ≤ n - 1` so `v_{n-r}` is a vertex).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Theorem 2.1(i)).
-/

public section

namespace Papers.arxiv_2306_05699

open SimpleGraph Finset

/-! ### 1. Transmission-Regular Graphs -/

section TransmissionRegular

/-- A finite simple graph `G` is *transmission regular* if all vertices have equal
transmission. -/
def IsTransmissionRegular {V : Type*} (G : SimpleGraph V) [Fintype V] : Prop :=
  ∀ u v : V, G.transmission u = G.transmission v

/-- Definitional unfolding of `IsTransmissionRegular`. -/
theorem isTransmissionRegular_def {V : Type*} (G : SimpleGraph V) [Fintype V] :
    IsTransmissionRegular G ↔ ∀ u v : V, G.transmission u = G.transmission v :=
  Iff.rfl

/-- Every cycle graph `cycleGraph n` is transmission regular. -/
theorem isTransmissionRegular_cycleGraph (n : ℕ) : IsTransmissionRegular (cycleGraph n) := by
  intro u v
  match n with
  | 0 => exact u.elim0
  | m + 1 =>
    let k : Fin (m + 1) := v - u
    let φ : cycleGraph (m + 1) ≃g cycleGraph (m + 1) :=
      { toFun := (· + k)
        invFun := (· - k)
        left_inv := (add_sub_cancel_right · k)
        right_inv := (sub_add_cancel · k)
        map_rel_iff' := fun {a b} ↦ by
          change (cycleGraph (m + 1)).Adj (a + k) (b + k) ↔ (cycleGraph (m + 1)).Adj a b
          simp only [cycleGraph_adj', add_sub_add_right_eq_sub] }
    simpa [φ, k] using ((cycleGraph (m + 1)).transmission_map_aut φ u).symm

end TransmissionRegular

/-! ### 2. One-Point Powers $rG(u)$ and $rC_{2q}(u)$ -/

section OnePointUnionPower

private def onePointUnionPowerProj {V : Type*} (G : SimpleGraph V) (u : V) (r : ℕ) :
    onePointUnionPower r G u →g G where
  toFun := Quotient.lift (fun p : Σ _ : Fin r, V ↦ p.2) fun ⟨i, a⟩ ⟨j, b⟩ h ↦ by
    change (onePointUnionSetoid (fun _ : Fin r ↦ u)).r ⟨i, a⟩ ⟨j, b⟩ at h
    rw [onePointUnionSetoid_r_mk] at h
    rcases h with ⟨rfl, he⟩ | ⟨rfl, rfl⟩ <;> [exact eq_of_heq he; rfl]
  map_rel' {x y} hxy := by
    rw [onePointUnion_adj_iff] at hxy
    rcases hxy with ⟨i, a, b, ha, hb, hadj⟩
    subst ha hb; simpa only [onePointUnionMk_def, Quotient.lift_mk] using hadj

private lemma onePointUnionPowerProj_mk {V : Type*} (G : SimpleGraph V) (u : V) {r : ℕ}
    (i : Fin r) (v : V) :
    onePointUnionPowerProj G u r (onePointUnionMk (fun _ : Fin r ↦ u) i v) = v := by
  rw [onePointUnionMk_def]; rfl

private lemma reachable_onePointUnionPower_mk {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {r : ℕ} (u : V) (i j : Fin r) (a b : V) :
    (onePointUnionPower r G u).Reachable
      (onePointUnionMk (fun _ : Fin r ↦ u) i a)
      (onePointUnionMk (fun _ : Fin r ↦ u) j b) := by
  have h1 : (onePointUnionPower r G u).Reachable
      (onePointUnionMk _ i a) (onePointUnionMk _ i u) :=
    (hconn a u).map (onePointUnionEmb (fun _ : Fin r ↦ G) (fun _ ↦ u) i).toHom
  have h2 : (onePointUnionPower r G u).Reachable
      (onePointUnionMk _ j u) (onePointUnionMk _ j b) :=
    (hconn u b).map (onePointUnionEmb (fun _ : Fin r ↦ G) (fun _ ↦ u) j).toHom
  rw [onePointUnionMk_center_eq (fun _ : Fin r ↦ u) i j] at h1
  exact h1.trans h2

private lemma connected_onePointUnionPower {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {r : ℕ} (hr : 1 ≤ r) (u : V) :
    (onePointUnionPower r G u).Connected := by
  have : Nonempty (OnePointUnionVertex (fun _ : Fin r ↦ u)) := ⟨onePointUnionMk _ ⟨0, by omega⟩ u⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨i, a, rfl⟩ := exists_onePointUnionMk _ x
  obtain ⟨j, b, rfl⟩ := exists_onePointUnionMk _ y
  exact reachable_onePointUnionPower_mk hconn u i j a b

/-- Within each component copy of `onePointUnionPower r G u`, shortest-path distances agree with
distances in `G`. -/
theorem dist_onePointUnionPower_mk_same {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {r : ℕ} (u : V) (i : Fin r) (a b : V) :
    (onePointUnionPower r G u).dist
      (onePointUnionMk (fun _ : Fin r ↦ u) i a)
      (onePointUnionMk (fun _ : Fin r ↦ u) i b) = G.dist a b := by
  refine le_antisymm
    ((onePointUnionEmb (fun _ : Fin r ↦ G) (fun _ : Fin r ↦ u) i).toHom.dist_le (hconn a b)) ?_
  have hproj :=
    (onePointUnionPowerProj G u r).dist_le (reachable_onePointUnionPower_mk hconn u i i a b)
  rwa [onePointUnionPowerProj_mk, onePointUnionPowerProj_mk] at hproj

private lemma walk_onePointUnionPower_avoid_center {V : Type*} {G : SimpleGraph V}
    {r : ℕ} [Nonempty (Fin r)] (u : V) :
    ∀ {v w : OnePointUnionVertex (fun _ : Fin r ↦ u)}
      (p : (onePointUnionPower r G u).Walk v w),
      onePointUnionCenter (fun _ : Fin r ↦ u) ∉ p.support →
      ∀ (i : Fin r) (a : V), a ≠ u → v = onePointUnionMk _ i a →
      ∃ b : V, b ≠ u ∧ w = onePointUnionMk _ i b
  | _, _, .nil, _, i, a, ha, hv => ⟨a, ha, hv⟩
  | _, _, .cons (v := z) hadj q, hnsupp, i, a, ha, hv => by
    subst hv
    have hqnsupp : onePointUnionCenter (fun _ : Fin r ↦ u) ∉ q.support :=
      fun hm ↦ hnsupp (List.mem_cons_of_mem _ hm)
    have hzne : z ≠ onePointUnionCenter (fun _ : Fin r ↦ u) :=
      fun heq ↦ hnsupp (List.mem_cons_of_mem _ (heq ▸ q.start_mem_support))
    have hzmem : z ∈ (onePointUnionPower r G u).neighborSet (onePointUnionMk _ i a) := hadj
    rw [neighborSet_onePointUnionMk_ne _ _ ha] at hzmem
    obtain ⟨c, _, hc⟩ := hzmem
    refine walk_onePointUnionPower_avoid_center u q hqnsupp i c (fun hcu ↦ hzne ?_) hc.symm
    rw [← hc, hcu, onePointUnionMk_eq_onePointUnionCenter]

private lemma mem_support_of_walk_onePointUnionPower_ne {V : Type*} {G : SimpleGraph V}
    {r : ℕ} [Nonempty (Fin r)] (u : V) {i j : Fin r} (hij : i ≠ j) {a b : V}
    (ha : a ≠ u) (hb : b ≠ u)
    (p : (onePointUnionPower r G u).Walk
      (onePointUnionMk (fun _ : Fin r ↦ u) i a)
      (onePointUnionMk (fun _ : Fin r ↦ u) j b)) :
    onePointUnionCenter (fun _ : Fin r ↦ u) ∈ p.support := by
  by_contra hnsupp
  obtain ⟨c, _, hceq⟩ := walk_onePointUnionPower_avoid_center u p hnsupp i a ha rfl
  rw [onePointUnionMk_eq_of_ne_iff _ hij.symm] at hceq
  exact hb hceq.1

/-- Between distinct component copies `i ≠ j` of `onePointUnionPower r G u`, the shortest-path
distance passes through the glued basepoint `u`. -/
theorem dist_onePointUnionPower_mk_ne {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {r : ℕ} (u : V) {i j : Fin r} (hij : i ≠ j) (a b : V) :
    (onePointUnionPower r G u).dist
      (onePointUnionMk (fun _ : Fin r ↦ u) i a)
      (onePointUnionMk (fun _ : Fin r ↦ u) j b) = G.dist a u + G.dist u b := by
  classical
  have : Nonempty (Fin r) := ⟨i⟩
  have hle : (onePointUnionPower r G u).dist (onePointUnionMk _ i a) (onePointUnionMk _ j b) ≤
      G.dist a u + G.dist u b := by
    have htri := (reachable_onePointUnionPower_mk hconn u i i a u).dist_triangle_left
      (onePointUnionMk _ j b)
    rwa [dist_onePointUnionPower_mk_same hconn u i a u, onePointUnionMk_center_eq _ i j,
      dist_onePointUnionPower_mk_same hconn u j u b] at htri
  have hge : G.dist a u + G.dist u b ≤
      (onePointUnionPower r G u).dist (onePointUnionMk _ i a) (onePointUnionMk _ j b) := by
    by_cases ha : a = u
    · rw [ha, SimpleGraph.dist_self, zero_add, onePointUnionMk_center_eq _ i j,
        dist_onePointUnionPower_mk_same hconn u j u b]
    by_cases hb : b = u
    · rw [hb, SimpleGraph.dist_self, add_zero, onePointUnionMk_center_eq _ j i,
        dist_onePointUnionPower_mk_same hconn u i a u]
    obtain ⟨p, hp⟩ := (reachable_onePointUnionPower_mk hconn u i j a b).exists_walk_length_eq_dist
    have hmem := mem_support_of_walk_onePointUnionPower_ne u hij ha hb p
    have hspec : (p.takeUntil _ hmem).length + (p.dropUntil _ hmem).length = p.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have h1 : G.dist a u ≤ (p.takeUntil _ hmem).length := by
      rw [← dist_onePointUnionPower_mk_same hconn u i a u, onePointUnionMk_eq_onePointUnionCenter]
      exact dist_le (p.takeUntil _ hmem)
    have h2 : G.dist u b ≤ (p.dropUntil _ hmem).length := by
      rw [← dist_onePointUnionPower_mk_same hconn u j u b, onePointUnionMk_eq_onePointUnionCenter]
      exact dist_le (p.dropUntil _ hmem)
    omega
  exact le_antisymm hle hge

private lemma sum_ne_add_apply {V : Type*} [Fintype V] (u : V) (f : V → ℕ)
    [DecidablePred fun w : V ↦ w = u] :
    f u + ∑ w : {w : V // w ≠ u}, f w.1 = ∑ w : V, f w := by
  have h1 : ∑ w : V, f w =
      ∑ w : {w : V // w = u} ⊕ {w : V // w ≠ u}, Sum.elim (fun x ↦ f x.1) (fun x ↦ f x.1) w :=
    (Fintype.sum_equiv (Equiv.sumCompl (fun w : V ↦ w = u)) _ _
      fun | .inl _ | .inr _ => rfl).symm
  have hu : ∑ x : {w : V // w = u}, f x.1 = f u := by
    have : Unique {w : V // w = u} := ⟨⟨⟨u, rfl⟩⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
    rw [Fintype.sum_unique]; exact congrArg f (default : {w : V // w = u}).2
  rw [h1, Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, hu]

private lemma card_subtype_ne {V : Type*} [Fintype V] (u : V)
    [DecidablePred fun w : V ↦ w = u] :
    Fintype.card {w : V // w ≠ u} = Fintype.card V - 1 := by
  have h := sum_ne_add_apply u (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h; omega

/-- Exact vertex transmission formula for `onePointUnionPower r G u` when `G` is finite and
connected. -/
theorem transmission_onePointUnionPower_mk {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {r : ℕ} (u : V) (i : Fin r) (v : V)
    [Fintype (OnePointUnionVertex (fun _ : Fin r ↦ u))] :
    (onePointUnionPower r G u).transmission (onePointUnionMk (fun _ : Fin r ↦ u) i v) =
      G.transmission v + (r - 1) * G.transmission u +
        (r - 1) * (Fintype.card V - 1) * G.dist u v := by
  have : Nonempty (Fin r) := ⟨i⟩
  classical
  rw [transmission_def]
  let x := fun _ : Fin r ↦ u
  have hsum : ∑ y : OnePointUnionVertex x,
      (onePointUnionPower r G u).dist (onePointUnionMk x i v) y =
      (onePointUnionPower r G u).dist (onePointUnionMk x i v) (onePointUnionCenter x) +
        ∑ j : Fin r, ∑ w : {w : V // w ≠ u},
          (onePointUnionPower r G u).dist (onePointUnionMk x i v) (onePointUnionMk x j w.1) := by
    rw [← Fintype.sum_equiv (onePointUnionVertexEquiv x).symm _ _ (fun _ ↦ rfl),
      Fintype.sum_option, onePointUnionVertexEquiv_symm_none]
    simp_rw [onePointUnionVertexEquiv_symm_some]; rw [Fintype.sum_sigma]
  rw [hsum, ← onePointUnionMk_eq_onePointUnionCenter x i,
    dist_onePointUnionPower_mk_same hconn u i v u,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hsame : G.dist v u + ∑ w : {w : V // w ≠ u},
      (onePointUnionPower r G u).dist (onePointUnionMk x i v) (onePointUnionMk x i w.1) =
      G.transmission v := by
    have hcongr : ∑ w : {w : V // w ≠ u},
        (onePointUnionPower r G u).dist (onePointUnionMk x i v) (onePointUnionMk x i w.1) =
        ∑ w : {w : V // w ≠ u}, G.dist v w.1 :=
      Finset.sum_congr rfl fun w _ ↦ dist_onePointUnionPower_mk_same hconn u i v w.1
    rw [hcongr, sum_ne_add_apply u (G.dist v), ← transmission_def]
  have hother : ∀ j ∈ Finset.univ.erase i,
      ∑ w : {w : V // w ≠ u},
        (onePointUnionPower r G u).dist (onePointUnionMk x i v) (onePointUnionMk x j w.1) =
        G.transmission u + (Fintype.card V - 1) * G.dist u v := fun j hj ↦ by
    have hcongr : ∑ w : {w : V // w ≠ u},
        (onePointUnionPower r G u).dist (onePointUnionMk x i v) (onePointUnionMk x j w.1) =
        ∑ w : {w : V // w ≠ u}, (G.dist u v + G.dist u w.1) :=
      Finset.sum_congr rfl fun w _ ↦ by
        rw [dist_onePointUnionPower_mk_ne hconn u (Finset.mem_erase.mp hj).1.symm v w.1,
          G.dist_comm (u := v) (v := u)]
    have htu : ∑ w : {w : V // w ≠ u}, G.dist u w.1 = G.transmission u := by
      have h0 := sum_ne_add_apply u (G.dist u)
      rwa [G.dist_self, zero_add, ← transmission_def] at h0
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_subtype_ne u, htu, add_comm]
  rw [Finset.sum_congr rfl hother, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← add_assoc, hsame]
  ring

/-- For a connected bipartite transmission-regular graph `G` of order `n ≥ 2` and any `u : V`,
`r ≥ 2`, the one-point power `onePointUnionPower r G u` is `((r - 1) * (n - 1))`-STI. -/
theorem isKSTI_onePointUnionPower {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite)
    (hreg : IsTransmissionRegular G) (u : V) {r : ℕ} (hr : 2 ≤ r)
    [Fintype (OnePointUnionVertex (fun _ : Fin r ↦ u))] :
    IsKSTI (onePointUnionPower r G u) ((r - 1) * (Fintype.card V - 1)) := by
  have hntQ : Nontrivial (OnePointUnionVertex (fun _ : Fin r ↦ u)) := by
    obtain ⟨a, ha⟩ := exists_ne u
    exact ⟨⟨onePointUnionMk _ ⟨0, by omega⟩ a, onePointUnionMk _ ⟨0, by omega⟩ u,
      fun heq ↦ ha (onePointUnionMk_injective _ _ heq)⟩⟩
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  refine ⟨connected_onePointUnionPower hconn (by omega) u, hntQ,
    Nat.mul_pos (by omega) (by omega), fun x y hadj ↦ ?_⟩
  rw [onePointUnion_adj_iff] at hadj
  rcases hadj with ⟨i, a, b, rfl, rfl, hab⟩
  rw [transmissionImbalance_def, transmission_onePointUnionPower_mk hconn u i a,
    transmission_onePointUnionPower_mk hconn u i b, hreg a b]
  have hdiff1 : G.dist u a ≤ G.dist u b + 1 :=
    (hconn.dist_triangle).trans_eq (by rw [dist_eq_one_iff_adj.mpr hab.symm])
  have hdiff2 : G.dist u b ≤ G.dist u a + 1 :=
    (hconn.dist_triangle).trans_eq (by rw [dist_eq_one_iff_adj.mpr hab])
  have hne : G.dist u a ≠ G.dist u b := fun heq ↦ by
    have hmem : u ∈ G.equidistantSet a b := hconn.mem_equidistantSet_iff.mpr heq
    rwa [hconn.equidistantSet_eq_empty_of_isBipartite_of_adj hbip hab] at hmem
  have hdist1 : Nat.dist (G.dist u a) (G.dist u b) = 1 := by rw [Nat.dist]; omega
  rw [Nat.dist_add_add_left, Nat.dist_mul_left, hdist1, mul_one]

/-- Specialization of one-point powers to even cycles: for `q ≥ 2`, `r ≥ 2`, and
`u : Fin (2 * q)`, `onePointUnionPower r (cycleGraph (2 * q)) u` is
`((r - 1) * (2 * q - 1))`-STI. -/
theorem isKSTI_onePointUnionPower_cycleGraph {q r : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r)
    (u : Fin (2 * q)) [Fintype (OnePointUnionVertex (fun _ : Fin r ↦ u))] :
    IsKSTI (onePointUnionPower r (cycleGraph (2 * q)) u) ((r - 1) * (2 * q - 1)) := by
  have hnt : Nontrivial (Fin (2 * q)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨m, hm⟩ : ∃ m, 2 * q = m + 1 := ⟨2 * q - 1, by omega⟩
  have hconn : (cycleGraph (2 * q)).Connected := hm ▸ connected_cycleGraph_add_one
  have h := isKSTI_onePointUnionPower hconn (isBipartite_cycleGraph_even q)
    (isTransmissionRegular_cycleGraph (2 * q)) u hr
  rwa [Fintype.card_fin] at h

/-- Concrete $3$-STI graph with a cut vertex obtained by identifying a vertex across two copies of
`cycleGraph 4`. -/
theorem isKSTI_two_cycleGraph_four :
    ∃ (inst : Fintype (OnePointUnionVertex (fun _ : Fin 2 ↦ (0 : Fin 4)))),
      @IsKSTI _ (onePointUnionPower 2 (cycleGraph 4) (0 : Fin 4)) inst 3 ∧
        (onePointUnionPower 2 (cycleGraph 4) (0 : Fin 4)).IsCutVertex
          (onePointUnionCenter (fun _ : Fin 2 ↦ (0 : Fin 4))) := by
  let : Fintype (OnePointUnionVertex (fun _ : Fin 2 ↦ (0 : Fin 4))) :=
    Fintype.ofEquiv _ (onePointUnionVertexEquiv _).symm
  refine ⟨inferInstance, ?_, ?_⟩
  · simpa using isKSTI_onePointUnionPower_cycleGraph (q := 2) (r := 2) (by omega) (by omega) 0
  · rw [isCutVertex_iff_exists_forall_walk_mem_support]
    exact ⟨onePointUnionMk _ 0 1, onePointUnionMk _ 1 1, by simp, by simp,
      reachable_onePointUnionPower_mk (connected_cycleGraph_add_one (n := 3)) 0 0 1 1 1,
      fun p ↦ mem_support_of_walk_onePointUnionPower_ne (0 : Fin 4) (by decide) (by decide)
        (by decide) p⟩

/-- The $3$-STI graph $2C_4(0)$ has order $7$ and diameter $4$, attaining the upper bound
`(n + k) / 2 - 1` at `k = 3`. -/
theorem two_cycleGraph_four_card_and_diam :
    ∃ (inst : Fintype (OnePointUnionVertex (fun _ : Fin 2 ↦ (0 : Fin 4)))),
      @Fintype.card _ inst = 7 ∧
        (onePointUnionPower 2 (cycleGraph 4) (0 : Fin 4)).diam = 4 := by
  let : Fintype (OnePointUnionVertex (fun _ : Fin 2 ↦ (0 : Fin 4))) :=
    Fintype.ofEquiv _ (onePointUnionVertexEquiv _).symm
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Fintype.card_congr (onePointUnionVertexEquiv _)]
    simp only [Fintype.card_option, Fintype.card_sigma]
    have hsub : Fintype.card {v : Fin 4 // v ≠ 0} = 3 := by
      have h := card_subtype_ne (0 : Fin 4)
      rw [Fintype.card_fin] at h
      exact h
    simp [hsub, Finset.sum_const, smul_eq_mul]
  · have hconnC : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
    have hconnG : (onePointUnionPower 2 (cycleGraph 4) (0 : Fin 4)).Connected :=
      connected_onePointUnionPower hconnC (by omega) 0
    have hdist0_le : ∀ a : Fin 4, (cycleGraph 4).dist 0 a ≤ 2 := fun a ↦ by
      match a with
      | 0 => simp
      | 1 =>
        exact (SimpleGraph.dist_le
          (Walk.cons (by rw [cycleGraph_adj']; decide : (cycleGraph 4).Adj 0 1) .nil)).trans
          (by decide)
      | 2 =>
        exact SimpleGraph.dist_le
          (Walk.cons (by rw [cycleGraph_adj']; decide : (cycleGraph 4).Adj 0 1)
            (Walk.cons (by rw [cycleGraph_adj']; decide : (cycleGraph 4).Adj 1 2) .nil))
      | 3 =>
        exact (SimpleGraph.dist_le
          (Walk.cons (by rw [cycleGraph_adj']; decide : (cycleGraph 4).Adj 0 3) .nil)).trans
          (by decide)
    have hdist02 : (cycleGraph 4).dist 0 2 = 2 := by
      have hle := hdist0_le 2
      have hgt : 1 < (cycleGraph 4).dist 0 2 :=
        hconnC.one_lt_dist_of_ne_of_not_adj (by decide) (by rw [cycleGraph_adj']; decide)
      omega
    have hge : 4 ≤ (onePointUnionPower 2 (cycleGraph 4) (0 : Fin 4)).diam := by
      calc 4 = (onePointUnionPower 2 (cycleGraph 4) (0 : Fin 4)).dist
              (onePointUnionMk _ 0 (2 : Fin 4)) (onePointUnionMk _ 1 (2 : Fin 4)) := by
            rw [dist_onePointUnionPower_mk_ne hconnC 0 (by decide : (0 : Fin 2) ≠ 1) 2 2,
              SimpleGraph.dist_comm (G := cycleGraph 4), hdist02]
        _ ≤ (onePointUnionPower 2 (cycleGraph 4) (0 : Fin 4)).diam :=
            SimpleGraph.dist_le_diam
              ((onePointUnionPower 2 (cycleGraph 4) (0 : Fin 4)).connected_iff_ediam_ne_top.mp
                hconnG)
    have hle : (onePointUnionPower 2 (cycleGraph 4) (0 : Fin 4)).diam ≤ 4 := by
      have : Nonempty (OnePointUnionVertex (fun _ : Fin 2 ↦ (0 : Fin 4))) := hconnG.nonempty
      obtain ⟨x, y, hxy⟩ := (onePointUnionPower 2 (cycleGraph 4) (0 : Fin 4)).exists_dist_eq_diam
      rw [← hxy]
      obtain ⟨i, a, rfl⟩ := exists_onePointUnionMk _ x
      obtain ⟨j, b, rfl⟩ := exists_onePointUnionMk _ y
      by_cases hij : i = j
      · subst hij
        rw [dist_onePointUnionPower_mk_same hconnC 0 i a b]
        have htri : (cycleGraph 4).dist a b ≤ (cycleGraph 4).dist a 0 + (cycleGraph 4).dist 0 b :=
          hconnC.dist_triangle
        have ha := hdist0_le a
        have hb := hdist0_le b
        rw [SimpleGraph.dist_comm] at ha
        omega
      · rw [dist_onePointUnionPower_mk_ne hconnC 0 hij a b]
        have ha := hdist0_le a
        have hb := hdist0_le b
        rw [SimpleGraph.dist_comm] at ha
        omega
    omega

end OnePointUnionPower

/-! ### 3. The Family $G_{n, r}$ -/

section GnrGraph

/-- The graph $G_{n,r}$ on `Fin n` (0-indexed): a path $0 - 1 - \dots - (n - r - 1)$ whose two
endpoints $0$ and $n - r - 1$ are each joined to all vertices $j \ge n - r$. -/
def gnrGraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧
    ((u.val < n - r ∧ v.val < n - r ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
     ((u.val = 0 ∨ u.val = n - r - 1) ∧ n - r ≤ v.val) ∨
     ((v.val = 0 ∨ v.val = n - r - 1) ∧ n - r ≤ u.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨hu, hv, hs⟩ | h | h
    exacts [Or.inl ⟨hv, hu, hs.symm⟩, Or.inr (Or.inr h), Or.inr (Or.inl h)]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Explicit adjacency characterization of `gnrGraph n r`. -/
@[simp]
theorem gnrGraph_adj {n r : ℕ} {u v : Fin n} :
    (gnrGraph n r).Adj u v ↔ u ≠ v ∧
      ((u.val < n - r ∧ v.val < n - r ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
       ((u.val = 0 ∨ u.val = n - r - 1) ∧ n - r ≤ v.val) ∨
       ((v.val = 0 ∨ v.val = n - r - 1) ∧ n - r ≤ u.val)) :=
  Iff.rfl

/-- Decidable adjacency for `gnrGraph`. -/
instance instDecidableRelGnrGraphAdj (n r : ℕ) : DecidableRel (gnrGraph n r).Adj :=
  fun _ _ ↦ decidable_of_iff' _ gnrGraph_adj

private lemma isKSTI_gnrGraph_of_eq_sub_one {n : ℕ} (hn : 5 ≤ n) :
    IsKSTI (gnrGraph n (n - 1)) ((n - 1) - 1) := by
  let e : gnrGraph n (n - 1) ≃g completeBipartiteGraph (Fin (n - 1)) (Fin 1) :=
    { toFun := fun i ↦ if hi : i.val = 0 then .inr 0 else .inl ⟨i.val - 1, by omega⟩
      invFun := fun | .inl j => ⟨j.val + 1, by omega⟩ | .inr _ => ⟨0, by omega⟩
      left_inv := fun i ↦ by
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte]; exact Fin.ext hi.symm
        · simp only [hi, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      right_inv := fun | .inl _ => by simp | .inr k => by simp [Fin.eq_zero k]
      map_rel_iff' := fun {u v} ↦ by
        change (completeBipartiteGraph (Fin (n - 1)) (Fin 1)).Adj
          (if hi : u.val = 0 then .inr 0 else .inl ⟨u.val - 1, by omega⟩)
          (if hv : v.val = 0 then .inr 0 else .inl ⟨v.val - 1, by omega⟩) ↔
          (gnrGraph n (n - 1)).Adj u v
        have hs : n - (n - 1) = 1 := by omega
        by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0
        · have heq : u = v := Fin.ext (hu.trans hv.symm); subst heq; simp
        · simp only [hu, hv, ↓reduceDIte, completeBipartiteGraph_adj, gnrGraph_adj, hs]
          exact ⟨fun _ ↦ ⟨fun h ↦ hv (congrArg Fin.val h ▸ hu),
            Or.inr (Or.inl ⟨Or.inl trivial, by omega⟩)⟩, fun _ ↦ Or.inr ⟨rfl, rfl⟩⟩
        · simp only [hu, hv, ↓reduceDIte, completeBipartiteGraph_adj, gnrGraph_adj, hs]
          exact ⟨fun _ ↦ ⟨fun h ↦ hu (congrArg Fin.val h ▸ hv),
            Or.inr (Or.inr ⟨Or.inl trivial, by omega⟩)⟩, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩
        · simp only [hu, hv, ↓reduceDIte, completeBipartiteGraph_adj]
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
          · rw [gnrGraph_adj, hs]
            rintro ⟨_, ⟨hu1, hv1, _⟩ | ⟨hu0, _⟩ | ⟨hv0, _⟩⟩
            · omega
            · rcases hu0 with h | h <;> omega
            · rcases hv0 with h | h <;> omega }
  have hk := isKSTI_completeBipartiteGraph (p := n - 1) (q := 1) (by omega) (by omega)
  exact (Iso.isKSTI_iff e (n - 1 - 1)).mpr hk

private lemma cycleGraph_adj_of_val_add_one {m : ℕ} {a b : Fin m}
    (h : a.val + 1 = b.val) : (cycleGraph m).Adj a b := by
  rw [cycleGraph_adj']; right
  rw [Fin.sub_val_of_le (show a ≤ b from Nat.le_of_lt (by omega))]; omega

private lemma cycleGraph_adj_zero_last {m : ℕ} (hm : 2 ≤ m) :
    (cycleGraph m).Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩ := by
  rw [cycleGraph_adj']; left
  have hlt : (⟨0, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ := by change 0 < m - 1; omega
  rw [Fin.coe_sub_iff_lt.mpr hlt]; dsimp; omega

private def gnrProj (n r : ℕ) (x : Fin n) : Fin (n - r + 1) :=
  if hx : x.val < n - r then ⟨x.val, by omega⟩ else ⟨n - r, Nat.lt_succ_self _⟩

private lemma gnrProj_lt {n r : ℕ} {x : Fin n} (hx : x.val < n - r) :
    gnrProj n r x = ⟨x.val, by omega⟩ := by simp [gnrProj, hx]

private lemma gnrProj_ge {n r : ℕ} {x : Fin n} (hx : n - r ≤ x.val) :
    gnrProj n r x = ⟨n - r, Nat.lt_succ_self _⟩ := by simp [gnrProj, Nat.not_lt_of_ge hx]

private def gnrProjHom (n r : ℕ) (hs : 3 ≤ n - r) :
    gnrGraph n r →g cycleGraph (n - r + 1) where
  toFun := gnrProj n r
  map_rel' {u v} hadj := by
    have hstep_aux : ∀ {a b : Fin n},
        (a.val = 0 ∨ a.val = n - r - 1) → n - r ≤ b.val →
        (cycleGraph (n - r + 1)).Adj (gnrProj n r a) (gnrProj n r b) := by
      intro a b ha hb; rw [gnrProj_ge hb, gnrProj_lt (by omega)]
      rcases ha with ha0 | has
      · convert cycleGraph_adj_zero_last (m := n - r + 1) (by omega) using 1 <;>
          exact Fin.ext (by simp [ha0])
      · exact cycleGraph_adj_of_val_add_one (by dsimp; omega)
    rw [gnrGraph_adj] at hadj
    rcases hadj with ⟨_, ⟨hu, hv, hstep⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · rw [gnrProj_lt hu, gnrProj_lt hv]
      rcases hstep with hstep | hstep
      exacts [cycleGraph_adj_of_val_add_one hstep, (cycleGraph_adj_of_val_add_one
        (m := n - r + 1) (a := ⟨v.val, by omega⟩) (b := ⟨u.val, by omega⟩) hstep).symm]
    · exact hstep_aux hu hv
    · exact (hstep_aux hv hu).symm

private lemma gnrSliceEmb_adj_aux {n r : ℕ} (hs : 3 ≤ n - r)
    {t₀ : Fin n} (ht₀ : n - r ≤ t₀.val) {k₁ k₂ : Fin (n - r + 1)}
    (hk1 : k₁.val < n - r) (hk2 : ¬ k₂.val < n - r) :
    (gnrGraph n r).Adj ⟨k₁.val, by omega⟩ t₀ ↔ (cycleGraph (n - r + 1)).Adj k₁ k₂ := by
  have hk2eq : k₂.val = n - r := by omega
  rw [gnrGraph_adj]
  refine ⟨?_, fun hadj ↦ ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
    Or.inr (Or.inl ⟨?_, ht₀⟩)⟩⟩
  · rintro ⟨_, ⟨_, _, _⟩ | ⟨hu, _⟩ | ⟨_, hge⟩⟩
    · omega
    · rcases hu with hu0 | hus
      · convert cycleGraph_adj_zero_last (m := n - r + 1) (by omega) using 1 <;>
          exact Fin.ext (by dsimp at hu0 ⊢; omega)
      · exact cycleGraph_adj_of_val_add_one (by dsimp at hus; omega)
    · dsimp at hge; omega
  · rcases cycleGraph_adj'.mp hadj with hsub | hsub
    · left; rw [Fin.coe_sub_iff_lt.mpr (show k₁ < k₂ by change k₁.val < k₂.val; omega)] at hsub
      dsimp; omega
    · right; rw [Fin.sub_val_of_le (show k₁ ≤ k₂ by change k₁.val ≤ k₂.val; omega)] at hsub
      dsimp; omega

private def gnrSliceFun (n r : ℕ) (t₀ : Fin n) (k : Fin (n - r + 1)) : Fin n :=
  if hk : k.val < n - r then ⟨k.val, by have := t₀.isLt; omega⟩ else t₀

private lemma gnrSliceFun_lt {n r : ℕ} (t₀ : Fin n) {k : Fin (n - r + 1)} (hk : k.val < n - r) :
    gnrSliceFun n r t₀ k = ⟨k.val, by have := t₀.isLt; omega⟩ := by simp [gnrSliceFun, hk]

private lemma gnrSliceFun_ge {n r : ℕ} (t₀ : Fin n) {k : Fin (n - r + 1)} (hk : ¬ k.val < n - r) :
    gnrSliceFun n r t₀ k = t₀ := by simp [gnrSliceFun, hk]

private def gnrSliceEmb {n r : ℕ} (hs : 3 ≤ n - r) (t₀ : Fin n) (ht₀ : n - r ≤ t₀.val) :
    cycleGraph (n - r + 1) ↪g gnrGraph n r where
  toFun := gnrSliceFun n r t₀
  inj' k₁ k₂ h := by
    by_cases h1 : k₁.val < n - r <;> by_cases h2 : k₂.val < n - r
    · rw [gnrSliceFun_lt t₀ h1, gnrSliceFun_lt t₀ h2] at h
      have := congrArg Fin.val h; exact Fin.ext this
    · rw [gnrSliceFun_lt t₀ h1, gnrSliceFun_ge t₀ h2] at h
      have := congrArg Fin.val h; dsimp at this; omega
    · rw [gnrSliceFun_ge t₀ h1, gnrSliceFun_lt t₀ h2] at h
      have := congrArg Fin.val h; dsimp at this; omega
    · exact Fin.ext (by omega)
  map_rel_iff' {k₁ k₂} := by
    change (gnrGraph n r).Adj (gnrSliceFun n r t₀ k₁) (gnrSliceFun n r t₀ k₂) ↔
      (cycleGraph (n - r + 1)).Adj k₁ k₂
    by_cases h1 : k₁.val < n - r <;> by_cases h2 : k₂.val < n - r
    · rw [gnrSliceFun_lt t₀ h1, gnrSliceFun_lt t₀ h2, gnrGraph_adj]
      refine ⟨?_, fun hadj ↦ ⟨fun h ↦ hadj.ne (by have := congrArg Fin.val h; exact Fin.ext this),
        Or.inl ⟨h1, h2, ?_⟩⟩⟩
      · rintro ⟨_, ⟨_, _, hstep⟩ | ⟨_, hge⟩ | ⟨_, hge⟩⟩
        · rcases hstep with hstep | hstep
          · exact cycleGraph_adj_of_val_add_one hstep
          · exact (cycleGraph_adj_of_val_add_one (a := k₂) (b := k₁) hstep).symm
        · dsimp at hge; omega
        · dsimp at hge; omega
      · have hk1 := k₁.isLt; have hk2 := k₂.isLt
        rcases cycleGraph_adj'.mp hadj with hsub | hsub
        · right; rcases le_or_gt k₂ k₁ with hle | hlt
          · rw [Fin.sub_val_of_le hle] at hsub; dsimp; omega
          · rw [Fin.coe_sub_iff_lt.mpr hlt] at hsub; dsimp; omega
        · left; rcases le_or_gt k₁ k₂ with hle | hlt
          · rw [Fin.sub_val_of_le hle] at hsub; dsimp; omega
          · rw [Fin.coe_sub_iff_lt.mpr hlt] at hsub; dsimp; omega
    · rw [gnrSliceFun_lt t₀ h1, gnrSliceFun_ge t₀ h2]; exact gnrSliceEmb_adj_aux hs ht₀ h1 h2
    · rw [gnrSliceFun_ge t₀ h1, gnrSliceFun_lt t₀ h2, SimpleGraph.adj_comm,
        SimpleGraph.adj_comm (G := cycleGraph (n - r + 1))]
      exact gnrSliceEmb_adj_aux hs ht₀ h2 h1
    · have heq : k₁ = k₂ := Fin.ext (by omega); subst heq; simp

private lemma sliceEmb_gnrProj_of_lt {n r : ℕ} (hs : 3 ≤ n - r) (t₀ : Fin n)
    (ht₀ : n - r ≤ t₀.val) {x : Fin n} (hx : x.val < n - r) :
    (gnrSliceEmb hs t₀ ht₀).toHom (gnrProj n r x) = x := by
  change gnrSliceFun n r t₀ (gnrProj n r x) = x
  rw [gnrProj_lt hx, gnrSliceFun_lt t₀ (by dsimp; omega)]

private lemma sliceEmb_gnrProj_self {n r : ℕ} (hs : 3 ≤ n - r) {x : Fin n} (hx : n - r ≤ x.val) :
    (gnrSliceEmb hs x hx).toHom (gnrProj n r x) = x := by
  change gnrSliceFun n r x (gnrProj n r x) = x
  rw [gnrProj_ge hx, gnrSliceFun_ge x (by dsimp; omega)]

private lemma reachable_gnrGraph {n r : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ n - r) :
    (gnrGraph n r).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  let z₀ : Fin n := ⟨0, by omega⟩
  have hz : ∀ w : Fin n, (gnrGraph n r).Reachable z₀ w := fun w ↦ by
    by_cases hw : w.val < n - r
    · let t₀ : Fin n := ⟨n - r, by omega⟩
      have hrG := (connected_cycleGraph_add_one (gnrProj n r z₀) (gnrProj n r w)).map
        (gnrSliceEmb hs t₀ le_rfl).toHom
      rwa [sliceEmb_gnrProj_of_lt hs t₀ le_rfl (by dsimp [z₀]; omega),
        sliceEmb_gnrProj_of_lt hs t₀ le_rfl hw] at hrG
    · exact Adj.reachable <| gnrGraph_adj.mpr ⟨fun h ↦ by
        have := congrArg Fin.val h; simp [z₀] at this; omega,
        Or.inr (Or.inl ⟨Or.inl rfl, Nat.le_of_not_lt hw⟩)⟩
  exact (hz x).symm.trans (hz y)

private lemma dist_gnrGraph_of_lt {n r : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ n - r)
    {x y : Fin n} (hxy : x.val < n - r ∨ y.val < n - r) :
    (gnrGraph n r).dist x y = (cycleGraph (n - r + 1)).dist (gnrProj n r x) (gnrProj n r y) := by
  have hge := (gnrProjHom n r hs).dist_le (reachable_gnrGraph hr hs x y)
  have hle_left : ∀ {a b : Fin n}, a.val < n - r → (gnrGraph n r).dist a b ≤
      (cycleGraph (n - r + 1)).dist (gnrProj n r a) (gnrProj n r b) := by
    intro a b ha
    by_cases hb : b.val < n - r
    · let t₀ : Fin n := ⟨n - r, by omega⟩
      have h := (gnrSliceEmb hs t₀ le_rfl).toHom.dist_le
        (connected_cycleGraph_add_one (gnrProj n r a) (gnrProj n r b))
      rwa [sliceEmb_gnrProj_of_lt hs t₀ le_rfl ha, sliceEmb_gnrProj_of_lt hs t₀ le_rfl hb] at h
    · have hbge : n - r ≤ b.val := Nat.le_of_not_lt hb
      have h := (gnrSliceEmb hs b hbge).toHom.dist_le
        (connected_cycleGraph_add_one (gnrProj n r a) (gnrProj n r b))
      rwa [sliceEmb_gnrProj_of_lt hs b hbge ha, sliceEmb_gnrProj_self hs hbge] at h
  refine le_antisymm ?_ hge
  rcases hxy with hx | hy
  · exact hle_left hx
  · rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (G := cycleGraph (n - r + 1))]
    exact hle_left hy

private lemma dist_gnrGraph_ge_of_ne {n r : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ n - r)
    {x y : Fin n} (hx : n - r ≤ x.val) (hy : n - r ≤ y.val) (hne : x ≠ y) :
    (gnrGraph n r).dist x y = 2 := by
  have hconn := reachable_gnrGraph hr hs
  have hge := hconn.one_lt_dist_of_ne_of_not_adj hne fun h ↦ by
    rw [gnrGraph_adj] at h; rcases h with ⟨_, ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
  let z₀ : Fin n := ⟨0, by omega⟩
  have hxz : (gnrGraph n r).Adj x z₀ := gnrGraph_adj.mpr ⟨fun h ↦ by
    have := congrArg Fin.val h; simp [z₀] at this; omega, Or.inr (Or.inr ⟨Or.inl rfl, hx⟩)⟩
  have hzy : (gnrGraph n r).Adj z₀ y := gnrGraph_adj.mpr ⟨fun h ↦ by
    have := congrArg Fin.val h; simp [z₀] at this; omega, Or.inr (Or.inl ⟨Or.inl rfl, hy⟩)⟩
  have hle : (gnrGraph n r).dist x y ≤ 2 := (hconn.dist_triangle).trans_eq
    (by rw [dist_eq_one_iff_adj.mpr hxz, dist_eq_one_iff_adj.mpr hzy])
  omega

private lemma ncard_ge_gnr {n r : ℕ} (hrn : r ≤ n - 1) :
    ({w : Fin n | n - r ≤ w.val}).ncard = r := by
  let f : Fin r → Fin n := fun j ↦ ⟨j.val + (n - r), by omega⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp [f] at this; omega)
  have hf_img : f '' Set.univ = {w : Fin n | n - r ≤ w.val} := by
    ext w; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨?_, fun hw ↦ ⟨⟨w.val - (n - r), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩⟩
    rintro ⟨j, rfl⟩; dsimp [f]; omega
  rw [← hf_img, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_fin]

private lemma ncard_closerSet_cycleGraph_even_adj {k : ℕ} (hk : 4 ≤ k) (heven : k % 2 = 0)
    {x y : Fin k} (hadj : (cycleGraph k).Adj x y) :
    ((cycleGraph k).closerSet x y).ncard = k / 2 := by
  have hconn : (cycleGraph k).Connected := by
    obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩; exact ht ▸ connected_cycleGraph_add_one
  have hbip : (cycleGraph k).IsBipartite := by
    rw [show k = 2 * (k / 2) by omega]; exact isBipartite_cycleGraph_even (k / 2)
  have hsum :=
    Connected.ncard_closerSet_add_ncard_closerSet_eq_of_isBipartite_of_adj hconn hbip hadj
  have hbal : ((cycleGraph k).closerSet x y).ncard = ((cycleGraph k).closerSet y x).ncard :=
    areDistanceBalanced_iff_ncard_eq.mp (areDistanceBalanced_cycleGraph x y)
  simp only [Fintype.card_fin] at hsum; omega

private lemma ncard_closerSet_lt_slice {n r : ℕ} (hr : 2 ≤ r) (hs : 3 ≤ n - r) (a b : Fin n) :
    ({w : Fin n | w.val < n - r} ∩ (gnrGraph n r).closerSet a b).ncard =
      ({k : Fin (n - r + 1) | k.val < n - r} ∩
        (cycleGraph (n - r + 1)).closerSet (gnrProj n r a) (gnrProj n r b)).ncard := by
  have hconnG := reachable_gnrGraph hr hs
  have hconnC : (cycleGraph (n - r + 1)).Connected := connected_cycleGraph_add_one
  have hinj : Set.InjOn (gnrProj n r)
      ({w : Fin n | w.val < n - r} ∩ (gnrGraph n r).closerSet a b) := fun w₁ hw₁ w₂ hw₂ h ↦ by
    rw [gnrProj_lt hw₁.1, gnrProj_lt hw₂.1] at h; have := congrArg Fin.val h; exact Fin.ext this
  have himg : gnrProj n r '' ({w : Fin n | w.val < n - r} ∩ (gnrGraph n r).closerSet a b) =
      ({k : Fin (n - r + 1) | k.val < n - r} ∩
        (cycleGraph (n - r + 1)).closerSet (gnrProj n r a) (gnrProj n r b)) := by
    ext k; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨hklt, hkmem⟩ ↦ ⟨⟨k.val, by omega⟩, ⟨hklt, ?_⟩, gnrProj_lt hklt⟩⟩
    · rintro ⟨w, ⟨hwlt, hwmem⟩, rfl⟩
      refine ⟨by rw [gnrProj_lt hwlt]; exact hwlt, ?_⟩
      rw [hconnC.mem_closerSet_iff]
      rwa [hconnG.mem_closerSet_iff, dist_gnrGraph_of_lt hr hs (Or.inl hwlt),
        dist_gnrGraph_of_lt hr hs (Or.inl hwlt)] at hwmem
    · rw [hconnG.mem_closerSet_iff, dist_gnrGraph_of_lt hr hs (Or.inl hklt),
        dist_gnrGraph_of_lt hr hs (Or.inl hklt), gnrProj_lt hklt]
      exact hconnC.mem_closerSet_iff.mp hkmem
  rw [← himg, hinj.ncard_image]

private lemma ncard_closerSet_splitG {n r : ℕ} (p q : Fin n) :
    ((gnrGraph n r).closerSet p q).ncard =
      ({w : Fin n | w.val < n - r} ∩ (gnrGraph n r).closerSet p q).ncard +
      ({w : Fin n | n - r ≤ w.val} ∩ (gnrGraph n r).closerSet p q).ncard := by
  have hdisj : Disjoint ({w : Fin n | w.val < n - r} ∩ (gnrGraph n r).closerSet p q)
      ({w : Fin n | n - r ≤ w.val} ∩ (gnrGraph n r).closerSet p q) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Nat.not_le_of_gt h1.1 h2.1
  have hu : ({w : Fin n | w.val < n - r} ∩ (gnrGraph n r).closerSet p q) ∪
      ({w : Fin n | n - r ≤ w.val} ∩ (gnrGraph n r).closerSet p q) =
      (gnrGraph n r).closerSet p q := by
    ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.right And.right, fun h ↦ (lt_or_ge w.val (n - r)).elim
      (fun hlt ↦ Or.inl ⟨hlt, h⟩) (fun hge ↦ Or.inr ⟨hge, h⟩)⟩
  have hnc := Set.ncard_union_eq hdisj; rwa [hu] at hnc

private lemma ncard_closerSet_lt_C_eq_sub {n r : ℕ} (x y : Fin (n - r + 1)) :
    {k : Fin (n - r + 1) | k.val < n - r} ∩ (cycleGraph (n - r + 1)).closerSet x y =
      (cycleGraph (n - r + 1)).closerSet x y \ {⟨n - r, Nat.lt_succ_self _⟩} := by
  ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hlt, hm⟩ ↦ ⟨hm, fun heq ↦ ?_⟩, fun ⟨hm, hne⟩ ↦ ⟨?_, hm⟩⟩
  · have := congrArg Fin.val heq; dsimp at this; omega
  · have := k.isLt; exact lt_of_le_of_ne (by omega) fun h ↦ hne (Fin.ext h)

private lemma isKSTI_gnrGraph_of_le_sub_three {n r : ℕ} (hrn : r ≤ n - 1) (hr : 2 ≤ r)
    (hs : 3 ≤ n - r) (hodd : (n - r) % 2 = 1) :
    IsKSTI (gnrGraph n r) (r - 1) := by
  have hconnG := reachable_gnrGraph hr hs
  have hconnC : (cycleGraph (n - r + 1)).Connected := connected_cycleGraph_add_one
  have hbipC : (cycleGraph (n - r + 1)).IsBipartite := by
    rw [show n - r + 1 = 2 * ((n - r + 1) / 2) by omega]
    exact isBipartite_cycleGraph_even ((n - r + 1) / 2)
  have hbipG : (gnrGraph n r).IsBipartite := by
    obtain ⟨c⟩ := hbipC; exact ⟨c.comp (gnrProjHom n r hs)⟩
  have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine ⟨hconnG, hnt, by omega, fun u v hadj ↦ ?_⟩
  let centerC : Fin (n - r + 1) := ⟨n - r, Nat.lt_succ_self _⟩
  have hmap : ∀ {x y : Fin n}, (gnrGraph n r).Adj x y →
      (cycleGraph (n - r + 1)).Adj (gnrProj n r x) (gnrProj n r y) :=
    fun h ↦ (gnrProjHom n r hs).map_rel h
  have hcyc_card : ∀ {x y : Fin (n - r + 1)}, (cycleGraph (n - r + 1)).Adj x y →
      ((cycleGraph (n - r + 1)).closerSet x y).ncard = (n - r + 1) / 2 :=
    fun hxy ↦ ncard_closerSet_cycleGraph_even_adj (by omega) (by omega) hxy
  have h_imbal : ∀ {p q : Fin n}, (gnrGraph n r).Adj p q →
      ((gnrGraph n r).closerSet p q).ncard = (n - r + 1) / 2 + r - 1 →
      transmissionImbalance (gnrGraph n r) p q = r - 1 := by
    intro p q hpq hcard
    have hent := entringer_transmissionImbalance hconnG hbipG hpq
    have hsumG :=
      Connected.ncard_closerSet_add_ncard_closerSet_eq_of_isBipartite_of_adj hconnG hbipG hpq
    simp only [Fintype.card_fin] at hsumG; rw [hent, Nat.dist]; omega
  have hbranch : ∀ {p q : Fin n}, (gnrGraph n r).Adj p q → p.val < n - r → q.val < n - r →
      centerC ∈ (cycleGraph (n - r + 1)).closerSet (gnrProj n r p) (gnrProj n r q) →
      transmissionImbalance (gnrGraph n r) p q = r - 1 := by
    intro p q hpq hp hq hc
    have hset : {w : Fin n | n - r ≤ w.val} ∩ (gnrGraph n r).closerSet p q =
        {w : Fin n | n - r ≤ w.val} := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hw
      rw [hconnG.mem_closerSet_iff, dist_gnrGraph_of_lt hr hs (Or.inr hp),
        dist_gnrGraph_of_lt hr hs (Or.inr hq), gnrProj_ge hw]
      exact hconnC.mem_closerSet_iff.mp hc
    have hsp := Set.ncard_sdiff_singleton_add_one hc
    rw [← ncard_closerSet_lt_C_eq_sub, ← ncard_closerSet_lt_slice hr hs p q,
      hcyc_card (hmap hpq)] at hsp
    apply h_imbal hpq; rw [ncard_closerSet_splitG, hset, ncard_ge_gnr hrn]; omega
  have h_lt_ge : ∀ {a b : Fin n}, (gnrGraph n r).Adj a b → a.val < n - r → n - r ≤ b.val →
      transmissionImbalance (gnrGraph n r) a b = r - 1 := by
    intro a b hab ha hbge
    have hset : {w : Fin n | n - r ≤ w.val} ∩ (gnrGraph n r).closerSet a b =
        {w : Fin n | n - r ≤ w.val} \ {b} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hw, hm⟩ ↦ ⟨hw, fun hwb ↦ ?_⟩, fun ⟨hw, hwb⟩ ↦ ⟨hw, ?_⟩⟩
      · subst hwb; exact right_notMem_closerSet hm
      · rw [hconnG.mem_closerSet_iff, SimpleGraph.dist_comm (G := gnrGraph n r),
          SimpleGraph.dist_comm (G := gnrGraph n r) (u := w),
          dist_eq_one_iff_adj.mpr ?_, dist_gnrGraph_ge_of_ne hr hs hbge hw (Ne.symm hwb)]
        · decide
        · rw [gnrGraph_adj] at hab ⊢
          rcases hab with ⟨_, ⟨_, _, _⟩ | ⟨hua, _⟩ | ⟨_, _⟩⟩
          · omega
          · exact ⟨fun h ↦ by have := congrArg Fin.val h; omega, Or.inr (Or.inl ⟨hua, hw⟩)⟩
          · omega
    apply h_imbal hab
    rw [ncard_closerSet_splitG, ncard_closerSet_lt_slice hr hs a b, ncard_closerSet_lt_C_eq_sub,
      Set.sdiff_singleton_eq_self (by rw [gnrProj_ge hbge]; exact right_notMem_closerSet),
      hcyc_card (hmap hab), hset, Set.ncard_sdiff_singleton_of_mem hbge, ncard_ge_gnr hrn]; omega
  by_cases hu : u.val < n - r <;> by_cases hv : v.val < n - r
  · have huniv : centerC ∈
        ((cycleGraph (n - r + 1)).closerSet (gnrProj n r u) (gnrProj n r v) ∪
         (cycleGraph (n - r + 1)).closerSet (gnrProj n r v) (gnrProj n r u) ∪
         (cycleGraph (n - r + 1)).equidistantSet (gnrProj n r u) (gnrProj n r v)) := by
      rw [closerSet_union_closerSet_union_equidistantSet]; exact Set.mem_univ _
    rcases huniv with (hc | hc) | h
    · exact hbranch hadj hu hv hc
    · rw [transmissionImbalance_comm]; exact hbranch hadj.symm hv hu hc
    · rw [hconnC.equidistantSet_eq_empty_of_isBipartite_of_adj hbipC (hmap hadj)] at h
      exact False.elim h
  · exact h_lt_ge hadj hu (Nat.le_of_not_lt hv)
  · rw [transmissionImbalance_comm]; exact h_lt_ge hadj.symm hv (Nat.le_of_not_lt hu)
  · rw [gnrGraph_adj] at hadj; rcases hadj with ⟨_, ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega

/-- For `n ≥ 5`, `2 ≤ r ≤ n - 1`, and `n ≡ r - 1 (mod 2)`, the graph `gnrGraph n r` is an
`(r - 1)`-STI graph. -/
theorem isKSTI_gnrGraph {n r : ℕ} (hn : 5 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n - 1)
    (hpar : n % 2 = (r - 1) % 2) :
    IsKSTI (gnrGraph n r) (r - 1) := by
  by_cases htop : r = n - 1
  · subst htop; exact isKSTI_gnrGraph_of_eq_sub_one hn
  · exact isKSTI_gnrGraph_of_le_sub_three hrn hr (by omega) (by omega)

end GnrGraph

end Papers.arxiv_2306_05699
