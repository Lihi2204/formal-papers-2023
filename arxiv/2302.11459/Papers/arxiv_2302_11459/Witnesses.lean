/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Johnston, Michael Tait, "Extremal
   values for the spectral radius of the normalized distance Laplacian", arXiv:2302.11459v1,
   https://arxiv.org/abs/2302.11459v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11459.OptimizationHierarchy
public import Papers.arxiv_2302_11459.ExtremalBounds

/-!
# Path-Graph Distance Rigidity, Exact Extremal Spectra, and Benchmark Witnesses

This module establishes metric and spectral rigidity for `SimpleGraph.pathGraph`, exact spectral
radii and extremality for `pathGraph 3` and `pathGraph 4`, base-case instances of
`SimpleGraph.ReinhartMaxBarbellConjecture` up to `n = 4` (both degenerate `n₁ = n₃ = 1` and
strictly nontrivial `n₁ = n₃ = 2` clique–path–clique realizations), and joint intended-domain
witnesses confirming consistency of all hypotheses across the optimization hierarchy and natural
conditions.

## Main declarations

- **Path distances, diameter & rigidity**: `pathGraph_dist_eq`, `pathGraph_diam`,
  `Connected.exists_iso_pathGraph_of_card_sub_one_le_diam`.
- **Three-vertex path `pathGraph 3`**: `normDistLapDualRayleigh_pathGraph_three_ge`,
  `normDistLapSpectralRadius_pathGraph_three`, `normDistLapRayleigh_pathGraph_three_witness`,
  `isExtremalNormDistLap_pathGraph_three`, `maxNormDistLapSpectralRadius_three`,
  `exists_cliquePathClique_maxNormDistLapSpectralRadius_three`,
  `exists_strict_cliquePathClique_maxNormDistLapSpectralRadius_three`,
  `pathGraph_three_natural_conditions_witness`.
- **Four-vertex path `pathGraph 4`**: `normDistLapDualRayleigh_pathGraph_four_ge`,
  `normDistLapSpectralRadius_pathGraph_four`, `normDistLapRayleigh_pathGraph_four_witness`,
  `isExtremalNormDistLap_pathGraph_four`, `maxNormDistLapSpectralRadius_four`,
  `exists_cliquePathClique_maxNormDistLapSpectralRadius_four`,
  `exists_strict_cliquePathClique_maxNormDistLapSpectralRadius_four`,
  `pathGraph_four_joint_natural_conditions_witness`.

## Source correspondence

Complements Sections 1, 4.1, and 4.2 of `paper.tex`:
- `\label{conj2}` (`ll. 107–110`): base-case extremal clique–path–clique realizations for
  `n = 3, 4` (`cliquePathClique 1 3 1`, `cliquePathClique 2 1 2`, `cliquePathClique 1 4 1`,
  `cliquePathClique 2 2 2`).
- `\label{min max}`, and
  `\label{natural conditions}` (`ll. 142–165, 259–294, 395–428`): non-degenerate joint witnesses on
  `pathGraph 3` (where `|N'| = 1` occurs) and `pathGraph 4` (where Conditions 1, 2, and 3 all hold
  simultaneously on an extremal graph with irrational harmonic eigenvector entries).

## Formalization notes

See `Papers/arxiv_2302_11459/Errata.lean` and `Papers/arxiv_2302_11459/README.md`. Here
`pathGraph_three_natural_conditions_witness` also exhibits `N'.card = 1` on a genuine extremal
graph, motivating `obj3Guarded` / the `P'.card ≠ 1, N'.card ≠ 1` guard in Note 2.
-/

public section

namespace Papers.arxiv_2302_11459

open SimpleGraph

open scoped Matrix

/-! ### 1. Path-Graph Distances, Diameter, and Maximal-Diameter Rigidity -/

section PathRigidity

private lemma pathGraph_walk_add {n : ℕ} :
    ∀ (d a : ℕ) (h : a + d < n),
      ∃ w : (pathGraph n).Walk ⟨a, by omega⟩ ⟨a + d, h⟩, w.length = d
  | 0, a, h => ⟨.nil, rfl⟩
  | d + 1, a, h => by
    have h' : a + d < n := by omega
    obtain ⟨w, hw⟩ := pathGraph_walk_add d a h'
    have hadj : (pathGraph n).Adj ⟨a + d, h'⟩ ⟨a + (d + 1), h⟩ := by
      simp [pathGraph_adj]
      omega
    exact ⟨w.concat hadj, by rw [Walk.length_concat, hw]⟩

private lemma pathGraph_sub_le_walk_length {n : ℕ} {u v : Fin n} (w : (pathGraph n).Walk u v) :
    (u.1 - v.1) + (v.1 - u.1) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b _ hab _ ih =>
    rw [pathGraph_adj] at hab
    simp only [Walk.length_cons]
    omega

/-- Exact shortest-path distance in `pathGraph n`: `dist u v = |u - v|`. -/
theorem pathGraph_dist_eq (n : ℕ) (u v : Fin n) :
    (pathGraph n).dist u v = (u.1 - v.1) + (v.1 - u.1) := by
  have hle : (pathGraph n).dist u v ≤ (u.1 - v.1) + (v.1 - u.1) := by
    rcases le_total u.1 v.1 with huv | hvu
    · obtain ⟨w, hw⟩ := pathGraph_walk_add (n := n) (v.1 - u.1) u.1 (by omega)
      let w' : (pathGraph n).Walk u v := w.copy (Fin.ext rfl) (Fin.ext (Nat.add_sub_of_le huv))
      have hd := (pathGraph n).dist_le w'
      rw [Walk.length_copy, hw] at hd
      omega
    · obtain ⟨w, hw⟩ := pathGraph_walk_add (n := n) (u.1 - v.1) v.1 (by omega)
      let w' : (pathGraph n).Walk v u := w.copy (Fin.ext rfl) (Fin.ext (Nat.add_sub_of_le hvu))
      have hd := (pathGraph n).dist_le w'
      rw [(pathGraph n).dist_comm, Walk.length_copy, hw] at hd
      omega
  obtain ⟨w, hw⟩ := ((preconnected_pathGraph n) u v).exists_walk_length_eq_dist
  exact le_antisymm hle ((pathGraph_sub_le_walk_length w).trans_eq hw)

/-- Exact diameter of a nonempty path graph: `diam (pathGraph n) = n - 1`. -/
theorem pathGraph_diam {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).diam = n - 1 := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  refine le_antisymm ?_ ?_
  · exact hconn.diam_le_card_sub_one.trans (by simp)
  · have hdist : (pathGraph n).dist ⟨0, hn⟩ ⟨n - 1, by omega⟩ = n - 1 := by
      rw [pathGraph_dist_eq]
      dsimp only
      omega
    have hed : (pathGraph n).ediam ≠ ⊤ :=
      have : Nonempty (Fin n) := hconn.nonempty
      (pathGraph n).connected_iff_ediam_ne_top.mp hconn
    exact hdist ▸ dist_le_diam hed

/-- Any connected finite simple graph with `diam(G) ≥ |V| - 1` is isomorphic to `pathGraph |V|`.
-/
theorem Connected.exists_iso_pathGraph_of_card_sub_one_le_diam {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hdiam : Fintype.card V - 1 ≤ G.diam) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  have : Nonempty V := hG.nonempty
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hdiam_eq : G.diam = Fintype.card V - 1 := le_antisymm hG.diam_le_card_sub_one hdiam
  obtain ⟨u₀, v₀, huv₀⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u₀ v₀
  have hlen : p.length = Fintype.card V - 1 := hp.trans (huv₀.trans hdiam_eq)
  let f : Fin (Fintype.card V) → V := fun i ↦ p.getVert i.1
  have hnodup := (p.isPath_of_length_eq_dist hp).support_nodup
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hi : i.1 < p.support.length := by rw [Walk.length_support, hlen]; omega
    have hj : j.1 < p.support.length := by rw [Walk.length_support, hlen]; omega
    have heq : p.support[i.1] = p.support[j.1] := by
      simpa only [f, Walk.support_getElem_eq_getVert] using hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, Fintype.card_fin _⟩
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hf_bij
  have hadj_iff : ∀ i j : Fin (Fintype.card V),
      G.Adj (e i) (e j) ↔ (pathGraph (Fintype.card V)).Adj i j := by
    intro i j
    constructor
    · intro hadj
      have hd1 : G.dist (p.getVert i.1) (p.getVert j.1) = 1 := dist_eq_one_iff_adj.mpr hadj
      rcases le_total i.1 j.1 with hij | hji
      · have hdist := dist_getVert_eq_sub_of_length_eq_dist hp hij (by omega : j.1 ≤ p.length)
        rw [pathGraph_adj]
        omega
      · have hdist := dist_getVert_eq_sub_of_length_eq_dist hp hji (by omega : i.1 ≤ p.length)
        rw [G.dist_comm] at hd1
        rw [pathGraph_adj]
        omega
    · intro hadj
      rw [pathGraph_adj] at hadj
      rcases hadj with hij | hji
      · have hk : i.1 < p.length := by omega
        have hstep := p.adj_getVert_succ hk
        simpa only [e, Equiv.coe_ofBijective, f, hij] using hstep
      · have hk : j.1 < p.length := by omega
        have hstep := (p.adj_getVert_succ hk).symm
        simpa only [e, Equiv.coe_ofBijective, f, hji] using hstep
  let iso : pathGraph (Fintype.card V) ≃g G :=
    { toEquiv := e, map_rel_iff' := fun {i j} ↦ hadj_iff i j }
  exact ⟨iso.symm⟩

private def cliquePathCliqueOneLeftRightIsoPath (n : ℕ) :
    cliquePathClique 1 n 1 ≃g pathGraph n where
  toFun
    | .inl a => Fin.elim0 a
    | .inr (.inl i) => i
    | .inr (.inr b) => Fin.elim0 b
  invFun i := .inr (.inl i)
  left_inv u := by
    rcases u with a | (i | b)
    · exact Fin.elim0 a
    · rfl
    · exact Fin.elim0 b
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    rcases u with a | (i | a) <;> rcases v with b | (j | b)
    · exact Fin.elim0 a
    · exact Fin.elim0 a
    · exact Fin.elim0 a
    · exact Fin.elim0 b
    · rfl
    · exact Fin.elim0 b
    · exact Fin.elim0 a
    · exact Fin.elim0 a
    · exact Fin.elim0 a

private def cliquePathCliqueTwoOneTwoIsoPath : cliquePathClique 2 1 2 ≃g pathGraph 3 where
  toFun | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 2
  invFun | 0 => .inl 0 | 1 => .inr (.inl 0) | 2 => .inr (.inr 0)
  left_inv u := by
    rcases u with a | (i | b)
    · fin_cases a; rfl
    · fin_cases i; rfl
    · fin_cases b; rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

private def cliquePathCliqueTwoTwoTwoIsoPath : cliquePathClique 2 2 2 ≃g pathGraph 4 where
  toFun | .inl _ => 0 | .inr (.inl i) => ⟨i.1 + 1, by omega⟩ | .inr (.inr _) => 3
  invFun | 0 => .inl 0 | 1 => .inr (.inl 0) | 2 => .inr (.inl 1) | 3 => .inr (.inr 0)
  left_inv u := by
    rcases u with a | (i | b)
    · fin_cases a; rfl
    · fin_cases i <;> rfl
    · fin_cases b; rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

end PathRigidity

/-! ### 2. Exact Spectral Radius, Extremality, and Witnesses on `pathGraph 3` -/

section PathThree

private lemma pathGraph_three_transmission :
    (pathGraph 3).transmission 0 = 3 ∧ (pathGraph 3).transmission 1 = 2 ∧
      (pathGraph 3).transmission 2 = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [transmission_def, Fin.sum_univ_three]
      simp only [pathGraph_dist_eq]
      decide

private lemma pathGraph_three_dualRayleigh_parts (z : Fin 3 → ℝ) :
    2⁻¹ * ∑ u : Fin 3, ∑ v : Fin 3, ((pathGraph 3).dist u v : ℝ) * (z u + z v) ^ 2 =
        (z 0 + z 1) ^ 2 + (z 1 + z 2) ^ 2 + 2 * (z 0 + z 2) ^ 2 ∧
      ∑ v : Fin 3, z v ^ 2 * ((pathGraph 3).transmission v : ℝ) =
        3 * z 0 ^ 2 + 2 * z 1 ^ 2 + 3 * z 2 ^ 2 := by
  obtain ⟨ht0, ht1, ht2⟩ := pathGraph_three_transmission
  constructor
  · simp only [Fin.sum_univ_three, pathGraph_dist_eq]
    norm_num
    ring
  · rw [Fin.sum_univ_three, ht0, ht1, ht2]
    norm_num
    ring

private lemma pathGraph_three_dualNum_ge (z : Fin 3 → ℝ) :
    (1 / 3 : ℝ) * ∑ v : Fin 3, z v ^ 2 * ((pathGraph 3).transmission v : ℝ) ≤
      2⁻¹ * ∑ u : Fin 3, ∑ v : Fin 3, ((pathGraph 3).dist u v : ℝ) * (z u + z v) ^ 2 := by
  obtain ⟨hnum, hden⟩ := pathGraph_three_dualRayleigh_parts z
  rw [hnum, hden]
  have hsos : 4 * (3 * ((z 0 + z 1) ^ 2 + (z 1 + z 2) ^ 2 + 2 * (z 0 + z 2) ^ 2) -
      (3 * z 0 ^ 2 + 2 * z 1 ^ 2 + 3 * z 2 ^ 2)) =
      (4 * z 1 + 3 * (z 0 + z 2)) ^ 2 + 15 * (z 0 + z 2) ^ 2 := by ring
  nlinarith [sq_nonneg (4 * z 1 + 3 * (z 0 + z 2)), sq_nonneg (z 0 + z 2)]

/-- Universal lower bound `1 / 3 ≤ R_Q(z)` on `pathGraph 3` for all nonzero `z : Fin 3 → ℝ`. -/
theorem normDistLapDualRayleigh_pathGraph_three_ge {z : Fin 3 → ℝ} (hz : z ≠ 0) :
    (1 / 3 : ℝ) ≤ (pathGraph 3).normDistLapDualRayleigh z := by
  have hden_pos : 0 < ∑ v : Fin 3, z v ^ 2 * ((pathGraph 3).transmission v : ℝ) := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hz
    exact lt_of_lt_of_le (mul_pos (sq_pos_iff.mpr hv₀)
        (Nat.cast_pos.mpr ((connected_pathGraph_add_one 2).transmission_pos v₀))) <|
      Finset.single_le_sum (f := fun v ↦ z v ^ 2 * ((pathGraph 3).transmission v : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ v₀)
  rw [normDistLapDualRayleigh_def, le_div_iff₀ hden_pos]
  exact pathGraph_three_dualNum_ge z

/-- Exact normalized distance Laplacian spectral radius of `pathGraph 3`: `ρ(P_3) = 5 / 3`. -/
theorem normDistLapSpectralRadius_pathGraph_three :
    (pathGraph 3).normDistLapSpectralRadius = 5 / 3 := by
  let y : Fin 3 → ℝ := ![1, 0, -1]
  have hy_ne : y ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [y] at h0
  have hy_dual : (pathGraph 3).normDistLapDualRayleigh y = 1 / 3 := by
    obtain ⟨hnum, hden⟩ := pathGraph_three_dualRayleigh_parts y
    rw [normDistLapDualRayleigh_def, hnum, hden]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hsInf : 2 - (pathGraph 3).normDistLapSpectralRadius = 1 / 3 := by
    rw [(connected_pathGraph_add_one 2).two_sub_normDistLapSpectralRadius_eq_sInf_dualRayleigh]
    exact IsLeast.csInf_eq ⟨⟨y, hy_ne, hy_dual⟩,
      fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ normDistLapDualRayleigh_pathGraph_three_ge hz⟩
  linarith

/-- Explicit harmonic eigenvector `y = ![1, 0, -1]` attaining `ρ(P_3) = 5 / 3`. -/
theorem normDistLapRayleigh_pathGraph_three_witness :
    let y : Fin 3 → ℝ := ![1, 0, -1]
    y ≠ 0 ∧ (pathGraph 3).normDistLapRayleigh y = 5 / 3 ∧
      (pathGraph 3).normDistLapMatrix *ᵥ ((pathGraph 3).sqrtTransmissionMatrix *ᵥ y) =
        (5 / 3 : ℝ) • ((pathGraph 3).sqrtTransmissionMatrix *ᵥ y) := by
  intro y
  have hy_ne : y ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [y] at h0
  obtain ⟨hnum, hden⟩ := pathGraph_three_dualRayleigh_parts y
  have hden_pos : 0 < ∑ v : Fin 3, y v ^ 2 * ((pathGraph 3).transmission v : ℝ) := by
    rw [hden]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hdual : (pathGraph 3).normDistLapDualRayleigh y = 1 / 3 := by
    rw [normDistLapDualRayleigh_def, hnum, hden]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hray : (pathGraph 3).normDistLapRayleigh y = 5 / 3 := by
    linarith [(pathGraph 3).normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two hden_pos]
  have heig : (pathGraph 3).normDistLapMatrix *ᵥ ((pathGraph 3).sqrtTransmissionMatrix *ᵥ y) =
      (5 / 3 : ℝ) • ((pathGraph 3).sqrtTransmissionMatrix *ᵥ y) := by
    rw [← normDistLapSpectralRadius_pathGraph_three]
    exact normDistLapMatrix_mulVec_eq_smul_of_normDistLapRayleigh_eq
      (connected_pathGraph_add_one 2) hy_ne
      (hray.trans normDistLapSpectralRadius_pathGraph_three.symm)
  exact ⟨hy_ne, hray, heig⟩

/-- `pathGraph 3` is extremal among connected 3-vertex graphs. -/
theorem isExtremalNormDistLap_pathGraph_three : (pathGraph 3).IsExtremalNormDistLap := by
  rw [isExtremalNormDistLap_iff_forall]
  refine ⟨connected_pathGraph_add_one 2, fun H hH ↦ ?_⟩
  rcases le_or_gt 2 H.diam with hdiam2 | hdiam_lt
  · obtain ⟨iso⟩ :=
      Connected.exists_iso_pathGraph_of_card_sub_one_le_diam hH (by simpa using hdiam2)
    rw [iso.normDistLapSpectralRadius_eq]
    exact le_rfl
  · have htop : H = ⊤ := by
      ext u v
      constructor
      · exact H.ne_of_adj
      · intro huv
        have hd_pos : 0 < H.dist u v := hH.pos_dist_of_ne huv
        have hed : H.ediam ≠ ⊤ := have : Nonempty (Fin 3) := hH.nonempty
          H.connected_iff_ediam_ne_top.mp hH
        have hd_le : H.dist u v ≤ H.diam := dist_le_diam hed
        have hd1 : H.dist u v = 1 := by omega
        exact dist_eq_one_iff_adj.mp hd1
    rw [htop, normDistLapSpectralRadius_top (by simp), Fintype.card_fin,
      normDistLapSpectralRadius_pathGraph_three]
    norm_num

/-- Exact extremal spectral radius on `3` vertices: `maxNormDistLapSpectralRadius 3 = 5 / 3`. -/
theorem maxNormDistLapSpectralRadius_three : maxNormDistLapSpectralRadius 3 = 5 / 3 :=
  isExtremalNormDistLap_pathGraph_three.2.symm.trans normDistLapSpectralRadius_pathGraph_three

/-- Base-case clique–path–clique realization of `maxNormDistLapSpectralRadius 3`. -/
theorem exists_cliquePathClique_maxNormDistLapSpectralRadius_three :
    ∃ n₁ n₂ n₃ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ 1 ≤ n₃ ∧ n₁ + n₂ + n₃ = 3 + 2 ∧
      (cliquePathClique n₁ n₂ n₃).normDistLapSpectralRadius = maxNormDistLapSpectralRadius 3 := by
  refine ⟨1, 3, 1, le_rfl, by omega, le_rfl, rfl, ?_⟩
  rw [(cliquePathCliqueOneLeftRightIsoPath 3).normDistLapSpectralRadius_eq,
    normDistLapSpectralRadius_pathGraph_three, maxNormDistLapSpectralRadius_three]

/-- Clique–path–clique realization of `maxNormDistLapSpectralRadius 3` with nontrivial end cliques
(`n₁ = 2, n₂ = 1, n₃ = 2`). -/
theorem exists_strict_cliquePathClique_maxNormDistLapSpectralRadius_three :
    ∃ n₁ n₂ n₃ : ℕ, 2 ≤ n₁ ∧ 1 ≤ n₂ ∧ 2 ≤ n₃ ∧ n₁ + n₂ + n₃ = 3 + 2 ∧
      (cliquePathClique n₁ n₂ n₃).normDistLapSpectralRadius = maxNormDistLapSpectralRadius 3 := by
  refine ⟨2, 1, 2, le_rfl, le_rfl, le_rfl, rfl, ?_⟩
  rw [cliquePathCliqueTwoOneTwoIsoPath.normDistLapSpectralRadius_eq,
    normDistLapSpectralRadius_pathGraph_three, maxNormDistLapSpectralRadius_three]

/-- Concrete witness on `pathGraph 3` realizing `N'.card = 1` on a genuine extremal graph while
satisfying both the `ℓ²` mass (`ε = 1 / 2`) and geodesic cardinality (`ε = 1 / 2`) conditions. -/
theorem pathGraph_three_natural_conditions_witness :
    ∃ (P N P' N' : Finset (Fin 3)) (y : Fin 3 → ℝ),
      (pathGraph 3).IsExtremalNormDistLap ∧
      IsGeodesicSignPartition (pathGraph 3) P N P' N' ∧ IsSignFeasible P N y ∧
      (pathGraph 3).normDistLapMatrix *ᵥ ((pathGraph 3).sqrtTransmissionMatrix *ᵥ y) =
        (pathGraph 3).normDistLapSpectralRadius •
          ((pathGraph 3).sqrtTransmissionMatrix *ᵥ y) ∧
      N'.card = 1 ∧
      ((1 / 2 : ℝ) * ∑ v : Fin 3, y v ^ 2 ≤ ∑ v ∈ P, y v ^ 2 ∧
        (1 / 2 : ℝ) * ∑ v : Fin 3, y v ^ 2 ≤ ∑ v ∈ N, y v ^ 2) ∧
      ((1 / 2 : ℝ) * ((pathGraph 3).diam : ℝ) ≤ P'.card ∧
        (1 / 2 : ℝ) * ((pathGraph 3).diam : ℝ) ≤ N'.card) := by
  let P : Finset (Fin 3) := {0, 1}
  let N : Finset (Fin 3) := {2}
  let y : Fin 3 → ℝ := ![1, 0, -1]
  obtain ⟨hy_ne, _, heig⟩ := normDistLapRayleigh_pathGraph_three_witness
  have heig' :
      (pathGraph 3).normDistLapMatrix *ᵥ ((pathGraph 3).sqrtTransmissionMatrix *ᵥ y) =
        (pathGraph 3).normDistLapSpectralRadius •
          ((pathGraph 3).sqrtTransmissionMatrix *ᵥ y) := by
    simpa [normDistLapSpectralRadius_pathGraph_three] using heig
  let p : (pathGraph 3).Walk 0 2 :=
    Walk.cons (by simp [pathGraph_adj] : (pathGraph 3).Adj 0 1)
      (Walk.cons (by simp [pathGraph_adj] : (pathGraph 3).Adj 1 2) Walk.nil)
  have hdist02 : (pathGraph 3).dist 0 2 = 2 := by rw [pathGraph_dist_eq]; decide
  have hdiam3 : (pathGraph 3).diam = 2 := pathGraph_diam (by omega)
  have hgeom : IsGeodesicSignPartition (pathGraph 3) P N P N := by
    rw [isGeodesicSignPartition_iff]
    refine ⟨⟨by decide, fun v ↦ by fin_cases v <;> simp [P, N]⟩, Finset.Subset.rfl,
      Finset.Subset.rfl, 0, 2, p, by simp [p, hdist02], by simp [p, hdiam3],
      fun v ↦ by fin_cases v <;> simp [p, P, N]⟩
  have hfeas : IsSignFeasible P N y := by
    rw [isSignFeasible_iff]
    refine ⟨hy_ne, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · fin_cases v <;> simp [P, y] at hv ⊢
    · fin_cases v <;> simp [N, y] at hv ⊢
  have hc1 : (1 / 2 : ℝ) * ∑ v : Fin 3, y v ^ 2 ≤ ∑ v ∈ P, y v ^ 2 ∧
      (1 / 2 : ℝ) * ∑ v : Fin 3, y v ^ 2 ≤ ∑ v ∈ N, y v ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [P, N, y, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor <;> norm_num
  have hc2 : (1 / 2 : ℝ) * ((pathGraph 3).diam : ℝ) ≤ P.card ∧
      (1 / 2 : ℝ) * ((pathGraph 3).diam : ℝ) ≤ N.card := by
    rw [hdiam3]
    simp only [P, N, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1), Finset.card_singleton]
    constructor <;> norm_num
  exact ⟨P, N, P, N, y, isExtremalNormDistLap_pathGraph_three, hgeom, hfeas, heig',
    by simp [N], hc1, hc2⟩

end PathThree

/-! ### 3. Exact Spectral Radius, Extremality, and Joint Witness on `pathGraph 4` -/

section PathFour

private lemma pathGraph_four_transmission :
    (pathGraph 4).transmission 0 = 6 ∧ (pathGraph 4).transmission 1 = 4 ∧
      (pathGraph 4).transmission 2 = 4 ∧ (pathGraph 4).transmission 3 = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [transmission_def, Fin.sum_univ_four]
      simp only [pathGraph_dist_eq]
      decide

private lemma pathGraph_four_dualRayleigh_parts (z : Fin 4 → ℝ) :
    2⁻¹ * ∑ u : Fin 4, ∑ v : Fin 4, ((pathGraph 4).dist u v : ℝ) * (z u + z v) ^ 2 =
        (z 0 + z 1) ^ 2 + (z 1 + z 2) ^ 2 + (z 2 + z 3) ^ 2 + 2 * (z 0 + z 2) ^ 2 +
          2 * (z 1 + z 3) ^ 2 + 3 * (z 0 + z 3) ^ 2 ∧
      ∑ v : Fin 4, z v ^ 2 * ((pathGraph 4).transmission v : ℝ) =
        6 * z 0 ^ 2 + 4 * z 1 ^ 2 + 4 * z 2 ^ 2 + 6 * z 3 ^ 2 := by
  obtain ⟨ht0, ht1, ht2, ht3⟩ := pathGraph_four_transmission
  constructor
  · simp only [Fin.sum_univ_four, pathGraph_dist_eq]
    norm_num
    ring
  · rw [Fin.sum_univ_four, ht0, ht1, ht2, ht3]
    norm_num
    ring

private lemma pathGraph_four_dualNum_ge (z : Fin 4 → ℝ) :
    (15 - Real.sqrt 33) / 24 * ∑ v : Fin 4, z v ^ 2 * ((pathGraph 4).transmission v : ℝ) ≤
      2⁻¹ * ∑ u : Fin 4, ∑ v : Fin 4, ((pathGraph 4).dist u v : ℝ) * (z u + z v) ^ 2 := by
  obtain ⟨hnum, hden⟩ := pathGraph_four_dualRayleigh_parts z
  rw [hnum, hden]
  let lam : ℝ := (15 - Real.sqrt 33) / 24
  let r : ℝ := Real.sqrt 33
  have hr_lo : 5 < r := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hr_pos : 0 < r + 3 := by linarith
  have h1lam : 0 < 1 - lam := by dsimp only [lam]; linarith
  have h2lam : 0 < 1 - 2 * lam := by dsimp only [lam]; linarith
  have hsq33 : r ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  let as : ℝ := z 0 + z 3
  let bs : ℝ := z 1 + z 2
  let ad : ℝ := z 0 - z 3
  let bd : ℝ := z 1 - z 2
  have hident :
      12 * (r + 3) * (((z 0 + z 1) ^ 2 + (z 1 + z 2) ^ 2 + (z 2 + z 3) ^ 2 +
            2 * (z 0 + z 2) ^ 2 + 2 * (z 1 + z 3) ^ 2 + 3 * (z 0 + z 3) ^ 2) -
          lam * (6 * z 0 ^ 2 + 4 * z 1 ^ 2 + 4 * z 2 ^ 2 + 6 * z 3 ^ 2)) =
        12 * (r + 3) * ((3 / 2) * (as + bs) ^ 2 + 3 * (1 - lam) * as ^ 2 +
            (1 - 2 * lam) * bs ^ 2) +
          (6 * ad - (r + 3) * bd) ^ 2 := by
    have hcoeff1 : 12 * (r + 3) * (3 / 2 - 3 * lam) = 36 := by
      dsimp only [lam]
      calc 12 * (r + 3) * (3 / 2 - 3 * ((15 - r) / 24)) = (3 * r ^ 2 - 27) / 2 := by ring
        _ = 36 := by rw [hsq33]; norm_num
    have hcoeff2 : 12 * (r + 3) * (3 / 2 - 2 * lam) = (r + 3) ^ 2 := by
      dsimp only [lam]; ring
    have hsplit : ((z 0 + z 1) ^ 2 + (z 1 + z 2) ^ 2 + (z 2 + z 3) ^ 2 +
          2 * (z 0 + z 2) ^ 2 + 2 * (z 1 + z 3) ^ 2 + 3 * (z 0 + z 3) ^ 2) -
          lam * (6 * z 0 ^ 2 + 4 * z 1 ^ 2 + 4 * z 2 ^ 2 + 6 * z 3 ^ 2) =
        ((3 / 2) * (as + bs) ^ 2 + 3 * (1 - lam) * as ^ 2 + (1 - 2 * lam) * bs ^ 2) +
          ((3 / 2 - 3 * lam) * ad ^ 2 - ad * bd + (3 / 2 - 2 * lam) * bd ^ 2) := by
      dsimp only [as, bs, ad, bd]; ring
    rw [hsplit, mul_add]
    congr 1
    calc 12 * (r + 3) * ((3 / 2 - 3 * lam) * ad ^ 2 - ad * bd + (3 / 2 - 2 * lam) * bd ^ 2)
        = (12 * (r + 3) * (3 / 2 - 3 * lam)) * ad ^ 2 - 12 * (r + 3) * ad * bd +
            (12 * (r + 3) * (3 / 2 - 2 * lam)) * bd ^ 2 := by ring
      _ = 36 * ad ^ 2 - 12 * (r + 3) * ad * bd + (r + 3) ^ 2 * bd ^ 2 := by rw [hcoeff1, hcoeff2]
      _ = (6 * ad - (r + 3) * bd) ^ 2 := by ring
  have hrhs_nn : 0 ≤ 12 * (r + 3) * ((3 / 2) * (as + bs) ^ 2 + 3 * (1 - lam) * as ^ 2 +
      (1 - 2 * lam) * bs ^ 2) + (6 * ad - (r + 3) * bd) ^ 2 := by positivity
  rw [← hident] at hrhs_nn
  have hdiff_nn := nonneg_of_mul_nonneg_right hrhs_nn (by positivity : 0 < 12 * (r + 3))
  exact sub_nonneg.mp hdiff_nn

/-- Universal lower bound `(15 - √33) / 24 ≤ R_Q(z)` on `pathGraph 4` for nonzero `z`. -/
theorem normDistLapDualRayleigh_pathGraph_four_ge {z : Fin 4 → ℝ} (hz : z ≠ 0) :
    (15 - Real.sqrt 33) / 24 ≤ (pathGraph 4).normDistLapDualRayleigh z := by
  have hden_pos : 0 < ∑ v : Fin 4, z v ^ 2 * ((pathGraph 4).transmission v : ℝ) := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hz
    exact lt_of_lt_of_le (mul_pos (sq_pos_iff.mpr hv₀)
        (Nat.cast_pos.mpr ((connected_pathGraph_add_one 3).transmission_pos v₀))) <|
      Finset.single_le_sum (f := fun v ↦ z v ^ 2 * ((pathGraph 4).transmission v : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ v₀)
  rw [normDistLapDualRayleigh_def, le_div_iff₀ hden_pos]
  exact pathGraph_four_dualNum_ge z

private lemma pathGraph_four_witness_dualNum_eq :
    let α : ℝ := (Real.sqrt 33 - 3) / 4
    let y : Fin 4 → ℝ := ![1, α, -α, -1]
    (y 0 + y 1) ^ 2 + (y 1 + y 2) ^ 2 + (y 2 + y 3) ^ 2 + 2 * (y 0 + y 2) ^ 2 +
        2 * (y 1 + y 3) ^ 2 + 3 * (y 0 + y 3) ^ 2 =
      (15 - Real.sqrt 33) / 24 * (6 * y 0 ^ 2 + 4 * y 1 ^ 2 + 4 * y 2 ^ 2 + 6 * y 3 ^ 2) := by
  intro α y
  have hsq33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hy0 : y 0 = 1 := rfl
  have hy1 : y 1 = α := rfl
  have hy2 : y 2 = -α := rfl
  have hy3 : y 3 = -1 := rfl
  rw [hy0, hy1, hy2, hy3]
  have hlhs : (1 + α) ^ 2 + (α + -α) ^ 2 + (-α + -1) ^ 2 + 2 * (1 + -α) ^ 2 +
      2 * (α + -1) ^ 2 + 3 * (1 + -1) ^ 2 = (198 - 26 * Real.sqrt 33) / 8 := by
    calc (1 + α) ^ 2 + (α + -α) ^ 2 + (-α + -1) ^ 2 + 2 * (1 + -α) ^ 2 +
          2 * (α + -1) ^ 2 + 3 * (1 + -1) ^ 2
        = (3 * Real.sqrt 33 ^ 2 - 26 * Real.sqrt 33 + 99) / 8 := by dsimp only [α]; ring
      _ = (198 - 26 * Real.sqrt 33) / 8 := by rw [hsq33]; ring
  have hden : (6 * 1 ^ 2 + 4 * α ^ 2 + 4 * (-α) ^ 2 + 6 * (-1) ^ 2) = 33 - 3 * Real.sqrt 33 := by
    calc 6 * 1 ^ 2 + 4 * α ^ 2 + 4 * (-α) ^ 2 + 6 * (-1) ^ 2
        = (Real.sqrt 33 ^ 2 - 6 * Real.sqrt 33 + 33) / 2 := by dsimp only [α]; ring
      _ = 33 - 3 * Real.sqrt 33 := by rw [hsq33]; ring
  rw [hlhs, hden]
  calc (198 - 26 * Real.sqrt 33) / 8
      = (Real.sqrt 33 ^ 2 - 26 * Real.sqrt 33 + 165) / 8 := by rw [hsq33]; ring
    _ = (15 - Real.sqrt 33) / 24 * (33 - 3 * Real.sqrt 33) := by ring

/-- Exact normalized distance Laplacian spectral radius of `pathGraph 4`:
`ρ(P_4) = (33 + √33) / 24`. -/
theorem normDistLapSpectralRadius_pathGraph_four :
    (pathGraph 4).normDistLapSpectralRadius = (33 + Real.sqrt 33) / 24 := by
  let α : ℝ := (Real.sqrt 33 - 3) / 4
  let y : Fin 4 → ℝ := ![1, α, -α, -1]
  have hy_ne : y ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [y] at h0
  obtain ⟨hnum, hden⟩ := pathGraph_four_dualRayleigh_parts y
  have hden_pos : 0 < ∑ v : Fin 4, y v ^ 2 * ((pathGraph 4).transmission v : ℝ) := by
    rw [hden]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    positivity
  have hden_ne : 6 * y 0 ^ 2 + 4 * y 1 ^ 2 + 4 * y 2 ^ 2 + 6 * y 3 ^ 2 ≠ 0 := by
    rw [← hden]
    exact hden_pos.ne'
  have hy_dual : (pathGraph 4).normDistLapDualRayleigh y = (15 - Real.sqrt 33) / 24 := by
    rw [normDistLapDualRayleigh_def, hnum, hden, pathGraph_four_witness_dualNum_eq,
      mul_div_cancel_right₀ _ hden_ne]
  have hsInf : 2 - (pathGraph 4).normDistLapSpectralRadius = (15 - Real.sqrt 33) / 24 := by
    rw [(connected_pathGraph_add_one 3).two_sub_normDistLapSpectralRadius_eq_sInf_dualRayleigh]
    exact IsLeast.csInf_eq ⟨⟨y, hy_ne, hy_dual⟩,
      fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ normDistLapDualRayleigh_pathGraph_four_ge hz⟩
  linarith

/-- Explicit irrational harmonic eigenvector `y = ![1, α, -α, -1]` (`α = (√33 - 3) / 4`) attaining
`ρ(P_4) = (33 + √33) / 24`. -/
theorem normDistLapRayleigh_pathGraph_four_witness :
    let α : ℝ := (Real.sqrt 33 - 3) / 4
    let y : Fin 4 → ℝ := ![1, α, -α, -1]
    y ≠ 0 ∧ (pathGraph 4).normDistLapRayleigh y = (33 + Real.sqrt 33) / 24 ∧
      (pathGraph 4).normDistLapMatrix *ᵥ ((pathGraph 4).sqrtTransmissionMatrix *ᵥ y) =
        ((33 + Real.sqrt 33) / 24) • ((pathGraph 4).sqrtTransmissionMatrix *ᵥ y) := by
  intro α y
  have hy_ne : y ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [y] at h0
  obtain ⟨hnum, hden⟩ := pathGraph_four_dualRayleigh_parts y
  have hden_pos : 0 < ∑ v : Fin 4, y v ^ 2 * ((pathGraph 4).transmission v : ℝ) := by
    rw [hden]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    positivity
  have hden_ne : 6 * y 0 ^ 2 + 4 * y 1 ^ 2 + 4 * y 2 ^ 2 + 6 * y 3 ^ 2 ≠ 0 := by
    rw [← hden]
    exact hden_pos.ne'
  have hdual : (pathGraph 4).normDistLapDualRayleigh y = (15 - Real.sqrt 33) / 24 := by
    rw [normDistLapDualRayleigh_def, hnum, hden, pathGraph_four_witness_dualNum_eq,
      mul_div_cancel_right₀ _ hden_ne]
  have hray : (pathGraph 4).normDistLapRayleigh y = (33 + Real.sqrt 33) / 24 := by
    linarith [(pathGraph 4).normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two hden_pos]
  have heig : (pathGraph 4).normDistLapMatrix *ᵥ ((pathGraph 4).sqrtTransmissionMatrix *ᵥ y) =
      ((33 + Real.sqrt 33) / 24) • ((pathGraph 4).sqrtTransmissionMatrix *ᵥ y) := by
    rw [← normDistLapSpectralRadius_pathGraph_four]
    exact normDistLapMatrix_mulVec_eq_smul_of_normDistLapRayleigh_eq
      (connected_pathGraph_add_one 3) hy_ne
      (hray.trans normDistLapSpectralRadius_pathGraph_four.symm)
  exact ⟨hy_ne, hray, heig⟩

private lemma Connected.transmission_le_five_of_diam_le_two {H : SimpleGraph (Fin 4)}
    (hH : H.Connected) (hdiam : H.diam ≤ 2) (u : Fin 4) : H.transmission u ≤ 5 := by
  have : Nontrivial (Fin 4) := inferInstance
  obtain ⟨w, huw⟩ := hH.preconnected.exists_adj_of_nontrivial u
  have huw_ne : u ≠ w := H.ne_of_adj huw
  have hdw : H.dist u w = 1 := dist_eq_one_iff_adj.mpr huw
  have hed : H.ediam ≠ ⊤ := have : Nonempty (Fin 4) := hH.nonempty
    H.connected_iff_ediam_ne_top.mp hH
  let S : Finset (Fin 4) := (Finset.univ.erase u).erase w
  have hScard : S.card = 2 := by
    have hw_mem : w ∈ Finset.univ.erase u :=
      Finset.mem_erase.mpr ⟨huw_ne.symm, Finset.mem_univ w⟩
    rw [Finset.card_erase_of_mem hw_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
  have hsum_split : H.transmission u = H.dist u u + (H.dist u w + ∑ v ∈ S, H.dist u v) := by
    rw [transmission_def,
      ← Finset.add_sum_erase Finset.univ (fun v ↦ H.dist u v) (Finset.mem_univ u)]
    congr 1
    exact (Finset.add_sum_erase (Finset.univ.erase u) (fun v ↦ H.dist u v)
      (Finset.mem_erase.mpr ⟨huw_ne.symm, Finset.mem_univ w⟩)).symm
  have hS_le : ∑ v ∈ S, H.dist u v ≤ 4 := by
    calc ∑ v ∈ S, H.dist u v ≤ ∑ _v ∈ S, H.diam :=
          Finset.sum_le_sum fun _ _ ↦ dist_le_diam hed
      _ = 2 * H.diam := by rw [Finset.sum_const, hScard, smul_eq_mul]
      _ ≤ 4 := by omega
  rw [hsum_split, dist_self, hdw]
  omega

private lemma Connected.normDistLapSpectralRadius_le_eight_fifths_of_diam_le_two
    {H : SimpleGraph (Fin 4)} (hH : H.Connected) (hdiam : H.diam ≤ 2) :
    H.normDistLapSpectralRadius ≤ 8 / 5 := by
  have htr5 : ∀ u : Fin 4, (H.transmission u : ℝ) ≤ 5 := fun u ↦ by
    exact_mod_cast Connected.transmission_le_five_of_diam_le_two hH hdiam u
  have hdual_ge : ∀ z : Fin 4 → ℝ, z ≠ 0 → (2 / 5 : ℝ) ≤ H.normDistLapDualRayleigh z := by
    intro z hz
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hz
    have hsq_pos : 0 < ∑ v : Fin 4, z v ^ 2 :=
      lt_of_lt_of_le (sq_pos_iff.mpr hv₀) <|
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v₀)
    have hden_pos : 0 < ∑ v : Fin 4, z v ^ 2 * (H.transmission v : ℝ) :=
      lt_of_lt_of_le (mul_pos (sq_pos_iff.mpr hv₀)
          (Nat.cast_pos.mpr (hH.transmission_pos v₀))) <|
        Finset.single_le_sum (f := fun v ↦ z v ^ 2 * (H.transmission v : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ v₀)
    have hnum_ge : 2 * ∑ v : Fin 4, z v ^ 2 ≤
        2⁻¹ * ∑ u : Fin 4, ∑ v : Fin 4, (H.dist u v : ℝ) * (z u + z v) ^ 2 := by
      have hbase : 2 * ∑ v : Fin 4, z v ^ 2 ≤
          2⁻¹ * ∑ u : Fin 4, ∑ v : Fin 4, if u = v then (0 : ℝ) else (z u + z v) ^ 2 := by
        rw [unorderedPairAddSq_eq, Fintype.card_fin]
        norm_num
        nlinarith [sq_nonneg (∑ v : Fin 4, z v)]
      refine hbase.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦
        Finset.sum_le_sum fun v _ ↦ ?_) (by norm_num))
      by_cases huv : u = v
      · subst huv; simp
      · have hd1 : (1 : ℝ) ≤ H.dist u v := Nat.one_le_cast.mpr (hH.pos_dist_of_ne huv)
        simpa only [huv, ↓reduceIte, one_mul] using mul_le_mul_of_nonneg_right hd1 (sq_nonneg _)
    have hden_le : ∑ v : Fin 4, z v ^ 2 * (H.transmission v : ℝ) ≤ 5 * ∑ v : Fin 4, z v ^ 2 := by
      calc ∑ v : Fin 4, z v ^ 2 * (H.transmission v : ℝ)
          ≤ ∑ v : Fin 4, z v ^ 2 * 5 :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (htr5 v) (sq_nonneg _)
        _ = 5 * ∑ v : Fin 4, z v ^ 2 := by rw [← Finset.sum_mul, mul_comm]
    rw [normDistLapDualRayleigh_def, le_div_iff₀ hden_pos]
    nlinarith
  obtain ⟨y₁, hy₁_ne, _, _, _⟩ := hH.exists_harmonicEigenvector_normDistLapSpectralRadius
  have hden₁ : 0 < ∑ v : Fin 4, y₁ v ^ 2 * (H.transmission v : ℝ) := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy₁_ne
    exact lt_of_lt_of_le (mul_pos (sq_pos_iff.mpr hv₀)
        (Nat.cast_pos.mpr (hH.transmission_pos v₀))) <|
      Finset.single_le_sum (f := fun v ↦ y₁ v ^ 2 * (H.transmission v : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ v₀)
  linarith [H.normDistLapRayleigh_add_normDistLapDualRayleigh_eq_two hden₁, hdual_ge y₁ hy₁_ne]

/-- `pathGraph 4` is extremal among connected 4-vertex graphs. -/
theorem isExtremalNormDistLap_pathGraph_four : (pathGraph 4).IsExtremalNormDistLap := by
  rw [isExtremalNormDistLap_iff_forall]
  refine ⟨connected_pathGraph_add_one 3, fun H hH ↦ ?_⟩
  let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
  let H' : SimpleGraph (Fin 4) := H.comap e.symm
  have hiso : H ≃g H' := { toEquiv := e, map_rel_iff' := fun {_ _} ↦ by simp [H'] }
  have hH' : H'.Connected := hiso.connected_iff.mp hH
  rcases le_or_gt 3 H'.diam with hdiam3 | hdiam_lt
  · obtain ⟨iso⟩ :=
      Connected.exists_iso_pathGraph_of_card_sub_one_le_diam hH' (by simpa using hdiam3)
    let iso4 : pathGraph (Fintype.card (Fin 4)) ≃g pathGraph 4 :=
      { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [pathGraph_adj, e] }
    rw [hiso.normDistLapSpectralRadius_eq, iso.normDistLapSpectralRadius_eq,
      iso4.normDistLapSpectralRadius_eq]
  · have hle85 :=
      Connected.normDistLapSpectralRadius_le_eight_fifths_of_diam_le_two hH' (by omega)
    have hsqrt_gt : 27 / 5 < Real.sqrt 33 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    rw [hiso.normDistLapSpectralRadius_eq, normDistLapSpectralRadius_pathGraph_four]
    linarith

/-- Exact extremal spectral radius on `4` vertices:
`maxNormDistLapSpectralRadius 4 = (33 + √33) / 24`. -/
theorem maxNormDistLapSpectralRadius_four :
    maxNormDistLapSpectralRadius 4 = (33 + Real.sqrt 33) / 24 :=
  isExtremalNormDistLap_pathGraph_four.2.symm.trans normDistLapSpectralRadius_pathGraph_four

/-- Base-case clique–path–clique realization of `maxNormDistLapSpectralRadius 4`. -/
theorem exists_cliquePathClique_maxNormDistLapSpectralRadius_four :
    ∃ n₁ n₂ n₃ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ 1 ≤ n₃ ∧ n₁ + n₂ + n₃ = 4 + 2 ∧
      (cliquePathClique n₁ n₂ n₃).normDistLapSpectralRadius = maxNormDistLapSpectralRadius 4 := by
  refine ⟨1, 4, 1, le_rfl, by omega, le_rfl, rfl, ?_⟩
  rw [(cliquePathCliqueOneLeftRightIsoPath 4).normDistLapSpectralRadius_eq,
    normDistLapSpectralRadius_pathGraph_four, maxNormDistLapSpectralRadius_four]

/-- Clique–path–clique realization of `maxNormDistLapSpectralRadius 4` with nontrivial end cliques
(`n₁ = 2, n₂ = 2, n₃ = 2`). -/
theorem exists_strict_cliquePathClique_maxNormDistLapSpectralRadius_four :
    ∃ n₁ n₂ n₃ : ℕ, 2 ≤ n₁ ∧ 1 ≤ n₂ ∧ 2 ≤ n₃ ∧ n₁ + n₂ + n₃ = 4 + 2 ∧
      (cliquePathClique n₁ n₂ n₃).normDistLapSpectralRadius = maxNormDistLapSpectralRadius 4 := by
  refine ⟨2, 2, 2, le_rfl, by omega, le_rfl, rfl, ?_⟩
  rw [cliquePathCliqueTwoTwoTwoIsoPath.normDistLapSpectralRadius_eq,
    normDistLapSpectralRadius_pathGraph_four, maxNormDistLapSpectralRadius_four]

/-- Simultaneous joint witness on `pathGraph 4` showing that `P = P' = {0, 1}`, `N = N' = {2, 3}`,
and the extremal harmonic eigenvector `y = ![1, α, -α, -1]` satisfy all hypotheses of the
optimization hierarchy and all three natural conditions (`ε₁ = 1 / 2`, `ε₂ = 2 / 3`,
`ε₃ = 1 / 6` with `c = 1 / 3`) together on a genuine non-complete extremal graph. -/
theorem pathGraph_four_joint_natural_conditions_witness :
    ∃ (P N P' N' : Finset (Fin 4)) (y : Fin 4 → ℝ),
      (pathGraph 4).IsExtremalNormDistLap ∧
      IsGeodesicSignPartition (pathGraph 4) P N P' N' ∧ IsSignFeasible P N y ∧
      P'.card ≠ 1 ∧ N'.card ≠ 1 ∧
      (pathGraph 4).normDistLapMatrix *ᵥ ((pathGraph 4).sqrtTransmissionMatrix *ᵥ y) =
        (pathGraph 4).normDistLapSpectralRadius •
          ((pathGraph 4).sqrtTransmissionMatrix *ᵥ y) ∧
      ((1 / 2 : ℝ) * ∑ v : Fin 4, y v ^ 2 ≤ ∑ v ∈ P, y v ^ 2 ∧
        (1 / 2 : ℝ) * ∑ v : Fin 4, y v ^ 2 ≤ ∑ v ∈ N, y v ^ 2) ∧
      ((2 / 3 : ℝ) * ((pathGraph 4).diam : ℝ) ≤ P'.card ∧
        (2 / 3 : ℝ) * ((pathGraph 4).diam : ℝ) ≤ N'.card) ∧
      ((1 / 3 : ℝ) / Real.sqrt (Fintype.card (Fin 4)) ≤ 1 / 6 ∧
        (∀ v : Fin 4, (1 / 6 : ℝ) * ((pathGraph 4).transmission v : ℝ) ≤
          subTransmission (pathGraph 4) P v) ∧
        (∀ v : Fin 4, (1 / 6 : ℝ) * ((pathGraph 4).transmission v : ℝ) ≤
          subTransmission (pathGraph 4) N v)) := by
  let P : Finset (Fin 4) := {0, 1}
  let N : Finset (Fin 4) := {2, 3}
  let α : ℝ := (Real.sqrt 33 - 3) / 4
  let y : Fin 4 → ℝ := ![1, α, -α, -1]
  have hα_pos : 0 < α := by
    have hgt : 3 < Real.sqrt 33 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp only [α]; linarith
  obtain ⟨hy_ne, _, heig⟩ := normDistLapRayleigh_pathGraph_four_witness
  have heig' :
      (pathGraph 4).normDistLapMatrix *ᵥ ((pathGraph 4).sqrtTransmissionMatrix *ᵥ y) =
        (pathGraph 4).normDistLapSpectralRadius •
          ((pathGraph 4).sqrtTransmissionMatrix *ᵥ y) := by
    simpa [normDistLapSpectralRadius_pathGraph_four] using heig
  let p : (pathGraph 4).Walk 0 3 :=
    Walk.cons (by simp [pathGraph_adj] : (pathGraph 4).Adj 0 1)
      (Walk.cons (by simp [pathGraph_adj] : (pathGraph 4).Adj 1 2)
        (Walk.cons (by simp [pathGraph_adj] : (pathGraph 4).Adj 2 3) Walk.nil))
  have hdist03 : (pathGraph 4).dist 0 3 = 3 := by rw [pathGraph_dist_eq]; decide
  have hdiam4 : (pathGraph 4).diam = 3 := pathGraph_diam (by omega)
  have hgeom : IsGeodesicSignPartition (pathGraph 4) P N P N := by
    rw [isGeodesicSignPartition_iff]
    refine ⟨⟨by decide, fun v ↦ by fin_cases v <;> simp [P, N]⟩, Finset.Subset.rfl,
      Finset.Subset.rfl, 0, 3, p, by simp [p, hdist03], by simp [p, hdiam4],
      fun v ↦ by fin_cases v <;> simp [p, P, N]⟩
  have hfeas : IsSignFeasible P N y := by
    rw [isSignFeasible_iff]
    refine ⟨hy_ne, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · fin_cases v <;> simp [P, y, hα_pos.le] at hv ⊢
    · fin_cases v <;> simp [N, y, hα_pos.le] at hv ⊢
  have hcardP : P.card = 2 := Finset.card_pair (by decide)
  have hcardN : N.card = 2 := Finset.card_pair (by decide)
  have hc1 : (1 / 2 : ℝ) * ∑ v : Fin 4, y v ^ 2 ≤ ∑ v ∈ P, y v ^ 2 ∧
      (1 / 2 : ℝ) * ∑ v : Fin 4, y v ^ 2 ≤ ∑ v ∈ N, y v ^ 2 := by
    rw [Fin.sum_univ_four]
    simp only [P, N, y, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    constructor <;> linarith [show (-α) ^ 2 = α ^ 2 by ring, show (-1 : ℝ) ^ 2 = 1 ^ 2 by norm_num]
  have hc2 : (2 / 3 : ℝ) * ((pathGraph 4).diam : ℝ) ≤ P.card ∧
      (2 / 3 : ℝ) * ((pathGraph 4).diam : ℝ) ≤ N.card := by
    rw [hdiam4, hcardP, hcardN]
    constructor <;> norm_num
  have hsqrt4 : Real.sqrt (Fintype.card (Fin 4)) = 2 := by
    rw [Fintype.card_fin, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc3 : (1 / 3 : ℝ) / Real.sqrt (Fintype.card (Fin 4)) ≤ 1 / 6 ∧
      (∀ v : Fin 4, (1 / 6 : ℝ) * ((pathGraph 4).transmission v : ℝ) ≤
        subTransmission (pathGraph 4) P v) ∧
      (∀ v : Fin 4, (1 / 6 : ℝ) * ((pathGraph 4).transmission v : ℝ) ≤
        subTransmission (pathGraph 4) N v) := by
    refine ⟨by rw [hsqrt4]; norm_num, fun v ↦ ?_, fun v ↦ ?_⟩
    · fin_cases v <;>
      · simp only [transmission_def, subTransmission_def, Fin.sum_univ_four, P,
          Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), pathGraph_dist_eq]
        norm_num
    · fin_cases v <;>
      · simp only [transmission_def, subTransmission_def, Fin.sum_univ_four, N,
          Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), pathGraph_dist_eq]
        norm_num
  exact ⟨P, N, P, N, y, isExtremalNormDistLap_pathGraph_four, hgeom, hfeas, by omega, by omega,
    heig', hc1, hc2, hc3⟩

end PathFour

end Papers.arxiv_2302_11459
