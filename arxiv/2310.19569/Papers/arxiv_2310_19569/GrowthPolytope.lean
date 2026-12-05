/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19569.GrowthPolytopeAux

import PaperLib.Analysis.PolyhedralBanach.FacePoly

/-!
# Growth Polytope Distance Comparison Bounds (Definition 3.12 & Proposition 3.14)

Proves the finiteness, nonnegativity, and finite-domain formulas/upper bounds for the distance
comparison invariants $C_1(\Gamma, \Phi, x_0)$ and $C_2(\Gamma, \Phi, x_0)$ on strongly connected
periodic graphs from Inoue–Nakamura (`arXiv:2310.19569`, Section 3.4 Definition 3.12
`\label{defi:C}` and Proposition 3.14 `\label{prop:C2}`), together with the path-displacement bound
used in Lemma 4.13 (`\label{lem:rs}`):

- **Proposition 3.14(1) (`\label{prop:C2}`(1))**: finiteness and nonemptiness of $B'_k(x_0)$
  (`finite_walkLengthBall`, `nonempty_walkLengthBall`), finiteness and nonnegativity of $C_1$
  (`bddAbove_distDiffLower`, `growthPolytopeDist_sub_dist_le_distDiffLower`,
  `distDiffLower_nonneg`), and exact equality
  $C_1(\Gamma, \Phi, x_0) = \max_{y \in B'_{c-1}} (d_{P_\Gamma, \Phi}(x_0, y) - d_\Gamma(x_0, y))$
  (`distDiffLower_eq_sup'_walkLengthBall`, `exists_mem_walkLengthBall_distDiffLower_eq`), plus
  $\mu(\langle q_0 \rangle) \in (C_1 + w(q_0)) P_\Gamma$
  (`chainRealizationMap_toChain_mem_smul_growthPolytope`).
- **Proposition 3.14(2) (`\label{prop:C2}`(2))**: minimum cycle weights $d_v$ (`minCycleWeightAt`),
  bounded fundamental set $Q$ (`boundedFundSet`), spanning-walk distance attainment
  (`exists_spanningWalk`, `dist_le_spanningWalkDist`), finiteness of $\{y \mid \Phi(y) - \Phi(x_0)
  \in Q\}$ (`finite_preimage_boundedFundSet`), and upper bound $C_2(\Gamma, \Phi, x_0) \le C'_2$
  (`c2UpperBound`, `distDiffUpper_le_c2UpperBound`, `exists_c2Bound`, `bddAbove_distDiffUpper`,
  `dist_sub_growthPolytopeDist_le_distDiffUpper`, `distDiffUpper_nonneg`).

## Source correspondence

- `bound_v12.tex` Section 3.4, Definition 3.12 (`\label{defi:C}`, lines 661–670) and
  Proposition 3.14(1)–(2) (`\label{prop:C2}`, lines 678–730).
- `bound_v12.tex` Section 4.3, Lemma 4.15 proof (`\label{lem:rs}`, line 1643).
-/

public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal RealInnerProductSpace

namespace WeightedDirectedGraph

/-! ### 1. Proposition 3.14(1) (`\label{prop:C2}`(1)), Finiteness of `C₁`, and Lemma 4.13 Bound -/

/-- Every vertex `x₀` belongs to `G.walkLengthBall x₀ k` via the zero-length walk `Walk.nil G x₀`.
-/
theorem self_mem_walkLengthBall {V E : Type*} (G : WeightedDirectedGraph V E) (x₀ : V) (k : ℕ) :
    x₀ ∈ G.walkLengthBall x₀ k := by
  rw [G.mem_walkLengthBall_iff]
  exact ⟨Walk.nil G x₀, rfl, rfl, Nat.zero_le k⟩

/-- Every walk-length ball `G.walkLengthBall x₀ k` contains `x₀` and is therefore nonempty. -/
theorem nonempty_walkLengthBall {V E : Type*} (G : WeightedDirectedGraph V E) (x₀ : V) (k : ℕ) :
    (G.walkLengthBall x₀ k).Nonempty :=
  ⟨x₀, G.self_mem_walkLengthBall x₀ k⟩

/-- On a periodic graph, every walk-length ball $B'_k(x_0)$ is finite
(`bound_v12.tex` Proposition 3.14(1), line 690). -/
theorem finite_walkLengthBall {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
    [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]
    (x₀ : V) (k : ℕ) : (G.walkLengthBall x₀ k).Finite := by
  have : Finite (QuotVertex L V) := hG_per.finite_quotient_vertex
  have : Finite (QuotEdge L E) := hG_per.finite_quotient_edge
  let S : Set (G.quotientGraph L).Walk := {q | q.length ≤ k ∧ q.src = quotVertexMk L x₀}
  have hfinS : S.Finite := ((G.quotientGraph L).finite_setOf_length_le k).subset fun _ hq ↦ hq.1
  have : Finite S := hfinS.to_subtype
  let f : S → V := fun q ↦ (G.liftWalk L q.1 x₀ q.2.2).tgt
  refine (Set.finite_range f).subset fun y hy ↦ ?_
  obtain ⟨p, hps, hpt, hplen⟩ := G.mem_walkLengthBall_iff.mp hy
  have hqS : p.toQuotient L ∈ S := ⟨by simpa using hplen, by simp [hps]⟩
  exact ⟨⟨p.toQuotient L, hqS⟩, by dsimp only [f]; rw [← G.eq_liftWalk hqS.2 rfl hps, hpt]⟩

section Prop314Part1

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

/-- Cycle-erasure reduction for $C_1$: for every $y \in V_\Gamma$, there exists
$y_0 \in B'_{c-1}(x_0)$ with
$d_{P_\Gamma, \Phi}(x_0, y) - d_\Gamma(x_0, y) \le
d_{P_\Gamma, \Phi}(x_0, y_0) - d_\Gamma(x_0, y_0)$. -/
theorem exists_mem_walkLengthBall_le_distDiff (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ y : V) :
    ∃ y₀ ∈ G.walkLengthBall x₀ (Nat.card (QuotVertex L V) - 1),
      G.growthPolytopeDist L Φ x₀ y - (G.dist x₀ y : ℝ) ≤
        G.growthPolytopeDist L Φ x₀ y₀ - (G.dist x₀ y₀ : ℝ) := by
  have : Nonempty V := ⟨x₀⟩
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  have : Finite (QuotVertex L V) := hG_per.finite_quotient_vertex
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  obtain ⟨p, hps, hpt, hpw⟩ := exists_walk_of_edist_eq_coe (hG.coe_dist x₀ y).symm
  obtain ⟨q₀, a, hwalk, hq₀_s, hq₀_t, _, _, hchain, _⟩ :=
    exists_walkablePair_of_walk (p.toQuotient L)
  have hq₀_src : q₀.src = quotVertexMk L x₀ := by simpa [hps] using hq₀_s
  let p₀ := G.liftWalk L q₀ x₀ hq₀_src
  let y₀ := p₀.tgt
  have hy₀_mem : y₀ ∈ G.walkLengthBall x₀ (Nat.card (QuotVertex L V) - 1) :=
    G.mem_walkLengthBall_iff.mpr ⟨p₀, G.src_liftWalk q₀ x₀ hq₀_src, rfl, by
      rw [G.length_liftWalk q₀ x₀ hq₀_src]; exact hwalk.1.length_le_card_sub_one⟩
  let z_hom : (G.quotientGraph L).homology1 :=
    ⟨a.sum fun c k ↦ (k : ℤ) • c.1.toChain, (G.quotientGraph L).cycle_sum_mem_homology1 a⟩
  have hchain' : (p.toQuotient L).toChain = (p₀.toQuotient L).toChain + z_hom.1 := by
    simpa [p₀, z_hom] using hchain
  obtain ⟨htgt_eq, hw_eq⟩ := G.tgt_eq_homologyMap_vadd_of_toChain_add
    (p := p₀) (p' := p) ((G.src_liftWalk q₀ x₀ hq₀_src).trans hps.symm)
    (by rw [G.toQuotient_liftWalk]; exact hq₀_t.symm) z_hom hchain'
  rw [hpt] at htgt_eq
  rw [G.weight_liftWalk, G.chainWeight_cycle_sum_eq L a] at hw_eq
  have hw_p : p.weight = q₀.weight + ∑ c ∈ a.support, a c * c.1.weight :=
    Int.ofNat_inj.mp (by simpa [Nat.cast_add] using hw_eq)
  have hdist_y₀ : G.dist x₀ y₀ ≤ q₀.weight := by
    simpa [p₀] using G.dist_le_walk_weight p₀ (G.src_liftWalk q₀ x₀ hq₀_src) rfl
  have hsub_eq : Φ y - Φ x₀ =
      LatticeReal.coeLattice L (G.homologyMap L z_hom) + (Φ y₀ - Φ x₀) := by
    rw [htgt_eq, hΦ _ y₀, LatticeReal.vadd_def, add_sub_assoc]
  have hcyc_dist : polytopeDist (G.growthPolytope L)
      (LatticeReal.coeLattice L (G.homologyMap L z_hom)) ≤
      ((∑ c ∈ a.support, a c * c.1.weight : ℕ) : ℝ) := by
    rw [polytopeDist_le_iff hP h0 (Nat.cast_nonneg _), G.homologyMap_cycle_sum_eq L a]
    exact G.sum_cycleDisplacement_mem_smul_growthPolytope L a.support a
  have htri : G.growthPolytopeDist L Φ x₀ y ≤
      ((∑ c ∈ a.support, a c * c.1.weight : ℕ) : ℝ) + G.growthPolytopeDist L Φ x₀ y₀ := by
    rw [growthPolytopeDist_def, growthPolytopeDist_def, hsub_eq]
    exact (polytopeDist_add_le hP h0 _ _).trans (add_le_add hcyc_dist le_rfl)
  refine ⟨y₀, hy₀_mem, ?_⟩
  have hdy : (G.dist x₀ y : ℝ) =
      (q₀.weight : ℝ) + ((∑ c ∈ a.support, a c * c.1.weight : ℕ) : ℝ) := by
    rw [← hpw, hw_p, Nat.cast_add]
  have hdy₀ : (G.dist x₀ y₀ : ℝ) ≤ (q₀.weight : ℝ) := Nat.cast_le.mpr hdist_y₀
  linarith

/-- $C_1(\Gamma, \Phi, x_0) < \infty$: the range defining `distDiffLower` is bounded above
(`bound_v12.tex` Definition 3.12, `\label{defi:C}`, line 669). -/
theorem bddAbove_distDiffLower (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V) :
    BddAbove (Set.range fun y : V ↦ G.growthPolytopeDist L Φ x₀ y - (G.dist x₀ y : ℝ)) := by
  classical
  let B := (G.finite_walkLengthBall L x₀ (Nat.card (QuotVertex L V) - 1)).toFinset
  have hBne : B.Nonempty :=
    (G.finite_walkLengthBall L x₀ _).toFinset_nonempty.mpr (G.nonempty_walkLengthBall x₀ _)
  refine ⟨B.sup' hBne (fun y ↦ G.growthPolytopeDist L Φ x₀ y - (G.dist x₀ y : ℝ)), ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨y₀, hy₀, hle⟩ := G.exists_mem_walkLengthBall_le_distDiff L hG Φ hΦ x₀ y
  exact hle.trans (Finset.le_sup' (fun z ↦ G.growthPolytopeDist L Φ x₀ z - (G.dist x₀ z : ℝ))
    ((G.finite_walkLengthBall L x₀ _).mem_toFinset.mpr hy₀))

/-- Every vertex $y \in V_\Gamma$ satisfies
$d_{P_\Gamma, \Phi}(x_0, y) - d_\Gamma(x_0, y) \le C_1(\Gamma, \Phi, x_0)$. -/
theorem growthPolytopeDist_sub_dist_le_distDiffLower (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ y : V) :
    G.growthPolytopeDist L Φ x₀ y - (G.dist x₀ y : ℝ) ≤ G.distDiffLower L Φ x₀ := by
  rw [G.distDiffLower_def]
  exact le_csSup (G.bddAbove_distDiffLower L hG Φ hΦ x₀) ⟨y, rfl⟩

/-- Nonnegativity $0 \le C_1(\Gamma, \Phi, x_0)$ (attained or exceeded at $y = x_0$). -/
theorem distDiffLower_nonneg (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V) :
    0 ≤ G.distDiffLower L Φ x₀ := by
  have : Nonempty V := ⟨x₀⟩
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  have h0_val : G.growthPolytopeDist L Φ x₀ x₀ - (G.dist x₀ x₀ : ℝ) = 0 := by
    rw [growthPolytopeDist_def, sub_self,
      polytopeDist_zero (G.isPolytope_growthPolytope (L := L))
        (G.zero_mem_interior_growthPolytope (L := L) hG),
      G.dist_self, Nat.cast_zero, sub_zero]
  exact h0_val ▸ G.growthPolytopeDist_sub_dist_le_distDiffLower L hG Φ hΦ x₀ x₀

/-- **Proposition 3.14(1) (`\label{prop:C2}`(1))** — $C_1(\Gamma, \Phi, x_0)$ equals the finite
maximum of $d_{P_\Gamma, \Phi}(x_0, y) - d_\Gamma(x_0, y)$ over $y \in B'_{c-1}(x_0)$
(`bound_v12.tex` lines 683–691). -/
theorem distDiffLower_eq_sup'_walkLengthBall (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V) :
    G.distDiffLower L Φ x₀ =
      (G.finite_walkLengthBall L x₀ (Nat.card (QuotVertex L V) - 1)).toFinset.sup'
        ((G.finite_walkLengthBall L x₀
          (Nat.card (QuotVertex L V) - 1)).toFinset_nonempty.mpr
          (G.nonempty_walkLengthBall x₀ _))
        (fun y ↦ G.growthPolytopeDist L Φ x₀ y - (G.dist x₀ y : ℝ)) := by
  refine le_antisymm ?_ ?_
  · rw [distDiffLower_def]
    refine csSup_le ⟨_, ⟨x₀, rfl⟩⟩ ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨y₀, hy₀, hle⟩ := G.exists_mem_walkLengthBall_le_distDiff L hG Φ hΦ x₀ y
    exact hle.trans (Finset.le_sup' (fun z ↦ G.growthPolytopeDist L Φ x₀ z - (G.dist x₀ z : ℝ))
      ((G.finite_walkLengthBall L x₀ _).mem_toFinset.mpr hy₀))
  · rw [Finset.sup'_le_iff]
    intro y _
    exact G.growthPolytopeDist_sub_dist_le_distDiffLower L hG Φ hΦ x₀ y

/-- Attainment form of Proposition 3.14(1): $C_1(\Gamma, \Phi, x_0)$ is attained at some vertex
$y_0 \in B'_{c-1}(x_0)$. -/
theorem exists_mem_walkLengthBall_distDiffLower_eq (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V) :
    ∃ y₀ ∈ G.walkLengthBall x₀ (Nat.card (QuotVertex L V) - 1),
      G.distDiffLower L Φ x₀ = G.growthPolytopeDist L Φ x₀ y₀ - (G.dist x₀ y₀ : ℝ) := by
  have hEq := G.distDiffLower_eq_sup'_walkLengthBall L hG Φ hΦ x₀
  obtain ⟨y₀, hy₀, hsup⟩ := Finset.exists_mem_eq_sup'
    ((G.finite_walkLengthBall L x₀ (Nat.card (QuotVertex L V) - 1)).toFinset_nonempty.mpr
      (G.nonempty_walkLengthBall x₀ _))
    (fun y ↦ G.growthPolytopeDist L Φ x₀ y - (G.dist x₀ y : ℝ))
  exact ⟨y₀, (G.finite_walkLengthBall L x₀ _).mem_toFinset.mp hy₀, hEq.trans hsup⟩

/-- **Path-displacement bound (`bound_v12.tex` Lemma 4.13 proof, line 1643)** — For any quotient
walk $q_0$ in $\Gamma / L$ starting at $\overline{x_0}$,
$\mu_\Phi(\langle q_0 \rangle) \in (C_1(\Gamma, \Phi, x_0) + w(q_0)) \cdot P_\Gamma$. -/
theorem chainRealizationMap_toChain_mem_smul_growthPolytope (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V)
    (q₀ : (G.quotientGraph L).Walk) (hq₀ : q₀.src = quotVertexMk L x₀) :
    G.chainRealizationMap L Φ hΦ q₀.toChain ∈
      (G.distDiffLower L Φ x₀ + (q₀.weight : ℝ)) • G.growthPolytope L := by
  have : Nonempty V := ⟨x₀⟩
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  let p₀ := G.liftWalk L q₀ x₀ hq₀
  let y₀ := p₀.tgt
  have hvec : G.chainRealizationMap L Φ hΦ q₀.toChain = Φ y₀ - Φ x₀ := by
    rw [← G.toQuotient_liftWalk q₀ x₀ hq₀, G.chainRealizationMap_toChain Φ hΦ p₀,
      G.walkVec_def, G.src_liftWalk]
  rw [hvec, ← polytopeDist_le_iff (G.isPolytope_growthPolytope (L := L))
    (G.zero_mem_interior_growthPolytope (L := L) hG)
    (add_nonneg (G.distDiffLower_nonneg L hG Φ hΦ x₀) (Nat.cast_nonneg _))]
  have h1 := G.growthPolytopeDist_sub_dist_le_distDiffLower L hG Φ hΦ x₀ y₀
  have h2 : (G.dist x₀ y₀ : ℝ) ≤ (q₀.weight : ℝ) := by
    exact_mod_cast (G.dist_le_walk_weight p₀ (G.src_liftWalk q₀ x₀ hq₀) rfl).trans_eq
      (G.weight_liftWalk q₀ x₀ hq₀)
  rw [← growthPolytopeDist_def]
  linarith

end Prop314Part1

/-! ### 2. Proposition 3.14(2) (`\label{prop:C2}`(2)) and Finiteness of `C₂` -/

section Prop314Part2

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

/-- Minimum cycle weight $d_v := \min_{q \in \nu^{-1}(v)} w(q)$ at $v \in L_{\mathbb{R}}$
(`bound_v12.tex` Proposition 3.14(2), line 698). -/
noncomputable def minCycleWeightAt (v : LatticeReal L) : ℕ :=
  sInf {w : ℕ | ∃ q : (G.quotientGraph L).cycles, G.cycleNormMap L q = v ∧ q.1.weight = w}

theorem minCycleWeightAt_def (v : LatticeReal L) :
    G.minCycleWeightAt L v =
      sInf {w : ℕ | ∃ q : (G.quotientGraph L).cycles,
        G.cycleNormMap L q = v ∧ q.1.weight = w} := by rfl

/-- Every cycle $q$ normalizing to $v$ satisfies $d_v \le w(q)$. -/
theorem minCycleWeightAt_le {v : LatticeReal L} {q : (G.quotientGraph L).cycles}
    (hq : G.cycleNormMap L q = v) : G.minCycleWeightAt L v ≤ q.1.weight := by
  rw [G.minCycleWeightAt_def]
  exact csInf_le (OrderBot.bddBelow _) ⟨q, hq, rfl⟩

/-- For every vertex $v \in V(P_\Gamma)$ of a strongly connected periodic graph, the minimum
$d_v = \mathrm{minCycleWeightAt}\ v$ is attained by a cycle $q \in \nu^{-1}(v)$. -/
theorem exists_cycle_minCycleWeightAt (hG : G.IsStronglyConnected) [Nonempty V]
    {v : LatticeReal L} (hv : v ∈ (G.growthPolytope L).extremePoints ℝ) :
    ∃ q : (G.quotientGraph L).cycles,
      G.cycleNormMap L q = v ∧ q.1.weight = G.minCycleWeightAt L v := by
  obtain ⟨q₀, hq₀⟩ := G.extremePoints_growthPolytope_subset_range_cycleNormMap (L := L) hG hv
  rw [G.minCycleWeightAt_def]
  exact Nat.sInf_mem (s := {w : ℕ | ∃ q : (G.quotientGraph L).cycles,
    G.cycleNormMap L q = v ∧ q.1.weight = w}) ⟨q₀.1.weight, q₀, hq₀, rfl⟩

/-- Every vertex $v \in V(P_\Gamma)$ has strictly positive minimum cycle weight $0 < d_v$. -/
theorem minCycleWeightAt_pos (hG : G.IsStronglyConnected) [Nonempty V]
    {v : LatticeReal L} (hv : v ∈ (G.growthPolytope L).extremePoints ℝ) :
    0 < G.minCycleWeightAt L v := by
  obtain ⟨q, _, hqw⟩ := G.exists_cycle_minCycleWeightAt L hG hv
  exact hqw ▸ G.cycle_weight_pos (L := L) q

/-- Half-open fundamental parallelepiped $\sum_{v \in V(\Delta)} [0, 1) d_v v$ over a simplex
$\Delta \subseteq L_{\mathbb{R}}$ (`bound_v12.tex` Proposition 3.14(2), line 709). -/
noncomputable def simplexFundBox (Δ : Set (LatticeReal L)) : Set (LatticeReal L) :=
  {z | ∃ (hfin : (Δ.extremePoints ℝ).Finite) (c : LatticeReal L → ℝ),
    (∀ v ∈ Δ.extremePoints ℝ, c v ∈ Set.Ico (0 : ℝ) 1) ∧
    z = ∑ v ∈ hfin.toFinset, c v • (G.minCycleWeightAt L v : ℝ) • v}

theorem simplexFundBox_def (Δ : Set (LatticeReal L)) :
    G.simplexFundBox L Δ =
      {z | ∃ (hfin : (Δ.extremePoints ℝ).Finite) (c : LatticeReal L → ℝ),
        (∀ v ∈ Δ.extremePoints ℝ, c v ∈ Set.Ico (0 : ℝ) 1) ∧
        z = ∑ v ∈ hfin.toFinset, c v • (G.minCycleWeightAt L v : ℝ) • v} := by rfl

theorem mem_simplexFundBox_iff {Δ : Set (LatticeReal L)} [Fintype (Δ.extremePoints ℝ)]
    {z : LatticeReal L} :
    z ∈ G.simplexFundBox L Δ ↔
      ∃ c : Δ.extremePoints ℝ → ℝ,
        (∀ v : Δ.extremePoints ℝ, c v ∈ Set.Ico (0 : ℝ) 1) ∧
        z = ∑ v : Δ.extremePoints ℝ, c v • (G.minCycleWeightAt L v.1 : ℝ) • v.1 := by
  classical
  rw [G.simplexFundBox_def]
  constructor
  · rintro ⟨hfin, c, hc, rfl⟩
    refine ⟨fun v ↦ c v.1, fun v ↦ hc v.1 v.2, ?_⟩
    have hset : hfin.toFinset = (Finset.univ : Finset (Δ.extremePoints ℝ)).image Subtype.val := by
      ext x; simp
    rw [hset, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  · rintro ⟨c, hc, rfl⟩
    have hfin : (Δ.extremePoints ℝ).Finite := Set.toFinite _
    refine ⟨hfin, fun x ↦ if hx : x ∈ Δ.extremePoints ℝ then c ⟨x, hx⟩ else 0,
      fun x hx ↦ by simp [hx, hc ⟨x, hx⟩], ?_⟩
    have hset : hfin.toFinset = (Finset.univ : Finset (Δ.extremePoints ℝ)).image Subtype.val := by
      ext x; simp
    rw [hset, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [v.2]

/-- Bounded fundamental set
$Q := \bigcup_{\sigma \in \mathrm{Facet}(P_\Gamma),\ \Delta \in T_\sigma}
(\sum_{v \in V(\Delta)} [0, 1) d_v v) \subseteq L_{\mathbb{R}}$
(`bound_v12.tex` Proposition 3.14(2), lines 706–710). -/
noncomputable def boundedFundSet
    (T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L))) :
    Set (LatticeReal L) :=
  ⋃ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ) (Δ ∈ T σ hσ),
    G.simplexFundBox L Δ

theorem boundedFundSet_def
    (T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L))) :
    G.boundedFundSet L T =
      ⋃ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ) (Δ ∈ T σ hσ),
        G.simplexFundBox L Δ := by rfl

/-- The origin $0$ belongs to `G.boundedFundSet L T` whenever each $T_\sigma$ triangulates
$\sigma$. -/
theorem zero_mem_boundedFundSet (hG : G.IsStronglyConnected) [Nonempty V]
    {T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L))}
    (hT : ∀ σ (hσ : IsFacet (G.growthPolytope L) σ), IsPolytopeTriangulation σ (T σ hσ)) :
    (0 : LatticeReal L) ∈ G.boundedFundSet L T := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  have hdim : 1 ≤ Module.finrank ℝ (LatticeReal L) := by
    rw [G.finrank_latticeReal (L := L)]; exact hG_per.pos_dim
  obtain ⟨σ, hσ⟩ := nonempty_facets_of_zero_mem_interior (G.isPolytope_growthPolytope (L := L))
    (G.zero_mem_interior_growthPolytope (L := L) hG) hdim
  have hσ_ne : σ.Nonempty := hσ.nonempty
  rw [(hT σ hσ).eq_biUnion] at hσ_ne
  obtain ⟨_, hx⟩ := hσ_ne
  obtain ⟨Δ, hΔ, _⟩ := Set.mem_iUnion₂.mp hx
  have hfin := ((hT σ hσ).isAffineSimplexOfDim hΔ).extremePoints_finite
  rw [G.boundedFundSet_def]
  refine Set.mem_iUnion₂.mpr ⟨σ, hσ, Set.mem_iUnion₂.mpr ⟨Δ, hΔ, ?_⟩⟩
  rw [G.simplexFundBox_def]
  exact ⟨hfin, fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_lt_one⟩, by simp⟩

/-- Nonemptiness of `{y : V | Φ y - Φ x₀ ∈ G.boundedFundSet L T}` (`x₀` belongs to it). -/
theorem nonempty_preimage_boundedFundSet (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (x₀ : V)
    {T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L))}
    (hT : ∀ σ (hσ : IsFacet (G.growthPolytope L) σ), IsPolytopeTriangulation σ (T σ hσ)) :
    {y : V | Φ y - Φ x₀ ∈ G.boundedFundSet L T}.Nonempty := by
  have : Nonempty V := ⟨x₀⟩
  exact ⟨x₀, by simpa using G.zero_mem_boundedFundSet L hG hT⟩

/-- Finiteness of `{y : V | Φ y - Φ x₀ ∈ G.boundedFundSet L T}`: `Q` is bounded, `V / L` is finite,
and `coeLattice L` embeds `L` discretely (`bound_v12.tex` Proposition 3.14(2), line 720). -/
theorem finite_preimage_boundedFundSet (Φ : V → LatticeReal L)
    (hΦ : IsPeriodicRealization L Φ) (x₀ : V)
    {T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L))}
    (hT : ∀ σ (hσ : IsFacet (G.growthPolytope L) σ), IsPolytopeTriangulation σ (T σ hσ)) :
    {y : V | Φ y - Φ x₀ ∈ G.boundedFundSet L T}.Finite := by
  classical
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  have : Finite (QuotVertex L V) := hG_per.finite_quotient_vertex
  let _ : Fintype (QuotVertex L V) := Fintype.ofFinite (QuotVertex L V)
  let b₀ := Module.Free.chooseBasis ℤ L
  have : Fintype (Module.Free.ChooseBasisIndex ℤ L) :=
    Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ L)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = n := by
    rw [← Module.finrank_eq_card_basis b₀, hG_per.finrank_lattice]
  let b : Module.Basis (Fin n) ℤ L := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  let e : LatticeReal L ≃L[ℝ] EuclideanSpace ℝ (Fin n) := LatticeReal.basisCoordCLE b
  have hQ_bdd : Bornology.IsBounded ((e : _ → _) '' G.boundedFundSet L T) := by
    have hF_fin := finite_facets_of_isModuleTopology (G.isPolytope_growthPolytope (L := L))
    have hcov : ((e : _ → _) '' G.boundedFundSet L T) =
        ⋃ (σ : hF_fin.toFinset) (Δ ∈ T σ.1 (hF_fin.mem_toFinset.mp σ.2)),
          (e : _ → _) '' G.simplexFundBox L Δ := by
      ext w
      simp only [boundedFundSet_def, Set.mem_image, Set.mem_iUnion, Subtype.exists,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun ⟨z, ⟨σ, hσ, Δ, hΔ, hz⟩, hze⟩ ↦ ⟨σ, hσ, Δ, hΔ, z, hz, hze⟩,
        fun ⟨σ, hσ, Δ, hΔ, z, hz, hze⟩ ↦ ⟨z, ⟨σ, hσ, Δ, hΔ, hz⟩, hze⟩⟩
    rw [hcov]
    refine Bornology.isBounded_iUnion.mpr fun σ ↦ ?_
    let hσ : IsFacet (G.growthPolytope L) σ.1 := hF_fin.mem_toFinset.mp σ.2
    have hT_fin := (hT σ.1 hσ).finite
    rw [← hT_fin.coe_toFinset]
    refine (Bornology.isBounded_biUnion_finset (s := hT_fin.toFinset)).mpr fun Δ hΔ_mem ↦ ?_
    have hΔ : Δ ∈ T σ.1 hσ := hT_fin.mem_toFinset.mp hΔ_mem
    have hext_fin := ((hT σ.1 hσ).isAffineSimplexOfDim hΔ).extremePoints_finite
    let RΔ : ℝ := ∑ v ∈ hext_fin.toFinset, (G.minCycleWeightAt L v : ℝ) * ‖e v‖
    refine (Metric.isBounded_closedBall (x := 0) (r := RΔ)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hfin', c, hc, rfl⟩ := by rwa [G.simplexFundBox_def] at hz
    rw [Metric.mem_closedBall, dist_zero_right, map_sum]
    have hfin_eq : hfin'.toFinset = hext_fin.toFinset := by ext; simp
    rw [hfin_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv ↦ ?_)
    have hcv := hc v (hext_fin.mem_toFinset.mp hv)
    rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hcv.1,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hcv.2.le
  obtain ⟨RQ, hRQ⟩ := Metric.isBounded_iff_subset_closedBall (c := 0).mp hQ_bdd
  choose rep hrep using fun q : QuotVertex L V ↦ Quotient.exists_rep q
  have hQ_univ_ne : (Finset.univ : Finset (QuotVertex L V)).Nonempty :=
    ⟨quotVertexMk L x₀, Finset.mem_univ _⟩
  let R_rep : ℝ := Finset.univ.sup' hQ_univ_ne (fun q : QuotVertex L V ↦ ‖e (Φ (rep q) - Φ x₀)‖)
  let M : ℤ := Int.ceil (max 0 (RQ + R_rep))
  let box : Set (Fin n → ℤ) := Set.univ.pi fun _ ↦ Set.Icc (-M) M
  have hbox_fin : box.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc (-M) M
  let U_set : Set L := (fun u : L ↦ (b.repr u : Fin n → ℤ)) ⁻¹' box
  have hU_fin : U_set.Finite :=
    hbox_fin.preimage (DFunLike.coe_injective.comp b.repr.injective).injOn
  refine ((hU_fin.prod Set.finite_univ).image fun p : L × QuotVertex L V ↦ p.1 +ᵥ rep p.2).subset ?_
  intro y hyQ
  let q := quotVertexMk L y
  have hqy : quotVertexMk L (rep q) = quotVertexMk L y := hrep q
  let u := orbitSub L hqy
  have huy : u +ᵥ rep q = y := orbitSub_vadd hqy
  refine ⟨(u, q), ⟨fun i _ ↦ ?_, trivial⟩, huy⟩
  have hQ_mem : e (Φ y - Φ x₀) ∈ Metric.closedBall 0 RQ := hRQ ⟨Φ y - Φ x₀, hyQ, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hQ_mem
  have hdecomp : e (LatticeReal.coeLattice L u) =
      e (Φ y - Φ x₀) - e (Φ (rep q) - Φ x₀) := by
    rw [← map_sub, ← huy, hΦ u (rep q), LatticeReal.vadd_def]
    congr 1; abel
  have hrep_le : ‖e (Φ (rep q) - Φ x₀)‖ ≤ R_rep :=
    Finset.le_sup' (fun q' : QuotVertex L V ↦ ‖e (Φ (rep q') - Φ x₀)‖) (Finset.mem_univ q)
  have hu_norm : ‖e (LatticeReal.coeLattice L u)‖ ≤ RQ + R_rep := by
    rw [hdecomp]
    exact (norm_sub_le _ _).trans (add_le_add hQ_mem hrep_le)
  have hcoord : |(b.repr u i : ℝ)| ≤ (M : ℝ) := by
    have h1 : |e (LatticeReal.coeLattice L u) i| ≤ ‖e (LatticeReal.coeLattice L u)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e (LatticeReal.coeLattice L u)) i
    rw [LatticeReal.basisCoordCLE_coeLattice_apply b u i] at h1
    exact (h1.trans hu_norm).trans ((le_max_right 0 _).trans (Int.le_ceil _))
  rw [← Int.cast_abs] at hcoord
  have habs : |b.repr u i| ≤ M := Int.cast_le.mp hcoord
  exact abs_le.mp habs

/-- On a strongly connected periodic graph, the infimum `G.spanningWalkDist L x₀ y` ($d'(x_0, y)$)
is attained by a walk $p$ from $x_0$ to $y$ with $\mathrm{supp}(\overline{p}) = V_\Gamma / L$
(`bound_v12.tex` Proposition 3.14(2), lines 714–715). -/
theorem exists_spanningWalk (hG : G.IsStronglyConnected) (x₀ y : V) :
    ∃ p : G.Walk, p.src = x₀ ∧ p.tgt = y ∧
      (p.toQuotient L).support = Set.univ ∧ p.weight = G.spanningWalkDist L x₀ y := by
  classical
  have : Finite (QuotVertex L V) := hG_per.finite_quotient_vertex
  let _ : Fintype (QuotVertex L V) := Fintype.ofFinite (QuotVertex L V)
  obtain ⟨q₁, hq₁s, _, hq₁supp⟩ := exists_walk_covering_list (hG.quotientGraph L)
    (Finset.univ : Finset (QuotVertex L V)).toList (quotVertexMk L x₀) (quotVertexMk L y)
  let p₁ := G.liftWalk L q₁ x₀ hq₁s
  obtain ⟨p₂, hp₂s, hp₂t⟩ := (G.isStronglyConnected_iff_exists_walk.mp hG) p₁.tgt y
  let p₀ := p₁.append p₂ hp₂s.symm
  have hp₀_supp : (p₀.toQuotient L).support = Set.univ := by
    refine Set.eq_univ_of_forall fun v ↦ ?_
    rw [Walk.toQuotient_append, Walk.append_support]
    left
    rw [G.toQuotient_liftWalk]
    exact hq₁supp (Finset.mem_toList.mpr (Finset.mem_univ v))
  rw [G.spanningWalkDist_def]
  exact Nat.sInf_mem (s := {w : ℕ | ∃ p : G.Walk, p.src = x₀ ∧ p.tgt = y ∧
    (p.toQuotient L).support = Set.univ ∧ p.weight = w})
    ⟨p₀.weight, p₀, G.src_liftWalk q₁ x₀ hq₁s, by simp [p₀, hp₂t], hp₀_supp, rfl⟩

/-- Shortest-walk distance is at most spanning-walk distance: $d_\Gamma(x_0, y) \le d'(x_0, y)$. -/
theorem dist_le_spanningWalkDist (hG : G.IsStronglyConnected) (x₀ y : V) :
    G.dist x₀ y ≤ G.spanningWalkDist L x₀ y := by
  obtain ⟨p, hs, ht, _, hw⟩ := G.exists_spanningWalk L hG x₀ y
  exact hw ▸ G.dist_le_walk_weight p hs ht

/-- Upper-bound invariant
$C'_2 := \max\{d'(x_0, y) - d_{P_\Gamma, \Phi}(x_0, y) \mid y \in V_\Gamma,\
\Phi(y) - \Phi(x_0) \in Q\}$ (`bound_v12.tex` Proposition 3.14(2), lines 720–722). -/
noncomputable def c2UpperBound (Φ : V → LatticeReal L) (x₀ : V)
    (T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L))) : ℝ :=
  sSup ((fun y : V ↦ (G.spanningWalkDist L x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y) ''
    {y : V | Φ y - Φ x₀ ∈ G.boundedFundSet L T})

theorem c2UpperBound_def (Φ : V → LatticeReal L) (x₀ : V)
    (T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L))) :
    G.c2UpperBound L Φ x₀ T =
      sSup ((fun y : V ↦ (G.spanningWalkDist L x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y) ''
        {y : V | Φ y - Φ x₀ ∈ G.boundedFundSet L T}) := by rfl

theorem le_c2UpperBound (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V)
    {T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L))}
    (hT : ∀ σ (hσ : IsFacet (G.growthPolytope L) σ), IsPolytopeTriangulation σ (T σ hσ))
    {y : V} (hy : Φ y - Φ x₀ ∈ G.boundedFundSet L T) :
    (G.spanningWalkDist L x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y ≤ G.c2UpperBound L Φ x₀ T := by
  rw [G.c2UpperBound_def]
  exact le_csSup ((G.finite_preimage_boundedFundSet L Φ hΦ x₀ hT).image _).bddAbove ⟨y, hy, rfl⟩

/-- `c2UpperBound` equals the `Finset.sup'` maximum over the finite nonempty set
`{y : V | Φ y - Φ x₀ ∈ G.boundedFundSet L T}`. -/
theorem c2UpperBound_eq_sup'_preimage_boundedFundSet (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V)
    {T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L))}
    (hT : ∀ σ (hσ : IsFacet (G.growthPolytope L) σ), IsPolytopeTriangulation σ (T σ hσ)) :
    G.c2UpperBound L Φ x₀ T =
      (G.finite_preimage_boundedFundSet L Φ hΦ x₀ hT).toFinset.sup'
        ((G.finite_preimage_boundedFundSet L Φ hΦ x₀ hT).toFinset_nonempty.mpr
          (G.nonempty_preimage_boundedFundSet L hG Φ x₀ hT))
        (fun y ↦ (G.spanningWalkDist L x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y) := by
  have hfin := G.finite_preimage_boundedFundSet L Φ hΦ x₀ hT
  have hne := G.nonempty_preimage_boundedFundSet L hG Φ x₀ hT
  refine le_antisymm ?_ ?_
  · rw [c2UpperBound_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.le_sup' (fun z ↦ (G.spanningWalkDist L x₀ z : ℝ) - G.growthPolytopeDist L Φ x₀ z)
      (hfin.mem_toFinset.mpr hy)
  · rw [Finset.sup'_le_iff]
    intro y hy
    exact G.le_c2UpperBound L Φ hΦ x₀ hT (hfin.mem_toFinset.mp hy)

/-- Attainment of `c2UpperBound` on `{y : V | Φ y - Φ x₀ ∈ G.boundedFundSet L T}`. -/
theorem exists_mem_boundedFundSet_c2UpperBound_eq (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V)
    {T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L))}
    (hT : ∀ σ (hσ : IsFacet (G.growthPolytope L) σ), IsPolytopeTriangulation σ (T σ hσ)) :
    ∃ y : V, Φ y - Φ x₀ ∈ G.boundedFundSet L T ∧
      G.c2UpperBound L Φ x₀ T =
        (G.spanningWalkDist L x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y := by
  have hfin := G.finite_preimage_boundedFundSet L Φ hΦ x₀ hT
  have hEq := G.c2UpperBound_eq_sup'_preimage_boundedFundSet L hG Φ hΦ x₀ hT
  obtain ⟨y, hy, hsup⟩ := Finset.exists_mem_eq_sup'
    (hfin.toFinset_nonempty.mpr (G.nonempty_preimage_boundedFundSet L hG Φ x₀ hT))
    (fun z ↦ (G.spanningWalkDist L x₀ z : ℝ) - G.growthPolytopeDist L Φ x₀ z)
  exact ⟨y, hfin.mem_toFinset.mp hy, hEq.trans hsup⟩

/-- Nonnegativity $0 \le C'_2$. -/
theorem c2UpperBound_nonneg (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V)
    {T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L))}
    (hT : ∀ σ (hσ : IsFacet (G.growthPolytope L) σ), IsPolytopeTriangulation σ (T σ hσ)) :
    0 ≤ G.c2UpperBound L Φ x₀ T := by
  have : Nonempty V := ⟨x₀⟩
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  have hx₀ : Φ x₀ - Φ x₀ ∈ G.boundedFundSet L T := by
    simpa using G.zero_mem_boundedFundSet L hG hT
  have hle := G.le_c2UpperBound L Φ hΦ x₀ hT hx₀
  have hd0 : G.growthPolytopeDist L Φ x₀ x₀ = 0 := by
    rw [growthPolytopeDist_def, sub_self,
      polytopeDist_zero (G.isPolytope_growthPolytope (L := L))
        (G.zero_mem_interior_growthPolytope (L := L) hG)]
  have hnn : 0 ≤ (G.spanningWalkDist L x₀ x₀ : ℝ) := Nat.cast_nonneg _
  linarith

/-- Pointwise bound of Proposition 3.14(2): for every $y \in V_\Gamma$,
$d_\Gamma(x_0, y) - d_{P_\Gamma, \Phi}(x_0, y) \le C'_2$. -/
theorem dist_sub_growthPolytopeDist_le_c2UpperBound (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V)
    (T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L)))
    (hT : ∀ σ (hσ : IsFacet (G.growthPolytope L) σ), IsPolytopeTriangulation σ (T σ hσ))
    (hT_vert : ∀ σ (hσ : IsFacet (G.growthPolytope L) σ),
      ∀ Δ ∈ T σ hσ, Δ.extremePoints ℝ ⊆ σ.extremePoints ℝ) (y : V) :
    (G.dist x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y ≤ G.c2UpperBound L Φ x₀ T := by
  classical
  have : Nonempty V := ⟨x₀⟩
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  have hP := G.isPolytope_growthPolytope (L := L)
  have h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  have hdim : 1 ≤ Module.finrank ℝ (LatticeReal L) := by
    rw [G.finrank_latticeReal (L := L)]; exact hG_per.pos_dim
  obtain ⟨σ, hσ, hy_coneσ⟩ := exists_isFacet_mem_coneOver hP h0 hdim (Φ y - Φ x₀)
  obtain ⟨t_σ, ht_σ, w_σ, hw_σ, htw_eq⟩ :=
    (mem_coneOver_iff hσ.nonempty (hP.of_isFace hσ.isFace).convex).mp hy_coneσ
  have hw_union : w_σ ∈ ⋃ Δ ∈ T σ hσ, Δ := (hT σ hσ).eq_biUnion ▸ hw_σ
  obtain ⟨Δ, hΔ, hw_Δ⟩ := Set.mem_iUnion₂.mp hw_union
  have hy_coneΔ : Φ y - Φ x₀ ∈ coneOver Δ :=
    htw_eq ▸ smul_mem_coneOver ht_σ (subset_coneOver Δ hw_Δ)
  have hΔ_simp := (hT σ hσ).isAffineSimplexOfDim hΔ
  have hΔ_sub := (hT σ hσ).subset hΔ
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  let α : Δ.extremePoints ℝ → ℝ := fun v ↦ simplexCoord _ hP h0 hσ hΔ_sub hΔ_simp v (Φ y - Φ x₀)
  have hα_nn : ∀ v, 0 ≤ α v :=
    (mem_coneOver_simplex_iff _ hP h0 hσ hΔ_sub hΔ_simp).mp hy_coneΔ
  have hv_extP (v : Δ.extremePoints ℝ) : v.1 ∈ (G.growthPolytope L).extremePoints ℝ := by
    have hvσ := hT_vert σ hσ Δ hΔ v.2
    rw [hσ.isFace.extremePoints_eq] at hvσ
    exact hvσ.1
  choose q_v hq_norm hq_wt using fun v : Δ.extremePoints ℝ ↦
    G.exists_cycle_minCycleWeightAt L hG (hv_extP v)
  let dv : Δ.extremePoints ℝ → ℕ := fun v ↦ G.minCycleWeightAt L v.1
  have hdv_pos (v : Δ.extremePoints ℝ) : 0 < (dv v : ℝ) :=
    Nat.cast_pos.mpr (G.minCycleWeightAt_pos L hG (hv_extP v))
  let kv : Δ.extremePoints ℝ → ℕ := fun v ↦ Nat.floor (α v / (dv v : ℝ))
  let rv : Δ.extremePoints ℝ → ℝ := fun v ↦ α v / (dv v : ℝ) - (kv v : ℝ)
  have hrv_Ico (v : Δ.extremePoints ℝ) : rv v ∈ Set.Ico (0 : ℝ) 1 := by
    have hfl := Nat.floor_le (div_nonneg (hα_nn v) (hdv_pos v).le)
    have hlt := Nat.lt_floor_add_one (α v / (dv v : ℝ))
    exact ⟨sub_nonneg.mpr hfl, by dsimp [rv, kv]; linarith⟩
  have hα_split (v : Δ.extremePoints ℝ) :
      α v = ((kv v * dv v : ℕ) : ℝ) + rv v * (dv v : ℝ) := by
    dsimp [rv]
    rw [Nat.cast_mul, sub_mul, div_mul_cancel₀ _ (hdv_pos v).ne']
    ring
  have hdv_vec (v : Δ.extremePoints ℝ) :
      (dv v : ℝ) • v.1 =
        LatticeReal.coeLattice L (G.cycleDisplacement L (q_v v).1 (q_v v).2) := by
    dsimp [dv]
    rw [← hq_wt v, ← hq_norm v, G.weight_smul_cycleNormMap (L := L) (q_v v)]
  let u : L := ∑ v : Δ.extremePoints ℝ, kv v • G.cycleDisplacement L (q_v v).1 (q_v v).2
  let y' : V := (-u) +ᵥ y
  have hy'_vec : Φ y' - Φ x₀ = ∑ v : Δ.extremePoints ℝ, rv v • (dv v : ℝ) • v.1 := by
    dsimp only [y']
    rw [hΦ (-u) y, LatticeReal.vadd_def, map_neg, neg_add_eq_sub, sub_right_comm]
    have hsum_α : Φ y - Φ x₀ = ∑ v : Δ.extremePoints ℝ, α v • v.1 :=
      (sum_simplexCoord_smul _ hP h0 hσ hΔ_sub hΔ_simp (Φ y - Φ x₀)).symm
    have hcoe_u : LatticeReal.coeLattice L u =
        ∑ v : Δ.extremePoints ℝ, ((kv v * dv v : ℕ) : ℝ) • v.1 := by
      dsimp only [u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_nsmul, ← hdv_vec v, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul]
    rw [hsum_α, hcoe_u, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hα_split v, add_smul, add_sub_cancel_left, smul_smul]
  have hy'_Q : Φ y' - Φ x₀ ∈ G.boundedFundSet L T := by
    rw [G.boundedFundSet_def]
    refine Set.mem_iUnion₂.mpr ⟨σ, hσ, Set.mem_iUnion₂.mpr ⟨Δ, hΔ, ?_⟩⟩
    exact (G.mem_simplexFundBox_iff L).mpr ⟨rv, hrv_Ico, hy'_vec⟩
  have hy'_coneΔ : Φ y' - Φ x₀ ∈ coneOver Δ := by
    rw [hy'_vec]
    refine (Submodule.span ℝ≥0 Δ).sum_mem fun v _ ↦ ?_
    exact smul_mem_coneOver (hrv_Ico v).1
      (smul_mem_coneOver (Nat.cast_nonneg _) (subset_coneOver Δ (extremePoints_subset v.2)))
  have hdistP_y : G.growthPolytopeDist L Φ x₀ y = ∑ v : Δ.extremePoints ℝ, α v := by
    rw [G.growthPolytopeDist_def]
    exact polytopeDist_eq_sum_simplexCoord _ hP h0 hσ hΔ_sub hΔ_simp hy_coneΔ
  have hdistP_y' : G.growthPolytopeDist L Φ x₀ y' =
      ∑ v : Δ.extremePoints ℝ, rv v * (dv v : ℝ) := by
    rw [growthPolytopeDist_def,
      polytopeDist_eq_sum_simplexCoord _ hP h0 hσ hΔ_sub hΔ_simp hy'_coneΔ]
    have hsum_r : ∑ v : Δ.extremePoints ℝ, (rv v * (dv v : ℝ)) • v.1 = Φ y' - Φ x₀ := by
      rw [hy'_vec]; exact Finset.sum_congr rfl fun v _ ↦ mul_smul (rv v) (dv v : ℝ) v.1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact (eq_simplexCoord_of_sum_smul_eq _ hP h0 hσ hΔ_sub hΔ_simp hsum_r v).symm
  obtain ⟨p', hp's, hp't, hp'u, hp'w⟩ := G.exists_spanningWalk L hG x₀ y'
  obtain ⟨q'', hq''s, hq''t, _, hq''ch⟩ :=
    exists_splice_finset_cycles_univ (Finset.univ : Finset (Δ.extremePoints ℝ))
      (p'.toQuotient L) hp'u q_v kv
  have hq''_src : q''.src = quotVertexMk L x₀ := by simpa [hp's] using hq''s
  let p := G.liftWalk L q'' x₀ hq''_src
  have hz_mem : (∑ v : Δ.extremePoints ℝ, (kv v : ℤ) • (q_v v).1.toChain) ∈
      (G.quotientGraph L).homology1 :=
    sum_mem fun v _ ↦ zsmul_mem ((G.quotientGraph L).toChain_mem_homology1_of_isCycle (q_v v).2) _
  let z_hom : (G.quotientGraph L).homology1 := ⟨_, hz_mem⟩
  have hchain_p : (p.toQuotient L).toChain = (p'.toQuotient L).toChain + z_hom.1 := by
    simpa [p, z_hom] using hq''ch
  obtain ⟨htgt_p, hw_p⟩ := G.tgt_eq_homologyMap_vadd_of_toChain_add
    (p := p') (p' := p) (hp's.trans (G.src_liftWalk q'' x₀ hq''_src).symm)
    (by rw [G.toQuotient_liftWalk]; exact hq''t) z_hom hchain_p
  have hhom_u : G.homologyMap L z_hom = u := by
    apply LatticeReal.coeLattice_injective (L := L)
    rw [G.coeLattice_homologyMap Φ hΦ z_hom]
    change G.chainRealizationMap L Φ hΦ (∑ v : Δ.extremePoints ℝ, (kv v : ℤ) • (q_v v).1.toChain) =
      LatticeReal.coeLattice L u
    dsimp only [u]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_zsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
    exact congrArg (kv v • ·) (G.coeLattice_homologyMap Φ hΦ
      ⟨(q_v v).1.toChain, (G.quotientGraph L).toChain_mem_homology1_of_isCycle (q_v v).2⟩).symm
  have hp_tgt_y : p.tgt = y := by
    rw [htgt_p, hhom_u, hp't]; exact vadd_neg_vadd u y
  have hw_z : (G.quotientGraph L).chainWeight z_hom.1 =
      ∑ v : Δ.extremePoints ℝ, ((kv v * dv v : ℕ) : ℤ) := by
    dsimp only [z_hom]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [chainWeight_toChain, hq_wt v, dv]
  have hp_wt : p.weight = G.spanningWalkDist L x₀ y' + ∑ v : Δ.extremePoints ℝ, kv v * dv v := by
    rw [hp'w, hw_z, ← Nat.cast_sum, ← Nat.cast_add] at hw_p
    exact Int.ofNat_inj.mp hw_p
  have hdist_le : (G.dist x₀ y : ℝ) ≤
      (G.spanningWalkDist L x₀ y' : ℝ) + ∑ v : Δ.extremePoints ℝ, ((kv v * dv v : ℕ) : ℝ) := by
    have h1 := G.dist_le_walk_weight p (G.src_liftWalk q'' x₀ hq''_src) hp_tgt_y
    rw [hp_wt] at h1
    exact_mod_cast h1
  have hdistP_split : G.growthPolytopeDist L Φ x₀ y =
      G.growthPolytopeDist L Φ x₀ y' + ∑ v : Δ.extremePoints ℝ, ((kv v * dv v : ℕ) : ℝ) := by
    rw [hdistP_y, hdistP_y', add_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ hα_split v
  have hle_Q := G.le_c2UpperBound L Φ hΦ x₀ hT hy'_Q
  linarith

/-- **Proposition 3.14(2) (`\label{prop:C2}`(2))** — For any vertex-preserving triangulation
choice $T_\sigma$ of the facets of $P_\Gamma$, $C_2(\Gamma, \Phi, x_0) \le C'_2$
(`bound_v12.tex` lines 694–725). -/
theorem distDiffUpper_le_c2UpperBound (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V)
    (T : ∀ σ : Set (LatticeReal L),
      IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L)))
    (hT : ∀ σ (hσ : IsFacet (G.growthPolytope L) σ), IsPolytopeTriangulation σ (T σ hσ))
    (hT_vert : ∀ σ (hσ : IsFacet (G.growthPolytope L) σ),
      ∀ Δ ∈ T σ hσ, Δ.extremePoints ℝ ⊆ σ.extremePoints ℝ) :
    G.distDiffUpper L Φ x₀ ≤ G.c2UpperBound L Φ x₀ T := by
  rw [distDiffUpper_def]
  refine csSup_le ⟨_, ⟨x₀, rfl⟩⟩ fun _ ⟨y, hy⟩ ↦
    hy ▸ G.dist_sub_growthPolytopeDist_le_c2UpperBound L hG Φ hΦ x₀ T hT hT_vert y

/-- Existential upper bound on $C_2(\Gamma, \Phi, x_0)$: there exists $C'_2 \ge 0$ with
$C_2(\Gamma, \Phi, x_0) \le C'_2$. -/
theorem exists_c2Bound (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V) :
    ∃ C'₂ : ℝ, 0 ≤ C'₂ ∧ G.distDiffUpper L Φ x₀ ≤ C'₂ := by
  have : Module.Free ℤ L := hG_per.free_lattice; have : Module.Finite ℤ L := hG_per.finite_lattice
  have hP := G.isPolytope_growthPolytope (L := L)
  choose T hT hT_vert using fun (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ) ↦
    exists_vertex_polytopeTriangulation (hP.of_isFace hσ.isFace) hσ.nonempty
  exact ⟨G.c2UpperBound L Φ x₀ T, G.c2UpperBound_nonneg L hG Φ hΦ x₀ hT,
    G.distDiffUpper_le_c2UpperBound L hG Φ hΦ x₀ T hT hT_vert⟩

/-- $C_2(\Gamma, \Phi, x_0) < \infty$: the range defining `distDiffUpper` is bounded above
(`bound_v12.tex` Definition 3.12, `\label{defi:C}`, line 669). -/
theorem bddAbove_distDiffUpper (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V) :
    BddAbove (Set.range fun y : V ↦ (G.dist x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y) := by
  have : Module.Free ℤ L := hG_per.free_lattice; have : Module.Finite ℤ L := hG_per.finite_lattice
  have hP := G.isPolytope_growthPolytope (L := L)
  choose T hT hT_vert using fun (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ) ↦
    exists_vertex_polytopeTriangulation (hP.of_isFace hσ.isFace) hσ.nonempty
  exact ⟨G.c2UpperBound L Φ x₀ T, fun _ ⟨y, hy⟩ ↦
    hy ▸ G.dist_sub_growthPolytopeDist_le_c2UpperBound L hG Φ hΦ x₀ T hT hT_vert y⟩

/-- Every vertex $y \in V_\Gamma$ satisfies
$d_\Gamma(x_0, y) - d_{P_\Gamma, \Phi}(x_0, y) \le C_2(\Gamma, \Phi, x_0)$. -/
theorem dist_sub_growthPolytopeDist_le_distDiffUpper (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ y : V) :
    (G.dist x₀ y : ℝ) - G.growthPolytopeDist L Φ x₀ y ≤ G.distDiffUpper L Φ x₀ := by
  rw [G.distDiffUpper_def]
  exact le_csSup (G.bddAbove_distDiffUpper L hG Φ hΦ x₀) ⟨y, rfl⟩

/-- Nonnegativity $0 \le C_2(\Gamma, \Phi, x_0)$ (attained or exceeded at $y = x_0$). -/
theorem distDiffUpper_nonneg (hG : G.IsStronglyConnected)
    (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (x₀ : V) :
    0 ≤ G.distDiffUpper L Φ x₀ := by
  have : Nonempty V := ⟨x₀⟩
  have : Module.Free ℤ L := hG_per.free_lattice; have : Module.Finite ℤ L := hG_per.finite_lattice
  have h0_val : (G.dist x₀ x₀ : ℝ) - G.growthPolytopeDist L Φ x₀ x₀ = 0 := by
    rw [G.dist_self, Nat.cast_zero, growthPolytopeDist_def, sub_self,
      polytopeDist_zero (G.isPolytope_growthPolytope (L := L))
        (G.zero_mem_interior_growthPolytope (L := L) hG), sub_zero]
  exact h0_val ▸ G.dist_sub_growthPolytopeDist_le_distDiffUpper L hG Φ hΦ x₀ x₀

end Prop314Part2

end WeightedDirectedGraph

end Papers.arxiv_2310_19569
