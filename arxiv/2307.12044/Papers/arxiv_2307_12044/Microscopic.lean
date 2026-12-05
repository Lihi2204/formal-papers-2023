module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_12044.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Microscopic Swarming Model with Topological Interaction and Transient Leaders

Formalization of the microscopic agent-based swarming ODE system, topological nearest-neighbor
selection, flock centre of mass, and exact Duhamel solution for the pure-alignment validation ODE
from Giacomo Albi and Federica Ferrarese, *Kinetic description of swarming dynamics with
topological interaction and transient leaders* (`AF_arxiv.tex`,
`arXiv:2307.12044`), built on `Papers.arxiv_2307_12044.Defs`.

## Main declarations
- `topoLt`, `topoRank`, `topologicalNeighbors`: topological `M`-nearest-neighbor index set with
  index tie-breaking.
- `flockCenterOfMass`, `hasDerivAt_flockCenterOfMass`: flock centre of mass (`eq:centre_of_mass`)
  and its time derivative.
- `microVelRHS`, `IsMicroSwarmSolution`, `microVelRHS_sum_eq_zero_of_symm`,
  `isMicroSwarmSolution_sum_eq_initial`: microscopic ODE (`eq:dynamics`) and momentum conservation
  for symmetric follower interactions.
- `localMeanVel`, `validationAlignmentRHS`, `validationAlignment_integral_rep`,
  `validationAlignment_of_integral_rep`, `validationAlignment_hasDerivAt_sum`,
  `validationAlignment_sum_eq_initial`, `validationAlignment_consensus`,
  `isMicroSwarmSolution_eq_validation`, `isMicroSwarmSolution_integral_rep`: pure-alignment
  validation ODE (`eq:validation_model_ord1`), Duhamel solution (`eq:exact_sol`), and bridges.
- `witnessPositions3`, `witnessNeighbors_zero`, `witnessNeighbors_one`, `witnessNeighbors_two`,
  `params2D_binaryKernel_follower_ne_zero`, `params2D_binaryKernel_leader_ne_zero`,
  `params3D_pos_params`, `witnessVel3`, `witnessVel3_solves_validationODE`,
  `witnessVel3_integral_rep`: 2D `N = 3, M = 2` witnesses and `IsMicroSwarmSolution` inhabitation.

## Source correspondence
- Section 2, eqs. (2.1)–(2.8) (`sec:micro_model`, `eq:dynamics`, `eq:centre_of_mass`)
- Section 4.1, eqs. (4.10), (4.13) (`sec:validation`, `eq:validation_model_ord1`, `eq:exact_sol`)
- Section 5, Table 1 (`tab:all_parameters`, via `params2D` and `params3D` from `Defs`)

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2307_12044

open Filter
open scoped RealInnerProductSpace Topology

section TopologicalNeighborhood

variable {d N nSrc : ℕ}

/-- Strict tie-breaking order `j ≺ k` relative to `y`: smaller Euclidean distance
`‖x j - y‖ < ‖x k - y‖`, or equal distance with smaller index `j < k`. -/
def topoLt (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))
    (j k : Fin N) : Prop := ‖x j - y‖ < ‖x k - y‖ ∨ (‖x j - y‖ = ‖x k - y‖ ∧ j < k)
/-- Unfolding equivalence for `topoLt`. -/
theorem topoLt_def (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d))
    (j k : Fin N) :
    topoLt x y j k ↔ ‖x j - y‖ < ‖x k - y‖ ∨ (‖x j - y‖ = ‖x k - y‖ ∧ j < k) := by
  exact Iff.rfl

private lemma topoLt_irrefl (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (j : Fin N) : ¬topoLt x y j j := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
private lemma topoLt_trans (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) {a b c : Fin N}
    (hab : topoLt x y a b) (hbc : topoLt x y b c) : topoLt x y a c := by
  rcases hab with hab | ⟨hab_eq, hab_idx⟩ <;> rcases hbc with hbc | ⟨hbc_eq, hbc_idx⟩
  · exact Or.inl (hab.trans hbc)
  · exact Or.inl (hbc_eq ▸ hab)
  · exact Or.inl (hab_eq ▸ hbc)
  · exact Or.inr ⟨hab_eq.trans hbc_eq, hab_idx.trans hbc_idx⟩
private lemma topoLt_trichotomous (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (a b : Fin N) :
    topoLt x y a b ∨ a = b ∨ topoLt x y b a := by
  rcases lt_trichotomy ‖x a - y‖ ‖x b - y‖ with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (Or.inr ⟨h, hab⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hba⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Number of agents strictly preceding `j` in the distance-and-index tie-breaking order. -/
noncomputable def topoRank (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (j : Fin N) : ℕ :=
  (@Finset.filter (Fin N) (fun k ↦ topoLt x y k j) (Classical.decPred _) Finset.univ).card
/-- Unfolding lemma for `topoRank`. -/
theorem topoRank_def (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (j : Fin N) : topoRank x y j =
      (@Finset.filter (Fin N) (fun k ↦ topoLt x y k j) (Classical.decPred _)
        Finset.univ).card := by
  rfl
private lemma topoRank_lt_of_topoLt (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) {j k : Fin N} (hjk : topoLt x y j k) :
    topoRank x y j < topoRank x y k := by
  classical
  rw [topoRank_def, topoRank_def]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr
    ⟨j, by simp [hjk], by simp [topoLt_irrefl]⟩)
  intro m hm; rw [Finset.mem_filter] at hm ⊢; exact ⟨Finset.mem_univ m, topoLt_trans x y hm.2 hjk⟩
/-- `topoRank` strictly preserves the tie-breaking order `topoLt`. -/
theorem topoRank_lt_iff (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) {j k : Fin N} :
    topoRank x y j < topoRank x y k ↔ topoLt x y j k := by
  refine ⟨fun hlt ↦ ?_, topoRank_lt_of_topoLt x y⟩
  rcases topoLt_trichotomous x y j k with h | rfl | h
  · exact h
  · exact (lt_irrefl _ hlt).elim
  · have := topoRank_lt_of_topoLt x y h; omega
/-- `topoRank x y` is injective on `Fin N`. -/
theorem topoRank_injective (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : Function.Injective (topoRank x y) := by
  intro j k hjk
  rcases topoLt_trichotomous x y j k with h | rfl | h
  · have := topoRank_lt_of_topoLt x y h; omega
  · rfl
  · have := topoRank_lt_of_topoLt x y h; omega
/-- Every rank is strictly less than `N`. -/
theorem topoRank_lt (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (j : Fin N) : topoRank x y j < N := by
  classical
  rw [topoRank_def]
  have hss : (Finset.univ.filter fun k ↦ topoLt x y k j) ⊂ (Finset.univ : Finset (Fin N)) :=
    (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨j, Finset.mem_univ j, by simp [topoLt_irrefl]⟩
  simpa using Finset.card_lt_card hss
/-- `topoRank x y` maps `Finset.univ` onto `Finset.range N`. -/
theorem image_topoRank_univ (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : Finset.univ.image (topoRank x y) = Finset.range N := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rintro n hn; rcases Finset.mem_image.mp hn with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (topoRank_lt x y j)
  · rw [Finset.card_range, Finset.card_image_of_injective _ (topoRank_injective x y),
      Finset.card_univ, Fintype.card_fin]

/-- Microscopic topological `M`-nearest-neighbor index set `B_M(y; x)` under distance
and index-order tie-breaking. -/
noncomputable def topologicalNeighbors (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (M : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ topoRank x y j < M
/-- Unfolding lemma for `topologicalNeighbors`. -/
theorem topologicalNeighbors_def (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (M : ℕ) :
    topologicalNeighbors x y M = Finset.univ.filter fun j ↦ topoRank x y j < M := by rfl
/-- Membership characterization for `topologicalNeighbors`. -/
@[simp, grind =] theorem mem_topologicalNeighbors (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (M : ℕ) (j : Fin N) :
    j ∈ topologicalNeighbors x y M ↔ topoRank x y j < M := by simp [topologicalNeighbors_def]
/-- Cardinality of `topologicalNeighbors x y M` equals `min M N`. -/
theorem card_topologicalNeighbors (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (M : ℕ) : (topologicalNeighbors x y M).card = min M N := by
  have himg : (topologicalNeighbors x y M).image (topoRank x y) = Finset.range (min M N) := by
    ext n; simp only [Finset.mem_image, mem_topologicalNeighbors, Finset.mem_range, lt_min_iff]
    refine ⟨by rintro ⟨j, hj, rfl⟩; exact ⟨hj, topoRank_lt x y j⟩, ?_⟩
    rintro ⟨hnM, hnN⟩
    have hn : n ∈ Finset.univ.image (topoRank x y) :=
      image_topoRank_univ x y ▸ Finset.mem_range.mpr hnN
    rcases Finset.mem_image.mp hn with ⟨j, _, rfl⟩; exact ⟨j, hnM, rfl⟩
  rw [← Finset.card_image_of_injective (topologicalNeighbors x y M) (topoRank_injective x y),
    himg, Finset.card_range]
/-- When `M ≤ N`, `topologicalNeighbors x y M` has cardinality `M`. -/
theorem card_topologicalNeighbors_of_le (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) {M : ℕ} (hMN : M ≤ N) :
    (topologicalNeighbors x y M).card = M := by rw [card_topologicalNeighbors, min_eq_left hMN]
/-- Strict tie-breaking separation between indices inside and outside `topologicalNeighbors`. -/
theorem topologicalNeighbors_order_spec (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (M : ℕ) {j k : Fin N}
    (hj : j ∈ topologicalNeighbors x y M) (hk : k ∉ topologicalNeighbors x y M) :
    ‖x j - y‖ < ‖x k - y‖ ∨ (‖x j - y‖ = ‖x k - y‖ ∧ j < k) := by
  rw [mem_topologicalNeighbors] at hj hk; rw [← topoLt_def, ← topoRank_lt_iff]; omega
/-- Every selected neighbor `j` is at least as close to `y` as every unselected `k`, with
strictly smaller index when distances are equal. -/
theorem topologicalNeighbors_le_dist (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (M : ℕ) {j k : Fin N}
    (hj : j ∈ topologicalNeighbors x y M) (hk : k ∉ topologicalNeighbors x y M) :
    ‖x j - y‖ ≤ ‖x k - y‖ ∧ (‖x j - y‖ = ‖x k - y‖ → j < k) := by
  rcases topologicalNeighbors_order_spec x y M hj hk with hlt | ⟨heq, hidx⟩
  · exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩
  · exact ⟨heq.le, fun _ ↦ hidx⟩
/-- For `N ≤ M`, `topologicalNeighbors` contains all agents `Finset.univ`. -/
theorem topologicalNeighbors_eq_univ (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) {M : ℕ} (hNM : N ≤ M) :
    topologicalNeighbors x y M = Finset.univ := by
  ext j; simp only [mem_topologicalNeighbors, Finset.mem_univ, iff_true]
  exact (topoRank_lt x y j).trans_le hNM
/-- Zero topological neighbors yields the empty finset. -/
@[simp, grind =] theorem topologicalNeighbors_zero (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : topologicalNeighbors x y 0 = ∅ := by ext j; simp
/-- Monotonicity of `topologicalNeighbors x y M` in `M`. -/
theorem topologicalNeighbors_mono (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    topologicalNeighbors x y M₁ ⊆ topologicalNeighbors x y M₂ := fun _ hj ↦
  (mem_topologicalNeighbors _ _ _ _).mpr (((mem_topologicalNeighbors _ _ _ _).mp hj).trans_le hM)
/-- For `1 ≤ M` and injective `x`, agent `i` belongs to `topologicalNeighbors x (x i) M`. -/
theorem self_mem_topologicalNeighbors {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ} (hM : 1 ≤ M) (hx : Function.Injective x) (i : Fin N) :
    i ∈ topologicalNeighbors x (x i) M := by
  rw [mem_topologicalNeighbors]
  have hrank : topoRank x (x i) i = 0 := by
    classical
    rw [topoRank_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk; rw [Finset.mem_filter] at hk
    rcases hk.2 with hlt | ⟨heq, hidx⟩
    · simp only [sub_self, norm_zero] at hlt; exact absurd hlt (norm_nonneg _).not_gt
    · simp only [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at heq
      exact lt_irrefl _ (hx heq ▸ hidx)
  omega

/-- Flock centre of mass `x_c = N⁻¹ ∑ i, x i` (`eq:centre_of_mass`). -/
noncomputable def flockCenterOfMass (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((N : ℝ)⁻¹) • ∑ i, x i
/-- Unfolding lemma for `flockCenterOfMass`. -/
theorem flockCenterOfMass_def (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    flockCenterOfMass x = ((N : ℝ)⁻¹) • ∑ i, x i := by rfl
/-- For `N ≠ 0`, the centre of mass of a constant configuration `fun _ ↦ c` equals `c`. -/
theorem flockCenterOfMass_const (hN : N ≠ 0) (c : EuclideanSpace ℝ (Fin d)) :
    flockCenterOfMass (fun _ : Fin N ↦ c) = c := by
  rw [flockCenterOfMass_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_smul]
/-- Time derivative of the flock centre of mass along trajectories `x` with velocities `v`. -/
theorem hasDerivAt_flockCenterOfMass {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i t, HasDerivAt (fun s ↦ x s i) (v t i) t) (t : ℝ) :
    HasDerivAt (fun s ↦ flockCenterOfMass (x s)) (((N : ℝ)⁻¹) • ∑ i, v t i) t := by
  simp_rw [flockCenterOfMass_def]
  exact (HasDerivAt.fun_sum fun i _ ↦ hx i t).const_smul ((N : ℝ)⁻¹)

/-- Microscopic velocity ODE right-hand side for agent `i` (`eq:dynamics`). -/
noncomputable def microVelRHS (P : SwarmParams d nSrc) (M : ℕ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → Fin 2) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  ((M : ℝ)⁻¹) • ∑ j ∈ topologicalNeighbors x (x i) M,
      (repulsionForce P.cRep (x i) (x j) + (1 - labelIndicator (lam i)) •
        (alignmentForce P.cAli (v i) (v j) + attractionForce P.cAtt (x i) (x j))) +
    labelIndicator (lam i) • (sourceForce P.cSrc P.rBar P.eps P.sources (x i) +
      centreForce P.cCtr P.rUnder P.eps P.xCenter (x i) + selfPropulsion P.cV P.s (v i))
/-- Unfolding lemma for `microVelRHS`. -/
theorem microVelRHS_def (P : SwarmParams d nSrc) (M : ℕ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → Fin 2) (i : Fin N) :
    microVelRHS P M x v lam i = ((M : ℝ)⁻¹) • ∑ j ∈ topologicalNeighbors x (x i) M,
        (repulsionForce P.cRep (x i) (x j) + (1 - labelIndicator (lam i)) •
          (alignmentForce P.cAli (v i) (v j) + attractionForce P.cAtt (x i) (x j))) +
      labelIndicator (lam i) • (sourceForce P.cSrc P.rBar P.eps P.sources (x i) +
        centreForce P.cCtr P.rUnder P.eps P.xCenter (x i) +
        selfPropulsion P.cV P.s (v i)) := by rfl
/-- Follower specialization (`lam i = 0`) of `microVelRHS`. -/
theorem microVelRHS_follower (P : SwarmParams d nSrc) (M : ℕ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) {lam : Fin N → Fin 2} {i : Fin N}
    (hlam : lam i = 0) :
    microVelRHS P M x v lam i = ((M : ℝ)⁻¹) • ∑ j ∈ topologicalNeighbors x (x i) M,
      (repulsionForce P.cRep (x i) (x j) +
        (alignmentForce P.cAli (v i) (v j) + attractionForce P.cAtt (x i) (x j))) := by
  simp [microVelRHS_def, hlam]
/-- Leader specialization (`lam i = 1`) of `microVelRHS`. -/
theorem microVelRHS_leader (P : SwarmParams d nSrc) (M : ℕ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) {lam : Fin N → Fin 2} {i : Fin N}
    (hlam : lam i = 1) :
    microVelRHS P M x v lam i =
      ((M : ℝ)⁻¹) • ∑ j ∈ topologicalNeighbors x (x i) M, repulsionForce P.cRep (x i) (x j) +
        (sourceForce P.cSrc P.rBar P.eps P.sources (x i) +
          centreForce P.cCtr P.rUnder P.eps P.xCenter (x i) +
          selfPropulsion P.cV P.s (v i)) := by
  simp [microVelRHS_def, hlam]
/-- For `0 < M ≤ N`, `microVelRHS` equals the topological average of `binaryKernel`. -/
theorem microVelRHS_eq_sum_binaryKernel (P : SwarmParams d nSrc) {M : ℕ}
    (hM : 0 < M) (hMN : M ≤ N) (x v : Fin N → EuclideanSpace ℝ (Fin d))
    (lam : Fin N → Fin 2) (i : Fin N) :
    microVelRHS P M x v lam i = ((M : ℝ)⁻¹) • ∑ j ∈ topologicalNeighbors x (x i) M,
      binaryKernel P (lam i) (x i) (x j) (v i) (v j) := by
  have hcard := card_topologicalNeighbors_of_le x (x i) hMN
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsplit : (∑ j ∈ topologicalNeighbors x (x i) M,
        binaryKernel P (lam i) (x i) (x j) (v i) (v j)) =
      (∑ j ∈ topologicalNeighbors x (x i) M, (repulsionForce P.cRep (x i) (x j) +
        (1 - labelIndicator (lam i)) •
          (alignmentForce P.cAli (v i) (v j) + attractionForce P.cAtt (x i) (x j)))) +
      ∑ _j ∈ topologicalNeighbors x (x i) M, labelIndicator (lam i) •
        (sourceForce P.cSrc P.rBar P.eps P.sources (x i) +
          centreForce P.cCtr P.rUnder P.eps P.xCenter (x i) + selfPropulsion P.cV P.s (v i)) := by
    simp_rw [binaryKernel_def]; exact Finset.sum_add_distrib
  rw [hsplit, smul_add, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hMne, one_smul, microVelRHS_def]

/-- Predicate asserting that `(x, v, lam)` solves the full microscopic swarming ODE system
(`eq:dynamics`). -/
def IsMicroSwarmSolution (P : SwarmParams d nSrc) (M : ℕ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ → Fin N → Fin 2) : Prop :=
  ∀ i t, HasDerivAt (fun s ↦ x s i) (v t i) t ∧
    HasDerivAt (fun s ↦ v s i) (microVelRHS P M (x t) (v t) (lam t) i) t
/-- Unfolding equivalence for `IsMicroSwarmSolution`. -/
theorem isMicroSwarmSolution_iff (P : SwarmParams d nSrc) (M : ℕ)
    (x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (lam : ℝ → Fin N → Fin 2) :
    IsMicroSwarmSolution P M x v lam ↔
      ∀ i t, HasDerivAt (fun s ↦ x s i) (v t i) t ∧
        HasDerivAt (fun s ↦ v s i) (microVelRHS P M (x t) (v t) (lam t) i) t := by
  exact Iff.rfl

private lemma sum_topologicalNeighbors_antisymm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ)
    (hsym : ∀ i j, j ∈ topologicalNeighbors x (x i) M ↔ i ∈ topologicalNeighbors x (x j) M)
    (F : Fin N → Fin N → E) (hF : ∀ i j, F j i = -F i j) :
    ∑ i : Fin N, ∑ j ∈ topologicalNeighbors x (x i) M, F i j = 0 := by
  classical
  let S : E := ∑ i : Fin N, ∑ j ∈ topologicalNeighbors x (x i) M, F i j
  have hite : S = ∑ i : Fin N, ∑ j : Fin N,
      if j ∈ topologicalNeighbors x (x i) M then F i j else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hswap : S = ∑ i : Fin N, ∑ j : Fin N,
      if j ∈ topologicalNeighbors x (x i) M then -F i j else 0 := by
    rw [hite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_congr (propext (hsym j i)) (fun _ ↦ rfl) (fun _ ↦ rfl), hF i j]
  have hneg : S = -S := by
    conv_lhs => rw [hswap]
    conv_rhs => rw [hite, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have htwo : (2 : ℝ) • S = 0 := by
    calc (2 : ℝ) • S = S + S := two_smul _ _
      _ = S + (-S) := by conv_lhs => rhs; rw [hneg]
      _ = 0 := add_neg_cancel S
  simpa [smul_smul] using congr_arg ((2 : ℝ)⁻¹ • ·) htwo

/-- Under symmetric topological neighborhoods, the total follower force sum vanishes identically
(in particular for pure repulsion and alignment when `P.cAtt = 0`). -/
theorem microVelRHS_sum_eq_zero_of_symm (P : SwarmParams d nSrc) (M : ℕ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) {lam : Fin N → Fin 2} (hlam : ∀ i, lam i = 0)
    (hsym : ∀ i j, j ∈ topologicalNeighbors x (x i) M ↔ i ∈ topologicalNeighbors x (x j) M) :
    ∑ i, microVelRHS P M x v lam i = 0 := by
  have hfol : ∀ i, microVelRHS P M x v lam i =
      ((M : ℝ)⁻¹) • ∑ j ∈ topologicalNeighbors x (x i) M,
        (repulsionForce P.cRep (x i) (x j) +
          (alignmentForce P.cAli (v i) (v j) + attractionForce P.cAtt (x i) (x j))) :=
    fun i ↦ microVelRHS_follower P M x v (hlam i)
  simp_rw [hfol, ← Finset.smul_sum]
  rw [sum_topologicalNeighbors_antisymm x M hsym _ (fun i j ↦ by
    rw [repulsionForce_swap, alignmentForce_swap, attractionForce_swap]; abel), smul_zero]

/-- For a follower solution (`lam = 0`) with symmetric topological neighborhoods, the time
derivative of total momentum `∑ i, v t i` vanishes identically. -/
theorem isMicroSwarmSolution_hasDerivAt_sum (P : SwarmParams d nSrc) (M : ℕ)
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ → Fin N → Fin 2}
    (hsol : IsMicroSwarmSolution P M x v lam) (hlam : ∀ t i, lam t i = 0)
    (hsym : ∀ t i j,
      j ∈ topologicalNeighbors (x t) (x t i) M ↔ i ∈ topologicalNeighbors (x t) (x t j) M)
    (t : ℝ) : HasDerivAt (fun s ↦ ∑ i, v s i) 0 t := by
  convert HasDerivAt.fun_sum fun i _ ↦ (hsol i t).2 using 1
  exact (microVelRHS_sum_eq_zero_of_symm P M (x t) (v t) (hlam t) (hsym t)).symm

/-- Conservation of total momentum `∑ i, v t i = ∑ i, v 0 i` for follower solutions under
symmetric topological neighborhoods. -/
theorem isMicroSwarmSolution_sum_eq_initial (P : SwarmParams d nSrc) (M : ℕ)
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ → Fin N → Fin 2}
    (hsol : IsMicroSwarmSolution P M x v lam) (hlam : ∀ t i, lam t i = 0)
    (hsym : ∀ t i j,
      j ∈ topologicalNeighbors (x t) (x t i) M ↔ i ∈ topologicalNeighbors (x t) (x t j) M)
    (t : ℝ) : ∑ i, v t i = ∑ i, v 0 i := by
  have hd := isMicroSwarmSolution_hasDerivAt_sum P M hsol hlam hsym
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Under symmetric follower dynamics, the flock centre of mass moves with constant initial mean
velocity `N⁻¹ ∑ i, v 0 i`. -/
theorem isMicroSwarmSolution_flockCenterOfMass_hasDerivAt (P : SwarmParams d nSrc) (M : ℕ)
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ → Fin N → Fin 2}
    (hsol : IsMicroSwarmSolution P M x v lam) (hlam : ∀ t i, lam t i = 0)
    (hsym : ∀ t i j,
      j ∈ topologicalNeighbors (x t) (x t i) M ↔ i ∈ topologicalNeighbors (x t) (x t j) M)
    (t : ℝ) :
    HasDerivAt (fun s ↦ flockCenterOfMass (x s)) (((N : ℝ)⁻¹) • ∑ i, v 0 i) t := by
  rw [← isMicroSwarmSolution_sum_eq_initial P M hsol hlam hsym t]
  exact hasDerivAt_flockCenterOfMass (fun i s ↦ (hsol i s).1) t

end TopologicalNeighborhood

section ValidationDuhamel

variable {d N : ℕ}

/-- Topological local mean velocity `v̄_i` over the `M` nearest neighbors (`eq:exact_sol`). -/
noncomputable def localMeanVel (x : Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ((M : ℝ)⁻¹) • ∑ j ∈ topologicalNeighbors x (x i) M, v j
/-- Unfolding lemma for `localMeanVel`. -/
theorem localMeanVel_def (x : Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    localMeanVel x M v i = ((M : ℝ)⁻¹) • ∑ j ∈ topologicalNeighbors x (x i) M, v j := by rfl

/-- Right-hand side of the pure-alignment microscopic validation ODE
(`eq:validation_model_ord1`). -/
noncomputable def validationAlignmentRHS (x : Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ((M : ℝ)⁻¹) • ∑ j ∈ topologicalNeighbors x (x i) M, (v j - v i)
/-- Unfolding lemma for `validationAlignmentRHS`. -/
theorem validationAlignmentRHS_def (x : Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : validationAlignmentRHS x M v i =
      ((M : ℝ)⁻¹) • ∑ j ∈ topologicalNeighbors x (x i) M, (v j - v i) := by rfl

/-- `microVelRHS` specializes to `validationAlignmentRHS` for pure unit alignment. -/
theorem microVelRHS_eq_validationAlignmentRHS {nSrc : ℕ} (P : SwarmParams d nSrc)
    (hcRep : P.cRep = 0) (hcAli : P.cAli = 1) (hcAtt : P.cAtt = 0) (M : ℕ)
    (x v : Fin N → EuclideanSpace ℝ (Fin d)) {lam : Fin N → Fin 2} {i : Fin N}
    (hlam : lam i = 0) : microVelRHS P M x v lam i = validationAlignmentRHS x M v i := by
  rw [microVelRHS_follower P M x v hlam]
  simp [hcRep, hcAli, hcAtt, repulsionForce_def, alignmentForce_def, attractionForce_def,
    validationAlignmentRHS_def]
/-- Normalization in terms of target topological mass `ρ^* = M / N`
(`eq:validation_model_ord1`). -/
theorem validationAlignmentRHS_eq_rhoStar (x : Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) {ρStar : ℝ}
    (hN : N ≠ 0) (hρ : ρStar = (M : ℝ) / N) : validationAlignmentRHS x M v i =
      ((ρStar * N)⁻¹) • ∑ j ∈ topologicalNeighbors x (x i) M, (v j - v i) := by
  rw [validationAlignmentRHS_def, hρ, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
/-- Decomposition `validationAlignmentRHS x M v i = localMeanVel x M v i - v i` (`0 < M ≤ N`). -/
theorem validationAlignmentRHS_eq_localMeanVel_sub (x : Fin N → EuclideanSpace ℝ (Fin d))
    {M : ℕ} (hM : 0 < M) (hMN : M ≤ N) (v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    validationAlignmentRHS x M v i = localMeanVel x M v i - v i := by
  have hcard := card_topologicalNeighbors_of_le x (x i) hMN
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [validationAlignmentRHS_def, localMeanVel_def, Finset.sum_sub_distrib, Finset.sum_const,
    hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hMne, one_smul]

private lemma continuous_localMeanVel (x : Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ)
    {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} (hcont : ∀ j, Continuous (fun s ↦ v s j))
    (i : Fin N) : Continuous (fun s ↦ localMeanVel x M (v s) i) := by
  simp_rw [localMeanVel_def]
  exact (continuous_finsetSum _ fun j _ ↦ hcont j).const_smul ((M : ℝ)⁻¹)

private lemma intervalIntegrable_exp_localMeanVel
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j, Continuous (fun s ↦ x s j)) (hv : ∀ j, Continuous (fun s ↦ v s j))
    (M : ℕ) (i : Fin N) (t : ℝ) :
    IntervalIntegrable (fun s ↦ Real.exp s • localMeanVel (x s) M (v s) i)
      MeasureTheory.volume 0 t := by
  classical
  have hmem : ∀ j, MeasurableSet {s : ℝ | j ∈ topologicalNeighbors (x s) (x s i) M} := fun j ↦ by
    have hlt : ∀ k, MeasurableSet {s : ℝ | topoLt (x s) (x s i) k j} := fun k ↦ by
      have hmk : Measurable (fun s ↦ ‖x s k - x s i‖) := ((hx k).sub (hx i)).norm.measurable
      have hmj : Measurable (fun s ↦ ‖x s j - x s i‖) := ((hx j).sub (hx i)).norm.measurable
      have heq : MeasurableSet {s : ℝ | ‖x s k - x s i‖ = ‖x s j - x s i‖ ∧ k < j} := by
        by_cases hkj : k < j
        · convert (measurableSet_le hmk hmj).inter (measurableSet_le hmj hmk) using 1
          ext s; simp [hkj, le_antisymm_iff]
        · simp [hkj]
      convert (measurableSet_lt hmk hmj).union heq using 1
      ext s; simp [topoLt_def]
    have hrank : Measurable (fun s ↦ topoRank (x s) (x s i) j) := by
      have hsum : (fun s ↦ topoRank (x s) (x s i) j) = fun s ↦
          ∑ k : Fin N, @ite ℕ (topoLt (x s) (x s i) k j) (Classical.dec _) 1 0 := by
        funext s; rw [topoRank_def, Finset.card_filter]
      rw [hsum]
      exact Finset.measurable_sum _ fun k _ ↦ measurable_const.ite (hlt k) measurable_const
    convert measurableSet_lt hrank (measurable_const (a := M)) using 1
    ext s; simp [mem_topologicalNeighbors]
  have hrewrite : (fun s ↦ Real.exp s • localMeanVel (x s) M (v s) i) =
      ((M : ℝ)⁻¹) • ∑ j : Fin N, Set.indicator
        {u : ℝ | j ∈ topologicalNeighbors (x u) (x u i) M}
        (fun u ↦ Real.exp u • v u j) := by
    funext s
    simp only [Pi.smul_apply, Finset.sum_apply, localMeanVel_def]
    rw [smul_comm (Real.exp s) ((M : ℝ)⁻¹)]
    congr 1
    rw [Finset.smul_sum]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hrewrite]
  apply IntervalIntegrable.smul
  apply IntervalIntegrable.sum
  intro j _
  have hf : IntervalIntegrable (fun u ↦ Real.exp u • v u j) MeasureTheory.volume 0 t :=
    (Real.continuous_exp.smul (hv j)).intervalIntegrable 0 t
  exact ⟨hf.1.indicator (hmem j), hf.2.indicator (hmem j)⟩

private lemma duhamel_of_moving_ode {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    (hx_cont : ∀ j, Continuous (fun s ↦ x s j))
    (hv : ∀ i t, HasDerivAt (fun s ↦ v s i) (validationAlignmentRHS (x t) M (v t) i) t)
    (t : ℝ) (i : Fin N) : v t i = Real.exp (-t) • v 0 i +
      Real.exp (-t) • ∫ s in (0 : ℝ)..t, Real.exp s • localMeanVel (x s) M (v s) i := by
  have hv_cont : ∀ j, Continuous (fun s ↦ v s j) :=
    fun j ↦ continuous_iff_continuousAt.mpr fun s ↦ (hv j s).continuousAt
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ Real.exp u • v u i) (Real.exp s • localMeanVel (x s) M (v s) i) s := by
    intro s _; convert (Real.hasDerivAt_exp s).smul (hv i s) using 1
    rw [validationAlignmentRHS_eq_localMeanVel_sub (x s) hM hMN (v s) i, smul_sub, sub_add_cancel]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_exp_localMeanVel hx_cont hv_cont M i t)
  simp only [Real.exp_zero, one_smul] at hint
  have hmul : Real.exp t • v t i = v 0 i +
      ∫ s in (0 : ℝ)..t, Real.exp s • localMeanVel (x s) M (v s) i := by rw [hint, add_sub_cancel]
  simpa [smul_smul, ← Real.exp_add, smul_add] using congr_arg (Real.exp (-t) • ·) hmul

/-- Exact Duhamel / integrating-factor representation (`eq:exact_sol`) for solutions of the
pure-alignment validation ODE (`eq:validation_model_ord1`) when `0 < M ≤ N`. -/
theorem validationAlignment_integral_rep (x : Fin N → EuclideanSpace ℝ (Fin d))
    {M : ℕ} (hM : 0 < M) (hMN : M ≤ N) {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i t, HasDerivAt (fun s ↦ v s i) (validationAlignmentRHS x M (v t) i) t)
    (t : ℝ) (i : Fin N) : v t i = Real.exp (-t) • v 0 i +
      Real.exp (-t) • ∫ s in (0 : ℝ)..t, Real.exp s • localMeanVel x M (v s) i :=
  duhamel_of_moving_ode (x := fun _ ↦ x) hM hMN (fun _ ↦ continuous_const) hv t i

/-- Converse to the Duhamel representation: any continuous trajectory satisfying the integral
equation (`eq:exact_sol`) solves the pure-alignment validation ODE (`eq:validation_model_ord1`)
for `0 < M ≤ N`. -/
theorem validationAlignment_of_integral_rep (x : Fin N → EuclideanSpace ℝ (Fin d))
    {M : ℕ} (hM : 0 < M) (hMN : M ≤ N) {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hcont : ∀ j, Continuous (fun s ↦ v s j))
    (hint : ∀ t i, v t i = Real.exp (-t) • v 0 i +
      Real.exp (-t) • ∫ s in (0 : ℝ)..t, Real.exp s • localMeanVel x M (v s) i)
    (i : Fin N) (t : ℝ) : HasDerivAt (fun s ↦ v s i) (validationAlignmentRHS x M (v t) i) t := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ Real.exp s • localMeanVel x M (v s) i
  have hg_cont : Continuous g := Real.continuous_exp.smul (continuous_localMeanVel x M hcont i)
  have hF : HasDerivAt (fun u ↦ v 0 i + ∫ s in (0 : ℝ)..u, g s) (g t) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).const_add
      (v 0 i)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hprod := hexp.fun_smul hF
  have hEq : (fun u ↦ Real.exp (-u) • (v 0 i + ∫ s in (0 : ℝ)..u, g s)) = fun u ↦ v u i := by
    ext u; rw [smul_add, ← hint u i]
  rw [hEq] at hprod; convert hprod using 1
  have hneg : (-Real.exp (-t)) • (v 0 i + ∫ s in (0 : ℝ)..t, g s) = -v t i := by
    rw [neg_smul, smul_add, ← hint t i]
  rw [hneg, validationAlignmentRHS_eq_localMeanVel_sub x hM hMN (v t) i, sub_eq_add_neg]
  dsimp only [g]
  rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, add_comm]

/-- Under symmetric neighborhoods (`j ∈ B i ↔ i ∈ B j`), the derivative of total momentum
`∑ i, v t i` vanishes identically for the validation ODE. -/
theorem validationAlignment_hasDerivAt_sum (x : Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ)
    {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i t, HasDerivAt (fun s ↦ v s i) (validationAlignmentRHS x M (v t) i) t)
    (hsym : ∀ i j, j ∈ topologicalNeighbors x (x i) M ↔ i ∈ topologicalNeighbors x (x j) M)
    (t : ℝ) : HasDerivAt (fun s ↦ ∑ i, v s i) 0 t := by
  convert HasDerivAt.fun_sum fun i _ ↦ hv i t using 1
  simp only [validationAlignmentRHS_def, ← Finset.smul_sum]
  rw [sum_topologicalNeighbors_antisymm x M hsym _ (fun i j ↦ by rw [neg_sub]), smul_zero]
/-- Momentum conservation for the validation ODE under symmetric neighborhoods. -/
theorem validationAlignment_sum_eq_initial (x : Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ)
    {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ i t, HasDerivAt (fun s ↦ v s i) (validationAlignmentRHS x M (v t) i) t)
    (hsym : ∀ i j, j ∈ topologicalNeighbors x (x i) M ↔ i ∈ topologicalNeighbors x (x j) M)
    (t : ℝ) : ∑ i, v t i = ∑ i, v 0 i := by
  have hd := validationAlignment_hasDerivAt_sum x M hv hsym
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
/-- Vanishing of `validationAlignmentRHS` on spatially uniform consensus velocity profiles. -/
theorem validationAlignmentRHS_const (x : Fin N → EuclideanSpace ℝ (Fin d)) (M : ℕ)
    (c : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    validationAlignmentRHS x M (fun _ ↦ c) i = 0 := by simp [validationAlignmentRHS_def]
/-- Local mean velocity equals `c` on a constant profile `fun _ ↦ c` whenever `0 < M ≤ N`. -/
theorem localMeanVel_const (x : Fin N → EuclideanSpace ℝ (Fin d)) {M : ℕ}
    (hM : 0 < M) (hMN : M ≤ N) (c : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    localMeanVel x M (fun _ ↦ c) i = c := by
  have hcard := card_topologicalNeighbors_of_le x (x i) hMN
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [localMeanVel_def, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hMne, one_smul]
/-- Stationary consensus solution: constant velocity `v t i = c` solves the validation ODE
for all `0 < M ≤ N`. -/
theorem validationAlignment_consensus (x : Fin N → EuclideanSpace ℝ (Fin d)) {M : ℕ}
    (hM : 0 < M) (hMN : M ≤ N) (c : EuclideanSpace ℝ (Fin d)) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ c) (validationAlignmentRHS x M (fun _ ↦ c) i) t := by
  rw [validationAlignmentRHS_eq_localMeanVel_sub x hM hMN (fun _ ↦ c) i,
    localMeanVel_const x hM hMN c i, sub_self]
  exact hasDerivAt_const t c

/-- For pure unit-alignment followers (`P.cRep = 0`, `P.cAli = 1`, `P.cAtt = 0`, `lam = 0`), a
microscopic swarm solution solves the pure-alignment validation ODE
(`eq:validation_model_ord1`). -/
theorem isMicroSwarmSolution_eq_validation {nSrc : ℕ} (P : SwarmParams d nSrc) (M : ℕ)
    {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {lam : ℝ → Fin N → Fin 2}
    (hsol : IsMicroSwarmSolution P M x v lam)
    (hcRep : P.cRep = 0) (hcAli : P.cAli = 1) (hcAtt : P.cAtt = 0)
    (hlam : ∀ t i, lam t i = 0) :
    ∀ i t, HasDerivAt (fun s ↦ v s i) (validationAlignmentRHS (x t) M (v t) i) t := fun i t ↦ by
  rw [← microVelRHS_eq_validationAlignmentRHS P hcRep hcAli hcAtt M (x t) (v t) (hlam t i)]
  exact (hsol i t).2

/-- Under pure unit-alignment follower dynamics with `0 < M ≤ N`, any microscopic swarm solution
inherits the exact Duhamel integral representation (`eq:exact_sol`). -/
theorem isMicroSwarmSolution_integral_rep {nSrc : ℕ} (P : SwarmParams d nSrc) {M : ℕ}
    (hM : 0 < M) (hMN : M ≤ N) {x v : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → Fin N → Fin 2} (hsol : IsMicroSwarmSolution P M x v lam)
    (hcRep : P.cRep = 0) (hcAli : P.cAli = 1) (hcAtt : P.cAtt = 0)
    (hlam : ∀ t i, lam t i = 0) (t : ℝ) (i : Fin N) :
    v t i = Real.exp (-t) • v 0 i +
      Real.exp (-t) • ∫ s in (0 : ℝ)..t, Real.exp s • localMeanVel (x s) M (v s) i :=
  duhamel_of_moving_ode hM hMN
    (fun j ↦ continuous_iff_continuousAt.mpr fun s ↦ (hsol j s).1.continuousAt)
    (isMicroSwarmSolution_eq_validation P M hsol hcRep hcAli hcAtt hlam) t i

end ValidationDuhamel

section Witness2D

/-- Non-degenerate 3-agent spatial configuration in `ℝ²`: `(0, 0)`, `(1, 0)`, `(3, 0)`. -/
noncomputable def witnessPositions3 : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[3, 0]]
/-- Unfolding lemma for `witnessPositions3`. -/
theorem witnessPositions3_def : witnessPositions3 = ![!₂[0, 0], !₂[1, 0], !₂[3, 0]] := by rfl
private lemma norm_witnessPositions3 (i j : Fin 3) :
    ‖witnessPositions3 i - witnessPositions3 j‖ =
      |(i : ℝ) * ((i : ℝ) + 1) / 2 - (j : ℝ) * ((j : ℝ) + 1) / 2| := by
  fin_cases i <;> fin_cases j <;>
    simp [witnessPositions3_def, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_sq_eq_abs] <;>
    norm_num
/-- Injectivity of the 3-agent 2D witness positions. -/
theorem witnessPositions3_injective : Function.Injective witnessPositions3 := by
  intro i j hij
  have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hij
  fin_cases i <;> fin_cases j <;> simp [witnessPositions3_def] at h0 ⊢
private lemma witnessNeighbors_of_chain (x : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 2)) (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : topoLt x y a b) (h2 : topoLt x y b c) : topologicalNeighbors x y 2 = {a, b} := by
  have hnotc : c ∉ topologicalNeighbors x y 2 := by
    intro hmem; have hlt := (mem_topologicalNeighbors _ _ _ _).mp hmem
    have hne := ((topoRank_lt_iff _ _).mpr h1).ne
    have hr1 := (topoRank_lt_iff _ _).mpr (topoLt_trans _ _ h1 h2)
    have hr2 := (topoRank_lt_iff _ _).mpr h2; omega
  have hsub : topologicalNeighbors x y 2 ⊆ {a, b} := fun k hk ↦ by
    have hcases : k = a ∨ k = b ∨ k = c := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases k <;> simp_all
    rcases hcases with rfl | rfl | rfl <;> [simp; simp; exact (hnotc hk).elim]
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [card_topologicalNeighbors_of_le _ _ (by decide), Finset.card_pair hab]
/-- Exact 2-nearest neighbors of agent `0` in `witnessPositions3` are `{0, 1}`. -/
theorem witnessNeighbors_zero :
    topologicalNeighbors witnessPositions3 (witnessPositions3 0) 2 = {0, 1} :=
  witnessNeighbors_of_chain witnessPositions3 (witnessPositions3 0) 0 1 2
    (by decide) (by decide) (by decide)
    (Or.inl (by rw [norm_witnessPositions3, norm_witnessPositions3]; norm_num))
    (Or.inl (by rw [norm_witnessPositions3, norm_witnessPositions3]; norm_num))
/-- Exact 2-nearest neighbors of agent `1` in `witnessPositions3` are `{0, 1}`. -/
theorem witnessNeighbors_one :
    topologicalNeighbors witnessPositions3 (witnessPositions3 1) 2 = {0, 1} := by
  rw [Finset.pair_comm]
  exact witnessNeighbors_of_chain witnessPositions3 (witnessPositions3 1) 1 0 2
    (by decide) (by decide) (by decide)
    (Or.inl (by rw [norm_witnessPositions3, norm_witnessPositions3]; norm_num))
    (Or.inl (by rw [norm_witnessPositions3, norm_witnessPositions3]; norm_num))
/-- Exact 2-nearest neighbors of agent `2` in `witnessPositions3` are `{1, 2}`. -/
theorem witnessNeighbors_two :
    topologicalNeighbors witnessPositions3 (witnessPositions3 2) 2 = {1, 2} := by
  rw [Finset.pair_comm]
  exact witnessNeighbors_of_chain witnessPositions3 (witnessPositions3 2) 2 1 0
    (by decide) (by decide) (by decide)
    (Or.inl (by rw [norm_witnessPositions3, norm_witnessPositions3]; norm_num))
    (Or.inl (by rw [norm_witnessPositions3, norm_witnessPositions3]; norm_num))
/-- Non-triviality check: `params2D` produces nonzero binary follower kernel. -/
theorem params2D_binaryKernel_follower_ne_zero :
    binaryKernel params2D 0 !₂[0, 0] !₂[1, 0] !₂[0, 0] !₂[1, 0] ≠ 0 := by
  intro h; have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  have hnorm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0]‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [binaryKernel_zero, repulsionForce_def, alignmentForce_def, attractionForce_def,
    params2D_def, hnorm] at h0; norm_num at h0
/-- Non-triviality check: `params2D` produces nonzero binary leader kernel. -/
theorem params2D_binaryKernel_leader_ne_zero :
    binaryKernel params2D 1 !₂[500, 500] !₂[501, 500] !₂[0, 1] !₂[0, 0] ≠ 0 := by
  intro h; have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
  have hnorm : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [binaryKernel_one, repulsionForce_def, sourceForce_def, selfPropulsion_def,
    params2D_def, hnorm] at h1; norm_num at h1
/-- Non-triviality check: `params3D` has strictly positive Table 1 parameters. -/
theorem params3D_pos_params :
    0 < params3D.cRep ∧ 0 < params3D.cAli ∧ 0 < params3D.cAtt ∧ 0 < params3D.eps := by
  simp [params3D_def]; norm_num

/-- Non-constant solution `(v₀, v₁, v₂)` to the 2D `N = 3, M = 2` pure-alignment validation ODE
on `witnessPositions3`: `v₀(t) = e^{-t} a`, `v₁(t) = -e^{-t} a`,
`v₂(t) = (e^{-t} - e^{-t/2}) a`. -/
noncomputable def witnessVel3 (a : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![Real.exp (-t) • a, (-Real.exp (-t)) • a, (Real.exp (-t) - Real.exp (-t / 2)) • a]
/-- Unfolding lemma for `witnessVel3`. -/
theorem witnessVel3_def (a : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    witnessVel3 a t = ![Real.exp (-t) • a, (-Real.exp (-t)) • a,
      (Real.exp (-t) - Real.exp (-t / 2)) • a] := by rfl
/-- `witnessVel3` solves the pure-alignment validation ODE for `N = 3, M = 2` on
`witnessPositions3`. -/
theorem witnessVel3_solves_validationODE (a : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s ↦ witnessVel3 a s i)
      (validationAlignmentRHS witnessPositions3 2 (witnessVel3 a t) i) t := by
  have hexp1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2)) ((-(1 / 2)) * Real.exp (-t / 2)) t := by
    simpa [neg_div, mul_comm] using ((hasDerivAt_neg t).div_const (2 : ℝ)).exp
  fin_cases i <;> dsimp
  · have hrhs : validationAlignmentRHS witnessPositions3 2 (witnessVel3 a t) 0 =
        (-Real.exp (-t)) • a := by
      rw [validationAlignmentRHS_def, witnessNeighbors_zero, Finset.sum_pair (by decide),
        witnessVel3_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_add]
      norm_num; module
    rw [hrhs]; simpa [witnessVel3_def] using hexp1.smul_const a
  · have hrhs : validationAlignmentRHS witnessPositions3 2 (witnessVel3 a t) 1 =
        Real.exp (-t) • a := by
      rw [validationAlignmentRHS_def, witnessNeighbors_one, Finset.sum_pair (by decide),
        witnessVel3_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, add_zero]
      norm_num; module
    rw [hrhs]; simpa [witnessVel3_def] using hexp1.neg.smul_const a
  · have hrhs : validationAlignmentRHS witnessPositions3 2 (witnessVel3 a t) 2 =
        (-Real.exp (-t) - (-(1 / 2)) * Real.exp (-t / 2)) • a := by
      rw [validationAlignmentRHS_def, witnessNeighbors_two, Finset.sum_pair (by decide),
        witnessVel3_def]
      simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, sub_self, add_zero]
      norm_num; module
    rw [hrhs]; simpa [witnessVel3_def] using (hexp1.sub hexp2).smul_const a
/-- `witnessVel3` satisfies the exact Duhamel integral representation (`eq:exact_sol`). -/
theorem witnessVel3_integral_rep (a : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 3) :
    witnessVel3 a t i = Real.exp (-t) • witnessVel3 a 0 i +
      Real.exp (-t) • ∫ s in (0 : ℝ)..t, Real.exp s •
        localMeanVel witnessPositions3 2 (witnessVel3 a s) i :=
  validationAlignment_integral_rep witnessPositions3 (by decide) (by decide)
    (witnessVel3_solves_validationODE a) t i
/-- Zero-velocity equilibrium witness showing `IsMicroSwarmSolution` inhabitation on
`witnessPositions3` and `witnessVel3 0` for pure unit-alignment followers. -/
theorem witnessPositions3_zeroVel_isMicroSwarmSolution {nSrc : ℕ}
    (P : SwarmParams 2 nSrc) (hcRep : P.cRep = 0) (hcAli : P.cAli = 1) (hcAtt : P.cAtt = 0) :
    IsMicroSwarmSolution P 2 (fun _ ↦ witnessPositions3) (witnessVel3 0) (fun _ _ ↦ 0) := by
  intro i t
  refine ⟨?_, ?_⟩
  · have hzero : witnessVel3 (0 : EuclideanSpace ℝ (Fin 2)) t i = 0 := by
      fin_cases i <;> simp [witnessVel3_def]
    simpa [hzero] using hasDerivAt_const t (witnessPositions3 i)
  · rw [microVelRHS_eq_validationAlignmentRHS P hcRep hcAli hcAtt 2 _ _ rfl]
    exact witnessVel3_solves_validationODE 0 i t
/-- Moving consensus witness showing non-degenerate `IsMicroSwarmSolution` inhabitation starting
at `witnessPositions3` with uniform velocity `c` under pure unit-alignment follower dynamics. -/
theorem witnessPositions3_constVel_isMicroSwarmSolution {nSrc : ℕ}
    (P : SwarmParams 2 nSrc) (hcRep : P.cRep = 0) (hcAli : P.cAli = 1) (hcAtt : P.cAtt = 0)
    (c : EuclideanSpace ℝ (Fin 2)) :
    IsMicroSwarmSolution P 2 (fun t i ↦ witnessPositions3 i + t • c) (fun _ _ ↦ c)
      (fun _ _ ↦ 0) := by
  intro i t
  refine ⟨?_, ?_⟩
  · simpa using ((hasDerivAt_id t).smul_const c).const_add (witnessPositions3 i)
  · rw [microVelRHS_eq_validationAlignmentRHS P hcRep hcAli hcAtt 2 _ _ rfl,
      validationAlignmentRHS_const]
    exact hasDerivAt_const t c
/-- Joint satisfiability and non-degeneracy witness for `IsMicroSwarmSolution` in `ℝ²` (`N = 3`,
`M = 2`, pure unit-alignment followers) with nonzero velocity and injective initial positions. -/
theorem exists_nondegenerate_isMicroSwarmSolution :
    ∃ (P : SwarmParams 2 0) (x v : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2))
      (lam : ℝ → Fin 3 → Fin 2),
      P.cRep = 0 ∧ P.cAli = 1 ∧ P.cAtt = 0 ∧ v 0 0 ≠ 0 ∧
        Function.Injective (x 0) ∧ IsMicroSwarmSolution P 2 x v lam := by
  let P : SwarmParams 2 0 :=
    { cRep := 0, cAli := 1, cAtt := 0, cV := 0, s := 0, cSrc := 0, cCtr := 0,
      rBar := 1, rUnder := 1, eps := 1, sources := Fin.elim0, xCenter := 0 }
  refine ⟨P, (fun t i ↦ witnessPositions3 i + t • !₂[1, 0]), (fun _ _ ↦ !₂[1, 0]),
    (fun _ _ ↦ 0), rfl, rfl, rfl, ?_, ?_,
    witnessPositions3_constVel_isMicroSwarmSolution P rfl rfl rfl !₂[1, 0]⟩
  · intro h; have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp at h0
  · simpa using witnessPositions3_injective

end Witness2D

end Papers.arxiv_2307_12044
