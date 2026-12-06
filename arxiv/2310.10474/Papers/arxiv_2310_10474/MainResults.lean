module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Owusu Adu, Daniel Keliher, "Optimal
   transport for some symmetric, multidimensional integer partitions", arXiv:2310.10474v1,
   https://arxiv.org/abs/2310.10474. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10474.OptimalTransport
public import TauCeti.MeasureTheory.OptimalTransport.Monge

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Main Optimal Transport Theorems and Self-Symmetry Characterization

This module formalizes Section 4 and Example 4.1 / Figure 4 of Daniel Owusu Adu and
Daniel Keliher, *"Optimal transport for some symmetric, multidimensional integer partitions"*
(`arXiv:2310.10474v1`), providing sharp repaired optimality theorems under the involution and
unit-band hypotheses, sharp one-sided `W₁` optimality theorems for transpositions,
Monge/Kantorovich map and discrete-plan formulations, and the unconditional characterization of
$\sigma$-self-symmetry.

## Main declarations

1. **Piecewise symmetry map, bijection, graph plan, and discrete transport matrix**:
   - `piecewiseSymmMap`, `piecewiseSymmMap_def`, `piecewiseSymmMap_eq_ite_support`,
     `measurable_piecewiseSymmMap`, `piecewiseSymmCell`, `piecewiseSymmCell_def`,
     `piecewiseSymmMap_cellPoint`.
   - `piecewiseSymmEquiv`, `coe_piecewiseSymmEquiv`, `inducedBijectionCoupling_piecewiseSymmEquiv`,
     `map_piecewiseSymmMap_eq_of_involution`, `hasLaw_piecewiseSymmMap_of_involution`,
     `piecewiseSymmPlan`, `piecewiseSymmPlan_apply`, `piecewiseSymmPlan_cost`.
2. **Sharp repaired optimal transport theorems**:
   - `transportCost_sqEuclidCost_eq`, `transportCost_euclidCost_eq`,
     `lintegral_sqEuclidCost_piecewiseSymmMap`, `lintegral_euclidCost_piecewiseSymmMap`.
   - `wassersteinEDist_sq_le_piecewiseSymmMap_of_involution`,
     `wassersteinEDist_one_le_piecewiseSymmMap_of_involution`,
     `isOptimalCoupling_piecewiseSymmMap_iff_cyclicallyMonotone`,
     `dist_sq_symmLinearIso_swap_eq`.
   - `isOptimalCoupling_piecewiseSymmMap_of_unitBand`,
     `isKantorovichOptimalTransportMap_piecewiseSymmMap_of_unitBand`,
     `isMongeMinimizer_piecewiseSymmMap_of_unitBand`,
     `piecewiseSymmPlan_optimal_of_unitBand`,
     `wassersteinEDist_sq_eq_of_unitBand`, `wassersteinEDist_one_eq_of_unitBand`,
     `isOptimalCoupling_piecewiseSymmMap_of_swap_unitDiff`.
   - `wassersteinEDist_one_eq_of_swap_oneSided`,
     `isOptimalCoupling_euclid_piecewiseSymmMap_of_swap_oneSided`,
     `isKantorovichOptimalTransportMap_euclid_piecewiseSymmMap_of_swap_oneSided`,
     `isMongeMinimizer_euclid_piecewiseSymmMap_of_swap_oneSided`,
     `piecewiseSymmPlan_euclid_optimal_of_swap_oneSided`.
3. **Unconditional characterization of $\sigma$-self-symmetry**:
   - `isSelfSymmetric_zero`, `isSelfSymmetric_iff_wassersteinEDist_eq_zero`,
     `isSelfSymmetric_iff_wassersteinEDist_sq_eq_zero`,
     `isSelfSymmetric_iff_exists_zero_cost_partitionTransportPlan`.
4. **Benchmark example and self-symmetric intended-domain witness**:
   - `example41_piecewiseSymmMap_optimal`, `example41_wassersteinEDist_sq_eq`,
     `example41_wassersteinEDist_one_eq`, `intendedDomainWitness_selfSymmetric`.

## Source correspondence

- Section 4, Theorem 4.1:
  `piecewiseSymmMap`, `piecewiseSymmEquiv`, `piecewiseSymmPlan`,
  `hasLaw_piecewiseSymmMap_of_involution`, `isOptimalCoupling_piecewiseSymmMap_of_unitBand`,
  `isKantorovichOptimalTransportMap_piecewiseSymmMap_of_unitBand`,
  `isMongeMinimizer_piecewiseSymmMap_of_unitBand`, `piecewiseSymmPlan_optimal_of_unitBand`,
  `wassersteinEDist_sq_eq_of_unitBand`, `wassersteinEDist_one_eq_of_unitBand`,
  `isOptimalCoupling_piecewiseSymmMap_of_swap_unitDiff`,
  `wassersteinEDist_one_eq_of_swap_oneSided`,
  `isOptimalCoupling_euclid_piecewiseSymmMap_of_swap_oneSided`,
  `isKantorovichOptimalTransportMap_euclid_piecewiseSymmMap_of_swap_oneSided`,
  `isMongeMinimizer_euclid_piecewiseSymmMap_of_swap_oneSided`,
  `piecewiseSymmPlan_euclid_optimal_of_swap_oneSided`.
- Section 4, Theorem 4.2:
  `isSelfSymmetric_zero`, `isSelfSymmetric_iff_wassersteinEDist_eq_zero`,
  `isSelfSymmetric_iff_wassersteinEDist_sq_eq_zero`,
  `isSelfSymmetric_iff_exists_zero_cost_partitionTransportPlan`.
- Section 4, Example 4.1 & Figure 4:
  `example41_piecewiseSymmMap_optimal`, `example41_wassersteinEDist_sq_eq`,
  `example41_wassersteinEDist_one_eq`, `intendedDomainWitness_selfSymmetric`.

See `Counterexamples.lean` for formal counterexamples to the unamended claims of Theorem 4.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_10474

/-! ### 1. Piecewise symmetry map, bijection, and discrete plan -/

/-- The piecewise symmetry map on $\mathbb{R}^{m+1}$ associated with $\sigma \in S_{m+1}$ and
$\pi \in \mathcal{P}_m(n)$, acting as the identity on the common cell corners of $\pi$ and
$\mathrm{sym}_\sigma(\pi)$ and as the coordinate-permutation isometry $T_\sigma$ elsewhere. -/
@[expose]
def piecewiseSymmMap {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (π : MultiDimPartition m n) :
    EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := by
  classical
  exact fun x ↦
    if x ∈ cellPoint '' (π.diagram.cells ∩ (symmPartition σ π).diagram.cells :
        Set (Fin (m + 1) → ℕ))
    then x
    else symmLinearIso m σ x

/-- Definitional equation for `piecewiseSymmMap`. -/
theorem piecewiseSymmMap_def {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (π : MultiDimPartition m n) :
    piecewiseSymmMap σ π = by
      classical
      exact fun x ↦
        if x ∈ cellPoint '' (π.diagram.cells ∩ (symmPartition σ π).diagram.cells :
            Set (Fin (m + 1) → ℕ))
        then x
        else symmLinearIso m σ x :=
  rfl

/-- For `[NeZero n]`, `piecewiseSymmMap σ π` equals the identity on
`spt(δ_π) ∩ spt(δ_{sym_σ(π)})` and `symmLinearIso m σ` elsewhere. -/
theorem piecewiseSymmMap_eq_ite_support {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (π : MultiDimPartition m n)
    [DecidablePred
      (· ∈ (partitionMeasure π).support ∩ (partitionMeasure (symmPartition σ π)).support)]
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    piecewiseSymmMap σ π x =
      if x ∈ (partitionMeasure π).support ∩ (partitionMeasure (symmPartition σ π)).support
      then x else symmLinearIso m σ x := by
  classical
  have hset :
      cellPoint '' (π.diagram.cells ∩ (symmPartition σ π).diagram.cells :
          Set (Fin (m + 1) → ℕ)) =
        (partitionMeasure π).support ∩ (partitionMeasure (symmPartition σ π)).support := by
    rw [support_partitionMeasure π, support_partitionMeasure (symmPartition σ π),
      ← Set.image_inter cellPoint_injective]
  by_cases h1 :
      x ∈ cellPoint '' (π.diagram.cells ∩ (symmPartition σ π).diagram.cells :
        Set (Fin (m + 1) → ℕ))
  · have h2 :
        x ∈ (partitionMeasure π).support ∩ (partitionMeasure (symmPartition σ π)).support :=
      hset ▸ h1
    simp [piecewiseSymmMap, h1, h2]
  · have h2 :
        x ∉ (partitionMeasure π).support ∩ (partitionMeasure (symmPartition σ π)).support :=
      fun h ↦ h1 (hset.symm ▸ h)
    simp [piecewiseSymmMap, h1, h2]

/-- `piecewiseSymmMap σ π` is Borel measurable. -/
theorem measurable_piecewiseSymmMap {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (π : MultiDimPartition m n) : Measurable (piecewiseSymmMap σ π) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    cellPoint '' (π.diagram.cells ∩ (symmPartition σ π).diagram.cells :
      Set (Fin (m + 1) → ℕ))
  have hS : MeasurableSet S := by
    change MeasurableSet
      (cellPoint '' (π.diagram.cells ∩ (symmPartition σ π).diagram.cells :
        Set (Fin (m + 1) → ℕ)))
    rw [← Finset.coe_inter]
    exact ((π.diagram.cells ∩ (symmPartition σ π).diagram.cells).finite_toSet.image
      cellPoint).measurableSet
  exact Measurable.ite hS measurable_id (symmLinearIso m σ).continuous.measurable

/-- The cell-level piecewise symmetry map on $\mathbb{N}^{m+1}$, fixing cells in
`π.diagram.cells ∩ (symmPartition σ π).diagram.cells` and applying `permCellEquiv σ` elsewhere. -/
@[expose]
def piecewiseSymmCell {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (π : MultiDimPartition m n)
    (c : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ :=
  if c ∈ π.diagram.cells ∩ (symmPartition σ π).diagram.cells
  then c
  else permCellEquiv σ c

/-- Definitional evaluation of `piecewiseSymmCell`. -/
theorem piecewiseSymmCell_def {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (π : MultiDimPartition m n) (c : Fin (m + 1) → ℕ) :
    piecewiseSymmCell σ π c =
      if c ∈ π.diagram.cells ∩ (symmPartition σ π).diagram.cells
      then c else permCellEquiv σ c :=
  rfl

/-- Action of `piecewiseSymmMap σ π` on a lattice cell corner `cellPoint c`. -/
@[simp]
theorem piecewiseSymmMap_cellPoint {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (π : MultiDimPartition m n) (c : Fin (m + 1) → ℕ) :
    piecewiseSymmMap σ π (cellPoint c) = cellPoint (piecewiseSymmCell σ π c) := by
  classical
  have hmem :
      cellPoint c ∈ cellPoint '' (π.diagram.cells ∩ (symmPartition σ π).diagram.cells :
          Set (Fin (m + 1) → ℕ)) ↔
        c ∈ π.diagram.cells ∩ (symmPartition σ π).diagram.cells := by
    rw [cellPoint_injective.mem_set_image, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_coe,
      ← Finset.mem_inter]
  simp only [piecewiseSymmMap, piecewiseSymmCell, hmem]
  split_ifs
  · rfl
  · exact symmLinearIso_cellPoint m σ c

private lemma permCellEquiv_involutive {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))}
    (hσ : σ * σ = 1) (c : Fin (m + 1) → ℕ) :
    permCellEquiv σ (permCellEquiv σ c) = c := by
  have hinv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right hσ
  have hss : ∀ j : Fin (m + 1), σ (σ j) = j := fun j ↦ by
    rw [← Equiv.Perm.mul_apply, hσ, Equiv.Perm.one_apply]
  ext j
  simp [hinv, hss]

/-- `piecewiseSymmCell σ π` maps every cell of $\pi$ into `(symmPartition σ π).diagram.cells`. -/
theorem piecewiseSymmCell_mem_symmPartition {m n : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) (π : MultiDimPartition m n)
    {c : Fin (m + 1) → ℕ} (hc : c ∈ π.diagram.cells) :
    piecewiseSymmCell σ π c ∈ (symmPartition σ π).diagram.cells := by
  dsimp only [piecewiseSymmCell]
  split_ifs with hI
  · exact (Finset.mem_inter.mp hI).2
  · exact Finset.mem_map_of_mem _ hc

/-- When $\sigma^2 = 1$, applying `piecewiseSymmCell σ (symmPartition σ π)` after
`piecewiseSymmCell σ π` fixes every cell of $\pi$. -/
theorem piecewiseSymmCell_involutive_on {m n : ℕ}
    {σ : Equiv.Perm (Fin (m + 1))} (hσ : σ * σ = 1) (π : MultiDimPartition m n)
    {c : Fin (m + 1) → ℕ} (hc : c ∈ π.diagram.cells) :
    piecewiseSymmCell σ (symmPartition σ π) (piecewiseSymmCell σ π c) = c := by
  have hπσ : symmPartition σ (symmPartition σ π) = π := symmPartition_involutive hσ π
  have hinter :
      (symmPartition σ π).diagram.cells ∩ (symmPartition σ (symmPartition σ π)).diagram.cells =
        π.diagram.cells ∩ (symmPartition σ π).diagram.cells := by
    rw [hπσ, Finset.inter_comm]
  dsimp only [piecewiseSymmCell]
  rw [hinter]
  split_ifs with h1 h2
  · rfl
  · exfalso
    have hmem1 : permCellEquiv σ c ∈ π.diagram.cells := (Finset.mem_inter.mp h2).1
    have hmem2 : permCellEquiv σ (permCellEquiv σ c) ∈ (symmPartition σ π).diagram.cells :=
      Finset.mem_map_of_mem _ hmem1
    rw [permCellEquiv_involutive hσ] at hmem2
    exact h1 (Finset.mem_inter.mpr ⟨hc, hmem2⟩)
  · exact permCellEquiv_involutive hσ c

/-- When $\sigma^2 = 1$, `piecewiseSymmCell σ π` restricts to a bijection between the cells of
$\pi$ and the cells of $\mathrm{sym}_\sigma(\pi)$. -/
@[expose]
def piecewiseSymmEquiv {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1)
    (π : MultiDimPartition m n) :
    π.diagram.cells ≃ (symmPartition σ π).diagram.cells where
  toFun c := ⟨piecewiseSymmCell σ π c.1, piecewiseSymmCell_mem_symmPartition σ π c.2⟩
  invFun d := ⟨piecewiseSymmCell σ (symmPartition σ π) d.1, by
    have hd := piecewiseSymmCell_mem_symmPartition σ (symmPartition σ π) d.2
    rwa [symmPartition_involutive hσ π] at hd⟩
  left_inv c := Subtype.ext (piecewiseSymmCell_involutive_on hσ π c.2)
  right_inv d := Subtype.ext <| by
    have hd := piecewiseSymmCell_involutive_on hσ (symmPartition σ π) d.2
    rwa [symmPartition_involutive hσ π] at hd

/-- Underlying cell evaluation of `piecewiseSymmEquiv`. -/
@[simp]
theorem coe_piecewiseSymmEquiv {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1)
    (π : MultiDimPartition m n) (c : π.diagram.cells) :
    ((piecewiseSymmEquiv σ hσ π c : (symmPartition σ π).diagram.cells) :
        Fin (m + 1) → ℕ) =
      piecewiseSymmCell σ π c.1 :=
  rfl

/-- When $\sigma^2 = 1$, the coupling induced by `piecewiseSymmEquiv σ hσ π` coincides with the
graph plan `TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π)`. -/
theorem inducedBijectionCoupling_piecewiseSymmEquiv {m n : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n) :
    inducedBijectionCoupling π (symmPartition σ π) (piecewiseSymmEquiv σ hσ π) =
      TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π) :=
  inducedBijectionCoupling_eq_graphPlan π (symmPartition σ π) (piecewiseSymmEquiv σ hσ π)
    (measurable_piecewiseSymmMap σ π) (fun c ↦ piecewiseSymmMap_cellPoint σ π c.1)

/-- When $\sigma^2 = 1$, `piecewiseSymmMap σ π` pushes `partitionMeasure π` forward to
`partitionMeasure (symmPartition σ π)`. -/
theorem map_piecewiseSymmMap_eq_of_involution {m n : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n) :
    (partitionMeasure π).map (piecewiseSymmMap σ π) = partitionMeasure (symmPartition σ π) := by
  have hsnd1 :
      (TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π)).snd =
        (partitionMeasure π).map (piecewiseSymmMap σ π) :=
    TauCeti.snd_graphPlan (measurable_piecewiseSymmMap σ π).aemeasurable
  have hsnd2 :
      (inducedBijectionCoupling π (symmPartition σ π) (piecewiseSymmEquiv σ hσ π)).snd =
        partitionMeasure (symmPartition σ π) :=
    (isCoupling_inducedBijectionCoupling π (symmPartition σ π)
      (piecewiseSymmEquiv σ hσ π)).snd_eq
  rw [← hsnd1, ← inducedBijectionCoupling_piecewiseSymmEquiv σ hσ π, hsnd2]

/-- When $\sigma^2 = 1$, `piecewiseSymmMap σ π` satisfies `ProbabilityTheory.HasLaw` from
`partitionMeasure π` to `partitionMeasure (symmPartition σ π)`. -/
theorem hasLaw_piecewiseSymmMap_of_involution {m n : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n) :
    ProbabilityTheory.HasLaw (piecewiseSymmMap σ π)
      (partitionMeasure (symmPartition σ π)) (partitionMeasure π) :=
  ⟨(measurable_piecewiseSymmMap σ π).aemeasurable, map_piecewiseSymmMap_eq_of_involution σ hσ π⟩

/-- When $\sigma^2 = 1$ and $n \ge 1$, the discrete permutation transport plan
`piecewiseSymmPlan σ hσ π : PartitionTransportPlan π (symmPartition σ π)` induced by
`piecewiseSymmEquiv σ hσ π`. -/
@[expose]
def piecewiseSymmPlan {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n) :
    PartitionTransportPlan π (symmPartition σ π) where
  matrix c₁ c₂ := if piecewiseSymmEquiv σ hσ π c₁ = c₂ then (n : ℝ≥0∞)⁻¹ else 0
  row_sum c₁ := by
    simp [Finset.sum_ite_eq, cellUniformPMF_apply]
  col_sum c₂ := by
    rw [Finset.sum_eq_single ((piecewiseSymmEquiv σ hσ π).symm c₂)]
    · simp [cellUniformPMF_apply]
    · intro c₁ _ hne
      have hne' : piecewiseSymmEquiv σ hσ π c₁ ≠ c₂ := fun h ↦
        hne (by simpa using congrArg (piecewiseSymmEquiv σ hσ π).symm h)
      simp [hne']
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim

/-- Entry evaluation of `piecewiseSymmPlan`. -/
theorem piecewiseSymmPlan_apply {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n)
    (c₁ : π.diagram.cells) (c₂ : (symmPartition σ π).diagram.cells) :
    piecewiseSymmPlan σ hσ π c₁ c₂ =
      if piecewiseSymmEquiv σ hσ π c₁ = c₂ then (n : ℝ≥0∞)⁻¹ else 0 :=
  rfl

/-- Exact discrete cost of `piecewiseSymmPlan σ hσ π` for an arbitrary real cost `c`. -/
theorem piecewiseSymmPlan_cost {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n)
    (c : π.diagram.cells × (symmPartition σ π).diagram.cells → ℝ) :
    (piecewiseSymmPlan σ hσ π).cost c =
      (∑ x : π.diagram.cells, c (x, piecewiseSymmEquiv σ hσ π x)) / n := by
  rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type]
  have hrow : ∀ x : π.diagram.cells,
      (∑ y : (symmPartition σ π).diagram.cells,
        c (x, y) * (piecewiseSymmPlan σ hσ π).toRealFun (x, y)) =
        c (x, piecewiseSymmEquiv σ hσ π x) * (n : ℝ)⁻¹ := fun x ↦ by
    rw [Finset.sum_eq_single (piecewiseSymmEquiv σ hσ π x)]
    · simp [TauCeti.TransportMatrix.toRealFun_apply, piecewiseSymmPlan_apply]
    · intro y _ hy
      simp [TauCeti.TransportMatrix.toRealFun_apply, piecewiseSymmPlan_apply, hy.symm]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  simp_rw [hrow, ← Finset.sum_mul, div_eq_mul_inv]

/-! ### 2. Sharp repaired optimal transport theorems -/

private lemma inv_natCast_eq_ofReal (n : ℕ) [NeZero n] :
    (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) := by
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (NeZero.pos n)), ENNReal.ofReal_natCast]

/-- Identification of `TauCeti.transportCost (sqEuclidCost (m + 1))` with squared
`2`-Wasserstein distance between `partitionMeasure π₁` and `partitionMeasure π₂`. -/
theorem transportCost_sqEuclidCost_eq {m n : ℕ} (π₁ π₂ : MultiDimPartition m n) :
    TauCeti.transportCost (sqEuclidCost (m + 1)) (partitionMeasure π₁) (partitionMeasure π₂) =
      TauCeti.wassersteinEDist 2 (partitionMeasure π₁) (partitionMeasure π₂) ^ 2 := by
  have h := TauCeti.wassersteinEDist_rpow_eq_transportCost
    (X := EuclideanSpace ℝ (Fin (m + 1))) measurable_edist two_ne_zero ENNReal.ofNat_ne_top
    (partitionMeasure π₁) (partitionMeasure π₂)
  have hcost_eq :
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) = sqEuclidCost (m + 1) := by
    ext z
    simp
  rw [hcost_eq, ENNReal.toReal_ofNat, ENNReal.rpow_two] at h
  exact h.symm

/-- Identification of `TauCeti.transportCost (euclidCost (m + 1))` with `1`-Wasserstein
distance between `partitionMeasure π₁` and `partitionMeasure π₂`. -/
theorem transportCost_euclidCost_eq {m n : ℕ} (π₁ π₂ : MultiDimPartition m n) :
    TauCeti.transportCost (euclidCost (m + 1)) (partitionMeasure π₁) (partitionMeasure π₂) =
      TauCeti.wassersteinEDist 1 (partitionMeasure π₁) (partitionMeasure π₂) := by
  have h := TauCeti.wassersteinEDist_one_eq_transportCost
    (X := EuclideanSpace ℝ (Fin (m + 1))) measurable_edist
    (partitionMeasure π₁) (partitionMeasure π₂)
  have hcost_eq :
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        edist z.1 z.2) = euclidCost (m + 1) := rfl
  rw [hcost_eq] at h
  exact h.symm

private lemma sum_piecewiseSymmEquiv_cell {m n : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n)
    (g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hg_self : ∀ x, g x x = 0) :
    ∑ c : π.diagram.cells, g (cellPoint c.1) (cellPoint (piecewiseSymmEquiv σ hσ π c).1) =
      ∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
        g (cellPoint c) (symmLinearIso m σ (cellPoint c)) := by
  have hcoe :
      (fun c : π.diagram.cells ↦
          g (cellPoint c.1) (cellPoint (piecewiseSymmEquiv σ hσ π c).1)) =
        fun c : π.diagram.cells ↦
          g (cellPoint c.1) (cellPoint (piecewiseSymmCell σ π c.1)) :=
    rfl
  rw [hcoe, Finset.sum_coe_sort π.diagram.cells
      (fun c ↦ g (cellPoint c) (cellPoint (piecewiseSymmCell σ π c))),
    ← Finset.sum_inter_add_sum_sdiff π.diagram.cells (symmPartition σ π).diagram.cells]
  have hinter_zero :
      (∑ c ∈ π.diagram.cells ∩ (symmPartition σ π).diagram.cells,
          g (cellPoint c) (cellPoint (piecewiseSymmCell σ π c))) = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    simp [piecewiseSymmCell_def, hc, hg_self]
  rw [hinter_zero, zero_add]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hnot : c ∉ π.diagram.cells ∩ (symmPartition σ π).diagram.cells := fun h ↦
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_inter.mp h).2
  have hcell : cellPoint (permCellEquiv σ c) = symmLinearIso m σ (cellPoint c) :=
    (symmLinearIso_cellPoint m σ c).symm
  simp [piecewiseSymmCell_def, hnot, hcell]

private lemma inv_mul_sum_piecewiseSymmEquiv {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n)
    (g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hg_self : ∀ x, g x x = 0) (hg_nonneg : ∀ x y, 0 ≤ g x y) :
    (n : ℝ≥0∞)⁻¹ *
        ∑ c : π.diagram.cells,
          ENNReal.ofReal (g (cellPoint c.1) (cellPoint (piecewiseSymmEquiv σ hσ π c).1)) =
      ENNReal.ofReal
        ((∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
          g (cellPoint c) (symmLinearIso m σ (cellPoint c))) / n) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hg_nonneg _ _),
    sum_piecewiseSymmEquiv_cell σ hσ π g hg_self, inv_natCast_eq_ofReal n,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)), inv_mul_eq_div]

/-- Exact squared Euclidean transport cost of the graph plan of `piecewiseSymmMap σ π`. -/
theorem lintegral_sqEuclidCost_piecewiseSymmMap {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n) :
    ∫⁻ z, sqEuclidCost (m + 1) z
        ∂TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π) =
      ENNReal.ofReal
        ((∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) ^ 2) / n) := by
  rw [← inducedBijectionCoupling_piecewiseSymmEquiv σ hσ π,
    lintegral_sqEuclidCost_inducedBijectionCoupling]
  have hterm :
      (∑ c : π.diagram.cells,
          edist (cellPoint c.1) (cellPoint (piecewiseSymmEquiv σ hσ π c).1) ^ 2) =
        ∑ c : π.diagram.cells,
          ENNReal.ofReal
            (dist (cellPoint c.1) (cellPoint (piecewiseSymmEquiv σ hσ π c).1) ^ 2) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [edist_dist, ENNReal.ofReal_pow dist_nonneg 2]
  rw [hterm]
  exact inv_mul_sum_piecewiseSymmEquiv σ hσ π (fun x y ↦ dist x y ^ 2)
    (fun x ↦ by simp) (fun _ _ ↦ sq_nonneg _)

/-- Exact Euclidean distance transport cost of the graph plan of `piecewiseSymmMap σ π`. -/
theorem lintegral_euclidCost_piecewiseSymmMap {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n) :
    ∫⁻ z, euclidCost (m + 1) z
        ∂TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π) =
      ENNReal.ofReal
        ((∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m σ (cellPoint c))) / n) := by
  rw [← inducedBijectionCoupling_piecewiseSymmEquiv σ hσ π,
    lintegral_euclidCost_inducedBijectionCoupling]
  have hterm :
      (∑ c : π.diagram.cells,
          edist (cellPoint c.1) (cellPoint (piecewiseSymmEquiv σ hσ π c).1)) =
        ∑ c : π.diagram.cells,
          ENNReal.ofReal
            (dist (cellPoint c.1) (cellPoint (piecewiseSymmEquiv σ hσ π c).1)) :=
    Finset.sum_congr rfl fun c _ ↦ edist_dist _ _
  rw [hterm]
  exact inv_mul_sum_piecewiseSymmEquiv σ hσ π dist dist_self (fun _ _ ↦ dist_nonneg)

/-- Squared `2`-Wasserstein upper bound induced by `piecewiseSymmMap σ π` when $\sigma^2 = 1$. -/
theorem wassersteinEDist_sq_le_piecewiseSymmMap_of_involution {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n) :
    TauCeti.wassersteinEDist 2 (partitionMeasure π) (partitionMeasure (symmPartition σ π)) ^ 2 ≤
      ENNReal.ofReal
        ((∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) ^ 2) / n) := by
  rw [← lintegral_sqEuclidCost_piecewiseSymmMap σ hσ π,
    ← inducedBijectionCoupling_piecewiseSymmEquiv σ hσ π, ← transportCost_sqEuclidCost_eq]
  exact TauCeti.transportCost_le_lintegral
    (isCoupling_inducedBijectionCoupling π (symmPartition σ π) (piecewiseSymmEquiv σ hσ π))
    (sqEuclidCost (m + 1))

/-- `1`-Wasserstein upper bound induced by `piecewiseSymmMap σ π` when $\sigma^2 = 1$. -/
theorem wassersteinEDist_one_le_piecewiseSymmMap_of_involution {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n) :
    TauCeti.wassersteinEDist 1 (partitionMeasure π) (partitionMeasure (symmPartition σ π)) ≤
      ENNReal.ofReal
        ((∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m σ (cellPoint c))) / n) := by
  rw [← lintegral_euclidCost_piecewiseSymmMap σ hσ π,
    ← inducedBijectionCoupling_piecewiseSymmEquiv σ hσ π, ← transportCost_euclidCost_eq]
  exact TauCeti.transportCost_le_lintegral
    (isCoupling_inducedBijectionCoupling π (symmPartition σ π) (piecewiseSymmEquiv σ hσ π))
    (euclidCost (m + 1))

/-- When $\sigma^2 = 1$, the graph plan of `piecewiseSymmMap σ π` is optimal for squared Euclidean
cost if and only if its topological support is `sqEuclidCost (m + 1)`-cyclically monotone. -/
theorem isOptimalCoupling_piecewiseSymmMap_iff_cyclicallyMonotone {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n) :
    TauCeti.IsOptimalCoupling (sqEuclidCost (m + 1))
        (TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π))
        (partitionMeasure π) (partitionMeasure (symmPartition σ π)) ↔
      TauCeti.IsCyclicallyMonotone (sqEuclidCost (m + 1))
        ((TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π)).support) := by
  rw [← inducedBijectionCoupling_piecewiseSymmEquiv σ hσ π]
  exact isOptimalBijection_iff_cyclicallyMonotone π (symmPartition σ π)
    (piecewiseSymmEquiv σ hσ π)

/-- Exact squared Euclidean displacement of `cellPoint c` under a coordinate transposition
`Equiv.swap a b` (`a ≠ b`). -/
theorem dist_sq_symmLinearIso_swap_eq {m : ℕ} (a b : Fin (m + 1)) (hab : a ≠ b)
    (c : Fin (m + 1) → ℕ) :
    dist (cellPoint c) (symmLinearIso m (Equiv.swap a b) (cellPoint c)) ^ 2 =
      2 * ((c a : ℝ) - (c b : ℝ)) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  have hterm : ∀ i : Fin (m + 1),
      dist (cellPoint c i) (symmLinearIso m (Equiv.swap a b) (cellPoint c) i) ^ 2 =
        ((c i : ℝ) - (c (Equiv.swap a b i) : ℝ)) ^ 2 := fun i ↦ by
    rw [Real.dist_eq, sq_abs, cellPoint_apply, symmLinearIso_apply, cellPoint_apply,
      Equiv.swap_inv]
  simp_rw [hterm]
  have hsub : ∑ i : Fin (m + 1), ((c i : ℝ) - (c (Equiv.swap a b i) : ℝ)) ^ 2 =
      ∑ i ∈ ({a, b} : Finset (Fin (m + 1))),
        ((c i : ℝ) - (c (Equiv.swap a b i) : ℝ)) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, sub_self, sq, mul_zero]
  rw [hsub, Finset.sum_pair hab, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- **Sharp Repaired Optimality Theorem (Unit-Band Condition)**: when $\sigma^2 = 1$ and every cell
$c \in \pi \setminus \mathrm{sym}_\sigma(\pi)$ satisfies
`dist (cellPoint c) (T_σ (cellPoint c))^2 = 2`, the graph plan of `piecewiseSymmMap σ π` is
optimal for both squared Euclidean cost and Euclidean distance. -/
theorem isOptimalCoupling_piecewiseSymmMap_of_unitBand {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n)
    (hunit : ∀ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
      dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) ^ 2 = 2) :
    TauCeti.IsOptimalCoupling (sqEuclidCost (m + 1))
        (TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π))
        (partitionMeasure π) (partitionMeasure (symmPartition σ π)) ∧
      TauCeti.IsOptimalCoupling (euclidCost (m + 1))
        (TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π))
        (partitionMeasure π) (partitionMeasure (symmPartition σ π)) := by
  have hcoup :
      TauCeti.IsCoupling
        (TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π))
        (partitionMeasure π) (partitionMeasure (symmPartition σ π)) := by
    rw [← inducedBijectionCoupling_piecewiseSymmEquiv σ hσ π]
    exact isCoupling_inducedBijectionCoupling π (symmPartition σ π) (piecewiseSymmEquiv σ hσ π)
  refine ⟨⟨hcoup, le_antisymm ?_
    (TauCeti.transportCost_le_lintegral hcoup (sqEuclidCost (m + 1)))⟩,
    ⟨hcoup, le_antisymm ?_
    (TauCeti.transportCost_le_lintegral hcoup (euclidCost (m + 1)))⟩⟩
  · rw [lintegral_sqEuclidCost_piecewiseSymmMap σ hσ π, transportCost_sqEuclidCost_eq]
    have hsum :
        (∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) ^ 2) =
          2 * ((π.diagram.cells \ (symmPartition σ π).diagram.cells).card : ℝ) := by
      rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]
    exact two_mul_card_sdiff_div_le_wassersteinEDist_sq π (symmPartition σ π)
  · rw [lintegral_euclidCost_piecewiseSymmMap σ hσ π, transportCost_euclidCost_eq]
    have hsum :
        (∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m σ (cellPoint c))) =
          Real.sqrt 2 * ((π.diagram.cells \ (symmPartition σ π).diagram.cells).card : ℝ) := by
      have hdist : ∀ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) = Real.sqrt 2 := fun c hc ↦ by
        rw [← Real.sqrt_sq dist_nonneg, hunit c hc]
      rw [Finset.sum_congr rfl hdist, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]
    exact sqrt_two_mul_card_sdiff_div_le_wassersteinEDist_one π (symmPartition σ π)

/-- Kantorovich optimal transport map formulation of the sharp repaired theorem: under the
involution and unit-band hypotheses, `piecewiseSymmMap σ π` is a
`TauCeti.IsKantorovichOptimalTransportMap` for both `sqEuclidCost (m + 1)` and
`euclidCost (m + 1)`. -/
theorem isKantorovichOptimalTransportMap_piecewiseSymmMap_of_unitBand {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n)
    (hunit : ∀ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
      dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) ^ 2 = 2) :
    TauCeti.IsKantorovichOptimalTransportMap (sqEuclidCost (m + 1))
        (partitionMeasure π) (partitionMeasure (symmPartition σ π))
        (piecewiseSymmMap σ π) ∧
      TauCeti.IsKantorovichOptimalTransportMap (euclidCost (m + 1))
        (partitionMeasure π) (partitionMeasure (symmPartition σ π))
        (piecewiseSymmMap σ π) := by
  have hlaw := hasLaw_piecewiseSymmMap_of_involution σ hσ π
  obtain ⟨hopt2, hopt1⟩ := isOptimalCoupling_piecewiseSymmMap_of_unitBand σ hσ π hunit
  exact ⟨(TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hlaw
      (continuous_sqEuclidCost (m + 1)).measurable.aemeasurable).mpr hopt2,
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hlaw
      (continuous_euclidCost (m + 1)).measurable.aemeasurable).mpr hopt1⟩

/-- Monge minimizer formulation of the sharp repaired theorem: under the involution and unit-band
hypotheses, `piecewiseSymmMap σ π` is a `TauCeti.IsMongeMinimizer` for both squared Euclidean
cost and Euclidean distance. -/
theorem isMongeMinimizer_piecewiseSymmMap_of_unitBand {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n)
    (hunit : ∀ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
      dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) ^ 2 = 2) :
    TauCeti.IsMongeMinimizer (sqEuclidCost (m + 1))
        (partitionMeasure π) (partitionMeasure (symmPartition σ π))
        (piecewiseSymmMap σ π) ∧
      TauCeti.IsMongeMinimizer (euclidCost (m + 1))
        (partitionMeasure π) (partitionMeasure (symmPartition σ π))
        (piecewiseSymmMap σ π) := by
  obtain ⟨hk2, hk1⟩ := isKantorovichOptimalTransportMap_piecewiseSymmMap_of_unitBand σ hσ π hunit
  exact ⟨hk2.isMongeMinimizer, hk1.isMongeMinimizer⟩

/-- Discrete Kantorovich matrix formulation of the sharp repaired theorem: under the involution
and unit-band hypotheses, `piecewiseSymmPlan σ hσ π` minimizes discrete transport cost over all
`B : PartitionTransportPlan π (symmPartition σ π)` for both squared Euclidean cost and Euclidean
distance. -/
theorem piecewiseSymmPlan_optimal_of_unitBand {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n)
    (hunit : ∀ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
      dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) ^ 2 = 2) :
    (∀ B : PartitionTransportPlan π (symmPartition σ π),
      (piecewiseSymmPlan σ hσ π).cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1) ^ 2) ≤
        B.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1) ^ 2)) ∧
      (∀ B : PartitionTransportPlan π (symmPartition σ π),
        (piecewiseSymmPlan σ hσ π).cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1)) ≤
          B.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1))) := by
  refine ⟨fun B ↦ ?_, fun B ↦ ?_⟩
  · rw [piecewiseSymmPlan_cost, sum_piecewiseSymmEquiv_cell σ hσ π (fun x y ↦ dist x y ^ 2)
      (fun x ↦ by simp)]
    have hsum :
        (∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) ^ 2) =
          2 * ((π.diagram.cells \ (symmPartition σ π).diagram.cells).card : ℝ) := by
      rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]
    exact two_mul_card_sdiff_div_le_partitionTransportPlan_cost_sq B
  · rw [piecewiseSymmPlan_cost, sum_piecewiseSymmEquiv_cell σ hσ π dist dist_self]
    have hdist : ∀ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
        dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) = Real.sqrt 2 := fun c hc ↦ by
      rw [← Real.sqrt_sq dist_nonneg, hunit c hc]
    have hsum :
        (∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m σ (cellPoint c))) =
          Real.sqrt 2 * ((π.diagram.cells \ (symmPartition σ π).diagram.cells).card : ℝ) := by
      rw [Finset.sum_congr rfl hdist, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]
    exact sqrt_two_mul_card_sdiff_div_le_partitionTransportPlan_cost_one B

/-- Exact squared `2`-Wasserstein value under the unit-band condition: `W₂² = 2 * k / n`, where
`k = #(π \ sym_σ(π))`. -/
theorem wassersteinEDist_sq_eq_of_unitBand {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n)
    (hunit : ∀ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
      dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) ^ 2 = 2) :
    TauCeti.wassersteinEDist 2 (partitionMeasure π) (partitionMeasure (symmPartition σ π)) ^ 2 =
      ENNReal.ofReal
        ((2 * ((π.diagram.cells \ (symmPartition σ π).diagram.cells).card : ℝ)) / n) := by
  refine le_antisymm ?_ (two_mul_card_sdiff_div_le_wassersteinEDist_sq π (symmPartition σ π))
  have hle := wassersteinEDist_sq_le_piecewiseSymmMap_of_involution σ hσ π
  have hsum :
      (∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
        dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) ^ 2) =
        2 * ((π.diagram.cells \ (symmPartition σ π).diagram.cells).card : ℝ) := by
    rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rwa [hsum] at hle

/-- Exact `1`-Wasserstein value under the unit-band condition: `W₁ = √2 * k / n`, where
`k = #(π \ sym_σ(π))`. -/
theorem wassersteinEDist_one_eq_of_unitBand {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (hσ : σ * σ = 1) (π : MultiDimPartition m n)
    (hunit : ∀ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
      dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) ^ 2 = 2) :
    TauCeti.wassersteinEDist 1 (partitionMeasure π) (partitionMeasure (symmPartition σ π)) =
      ENNReal.ofReal
        ((Real.sqrt 2 * ((π.diagram.cells \ (symmPartition σ π).diagram.cells).card : ℝ)) /
          n) := by
  refine le_antisymm ?_
    (sqrt_two_mul_card_sdiff_div_le_wassersteinEDist_one π (symmPartition σ π))
  have hle := wassersteinEDist_one_le_piecewiseSymmMap_of_involution σ hσ π
  have hsum :
      (∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
        dist (cellPoint c) (symmLinearIso m σ (cellPoint c))) =
        Real.sqrt 2 * ((π.diagram.cells \ (symmPartition σ π).diagram.cells).card : ℝ) := by
    have hdist : ∀ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
        dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) = Real.sqrt 2 := fun c hc ↦ by
      rw [← Real.sqrt_sq dist_nonneg, hunit c hc]
    rw [Finset.sum_congr rfl hdist, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rwa [hsum] at hle

/-- Transposition specialization of the sharp optimality theorem: if $\sigma = \mathrm{swap}\;a\;b$
and every cell $c \in \pi \setminus \mathrm{sym}_\sigma(\pi)$ satisfies $|c_a - c_b| = 1$, then
`piecewiseSymmMap (Equiv.swap a b) π` induces an optimal coupling for both squared Euclidean cost
and Euclidean distance. -/
theorem isOptimalCoupling_piecewiseSymmMap_of_swap_unitDiff {m n : ℕ} [NeZero n]
    (a b : Fin (m + 1)) (π : MultiDimPartition m n)
    (hunit : ∀ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells,
      Int.natAbs ((c a : ℤ) - (c b : ℤ)) = 1) :
    TauCeti.IsOptimalCoupling (sqEuclidCost (m + 1))
        (TauCeti.graphPlan (piecewiseSymmMap (Equiv.swap a b) π) (partitionMeasure π))
        (partitionMeasure π) (partitionMeasure (symmPartition (Equiv.swap a b) π)) ∧
      TauCeti.IsOptimalCoupling (euclidCost (m + 1))
        (TauCeti.graphPlan (piecewiseSymmMap (Equiv.swap a b) π) (partitionMeasure π))
        (partitionMeasure π) (partitionMeasure (symmPartition (Equiv.swap a b) π)) := by
  refine isOptimalCoupling_piecewiseSymmMap_of_unitBand (Equiv.swap a b)
    (Equiv.swap_mul_self a b) π fun c hc ↦ ?_
  by_cases hab : a = b
  · subst hab
    simp at hc
  · rw [dist_sq_symmLinearIso_swap_eq a b hab c]
    rcases Int.natAbs_eq_iff.mp (hunit c hc) with h | h
    · have hreal : (c a : ℝ) - (c b : ℝ) = 1 := by exact_mod_cast h
      rw [hreal]
      norm_num
    · have hreal : (c a : ℝ) - (c b : ℝ) = -1 := by exact_mod_cast h
      rw [hreal]
      norm_num

private lemma lipschitzWith_one_coord_diff_div_sqrt_two {m : ℕ} (a b : Fin (m + 1)) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (x b - x a) / Real.sqrt 2) := by
  by_cases hab : a = b
  · subst hab
    simpa using ((LipschitzWith.const (0 : ℝ)).weaken (by norm_num) :
      LipschitzWith 1 (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (0 : ℝ)))
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hsq_le :
        ((x b - x a) / Real.sqrt 2 - (y b - y a) / Real.sqrt 2) ^ 2 ≤ dist x y ^ 2 := by
      have hdiv :
          (x b - x a) / Real.sqrt 2 - (y b - y a) / Real.sqrt 2 =
            ((x b - y b) - (x a - y a)) / Real.sqrt 2 := by
        ring
      rw [hdiv, div_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.dist_sq_eq]
      have hcross : ((x b - y b) - (x a - y a)) ^ 2 ≤
          2 * ((x a - y a) ^ 2 + (x b - y b) ^ 2) := by
        nlinarith [sq_nonneg ((x a - y a) + (x b - y b))]
      have hpair : (x a - y a) ^ 2 + (x b - y b) ^ 2 ≤
          ∑ i : Fin (m + 1), dist (x i) (y i) ^ 2 := by
        have hsub :
            ∑ i ∈ ({a, b} : Finset (Fin (m + 1))), dist (x i) (y i) ^ 2 ≤
              ∑ i : Fin (m + 1), dist (x i) (y i) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
        rwa [Finset.sum_pair hab, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs] at hsub
      linarith
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq_le dist_nonneg)

private lemma wassersteinEDist_one_ge_of_swap_le {m n : ℕ}
    (a b : Fin (m + 1)) (π : MultiDimPartition m n)
    (hle : ∀ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells,
      c a ≤ c b) :
    ENNReal.ofReal
        ((∑ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m (Equiv.swap a b) (cellPoint c))) / n) ≤
      TauCeti.wassersteinEDist 1 (partitionMeasure π)
        (partitionMeasure (symmPartition (Equiv.swap a b) π)) := by
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap a b
  have hσ : σ * σ = 1 := Equiv.swap_mul_self a b
  let φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ (x b - x a) / Real.sqrt 2
  have hLip : LipschitzWith 1 φ := lipschitzWith_one_coord_diff_div_sqrt_two a b
  have hint1 : Integrable φ (partitionMeasure π) := by
    rw [partitionMeasure_def, MeasureTheory.uniformProbMeasure_def]
    exact MeasureTheory.integrable_finiteProbMeasure _ _ φ
  have hint2 : Integrable φ (partitionMeasure (symmPartition σ π)) := by
    rw [partitionMeasure_def, MeasureTheory.uniformProbMeasure_def]
    exact MeasureTheory.integrable_finiteProbMeasure _ _ φ
  have hdual := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hLip hint1 hint2
  have hI1 : ∫ x, φ x ∂partitionMeasure π =
      (n : ℝ)⁻¹ * ∑ c : π.diagram.cells, φ (cellPoint c.1) := by
    rw [partitionMeasure_def, MeasureTheory.integral_uniformProbMeasure,
      Fintype.card_coe, ← MultidimYoungDiagram.volume_def, π.volume_eq, smul_eq_mul]
  have hI2 : ∫ x, φ x ∂partitionMeasure (symmPartition σ π) =
      (n : ℝ)⁻¹ *
        ∑ c : π.diagram.cells, φ (cellPoint (piecewiseSymmEquiv σ hσ π c).1) := by
    rw [partitionMeasure_def, MeasureTheory.integral_uniformProbMeasure,
      Fintype.card_coe, ← MultidimYoungDiagram.volume_def, (symmPartition σ π).volume_eq,
      smul_eq_mul]
    congr 1
    exact (Fintype.sum_equiv (piecewiseSymmEquiv σ hσ π)
      (fun c ↦ φ (cellPoint (piecewiseSymmEquiv σ hσ π c).1))
      (fun d ↦ φ (cellPoint d.1)) (fun _ ↦ rfl)).symm
  have hsub :
      ∫ x, φ x ∂partitionMeasure π - ∫ x, φ x ∂partitionMeasure (symmPartition σ π) =
        (∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m σ (cellPoint c))) / n := by
    rw [hI1, hI2, ← mul_sub, ← Finset.sum_sub_distrib,
      sum_piecewiseSymmEquiv_cell σ hσ π (fun x y ↦ φ x - φ y) (fun _ ↦ sub_self _),
      inv_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    by_cases hab : a = b
    · subst hab
      simp [σ]
    · have hdist :
          dist (cellPoint c) (symmLinearIso m σ (cellPoint c)) =
            Real.sqrt 2 * ((c b : ℝ) - (c a : ℝ)) := by
        rw [← Real.sqrt_sq dist_nonneg, dist_sq_symmLinearIso_swap_eq a b hab c,
          show 2 * ((c a : ℝ) - (c b : ℝ)) ^ 2 = 2 * ((c b : ℝ) - (c a : ℝ)) ^ 2 by ring,
          Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (sub_nonneg.2 (Nat.cast_le.2 (hle c hc)))]
      have hφ :
          φ (cellPoint c) - φ (symmLinearIso m σ (cellPoint c)) =
            Real.sqrt 2 * ((c b : ℝ) - (c a : ℝ)) := by
        simp only [φ, symmLinearIso_apply, cellPoint_apply, σ, Equiv.swap_inv,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
        have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [hsqrt_ne]
        nlinarith [hsq]
      rw [hφ, hdist]
  rwa [hsub] at hdual

/-- **Sharp `1`-Wasserstein Value for One-Sided Transpositions**: when
$\sigma = \mathrm{swap}\;a\;b$ and $\pi \setminus \mathrm{sym}_\sigma(\pi)$ is one-sided
(either $c_a \le c_b$ for all moved cells or $c_b \le c_a$ for all moved cells),
$W_1(\delta_\pi, \delta_{\mathrm{sym}_\sigma(\pi)})$ equals the average Euclidean displacement
of `piecewiseSymmMap σ π`. -/
theorem wassersteinEDist_one_eq_of_swap_oneSided {m n : ℕ} [NeZero n]
    (a b : Fin (m + 1)) (π : MultiDimPartition m n)
    (hside :
      (∀ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells, c a ≤ c b) ∨
      (∀ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells, c b ≤ c a)) :
    TauCeti.wassersteinEDist 1 (partitionMeasure π)
        (partitionMeasure (symmPartition (Equiv.swap a b) π)) =
      ENNReal.ofReal
        ((∑ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m (Equiv.swap a b) (cellPoint c))) / n) := by
  refine le_antisymm
    (wassersteinEDist_one_le_piecewiseSymmMap_of_involution (Equiv.swap a b)
      (Equiv.swap_mul_self a b) π) ?_
  rcases hside with hle | hge
  · exact wassersteinEDist_one_ge_of_swap_le a b π hle
  · simpa only [Equiv.swap_comm b a] using
      wassersteinEDist_one_ge_of_swap_le b a π (by simpa only [Equiv.swap_comm a b] using hge)

/-- **Sharp `1`-Wasserstein Optimality for One-Sided Transpositions**: for Euclidean distance
cost `euclidCost (m + 1)` alone with $\sigma = \mathrm{swap}\;a\;b$, one-sidedness of
$\pi \setminus \mathrm{sym}_\sigma(\pi)$ suffices for `piecewiseSymmMap (Equiv.swap a b) π` to
induce an optimal coupling. -/
theorem isOptimalCoupling_euclid_piecewiseSymmMap_of_swap_oneSided {m n : ℕ} [NeZero n]
    (a b : Fin (m + 1)) (π : MultiDimPartition m n)
    (hside :
      (∀ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells, c a ≤ c b) ∨
      (∀ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells, c b ≤ c a)) :
    TauCeti.IsOptimalCoupling (euclidCost (m + 1))
      (TauCeti.graphPlan (piecewiseSymmMap (Equiv.swap a b) π) (partitionMeasure π))
      (partitionMeasure π) (partitionMeasure (symmPartition (Equiv.swap a b) π)) := by
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap a b
  have hσ : σ * σ = 1 := Equiv.swap_mul_self a b
  have hcoup :
      TauCeti.IsCoupling
        (TauCeti.graphPlan (piecewiseSymmMap σ π) (partitionMeasure π))
        (partitionMeasure π) (partitionMeasure (symmPartition σ π)) := by
    rw [← inducedBijectionCoupling_piecewiseSymmEquiv σ hσ π]
    exact isCoupling_inducedBijectionCoupling π (symmPartition σ π) (piecewiseSymmEquiv σ hσ π)
  refine ⟨hcoup, le_antisymm ?_ (TauCeti.transportCost_le_lintegral hcoup (euclidCost (m + 1)))⟩
  rw [lintegral_euclidCost_piecewiseSymmMap σ hσ π, transportCost_euclidCost_eq,
    wassersteinEDist_one_eq_of_swap_oneSided a b π hside]

/-- Kantorovich optimal transport map formulation of the sharp one-sided `1`-Wasserstein
optimality theorem for transpositions. -/
theorem isKantorovichOptimalTransportMap_euclid_piecewiseSymmMap_of_swap_oneSided
    {m n : ℕ} [NeZero n] (a b : Fin (m + 1)) (π : MultiDimPartition m n)
    (hside :
      (∀ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells, c a ≤ c b) ∨
      (∀ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells, c b ≤ c a)) :
    TauCeti.IsKantorovichOptimalTransportMap (euclidCost (m + 1))
      (partitionMeasure π) (partitionMeasure (symmPartition (Equiv.swap a b) π))
      (piecewiseSymmMap (Equiv.swap a b) π) :=
  (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
    (hasLaw_piecewiseSymmMap_of_involution (Equiv.swap a b) (Equiv.swap_mul_self a b) π)
    (continuous_euclidCost (m + 1)).measurable.aemeasurable).mpr
    (isOptimalCoupling_euclid_piecewiseSymmMap_of_swap_oneSided a b π hside)

/-- Monge minimizer formulation of the sharp one-sided `1`-Wasserstein optimality theorem for
transpositions. -/
theorem isMongeMinimizer_euclid_piecewiseSymmMap_of_swap_oneSided {m n : ℕ} [NeZero n]
    (a b : Fin (m + 1)) (π : MultiDimPartition m n)
    (hside :
      (∀ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells, c a ≤ c b) ∨
      (∀ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells, c b ≤ c a)) :
    TauCeti.IsMongeMinimizer (euclidCost (m + 1))
      (partitionMeasure π) (partitionMeasure (symmPartition (Equiv.swap a b) π))
      (piecewiseSymmMap (Equiv.swap a b) π) :=
  (isKantorovichOptimalTransportMap_euclid_piecewiseSymmMap_of_swap_oneSided
    a b π hside).isMongeMinimizer

/-- Discrete Kantorovich matrix formulation of the sharp one-sided `1`-Wasserstein optimality
theorem for transpositions. -/
theorem piecewiseSymmPlan_euclid_optimal_of_swap_oneSided {m n : ℕ} [NeZero n]
    (a b : Fin (m + 1)) (π : MultiDimPartition m n)
    (hside :
      (∀ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells, c a ≤ c b) ∨
      (∀ c ∈ π.diagram.cells \ (symmPartition (Equiv.swap a b) π).diagram.cells, c b ≤ c a))
    (B : PartitionTransportPlan π (symmPartition (Equiv.swap a b) π)) :
    (piecewiseSymmPlan (Equiv.swap a b) (Equiv.swap_mul_self a b) π).cost
        (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1)) ≤
      B.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1)) := by
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap a b
  have hσ : σ * σ = 1 := Equiv.swap_mul_self a b
  have hcostA :
      (piecewiseSymmPlan σ hσ π).cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1)) =
        (∑ c ∈ π.diagram.cells \ (symmPartition σ π).diagram.cells,
          dist (cellPoint c) (symmLinearIso m σ (cellPoint c))) / n := by
    rw [piecewiseSymmPlan_cost, sum_piecewiseSymmEquiv_cell σ hσ π dist dist_self]
  let x : π.diagram.cells → EuclideanSpace ℝ (Fin (m + 1)) := fun c ↦ cellPoint c.1
  let y : (symmPartition σ π).diagram.cells → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun c ↦ cellPoint c.1
  let W : π.diagram.cells → (symmPartition σ π).diagram.cells → ℝ :=
    fun c₁ c₂ ↦ B.toRealFun (c₁, c₂)
  let γ := MeasureTheory.discreteCouplingMeasure x y W
  have hγ : TauCeti.IsCoupling γ (partitionMeasure π) (partitionMeasure (symmPartition σ π)) := by
    have hcard₁ : Fintype.card π.diagram.cells = n := by
      rw [Fintype.card_coe, ← MultidimYoungDiagram.volume_def, π.volume_eq]
    have hcard₂ : Fintype.card (symmPartition σ π).diagram.cells = n := by
      rw [Fintype.card_coe, ← MultidimYoungDiagram.volume_def, (symmPartition σ π).volume_eq]
    have h1 : partitionMeasure π = MeasureTheory.finiteProbMeasure x (fun _ ↦ (n : ℝ)⁻¹) := by
      rw [partitionMeasure_def, MeasureTheory.uniformProbMeasure_def, hcard₁]
    have h2 : partitionMeasure (symmPartition σ π) =
        MeasureTheory.finiteProbMeasure y (fun _ ↦ (n : ℝ)⁻¹) := by
      rw [partitionMeasure_def, MeasureTheory.uniformProbMeasure_def, hcard₂]
    rw [h1, h2]
    exact MeasureTheory.isCoupling_discreteCouplingMeasure x y
      (isDiscreteCoupling_partitionTransportPlan B)
  have hlint : ∫⁻ z, edist z.1 z.2 ^ (1 : ℝ≥0∞).toReal ∂γ =
      ENNReal.ofReal (B.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1))) := by
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, γ,
      MeasureTheory.lintegral_discreteCouplingMeasure]
    rw [B.cost_def, Fintype.sum_prod_type, ENNReal.ofReal_sum_of_nonneg
      (fun c₁ _ ↦ Finset.sum_nonneg fun c₂ _ ↦ mul_nonneg dist_nonneg (B.toRealFun_nonneg _))]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun c₂ _ ↦ mul_nonneg dist_nonneg (B.toRealFun_nonneg _))]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [mul_comm (dist _ _), ENNReal.ofReal_mul (B.toRealFun_nonneg _), edist_dist]
  have hw := TauCeti.wassersteinEDist_rpow_le_lintegral
    (X := EuclideanSpace ℝ (Fin (m + 1))) measurable_edist one_ne_zero ENNReal.one_ne_top hγ
  rw [ENNReal.toReal_one, ENNReal.rpow_one] at hw
  have hof :
      ENNReal.ofReal
          ((piecewiseSymmPlan σ hσ π).cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1))) ≤
        ENNReal.ofReal (B.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1))) := by
    rw [hcostA, ← wassersteinEDist_one_eq_of_swap_oneSided a b π hside]
    exact hw.trans_eq hlint
  have hnonneg : 0 ≤ B.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1)) := by
    rw [B.cost_def]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg dist_nonneg (B.toRealFun_nonneg q)
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).1 hof

/-! ### 3. Unconditional characterization of $\sigma$-self-symmetry -/

/-- The unique $m$-dimensional partition of $0$ is trivially $\sigma$-self-symmetric. -/
theorem isSelfSymmetric_zero {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (π : MultiDimPartition m 0) :
    IsSelfSymmetric σ π := by
  rw [isSelfSymmetric_def]
  ext c
  have h1 : π.diagram.cells = ∅ :=
    Finset.card_eq_zero.1 ((MultidimYoungDiagram.volume_def _).symm.trans π.volume_eq)
  have h2 : (symmPartition σ π).diagram.cells = ∅ :=
    Finset.card_eq_zero.1
      ((MultidimYoungDiagram.volume_def _).symm.trans (symmPartition σ π).volume_eq)
  rw [h1, h2]

/-- **Unconditional Characterization of $\sigma$-Self-Symmetry**: for any $m$, $n \ge 1$,
$\pi \in \mathcal{P}_m(n)$, $\sigma \in S_{m+1}$, and finite nonzero exponent $p \in (0, \infty)$,
$\pi$ is $\sigma$-self-symmetric if and only if
$W_p(\delta_\pi, \delta_{\mathrm{sym}_\sigma(\pi)}) = 0$. -/
theorem isSelfSymmetric_iff_wassersteinEDist_eq_zero {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (π : MultiDimPartition m n)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    IsSelfSymmetric σ π ↔
      TauCeti.wassersteinEDist p (partitionMeasure π)
        (partitionMeasure (symmPartition σ π)) = 0 := by
  have : IsProbabilityMeasure (partitionMeasure π) := isProbabilityMeasure_partitionMeasure π
  rw [TauCeti.wassersteinEDist_eq_zero_iff hp0 hp, (partitionMeasure_injective m n).eq_iff,
    isSelfSymmetric_def]

/-- Squared `2`-Wasserstein characterization of $\sigma$-self-symmetry: for any $m$, $n \ge 1$,
$\pi \in \mathcal{P}_m(n)$, and $\sigma \in S_{m+1}$, $\pi$ is $\sigma$-self-symmetric if and only
if $W_2(\delta_\pi, \delta_{\mathrm{sym}_\sigma(\pi)})^2 = 0$. -/
theorem isSelfSymmetric_iff_wassersteinEDist_sq_eq_zero {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (π : MultiDimPartition m n) :
    IsSelfSymmetric σ π ↔
      TauCeti.wassersteinEDist 2 (partitionMeasure π)
        (partitionMeasure (symmPartition σ π)) ^ 2 = 0 := by
  rw [sq_eq_zero_iff]
  exact isSelfSymmetric_iff_wassersteinEDist_eq_zero σ π two_ne_zero ENNReal.ofNat_ne_top

/-- Discrete Kantorovich matrix characterization of $\sigma$-self-symmetry: for any $m$, $n \ge 1$,
$\pi \in \mathcal{P}_m(n)$, and $\sigma \in S_{m+1}$, $\pi$ is $\sigma$-self-symmetric if and only
if there exists a discrete plan `A : PartitionTransportPlan π (symmPartition σ π)` with zero
squared Euclidean cost. -/
theorem isSelfSymmetric_iff_exists_zero_cost_partitionTransportPlan {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (π : MultiDimPartition m n) :
    IsSelfSymmetric σ π ↔
      ∃ A : PartitionTransportPlan π (symmPartition σ π),
        A.cost (fun q ↦ dist (cellPoint q.1.1) (cellPoint q.2.1) ^ 2) = 0 := by
  constructor
  · intro hself
    rw [isSelfSymmetric_def] at hself
    have hcells : π.diagram.cells = (symmPartition σ π).diagram.cells :=
      congrArg (fun ρ ↦ ρ.diagram.cells) hself
    let A : PartitionTransportPlan π (symmPartition σ π) :=
      { matrix := fun c₁ c₂ ↦ if c₁.1 = c₂.1 then (n : ℝ≥0∞)⁻¹ else 0
        row_sum := fun c₁ ↦ by
          have hc : c₁.1 ∈ (symmPartition σ π).diagram.cells := hcells ▸ c₁.2
          rw [Finset.sum_eq_single ⟨c₁.1, hc⟩]
          · simp [cellUniformPMF_apply]
          · intro c₂ _ hne
            have hne' : c₁.1 ≠ c₂.1 := fun h ↦ hne (Subtype.ext h.symm)
            simp [hne']
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
        col_sum := fun c₂ ↦ by
          have hc : c₂.1 ∈ π.diagram.cells := hcells.symm ▸ c₂.2
          rw [Finset.sum_eq_single ⟨c₂.1, hc⟩]
          · simp [cellUniformPMF_apply]
          · intro c₁ _ hne
            have hne' : c₁.1 ≠ c₂.1 := fun h ↦ hne (Subtype.ext h)
            simp [hne']
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim }
    refine ⟨A, ?_⟩
    rw [TauCeti.TransportMatrix.cost_def, Finset.sum_eq_zero]
    rintro ⟨c₁, c₂⟩ _
    by_cases heq : c₁.1 = c₂.1
    · simp [heq]
    · simp [TauCeti.TransportMatrix.toRealFun_apply, A, heq]
  · rintro ⟨A, hcost⟩
    have hle := two_mul_card_sdiff_div_le_partitionTransportPlan_cost_sq A
    rw [hcost] at hle
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have hnum_le : 2 * ((π.diagram.cells \ (symmPartition σ π).diagram.cells).card : ℝ) ≤ 0 := by
      nlinarith [div_mul_cancel₀ (2 * ((π.diagram.cells \ (symmPartition σ π).diagram.cells).card :
        ℝ)) hn_pos.ne']
    have hcard_zero : (π.diagram.cells \ (symmPartition σ π).diagram.cells).card = 0 := by
      have hcast : ((π.diagram.cells \ (symmPartition σ π).diagram.cells).card : ℝ) ≤ 0 := by
        linarith
      exact Nat.cast_nonpos.1 hcast
    have hsub : π.diagram.cells ⊆ (symmPartition σ π).diagram.cells :=
      Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hcard_zero)
    have heq_card : π.diagram.cells.card = (symmPartition σ π).diagram.cells.card := by
      rw [← MultidimYoungDiagram.volume_def, π.volume_eq,
        ← MultidimYoungDiagram.volume_def, (symmPartition σ π).volume_eq]
    have hcells : π.diagram.cells = (symmPartition σ π).diagram.cells :=
      Finset.eq_of_subset_of_card_le hsub heq_card.ge
    rw [isSelfSymmetric_def]
    exact MultiDimPartition.ext (MultidimYoungDiagram.ext hcells)

/-! ### 4. Benchmark example and self-symmetric intended-domain witness -/

private lemma fig3_sdiff_cells :
    fig3Partition.diagram.cells \
        (symmPartition (Equiv.swap (0 : Fin 3) 1) fig3Partition).diagram.cells =
      {![0, 1, 1]} := by
  rw [symmPartition_fig3, cells_fig3Partition, cells_fig3SymmPartition]
  decide

private lemma fig3_unitBand :
    ∀ c ∈ fig3Partition.diagram.cells \
        (symmPartition (Equiv.swap (0 : Fin 3) 1) fig3Partition).diagram.cells,
      dist (cellPoint c) (symmLinearIso 2 (Equiv.swap (0 : Fin 3) 1) (cellPoint c)) ^ 2 = 2 := by
  intro c hc
  rw [fig3_sdiff_cells, Finset.mem_singleton] at hc
  subst hc
  rw [dist_sq_symmLinearIso_swap_eq 0 1 (by decide) ![0, 1, 1]]
  norm_num

/-- On the benchmark $2$-dimensional partition `fig3Partition` of $6$ with transposition
$\sigma = \mathrm{swap}\;0\;1$, `piecewiseSymmMap (Equiv.swap 0 1) fig3Partition` induces an
optimal coupling for both squared Euclidean cost and Euclidean distance. -/
theorem example41_piecewiseSymmMap_optimal :
    TauCeti.IsOptimalCoupling (sqEuclidCost 3)
        (TauCeti.graphPlan (piecewiseSymmMap (Equiv.swap 0 1) fig3Partition)
          (partitionMeasure fig3Partition))
        (partitionMeasure fig3Partition)
        (partitionMeasure (symmPartition (Equiv.swap 0 1) fig3Partition)) ∧
      TauCeti.IsOptimalCoupling (euclidCost 3)
        (TauCeti.graphPlan (piecewiseSymmMap (Equiv.swap 0 1) fig3Partition)
          (partitionMeasure fig3Partition))
        (partitionMeasure fig3Partition)
        (partitionMeasure (symmPartition (Equiv.swap 0 1) fig3Partition)) :=
  isOptimalCoupling_piecewiseSymmMap_of_unitBand (Equiv.swap (0 : Fin 3) 1)
    (Equiv.swap_mul_self 0 1) fig3Partition fig3_unitBand

/-- On `fig3Partition` with $\sigma = \mathrm{swap}\;0\;1$, the squared `2`-Wasserstein distance
equals `ENNReal.ofReal (1 / 3)`. -/
theorem example41_wassersteinEDist_sq_eq :
    TauCeti.wassersteinEDist 2 (partitionMeasure fig3Partition)
        (partitionMeasure (symmPartition (Equiv.swap 0 1) fig3Partition)) ^ 2 =
      ENNReal.ofReal (1 / 3) := by
  rw [wassersteinEDist_sq_eq_of_unitBand (Equiv.swap (0 : Fin 3) 1) (Equiv.swap_mul_self 0 1)
    fig3Partition fig3_unitBand, fig3_sdiff_cells, Finset.card_singleton]
  norm_num

/-- On `fig3Partition` with $\sigma = \mathrm{swap}\;0\;1$, the `1`-Wasserstein distance equals
`ENNReal.ofReal (Real.sqrt 2 / 6)`. -/
theorem example41_wassersteinEDist_one_eq :
    TauCeti.wassersteinEDist 1 (partitionMeasure fig3Partition)
        (partitionMeasure (symmPartition (Equiv.swap 0 1) fig3Partition)) =
      ENNReal.ofReal (Real.sqrt 2 / 6) := by
  rw [wassersteinEDist_one_eq_of_unitBand (Equiv.swap (0 : Fin 3) 1) (Equiv.swap_mul_self 0 1)
    fig3Partition fig3_unitBand, fig3_sdiff_cells, Finset.card_singleton]
  ring_nf

/-- Non-vacuity witness on the intended domain: there exists a nontrivial $2$-dimensional
$\sigma$-self-symmetric partition $\pi$ of $6$ (with cells
`{(0,0,0), (1,0,0), (0,1,0), (0,0,1), (1,0,1), (0,1,1)}` and $\sigma = \mathrm{swap}\;0\;1$),
which satisfies `IsSelfSymmetric (Equiv.swap 0 1) π` and has zero `2`-Wasserstein distance to its
symmetric image. -/
theorem intendedDomainWitness_selfSymmetric :
    ∃ π : MultiDimPartition 2 6,
      IsSelfSymmetric (Equiv.swap (0 : Fin 3) 1) π ∧
        TauCeti.wassersteinEDist 2 (partitionMeasure π)
          (partitionMeasure (symmPartition (Equiv.swap (0 : Fin 3) 1) π)) = 0 := by
  let S : Finset (ℕ × ℕ × ℕ) :=
    {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1)}
  let π : MultiDimPartition 2 6 := ofProdFinset3 S (by decide) (by decide)
  have hself : IsSelfSymmetric (Equiv.swap (0 : Fin 3) 1) π := by
    rw [isSelfSymmetric_def]
    ext c
    rw [MultiDimPartition.mem_cells, MultiDimPartition.mem_cells]
    dsimp only [π]
    rw [mem_symmPartition_iff, mem_ofProdFinset3, mem_ofProdFinset3]
    have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := rfl
    have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := rfl
    have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := rfl
    rw [h0, h1, h2]
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    tauto
  exact ⟨π, hself,
    (isSelfSymmetric_iff_wassersteinEDist_eq_zero (Equiv.swap (0 : Fin 3) 1) π
      two_ne_zero ENNReal.ofNat_ne_top).1 hself⟩

end Papers.arxiv_2310_10474
