module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Amorim, Miriam Manoel, "Synchrony
   patterns in Laplacian networks", arXiv:2308.09097, https://arxiv.org/abs/2308.09097, DOI:
   https://doi.org/10.1007/s40687-024-00428-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignedLaplacianInertia
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Papers.arxiv_2308_09097.Defs
public import Papers.arxiv_2308_09097.LaplacianMaps
public import Papers.arxiv_2308_09097.Synchrony

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kuramoto Network on $G_6$: Synchrony Lattice and Critical-Point Classification

Formalization of the first half of Section 5.2 (together with the `G_6` coupling-derivative claim
in Section 3.1) of Tiago Amorim and Miriam Manoel, *Synchrony patterns in Laplacian networks*
(`arXiv:2308.09097`, `Laplacian_network.tex`, lines 265 and
627–686), proved under standard Lean axioms. For the disconnected Jacobian example, Table 1
signed-component inertia bounds, and universal instability theorem, see
`Papers/arxiv_2308_09097/KuramotoG6Instability.lean`.

Cells `1, 2, 3, 4, 5, 6` of `G_6` are indexed by `Fin 6` (`0, 1, 2, 3, 4, 5`).

## Main declarations

- **Kuramoto vector field and Jacobian on `G_6`**:
  `kuramotoG6`, `kuramotoG6_apply_eq_sum_offsets`, `kuramotoG6Weight`, `kuramotoG6Weight_symm`,
  `jacobianMatrix_kuramotoG6`, `isAdmissible_kuramotoG6`, `isLaplacianMap_kuramotoG6`,
  `isLaplacianNetwork_kuramotoG6`, `jacobianMatrix_kuramotoG6_const`,
  `syncCouplingDeriv_kuramotoG6`, `exists_autSubgroup_fixedPointSet_of_mapsTo_kuramotoG6`.
- **Octahedral symmetry group `Aut(G_6)` and Diagram `(5.4)` synchrony lattice**:
  `card_autSubgroup_gnNetwork_six`, `autSubgroup_gnNetwork_six_eq_closure`,
  `patternGen1`..`patternGen8`, `patternSubgroup1`..`patternSubgroup8`,
  `patternSubgroup_le_autSubgroup`, and the ten fixed-point inclusion theorems of Diagram `(5.4)`.
- **Complete modulo-`2π` critical-point classifications**:
  `ModTwoPiEq`, `kuramotoG6_congr_modTwoPiEq`, `kuramotoG6Weight_congr_modTwoPiEq`,
  `kuramotoG6_pattern1_eq_zero_iff_scalar`, `kuramotoG6_pattern1_eq_zero_iff_vec`,
  `kuramotoG6_eq_zero_on_pattern1_iff`, `kuramotoG6_pattern3_eq_zero_iff_scalar`,
  `kuramotoG6_eq_zero_on_pattern3_iff`.

## Source correspondence

- Line 265 & lines 629–640 (eq. `(5.3)` / `\label{eq: kuramoto G6}`):
  `kuramotoG6`, `kuramotoG6_apply_eq_sum_offsets`, `isLaplacianNetwork_kuramotoG6`,
  `jacobianMatrix_kuramotoG6_const`, `syncCouplingDeriv_kuramotoG6`.
- Lines 642–650 (Diagram `(5.4)` / `\label{eq:diagram}`):
  `card_autSubgroup_gnNetwork_six`, `autSubgroup_gnNetwork_six_eq_closure`,
  `patternSubgroup1`..`patternSubgroup8`, fixed-point subspace inclusions.
- Lines 652–686:
  `kuramotoG6_eq_zero_on_pattern1_iff`, `kuramotoG6_eq_zero_on_pattern3_iff`.

## Formalization Notes

Line 673 writes a 7-tuple `(0, 4π/3, 2π/3, 0, 4π/3, 2π/3, 0)` with a trailing extra `0` for the
twisted equilibrium on `G_6`; Table 1 row 8 (line 732) gives the intended 6-tuple
`(0, 4π/3, 2π/3, 0, 4π/3, 2π/3)` (together with its conjugate `(0, 2π/3, 4π/3, 0, 2π/3, 4π/3)`).
-/

@[expose] public section

namespace Papers.arxiv_2308_09097

open scoped Fin.CommRing Fin.NatCast Fin.IntCast ContDiff

/-! ### 1. Kuramoto Vector Field and Signed Graph Laplacian Jacobian on $G_6$ -/

section KuramotoVectorField

/-- The Kuramoto vector field on the six-cell network `G_6` (`gnNetwork 6`), eq. `(5.3)`. -/
noncomputable def kuramotoG6 (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i ↦ ∑ j : Fin 6, if (gnSimpleGraph 6).Adj j i then Real.sin (x j - x i) else 0

theorem kuramotoG6_def :
    kuramotoG6 = fun (x : Fin 6 → ℝ) (i : Fin 6) ↦
      ∑ j : Fin 6, if (gnSimpleGraph 6).Adj j i then Real.sin (x j - x i) else 0 := rfl

@[simp, grind =]
theorem kuramotoG6_apply (x : Fin 6 → ℝ) (i : Fin 6) :
    kuramotoG6 x i =
      ∑ j : Fin 6, if (gnSimpleGraph 6).Adj j i then Real.sin (x j - x i) else 0 := rfl

/-- Equivalence of `kuramotoG6` with the offset sum over `{-2, -1, 1, 2}` from eq. `(5.3)`. -/
theorem kuramotoG6_apply_eq_sum_offsets (x : Fin 6 → ℝ) (i : Fin 6) :
    kuramotoG6 x i =
      Real.sin (x (i - 2) - x i) + Real.sin (x (i - 1) - x i) +
        Real.sin (x (i + 1) - x i) + Real.sin (x (i + 2) - x i) := by
  have hsum : kuramotoG6 x i =
      ∑ j ∈ (gnSimpleGraph 6).neighborFinset i, Real.sin (x j - x i) := by
    rw [kuramotoG6_apply, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  have hall : ∀ k : Fin 6,
      (k - 2 ≠ k - 1 ∧ k - 2 ≠ k + 1 ∧ k - 2 ≠ k + 2) ∧
        (k - 1 ≠ k + 1 ∧ k - 1 ≠ k + 2) ∧ k + 1 ≠ k + 2 := by decide
  have hne := hall i
  rw [hsum, gnSimpleGraph_neighborFinset (by omega : 5 ≤ 6) i]
  simp only [Finset.mem_insert, Finset.mem_singleton, hne.1.1, hne.1.2.1, hne.1.2.2,
    hne.2.1.1, hne.2.1.2, hne.2.2, or_self, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton]; ring

/-- Equivalence of `kuramotoG6` with the full 5-term offset sum `j = -2, -1, 0, 1, 2` of
eq. `(5.3)` (`sin (x_i - x_i) = 0`). -/
theorem kuramotoG6_apply_eq_five_term_sum (x : Fin 6 → ℝ) (i : Fin 6) :
    kuramotoG6 x i =
      Real.sin (x (i + 2) - x i) + Real.sin (x (i + 1) - x i) + Real.sin (x i - x i) +
        Real.sin (x (i - 1) - x i) + Real.sin (x (i - 2) - x i) := by
  rw [kuramotoG6_apply_eq_sum_offsets, sub_self, Real.sin_zero]; ring

/-- Edge-weight function `w_{ij}(x) = cos(x_j - x_i)` on edges of `G_6` for the Kuramoto Jacobian
signed graph Laplacian. -/
noncomputable def kuramotoG6Weight (x : Fin 6 → ℝ) (i j : Fin 6) : ℝ :=
  if (gnSimpleGraph 6).Adj i j then Real.cos (x j - x i) else 0

theorem kuramotoG6Weight_def :
    kuramotoG6Weight = fun (x : Fin 6 → ℝ) (i j : Fin 6) ↦
      if (gnSimpleGraph 6).Adj i j then Real.cos (x j - x i) else 0 := rfl

@[simp, grind =]
theorem kuramotoG6Weight_apply (x : Fin 6 → ℝ) (i j : Fin 6) :
    kuramotoG6Weight x i j =
      if (gnSimpleGraph 6).Adj i j then Real.cos (x j - x i) else 0 := rfl

/-- The Kuramoto Jacobian weight matrix `kuramotoG6Weight x` is symmetric for every `x`. -/
theorem kuramotoG6Weight_symm (x : Fin 6 → ℝ) (i j : Fin 6) :
    kuramotoG6Weight x i j = kuramotoG6Weight x j i := by
  by_cases h : (gnSimpleGraph 6).Adj i j
  · simp only [kuramotoG6Weight_apply, h, h.symm, ↓reduceIte, ← Real.cos_neg (x i - x j), neg_sub]
  · have h' : ¬ (gnSimpleGraph 6).Adj j i := fun hji ↦ h hji.symm
    simp only [kuramotoG6Weight_apply, h, h', ↓reduceIte]

/-- `kuramotoG6` is smooth (`C^∞`). -/
theorem contDiff_kuramotoG6 : ContDiff ℝ ∞ kuramotoG6 := by
  refine contDiff_pi.mpr fun i ↦ ContDiff.sum fun j _ ↦ ?_
  by_cases h : (gnSimpleGraph 6).Adj j i
  · simp only [h, ↓reduceIte]
    exact Real.contDiff_sin.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).contDiff)
  · simp only [h, ↓reduceIte]; exact contDiff_const

/-- `kuramotoG6` is everywhere differentiable over `ℝ`. -/
theorem differentiable_kuramotoG6 : Differentiable ℝ kuramotoG6 :=
  contDiff_kuramotoG6.differentiable (by simp)

private lemma hasFDerivAt_kuramotoG6_term (x : Fin 6 → ℝ) (i j : Fin 6) :
    HasFDerivAt
      (fun y : Fin 6 → ℝ ↦ if (gnSimpleGraph 6).Adj j i then Real.sin (y j - y i) else 0)
      (if (gnSimpleGraph 6).Adj j i then
        Real.cos (x j - x i) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i)
      else 0) x := by
  by_cases h : (gnSimpleGraph 6).Adj j i
  · simp only [h, ↓reduceIte]
    exact (Real.hasDerivAt_sin (x j - x i)).comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).hasFDerivAt
  · simp only [h, ↓reduceIte]; exact hasFDerivAt_const 0 x

/-- At every phase configuration `x : Fin 6 → ℝ`, `jacobianMatrix kuramotoG6 x` is the
Jacobian-convention signed graph Laplacian `Matrix.signedGraphLaplacian (kuramotoG6Weight x)`. -/
theorem jacobianMatrix_kuramotoG6 (x : Fin 6 → ℝ) :
    jacobianMatrix kuramotoG6 x = Matrix.signedGraphLaplacian (kuramotoG6Weight x) := by
  ext i k
  have hfd : HasFDerivAt (fun y : Fin 6 → ℝ ↦ kuramotoG6 y i)
      (∑ j : Fin 6, if (gnSimpleGraph 6).Adj j i then
        Real.cos (x j - x i) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) j -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i)
      else 0) x := by
    simpa only [kuramotoG6_apply] using
      HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hasFDerivAt_kuramotoG6_term x i j
  rw [jacobianMatrix_apply, hfd.fderiv, FunLike.coe_sum, Finset.sum_apply]
  by_cases hik : i = k
  · subst hik
    rw [Matrix.signedGraphLaplacian_apply_diag, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : (if (gnSimpleGraph 6).Adj i i then Real.cos (x i - x i) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i) else 0)
        (Pi.single i 1) = 0 := by simp
    rw [hdiag, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    by_cases hadj : (gnSimpleGraph 6).Adj j i
    · simp only [kuramotoG6Weight_apply, hadj, hadj.symm, ↓reduceIte,
        FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
        ContinuousLinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_of_ne hji,
        smul_eq_mul, zero_sub, mul_neg, mul_one]
    · have hij : ¬ (gnSimpleGraph 6).Adj i j := fun h ↦ hadj h.symm
      simp only [kuramotoG6Weight_apply, hadj, hij, ↓reduceIte, zero_apply, neg_zero]
  · rw [Matrix.signedGraphLaplacian_apply_ne _ hik,
      Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    · by_cases hadj : (gnSimpleGraph 6).Adj k i
      · simp only [kuramotoG6Weight_apply, hadj, hadj.symm, ↓reduceIte,
          FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
          ContinuousLinearMap.proj_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hik, smul_eq_mul, sub_zero, mul_one]
      · have hik_adj : ¬ (gnSimpleGraph 6).Adj i k := fun h ↦ hadj h.symm
        simp only [kuramotoG6Weight_apply, hadj, hik_adj, ↓reduceIte, zero_apply]
    · by_cases hadj : (gnSimpleGraph 6).Adj j i
      · simp only [hadj, ↓reduceIte, FunLike.coe_smul, FunLike.coe_sub,
          Pi.smul_apply, Pi.sub_apply, ContinuousLinearMap.proj_apply,
          Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hik, sub_self, smul_zero]
      · simp only [hadj, ↓reduceIte, zero_apply]

/-- `kuramotoG6` is a `G_6`-admissible vector field. -/
theorem isAdmissible_kuramotoG6 : (gnNetwork 6).IsAdmissible kuramotoG6 := by
  classical
  refine ⟨fun c x y hc hin ↦ ?_, fun c d β x y hcd hin ↦ ?_⟩
  · simp only [kuramotoG6_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (gnSimpleGraph 6).Adj j c
    · simp only [hj, ↓reduceIte, hin ⟨⟨(j, c), hj⟩, rfl⟩, hc]
    · simp only [hj, ↓reduceIte]
  · have hsum (u : Fin 6) (z : Fin 6 → ℝ) :
        kuramotoG6 z u = ∑ e : (gnNetwork 6).InputSet u, Real.sin (z e.1.1.1 - z u) := by
      rw [kuramotoG6_apply, ← Finset.sum_filter,
        ← Finset.sum_coe_sort (Finset.univ.filter fun j ↦ (gnSimpleGraph 6).Adj j u)
          (fun j ↦ Real.sin (z j - z u))]
      let heq : (gnNetwork 6).InputSet u ≃
          ↑(Finset.univ.filter fun j : Fin 6 ↦ (gnSimpleGraph 6).Adj j u) :=
        ((gnNetwork 6).inputSetEquiv u).trans
          { toFun := fun j ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
            invFun := fun j ↦ ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      exact (Fintype.sum_equiv heq (fun e ↦ Real.sin (z e.1.1.1 - z u))
        (fun j ↦ Real.sin (z j.1 - z u)) fun e ↦ by
          dsimp only [heq]; simp).symm
    rw [hsum c x, hsum d y]
    exact Fintype.sum_equiv β.toEquiv _ _ fun e ↦ by rw [hin e, hcd]

/-- `kuramotoG6` is a Laplacian mapping (`kuramotoG6 ∈ LS(ℝ^6)`). -/
theorem isLaplacianMap_kuramotoG6 : IsLaplacianMap kuramotoG6 := by
  refine ⟨contDiff_kuramotoG6.of_le (by norm_num), fun x ↦ ?_⟩
  rw [jacobianMatrix_kuramotoG6]
  exact Matrix.isLaplacian_signedGraphLaplacian (kuramotoG6Weight_symm x)

/-- `(gnNetwork 6, kuramotoG6)` is a Laplacian network. -/
theorem isLaplacianNetwork_kuramotoG6 : (gnNetwork 6).IsLaplacianNetwork kuramotoG6 :=
  ⟨isBidirected_gnNetwork 6, isAdmissible_kuramotoG6, isLaplacianMap_kuramotoG6⟩

/-- Every total-synchrony point `fun _ ↦ t` is an equilibrium of `kuramotoG6`. -/
@[simp]
theorem kuramotoG6_const (t : ℝ) : kuramotoG6 (fun _ ↦ t) = 0 := by
  ext i; simp [kuramotoG6_apply]

/-- Explicit Jacobian of `kuramotoG6` at any total-synchrony point `fun _ ↦ t`:
`Jf(t, ..., t) = -4 I + A_{G_6}` (Section 3.1, line 265). -/
theorem jacobianMatrix_kuramotoG6_const (t : ℝ) :
    jacobianMatrix kuramotoG6 (fun _ ↦ t) =
      (-4 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) + (1 : ℝ) • (gnNetwork 6).totalAdjMatrix := by
  ext i j
  rw [jacobianMatrix_kuramotoG6, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.signedGraphLaplacian_apply_diag, Matrix.one_apply_eq,
      CoupledCellNetwork.totalAdjMatrix_diag, mul_one, mul_zero, add_zero]
    have hdeg : ∑ k ∈ Finset.univ.erase i, kuramotoG6Weight (fun _ ↦ t) i k = 4 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      have hcard : ∀ u : Fin 6,
          (∑ k : Fin 6, if (gnSimpleGraph 6).Adj u k then (1 : ℝ) else 0) = 4 := fun u ↦ by
        have hc : (Finset.univ.filter fun k : Fin 6 ↦ (gnSimpleGraph 6).Adj u k).card = 4 := by
          revert u; decide
        rw [← Finset.sum_filter, Finset.sum_const, hc]; norm_num
      have hterm : ∀ k : Fin 6, kuramotoG6Weight (fun _ ↦ t) i k =
          if (gnSimpleGraph 6).Adj i k then (1 : ℝ) else 0 := fun k ↦ by
        simp only [kuramotoG6Weight_apply, sub_self, Real.cos_zero]
      simp only [hterm, hcard i, SimpleGraph.irrefl, ↓reduceIte, sub_zero]
    rw [hdeg]
  · rw [Matrix.signedGraphLaplacian_apply_ne _ hij, Matrix.one_apply_ne hij, mul_zero, zero_add]
    by_cases hadj : (gnSimpleGraph 6).Adj i j
    · have hedge : (gnNetwork 6).edge j i := hadj.symm
      rw [kuramotoG6Weight_apply, ite_eq_left_iff.mpr fun h ↦ (h hadj).elim, sub_self,
        Real.cos_zero, CoupledCellNetwork.totalAdjMatrix_apply_of_edge _ hedge, one_mul]
    · have hji : ¬ (gnNetwork 6).edge j i := fun h ↦ hadj h.symm
      rw [kuramotoG6Weight_apply, ite_eq_right_iff.mpr fun h ↦ (hadj h).elim,
        CoupledCellNetwork.totalAdjMatrix_apply_of_not_edge _ hji, mul_zero]

/-- For `kuramotoG6` on `G_6`, the total-synchrony coupling derivative `β(ν)` equals `1` at every
`t : ℝ` (line 265). -/
theorem syncCouplingDeriv_kuramotoG6 (t : ℝ) :
    (gnNetwork 6).syncCouplingDeriv kuramotoG6 t = 1 := by
  have hedge : (gnNetwork 6).edge 1 0 := by
    rw [gnNetwork_def, CoupledCellNetwork.ofSimpleGraph_edge]; decide
  have h := CoupledCellNetwork.jacobianMatrix_const_apply_of_edge
    (isRegular_gnNetwork (by omega : 5 ≤ 6)) isAdmissible_kuramotoG6
    (differentiableAt_pi.mp (differentiable_kuramotoG6 (fun _ ↦ t))) hedge
  rw [jacobianMatrix_kuramotoG6_const] at h
  simpa [CoupledCellNetwork.totalAdjMatrix_apply_of_edge _ hedge] using h.symm

/-- Every `kuramotoG6`-invariant polydiagonal subspace on `G_6` is the fixed-point subspace of a
subgroup of `Aut(G_6)` (combining Proposition 3.3, line 265, and Proposition 3.6, line 642). -/
theorem exists_autSubgroup_fixedPointSet_of_mapsTo_kuramotoG6 {R : Setoid (Fin 6)}
    (hinv : Set.MapsTo kuramotoG6 (CoupledCellNetwork.polydiagonal R ℝ)
      (CoupledCellNetwork.polydiagonal R ℝ)) :
    ∃ H : Subgroup (Equiv.Perm (Fin 6)),
      H ≤ (gnNetwork 6).autSubgroup ∧
        CoupledCellNetwork.polydiagonal R ℝ = CoupledCellNetwork.fixedPointSet H ℝ := by
  have hbal : (gnNetwork 6).IsBalanced R :=
    (CoupledCellNetwork.isSynchronySubspace_of_mapsTo_of_syncCouplingDeriv_ne_zero
      (isRegular_gnNetwork (by omega : 5 ≤ 6)) isAdmissible_kuramotoG6 hinv
      (Or.inr ⟨0, differentiable_kuramotoG6 _, by rw [syncCouplingDeriv_kuramotoG6]; norm_num⟩)).1
  have hnex := not_isExotic_gnNetwork (n := 6) (Or.inl ⟨by omega, by omega⟩) R
  rw [CoupledCellNetwork.isExotic_iff, not_and, Classical.not_not] at hnex
  obtain ⟨H, hH, hR⟩ := hnex hbal
  refine ⟨H, fun γ hγ ↦ hH γ hγ, ?_⟩
  rw [hR, CoupledCellNetwork.polydiagonal_orbitSetoid_eq_fixedPointSet]

end KuramotoVectorField

/-! ### 2. Octahedral Symmetry Group $\mathrm{Aut}(G_6)$ and Diagram `(5.4)` Lattice -/

section SymmetryGroupAndLattice

private def g6AutParam (p : Fin 6 × Bool × Bool × Bool) : Equiv.Perm (Fin 6) :=
  rotPerm p.1 * (if p.2.1 then reflPerm 0 else 1) *
    (if p.2.2.1 then Equiv.swap 1 4 else 1) * (if p.2.2.2 then Equiv.swap 2 5 else 1)

private def g6AutUnparam (γ : Equiv.Perm (Fin 6)) : Fin 6 × Bool × Bool × Bool :=
  let s := γ 0; let γ₁ := rotPerm (-s) * γ; let bRefl := decide (γ₁ 1 = 2 ∨ γ₁ 1 = 5)
  let γ₂ := if bRefl then reflPerm 0 * γ₁ else γ₁; let b14 := decide (γ₂ 1 = 4)
  let γ₃ := if b14 then Equiv.swap 1 4 * γ₂ else γ₂
  (s, bRefl, b14, decide (γ₃ 2 = 5))

private lemma g6AutParam_isAut (p : Fin 6 × Bool × Bool × Bool) :
    (gnNetwork 6).IsAut (g6AutParam p) := by
  rw [isAut_gnNetwork_six_iff]; revert p; decide

private lemma g6AutUnparam_left_inv (p : Fin 6 × Bool × Bool × Bool) :
    g6AutUnparam (g6AutParam p) = p := by revert p; decide

private lemma eq_one_or_swap25_of_fix01 {σ : Equiv.Perm (Fin 6)}
    (hcomm : ∀ x : Fin 6, σ (x + 3) = σ x + 3) (h0 : σ 0 = 0) (h1 : σ 1 = 1) :
    σ = 1 ∨ σ = Equiv.swap 2 5 := by
  have h3 : σ 3 = 3 := by simpa [h0] using hcomm 0
  have h4 : σ 4 = 4 := by simpa [h1] using hcomm 1
  have hne : ∀ a, σ a = a → a ≠ 2 → σ 2 ≠ a := fun a ha h2a h ↦
    h2a (σ.injective (h.trans ha.symm)).symm
  have hfin : ∀ w : Fin 6, w ≠ 0 → w ≠ 1 → w ≠ 3 → w ≠ 4 → w = 2 ∨ w = 5 := by decide
  rcases hfin (σ 2) (hne 0 h0 (by decide)) (hne 1 h1 (by decide))
      (hne 3 h3 (by decide)) (hne 4 h4 (by decide)) with h2 | h2
  · left; have h5 : σ 5 = 5 := by simpa [h2] using hcomm 2
    exact Equiv.ext fun x ↦ by fin_cases x <;> simp [h0, h1, h2, h3, h4, h5]
  · right; have h5 : σ 5 = 2 := by simpa [h2] using hcomm 2
    exact Equiv.ext fun x ↦ by
      fin_cases x <;> first | exact h0.trans (by decide) | exact h1.trans (by decide) |
        exact h2.trans (by decide) | exact h3.trans (by decide) |
        exact h4.trans (by decide) | exact h5.trans (by decide)

private lemma g6AutParam_right_inv {γ : Equiv.Perm (Fin 6)} (hγ : (gnNetwork 6).IsAut γ) :
    g6AutParam (g6AutUnparam γ) = γ := by
  let s := γ 0; let γ₁ := rotPerm (-s) * γ; let bRefl := decide (γ₁ 1 = 2 ∨ γ₁ 1 = 5)
  let γ₂ := if bRefl then reflPerm 0 * γ₁ else γ₁; let b14 := decide (γ₂ 1 = 4)
  let γ₃ := if b14 then Equiv.swap 1 4 * γ₂ else γ₂; let b25 := decide (γ₃ 2 = 5)
  have hγ₁_aut : (gnNetwork 6).IsAut γ₁ := (isAut_gnNetwork_rotPerm (-s)).mul hγ
  have hγ₁_0 : γ₁ 0 = 0 := by simp [γ₁, s]
  have hγ₁_3 : γ₁ 3 = 3 := by simpa [hγ₁_0] using (isAut_gnNetwork_six_iff γ₁).mp hγ₁_aut 0
  have hγ₂_aut : (gnNetwork 6).IsAut γ₂ := by
    dsimp only [γ₂]; split_ifs; exacts [(isAut_gnNetwork_reflPerm 0).mul hγ₁_aut, hγ₁_aut]
  have hγ₂_0 : γ₂ 0 = 0 := by dsimp only [γ₂]; split_ifs <;> simp [hγ₁_0]
  have hγ₂_1 : γ₂ 1 = 1 ∨ γ₂ 1 = 4 := by
    have h10 : γ₁ 1 ≠ 0 :=
      fun h ↦ (by decide : (1 : Fin 6) ≠ 0) (γ₁.injective (h.trans hγ₁_0.symm))
    have h13 : γ₁ 1 ≠ 3 :=
      fun h ↦ (by decide : (1 : Fin 6) ≠ 3) (γ₁.injective (h.trans hγ₁_3.symm))
    by_cases h25 : γ₁ 1 = 2 ∨ γ₁ 1 = 5
    · have hb : bRefl = true := decide_eq_true h25
      dsimp only [γ₂]; rw [hb]; simp only [↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply,
        reflPerm_apply]
      rcases h25 with h2 | h5
      · right; rw [h2]; decide
      · left; rw [h5]; decide
    · have hb : bRefl = false := decide_eq_false h25
      dsimp only [γ₂]; rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hfin : ∀ u : Fin 6, u ≠ 0 → u ≠ 3 → ¬ (u = 2 ∨ u = 5) → u = 1 ∨ u = 4 := by decide
      exact hfin (γ₁ 1) h10 h13 h25
  have hs14_aut : (gnNetwork 6).IsAut (Equiv.swap 1 4) :=
    (isAut_gnNetwork_six_iff _).mpr (by decide)
  have hγ₃_aut : (gnNetwork 6).IsAut γ₃ := by
    dsimp only [γ₃]; split_ifs; exacts [hs14_aut.mul hγ₂_aut, hγ₂_aut]
  have hγ₃_0 : γ₃ 0 = 0 := by
    dsimp only [γ₃]; split_ifs
    · change (Equiv.swap 1 4) (γ₂ 0) = 0; rw [hγ₂_0]; decide
    · exact hγ₂_0
  have hγ₃_1 : γ₃ 1 = 1 := by
    rcases hγ₂_1 with h1 | h4
    · simp [γ₃, show b14 = false by simp [b14, h1], h1]
    · simp [γ₃, show b14 = true by simp [b14, h4], h4]
  have hγ₃_eq : γ₃ = if b25 then Equiv.swap 2 5 else 1 := by
    rcases eq_one_or_swap25_of_fix01
        ((isAut_gnNetwork_six_iff γ₃).mp hγ₃_aut) hγ₃_0 hγ₃_1 with h3 | h3
    · simp [show b25 = false by simp [b25, h3], h3]
    · have hb : b25 = true := by simp [b25, h3]
      simp [hb, h3]
  have hγ₂_eq : γ₂ = (if b14 then Equiv.swap 1 4 else 1) * γ₃ := by
    dsimp only [γ₃]; cases b14 <;> simp [← mul_assoc]
  have hγ₁_eq : γ₁ = (if bRefl then reflPerm 0 else 1) * γ₂ := by
    dsimp only [γ₂]; cases bRefl
    · simp
    · simp only [↓reduceIte, ← mul_assoc]
      rw [show reflPerm (0 : Fin 6) * reflPerm 0 = 1 by decide, one_mul]
  change g6AutParam (s, bRefl, b14, b25) = γ
  rw [g6AutParam, show γ = rotPerm s * γ₁ by simp [γ₁, ← mul_assoc, rotPerm_mul],
    hγ₁_eq, hγ₂_eq, hγ₃_eq]; simp only [mul_assoc]

/-- The symmetry group `Aut(G_6)` (`(gnNetwork 6).autSubgroup`) has order `48`
(octahedral group). -/
theorem card_autSubgroup_gnNetwork_six : Nat.card (gnNetwork 6).autSubgroup = 48 := by
  let e : (Fin 6 × Bool × Bool × Bool) ≃ (gnNetwork 6).autSubgroup :=
    ⟨fun p ↦ ⟨g6AutParam p, g6AutParam_isAut p⟩, fun γ ↦ g6AutUnparam γ.1,
      g6AutUnparam_left_inv, fun ⟨_, hγ⟩ ↦ Subtype.ext (g6AutParam_right_inv hγ)⟩
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]; decide

private lemma swap25_eq_conj :
    (Equiv.swap 2 5 : Equiv.Perm (Fin 6)) =
      rotPerm 1 * Equiv.swap 1 4 * (rotPerm 1)⁻¹ := by decide

/-- `Aut(G_6)` is generated by `D_6` (`rotPerm 1`, `reflPerm 0`) together with the antipodal
transpositions `(0 3)` and `(1 4)` (matching `Aut(G_6) = ⟨D_6, (14), (25)⟩`, line 643). -/
theorem autSubgroup_gnNetwork_six_eq_closure :
    (gnNetwork 6).autSubgroup =
      Subgroup.closure {rotPerm 1, reflPerm 0, Equiv.swap 0 3, Equiv.swap 1 4} := by
  let S : Set (Equiv.Perm (Fin 6)) := {rotPerm 1, reflPerm 0, Equiv.swap 0 3, Equiv.swap 1 4}
  let K : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure S
  have hrefl0_mem : reflPerm (0 : Fin 6) ∈ K :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hrot1_mem : rotPerm (1 : Fin 6) ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have hswap14_mem : (Equiv.swap 1 4 : Equiv.Perm (Fin 6)) ∈ K :=
    Subgroup.subset_closure
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · intro γ hγ
    have hrot_mem : ∀ s : Fin 6, rotPerm s ∈ K := fun s ↦ by
      have hD : dihedralSubgroup 6 ≤ K := by
        rw [dihedralSubgroup_eq_closure]
        refine (Subgroup.closure_le K).mpr fun x hx ↦ ?_
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact hrot1_mem
        · rw [Set.mem_singleton_iff.mp hx]; exact hrefl0_mem
      exact hD (Or.inl ⟨s, rfl⟩)
    have hswap25_mem : (Equiv.swap 2 5 : Equiv.Perm (Fin 6)) ∈ K := by
      rw [swap25_eq_conj]
      exact K.mul_mem (K.mul_mem (hrot_mem 1) hswap14_mem) (K.inv_mem (hrot_mem 1))
    rw [← g6AutParam_right_inv hγ, g6AutParam]
    refine K.mul_mem (K.mul_mem (K.mul_mem (hrot_mem _) ?_) ?_) ?_ <;>
      split_ifs <;>
        first | exact hrefl0_mem | exact hswap14_mem | exact hswap25_mem | exact K.one_mem
  · intro γ hγ; change γ ∈ S at hγ
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
    rcases hγ with rfl | rfl | rfl | rfl <;> exact (isAut_gnNetwork_six_iff _).mpr (by decide)

/-- Generator `(0 3)` (`(14)` in 1-indexed cell labels) of Pattern 1. -/
def patternGen1 : Equiv.Perm (Fin 6) := Equiv.swap 0 3
/-- Generator `c[0, 1, 3, 4]` (`(1245)` in 1-indexed cell labels) of Pattern 2. -/
def patternGen2 : Equiv.Perm (Fin 6) := c[0, 1, 3, 4]
/-- Generator `(0 1)(3 4)` (`(12)(45)` in 1-indexed cell labels) of Pattern 3. -/
def patternGen3 : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 3 4
/-- Generator `(0 3)(1 4)` (`(14)(25)` in 1-indexed cell labels) of Pattern 4. -/
def patternGen4 : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 4
/-- Generator `c[0, 1, 3, 4] * (2 5)` (`(1245)(36)` in 1-indexed cell labels) of Pattern 5. -/
def patternGen5 : Equiv.Perm (Fin 6) := c[0, 1, 3, 4] * Equiv.swap 2 5
/-- Generator `c[0, 1, 2] * c[3, 4, 5]` (`(123)(456)` in 1-indexed cell labels) of Pattern 6. -/
def patternGen6 : Equiv.Perm (Fin 6) := c[0, 1, 2] * c[3, 4, 5]
/-- Generator `(0 1)(2 5)(3 4)` (`(12)(36)(45)` in 1-indexed cell labels) of Pattern 7. -/
def patternGen7 : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 5 * Equiv.swap 3 4
/-- Generator `(0 3)(1 4)(2 5)` (`(14)(25)(36)` in 1-indexed cell labels) of Pattern 8. -/
def patternGen8 : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5

/-- Cyclic subgroup `⟨(0 3)⟩` for Pattern 1 of Diagram `(5.4)`. -/
def patternSubgroup1 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {patternGen1}
/-- Cyclic subgroup `⟨c[0, 1, 3, 4]⟩` for Pattern 2 of Diagram `(5.4)`. -/
def patternSubgroup2 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {patternGen2}
/-- Cyclic subgroup `⟨(0 1)(3 4)⟩` for Pattern 3 of Diagram `(5.4)`. -/
def patternSubgroup3 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {patternGen3}
/-- Cyclic subgroup `⟨(0 3)(1 4)⟩` for Pattern 4 of Diagram `(5.4)`. -/
def patternSubgroup4 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {patternGen4}
/-- Cyclic subgroup `⟨c[0, 1, 3, 4] * (2 5)⟩` for Pattern 5 of Diagram `(5.4)`. -/
def patternSubgroup5 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {patternGen5}
/-- Cyclic subgroup `⟨c[0, 1, 2] * c[3, 4, 5]⟩` for Pattern 6 of Diagram `(5.4)`. -/
def patternSubgroup6 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {patternGen6}
/-- Cyclic subgroup `⟨(0 1)(2 5)(3 4)⟩` for Pattern 7 of Diagram `(5.4)`. -/
def patternSubgroup7 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {patternGen7}
/-- Cyclic subgroup `⟨(0 3)(1 4)(2 5)⟩` for Pattern 8 of Diagram `(5.4)`. -/
def patternSubgroup8 : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure {patternGen8}

/-- Every generator `patternGen1`..`patternGen8` belongs to `Aut(G_6)`. -/
theorem patternGen_mem_autSubgroup :
    patternGen1 ∈ (gnNetwork 6).autSubgroup ∧ patternGen2 ∈ (gnNetwork 6).autSubgroup ∧
    patternGen3 ∈ (gnNetwork 6).autSubgroup ∧ patternGen4 ∈ (gnNetwork 6).autSubgroup ∧
    patternGen5 ∈ (gnNetwork 6).autSubgroup ∧ patternGen6 ∈ (gnNetwork 6).autSubgroup ∧
    patternGen7 ∈ (gnNetwork 6).autSubgroup ∧ patternGen8 ∈ (gnNetwork 6).autSubgroup := by
  simp only [CoupledCellNetwork.mem_autSubgroup_iff, isAut_gnNetwork_six_iff]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Every subgroup `patternSubgroup1`..`patternSubgroup8` is a subgroup of `Aut(G_6)`. -/
theorem patternSubgroup_le_autSubgroup :
    patternSubgroup1 ≤ (gnNetwork 6).autSubgroup ∧ patternSubgroup2 ≤ (gnNetwork 6).autSubgroup ∧
    patternSubgroup3 ≤ (gnNetwork 6).autSubgroup ∧ patternSubgroup4 ≤ (gnNetwork 6).autSubgroup ∧
    patternSubgroup5 ≤ (gnNetwork 6).autSubgroup ∧ patternSubgroup6 ≤ (gnNetwork 6).autSubgroup ∧
    patternSubgroup7 ≤ (gnNetwork 6).autSubgroup ∧
    patternSubgroup8 ≤ (gnNetwork 6).autSubgroup := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := patternGen_mem_autSubgroup
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr ‹_›)

/-- Membership in `Fix⟨g⟩` reduces to invariance under the single generator `g`. -/
theorem mem_fixedPointSet_closure_singleton_iff {C : Type*} (g : Equiv.Perm C) {P : Type*}
    (x : C → P) :
    x ∈ CoupledCellNetwork.fixedPointSet (Subgroup.closure {g}) P ↔ ∀ c : C, x (g c) = x c := by
  refine ⟨fun hx c ↦ hx g (Subgroup.subset_closure (Set.mem_singleton g)) c, fun hx ↦ ?_⟩
  let S : Subgroup (Equiv.Perm C) :=
    { carrier := {γ | ∀ c, x (γ c) = x c}
      one_mem' := fun _ ↦ rfl
      mul_mem' := fun h₁ h₂ c ↦ (h₁ (‹Equiv.Perm C› c)).trans (h₂ c)
      inv_mem' := fun {γ} h c ↦ by simpa using (h (γ⁻¹ c)).symm }
  exact fun γ hγ c ↦ ((Subgroup.closure_le S).mpr (Set.singleton_subset_iff.mpr hx)) hγ c

private lemma fixedPointSet_closure_singleton_subset_of_pow {g₁ g₂ : Equiv.Perm (Fin 6)}
    (horb : ∀ c : Fin 6, ∃ k : Fin 6, (g₁ ^ k.val) c = g₂ c) (P : Type*) :
    CoupledCellNetwork.fixedPointSet (Subgroup.closure {g₁}) P ⊆
      CoupledCellNetwork.fixedPointSet (Subgroup.closure {g₂}) P := by
  intro x hx; rw [mem_fixedPointSet_closure_singleton_iff] at hx ⊢
  have hpow : ∀ (n : ℕ) (c : Fin 6), x ((g₁ ^ n) c) = x c := by
    intro n; induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [pow_succ', Equiv.Perm.mul_apply, hx, ih]
  intro c; obtain ⟨k, hk⟩ := horb c; rw [← hk, hpow]

/-- Diagram `(5.4)` inclusion: `Fix(Pattern 8) ⊆ Fix(Pattern 4)`. -/
theorem fixedPointSet_pattern8_subset_pattern4 (P : Type*) :
    CoupledCellNetwork.fixedPointSet patternSubgroup8 P ⊆
      CoupledCellNetwork.fixedPointSet patternSubgroup4 P :=
  fixedPointSet_closure_singleton_subset_of_pow (by decide) P

/-- Diagram `(5.4)` inclusion: `Fix(Pattern 4) ⊆ Fix(Pattern 1)`. -/
theorem fixedPointSet_pattern4_subset_pattern1 (P : Type*) :
    CoupledCellNetwork.fixedPointSet patternSubgroup4 P ⊆
      CoupledCellNetwork.fixedPointSet patternSubgroup1 P :=
  fixedPointSet_closure_singleton_subset_of_pow (by decide) P

/-- Diagram `(5.4)` inclusion: `Fix(Pattern 5) ⊆ Fix(Pattern 2)`. -/
theorem fixedPointSet_pattern5_subset_pattern2 (P : Type*) :
    CoupledCellNetwork.fixedPointSet patternSubgroup5 P ⊆
      CoupledCellNetwork.fixedPointSet patternSubgroup2 P :=
  fixedPointSet_closure_singleton_subset_of_pow (by decide) P

/-- Diagram `(5.4)` inclusion: `Fix(Pattern 5) ⊆ Fix(Pattern 8)`. -/
theorem fixedPointSet_pattern5_subset_pattern8 (P : Type*) :
    CoupledCellNetwork.fixedPointSet patternSubgroup5 P ⊆
      CoupledCellNetwork.fixedPointSet patternSubgroup8 P :=
  fixedPointSet_closure_singleton_subset_of_pow (by decide) P

/-- Diagram `(5.4)` inclusion: `Fix(Pattern 5) ⊆ Fix(Pattern 7)`. -/
theorem fixedPointSet_pattern5_subset_pattern7 (P : Type*) :
    CoupledCellNetwork.fixedPointSet patternSubgroup5 P ⊆
      CoupledCellNetwork.fixedPointSet patternSubgroup7 P :=
  fixedPointSet_closure_singleton_subset_of_pow (by decide) P

/-- Diagram `(5.4)` inclusion: `Fix(Pattern 2) ⊆ Fix(Pattern 1)`. -/
theorem fixedPointSet_pattern2_subset_pattern1 (P : Type*) :
    CoupledCellNetwork.fixedPointSet patternSubgroup2 P ⊆
      CoupledCellNetwork.fixedPointSet patternSubgroup1 P :=
  fixedPointSet_closure_singleton_subset_of_pow (by decide) P

/-- Diagram `(5.4)` inclusion: `Fix(Pattern 2) ⊆ Fix(Pattern 4)`. -/
theorem fixedPointSet_pattern2_subset_pattern4 (P : Type*) :
    CoupledCellNetwork.fixedPointSet patternSubgroup2 P ⊆
      CoupledCellNetwork.fixedPointSet patternSubgroup4 P :=
  fixedPointSet_closure_singleton_subset_of_pow (by decide) P

/-- Diagram `(5.4)` inclusion: `Fix(Pattern 2) ⊆ Fix(Pattern 3)`. -/
theorem fixedPointSet_pattern2_subset_pattern3 (P : Type*) :
    CoupledCellNetwork.fixedPointSet patternSubgroup2 P ⊆
      CoupledCellNetwork.fixedPointSet patternSubgroup3 P :=
  fixedPointSet_closure_singleton_subset_of_pow (by decide) P

/-- Diagram `(5.4)` inclusion: `Fix(Pattern 7) ⊆ Fix(Pattern 3)`. -/
theorem fixedPointSet_pattern7_subset_pattern3 (P : Type*) :
    CoupledCellNetwork.fixedPointSet patternSubgroup7 P ⊆
      CoupledCellNetwork.fixedPointSet patternSubgroup3 P :=
  fixedPointSet_closure_singleton_subset_of_pow (by decide) P

/-- Diagram `(5.4)` inclusion: `Fix(Pattern 6) ⊆ Fix(Pattern 3)`. -/
theorem fixedPointSet_pattern6_subset_pattern3 (P : Type*) :
    CoupledCellNetwork.fixedPointSet patternSubgroup6 P ⊆
      CoupledCellNetwork.fixedPointSet patternSubgroup3 P :=
  fixedPointSet_closure_singleton_subset_of_pow (by decide) P

end SymmetryGroupAndLattice

/-! ### 3. Critical Points on $\mathrm{Fix}\langle(14)\rangle$ and
$\mathrm{Fix}\langle(12)(45)\rangle$ -/

section CriticalPointClassification

/-- Coordinatewise congruence modulo `2π` on `Fin 6 → ℝ`. -/
def ModTwoPiEq (x y : Fin 6 → ℝ) : Prop :=
  ∀ i : Fin 6, ∃ k : ℤ, x i - y i = k * (2 * Real.pi)

theorem modTwoPiEq_def (x y : Fin 6 → ℝ) :
    ModTwoPiEq x y ↔ ∀ i : Fin 6, ∃ k : ℤ, x i - y i = k * (2 * Real.pi) := Iff.rfl

@[simp, grind =]
theorem modTwoPiEq_iff (x y : Fin 6 → ℝ) :
    ModTwoPiEq x y ↔ ∀ i : Fin 6, ∃ k : ℤ, x i - y i = k * (2 * Real.pi) := Iff.rfl

theorem modTwoPiEq_refl (x : Fin 6 → ℝ) : ModTwoPiEq x x := fun _ ↦ ⟨0, by simp⟩

theorem modTwoPiEq_symm {x y : Fin 6 → ℝ} (h : ModTwoPiEq x y) : ModTwoPiEq y x := fun i ↦ by
  obtain ⟨k, hk⟩ := h i; exact ⟨-k, by push_cast; linarith⟩

theorem modTwoPiEq_trans {x y z : Fin 6 → ℝ} (hxy : ModTwoPiEq x y) (hyz : ModTwoPiEq y z) :
    ModTwoPiEq x z := fun i ↦ by
  obtain ⟨k₁, hk₁⟩ := hxy i; obtain ⟨k₂, hk₂⟩ := hyz i; exact ⟨k₁ + k₂, by push_cast; linarith⟩

private lemma sin_eq_sin_of_sub_eq_int_mul_two_pi {a b : ℝ}
    (h : ∃ k : ℤ, a - b = k * (2 * Real.pi)) : Real.sin a = Real.sin b := by
  obtain ⟨k, hk⟩ := h
  rw [show a = b + k * (2 * Real.pi) by linarith, Real.sin_add_int_mul_two_pi]

private lemma cos_eq_cos_of_sub_eq_int_mul_two_pi {a b : ℝ}
    (h : ∃ k : ℤ, a - b = k * (2 * Real.pi)) : Real.cos a = Real.cos b := by
  obtain ⟨k, hk⟩ := h
  rw [show a = b + k * (2 * Real.pi) by linarith, Real.cos_add_int_mul_two_pi]

/-- `kuramotoG6` is invariant under coordinatewise shifts by multiples of `2π`. -/
theorem kuramotoG6_congr_modTwoPiEq {x y : Fin 6 → ℝ} (h : ModTwoPiEq x y) :
    kuramotoG6 x = kuramotoG6 y := by
  ext i; simp only [kuramotoG6_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : (gnSimpleGraph 6).Adj j i
  · obtain ⟨kj, hkj⟩ := h j; obtain ⟨ki, hki⟩ := h i
    simp only [hadj, ↓reduceIte]
    exact sin_eq_sin_of_sub_eq_int_mul_two_pi ⟨kj - ki, by push_cast; linarith⟩
  · simp only [hadj, ↓reduceIte]

/-- The Jacobian weight matrix `kuramotoG6Weight` is invariant under `ModTwoPiEq`. -/
theorem kuramotoG6Weight_congr_modTwoPiEq {x y : Fin 6 → ℝ} (h : ModTwoPiEq x y) :
    kuramotoG6Weight x = kuramotoG6Weight y := by
  ext i j; simp only [kuramotoG6Weight_apply]
  by_cases hadj : (gnSimpleGraph 6).Adj i j
  · obtain ⟨kj, hkj⟩ := h j; obtain ⟨ki, hki⟩ := h i
    simp only [hadj, ↓reduceIte]
    exact cos_eq_cos_of_sub_eq_int_mul_two_pi ⟨kj - ki, by push_cast; linarith⟩
  · simp only [hadj, ↓reduceIte]

private lemma modTwoPi_zero_of_cos_one {u : ℝ} (hc : Real.cos u = 1) :
    ∃ k : ℤ, u - 0 = k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff u).mp hc; exact ⟨k, by linarith⟩

private lemma modTwoPi_pi_of_cos_neg_one {u : ℝ} (hc : Real.cos u = -1) :
    ∃ k : ℤ, u - Real.pi = k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp hc; exact ⟨k, by linarith⟩

private lemma sin_cos_eq_iff_modTwoPi {u v : ℝ} :
    (Real.sin u = Real.sin v ∧ Real.cos u = Real.cos v) ↔
      ∃ k : ℤ, u - v = k * (2 * Real.pi) := by
  constructor
  · rintro ⟨hs, hc⟩
    rcases Real.cos_eq_cos_iff.mp hc with ⟨k, hk | hk⟩
    · exact ⟨-k, by push_cast; linarith⟩
    · have hu : u = -v + k * (2 * Real.pi) := by linarith
      have hs0 : Real.sin v = 0 := by
        rw [hu, Real.sin_add_int_mul_two_pi, Real.sin_neg] at hs; linarith
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs0; exact ⟨k - m, by push_cast; linarith⟩
  · exact fun h ↦ ⟨sin_eq_sin_of_sub_eq_int_mul_two_pi h, cos_eq_cos_of_sub_eq_int_mul_two_pi h⟩

private lemma modTwoPi_four_pi_div_three {u : ℝ}
    (hs : Real.sin u = -(Real.sqrt 3 / 2)) (hc : Real.cos u = -(1 / 2)) :
    ∃ k : ℤ, u - 4 * Real.pi / 3 = k * (2 * Real.pi) := by
  refine sin_cos_eq_iff_modTwoPi.mp ⟨?_, ?_⟩ <;>
    [rw [hs, show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three];
     rw [hc, show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]]

private lemma modTwoPi_two_pi_div_three {u : ℝ}
    (hs : Real.sin u = Real.sqrt 3 / 2) (hc : Real.cos u = -(1 / 2)) :
    ∃ k : ℤ, u - 2 * Real.pi / 3 = k * (2 * Real.pi) := by
  refine sin_cos_eq_iff_modTwoPi.mp ⟨?_, ?_⟩ <;>
    [rw [hs, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three];
     rw [hc, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]]

private lemma modTwoPi_zero_or_pi_of_sin_eq_zero {u : ℝ} (h : Real.sin u = 0) :
    (∃ k : ℤ, u - 0 = k * (2 * Real.pi)) ∨ (∃ k : ℤ, u - Real.pi = k * (2 * Real.pi)) :=
  (Real.sin_eq_zero_iff_cos_eq.mp h).elim
    (Or.inl ∘ modTwoPi_zero_of_cos_one) (Or.inr ∘ modTwoPi_pi_of_cos_neg_one)

private lemma modTwoPi_add_of_sub {x y z : ℝ}
    (hxy : ∃ k : ℤ, x - y = k * (2 * Real.pi)) (hyz : ∃ k : ℤ, y - z = k * (2 * Real.pi)) :
    ∃ k : ℤ, x - z = k * (2 * Real.pi) := by
  obtain ⟨k₁, hk₁⟩ := hxy; obtain ⟨k₂, hk₂⟩ := hyz; exact ⟨k₁ + k₂, by push_cast; linarith⟩

private lemma modTwoPiEq_pattern1 {a b c d a' b' c' d' : ℝ}
    (ha : ∃ k : ℤ, a - a' = k * (2 * Real.pi)) (hb : ∃ k : ℤ, b - b' = k * (2 * Real.pi))
    (hc : ∃ k : ℤ, c - c' = k * (2 * Real.pi)) (hd : ∃ k : ℤ, d - d' = k * (2 * Real.pi)) :
    ModTwoPiEq ![0, a, b, 0, c, d] ![0, a', b', 0, c', d'] := fun i ↦ by
  fin_cases i
  · exact ⟨0, by simp⟩
  · exact ha
  · exact hb
  · exact ⟨0, by simp⟩
  · exact hc
  · exact hd

private lemma modTwoPiEq_pattern3 {a b c a' b' c' : ℝ}
    (ha : ∃ k : ℤ, a - a' = k * (2 * Real.pi)) (hb : ∃ k : ℤ, b - b' = k * (2 * Real.pi))
    (hc : ∃ k : ℤ, c - c' = k * (2 * Real.pi)) :
    ModTwoPiEq ![0, 0, a, b, b, c] ![0, 0, a', b', b', c'] := fun i ↦ by
  fin_cases i
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ha
  · exact hb
  · exact hb
  · exact hc

private lemma kuramotoG6_pattern1_coords (a b c d : ℝ) :
    kuramotoG6 ![0, a, b, 0, c, d] 0 = Real.sin a + Real.sin b + Real.sin c + Real.sin d ∧
    kuramotoG6 ![0, a, b, 0, c, d] 1 = 2 * Real.sin (-a) + Real.sin (b - a) + Real.sin (d - a) ∧
    kuramotoG6 ![0, a, b, 0, c, d] 2 = 2 * Real.sin (-b) + Real.sin (a - b) + Real.sin (c - b) ∧
    kuramotoG6 ![0, a, b, 0, c, d] 3 = Real.sin a + Real.sin b + Real.sin c + Real.sin d ∧
    kuramotoG6 ![0, a, b, 0, c, d] 4 = 2 * Real.sin (-c) + Real.sin (b - c) + Real.sin (d - c) ∧
    kuramotoG6 ![0, a, b, 0, c, d] 5 =
      2 * Real.sin (-d) + Real.sin (a - d) + Real.sin (c - d) := by
  have hk := kuramotoG6_apply_eq_sum_offsets ![0, a, b, 0, c, d]
  exact ⟨by rw [hk 0]; norm_num; ring, by rw [hk 1]; norm_num; ring,
    by rw [hk 2]; norm_num; ring, by rw [hk 3]; norm_num,
    by rw [hk 4]; norm_num; ring, by rw [hk 5]; norm_num; ring⟩

/-- Equivalence of `kuramotoG6 ![0, a, b, 0, c, d] = 0` on `Fix⟨(14)⟩` with the four scalar
equations (lines 656–659). -/
theorem kuramotoG6_pattern1_eq_zero_iff_scalar (a b c d : ℝ) :
    kuramotoG6 ![0, a, b, 0, c, d] = 0 ↔
      2 * Real.sin (-a) + Real.sin (b - a) + Real.sin (d - a) = 0 ∧
      2 * Real.sin (-b) + Real.sin (a - b) + Real.sin (c - b) = 0 ∧
      2 * Real.sin (-c) + Real.sin (b - c) + Real.sin (d - c) = 0 ∧
      2 * Real.sin (-d) + Real.sin (a - d) + Real.sin (c - d) = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := kuramotoG6_pattern1_coords a b c d
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      [rw [← h1, h]; rw [← h2, h]; rw [← h4, h]; rw [← h5, h]] <;> rfl
  · rintro ⟨ha, hb, hc, hd⟩
    have hsum : Real.sin a + Real.sin b + Real.sin c + Real.sin d = 0 := by
      rw [Real.sin_neg] at ha hb hc hd
      have hba : Real.sin (b - a) = -Real.sin (a - b) := by rw [← Real.sin_neg, neg_sub]
      have hda : Real.sin (d - a) = -Real.sin (a - d) := by rw [← Real.sin_neg, neg_sub]
      have hbc : Real.sin (b - c) = -Real.sin (c - b) := by rw [← Real.sin_neg, neg_sub]
      have hdc : Real.sin (d - c) = -Real.sin (c - d) := by rw [← Real.sin_neg, neg_sub]
      linarith
    ext i; fin_cases i <;> [exact h0.trans hsum; exact h1.trans ha; exact h2.trans hb;
      exact h3.trans hsum; exact h4.trans hc; exact h5.trans hd]

private lemma trig_linear_rearrange (u v w : ℝ) :
    2 * Real.sin (-u) + Real.sin (v - u) + Real.sin (w - u) = 0 ↔
      2 * Real.sin u = (Real.sin v + Real.sin w) * Real.cos u -
        (Real.cos v + Real.cos w) * Real.sin u := by
  rw [Real.sin_neg, Real.sin_sub, Real.sin_sub]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence of `kuramotoG6 ![0, a, b, 0, c, d] = 0` with the vector system
`\label{eq: G6 5}`–`\label{eq: G6 6}` (lines 663–664). -/
theorem kuramotoG6_pattern1_eq_zero_iff_vec (a b c d : ℝ) :
    kuramotoG6 ![0, a, b, 0, c, d] = 0 ↔
      (![2 * Real.sin a, 2 * Real.sin c] =
        (Real.sin b + Real.sin d) • ![Real.cos a, Real.cos c] -
          (Real.cos b + Real.cos d) • ![Real.sin a, Real.sin c]) ∧
      (![2 * Real.sin b, 2 * Real.sin d] =
        (Real.sin a + Real.sin c) • ![Real.cos b, Real.cos d] -
          (Real.cos a + Real.cos c) • ![Real.sin b, Real.sin d]) := by
  rw [kuramotoG6_pattern1_eq_zero_iff_scalar, trig_linear_rearrange a b d,
    trig_linear_rearrange b a c, trig_linear_rearrange c b d, trig_linear_rearrange d a c]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩; refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [ha, hb, hc, hd]
  · rintro ⟨h56, h57⟩; exact ⟨by simpa using congrFun h56 0, by simpa using congrFun h57 0,
      by simpa using congrFun h56 1, by simpa using congrFun h57 1⟩

private lemma cos_add_cos_eq_neg_two_iff (v w : ℝ) :
    Real.cos v + Real.cos w = -2 ↔ Real.cos v = -1 ∧ Real.cos w = -1 := by
  have := Real.neg_one_le_cos v; have := Real.neg_one_le_cos w
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩

private lemma pattern1_lin_indep_case {u v w₁ w₂ : ℝ}
    (hdet : Real.sin w₁ * Real.cos w₂ - Real.cos w₁ * Real.sin w₂ ≠ 0)
    (h1 : 2 * Real.sin w₁ = (Real.sin u + Real.sin v) * Real.cos w₁ -
      (Real.cos u + Real.cos v) * Real.sin w₁)
    (h2 : 2 * Real.sin w₂ = (Real.sin u + Real.sin v) * Real.cos w₂ -
      (Real.cos u + Real.cos v) * Real.sin w₂)
    (h3 : 2 * Real.sin u = (Real.sin w₁ + Real.sin w₂) * Real.cos u -
      (Real.cos w₁ + Real.cos w₂) * Real.sin u) :
    (∃ k₁ : ℤ, u - Real.pi = k₁ * (2 * Real.pi)) ∧
    (∃ k₂ : ℤ, v - Real.pi = k₂ * (2 * Real.pi)) ∧
    ((∃ k : ℤ, w₂ - (-w₁) = k * (2 * Real.pi)) ∨
     (∃ k : ℤ, w₂ - (w₁ + Real.pi) = k * (2 * Real.pi))) := by
  let S : ℝ := Real.sin u + Real.sin v; let C : ℝ := 2 + Real.cos u + Real.cos v
  have e1 : C * Real.sin w₁ - S * Real.cos w₁ = 0 := by dsimp [C, S]; linarith
  have e2 : C * Real.sin w₂ - S * Real.cos w₂ = 0 := by dsimp [C, S]; linarith
  have hC : C = 0 := (mul_eq_zero.mp (by linear_combination Real.cos w₂ * e1 - Real.cos w₁ * e2 :
    C * (Real.sin w₁ * Real.cos w₂ - Real.cos w₁ * Real.sin w₂) = 0)).resolve_right hdet
  have hcv : Real.cos u = -1 ∧ Real.cos v = -1 :=
    (cos_add_cos_eq_neg_two_iff u v).mp (by dsimp [C] at hC; linarith)
  have hsu : Real.sin u = 0 := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inr hcv.1)
  have hwsum : Real.sin w₁ + Real.sin w₂ = 0 := by rw [hsu, hcv.1] at h3; linarith
  have hwcos : Real.cos w₁ + Real.cos w₂ = 0 ∨ Real.cos w₁ - Real.cos w₂ = 0 := by
    have hsq1 := Real.sin_sq_add_cos_sq w₁; have hsq2 := Real.sin_sq_add_cos_sq w₂
    rw [show Real.sin w₂ = -Real.sin w₁ by linarith] at hsq2
    exact mul_eq_zero.mp
      (by linarith : (Real.cos w₁ + Real.cos w₂) * (Real.cos w₁ - Real.cos w₂) = 0)
  refine ⟨modTwoPi_pi_of_cos_neg_one hcv.1, modTwoPi_pi_of_cos_neg_one hcv.2, ?_⟩
  rcases hwcos with hcp | hcm
  · exact Or.inr (sin_cos_eq_iff_modTwoPi.mp ⟨by rw [Real.sin_add_pi]; linarith,
      by rw [Real.cos_add_pi]; linarith⟩)
  · exact Or.inl (sin_cos_eq_iff_modTwoPi.mp ⟨by rw [Real.sin_neg]; linarith,
      by rw [Real.cos_neg]; linarith⟩)

private lemma pattern1_lin_dep_same_case {a b : ℝ}
    (ha : 2 * Real.sin a = (Real.sin b + Real.sin b) * Real.cos a -
      (Real.cos b + Real.cos b) * Real.sin a)
    (hb : 2 * Real.sin b = (Real.sin a + Real.sin a) * Real.cos b -
      (Real.cos a + Real.cos a) * Real.sin b) :
    (Real.sin a = 0 ∧ Real.sin b = 0) ∨
      ((Real.sin a = -(Real.sqrt 3 / 2) ∧ Real.cos a = -(1 / 2) ∧
        Real.sin b = Real.sqrt 3 / 2 ∧ Real.cos b = -(1 / 2)) ∨
       (Real.sin a = Real.sqrt 3 / 2 ∧ Real.cos a = -(1 / 2) ∧
        Real.sin b = -(Real.sqrt 3 / 2) ∧ Real.cos b = -(1 / 2))) := by
  have ha' : Real.sin a = Real.sin b * Real.cos a - Real.cos b * Real.sin a := by linarith
  have hsb : Real.sin b = -Real.sin a := by linarith
  by_cases hsa0 : Real.sin a = 0
  · exact Or.inl ⟨hsa0, by linarith⟩
  · right; have hca_eq : (Real.cos b + Real.cos a) * Real.sin a = -Real.sin a := by
      rw [hsb] at ha'; linarith
    have hcb_sq : Real.cos b ^ 2 = Real.cos a ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq a; have h2 := Real.sin_sq_add_cos_sq b
      rw [hsb] at h2; linarith
    have hcb : Real.cos b = Real.cos a := by
      rcases mul_eq_zero.mp (by linarith :
        (Real.cos b - Real.cos a) * (Real.cos b + Real.cos a) = 0) with hm | hp
      · linarith
      · exfalso; rw [show Real.cos b + Real.cos a = 0 by linarith, zero_mul] at hca_eq
        exact hsa0 (by linarith)
    have hca : Real.cos a = -(1 / 2) := by
      rw [hcb] at hca_eq
      linarith [(mul_eq_zero.mp
        (by linarith : Real.sin a * (2 * Real.cos a + 1) = 0)).resolve_left hsa0]
    have hsa_sq : Real.sin a ^ 2 = 3 / 4 := by
      have h1 := Real.sin_sq_add_cos_sq a; rw [hca] at h1; linarith
    have hfac : (Real.sin a + Real.sqrt 3 / 2) * (Real.sin a - Real.sqrt 3 / 2) = 0 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hsa_sq]
    rcases mul_eq_zero.mp hfac with hp | hm
    · exact Or.inl ⟨by linarith, hca, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, hca, by linarith, by linarith⟩

private lemma pattern1_lin_dep_mixed_case {u v : ℝ} (hu : 2 * Real.sin u = 0)
    (hv : 2 * Real.sin v = (Real.sin u + Real.sin u) * Real.cos v -
      (Real.cos u + Real.cos u) * Real.sin v) :
    (∃ k : ℤ, u - Real.pi = k * (2 * Real.pi)) ∨ (Real.sin u = 0 ∧ Real.sin v = 0) := by
  have hsu : Real.sin u = 0 := by linarith
  rcases Real.sin_eq_zero_iff_cos_eq.mp hsu with hc1 | hcm1
  · exact Or.inr ⟨hsu, by rw [hsu, hc1] at hv; linarith⟩
  · exact Or.inl (modTwoPi_pi_of_cos_neg_one hcm1)

private lemma sin_cos_eq_of_sin_sub_zero_pos {u v : ℝ}
    (hcos : Real.cos (u - v) = 1) : Real.sin v = Real.sin u ∧ Real.cos v = Real.cos u := by
  have h1 := Real.cos_sub u v; rw [hcos] at h1
  have := Real.sin_sq_add_cos_sq u; have := Real.sin_sq_add_cos_sq v
  refine ⟨?_, ?_⟩ <;>
    nlinarith [sq_nonneg (Real.sin u - Real.sin v), sq_nonneg (Real.cos u - Real.cos v)]

private lemma sin_cos_eq_of_sin_sub_zero_neg {u v : ℝ}
    (hcos : Real.cos (u - v) = -1) : Real.sin v = -Real.sin u ∧ Real.cos v = -Real.cos u := by
  have h1 := Real.cos_sub u v; rw [hcos] at h1
  have := Real.sin_sq_add_cos_sq u; have := Real.sin_sq_add_cos_sq v
  refine ⟨?_, ?_⟩ <;>
    nlinarith [sq_nonneg (Real.sin u + Real.sin v), sq_nonneg (Real.cos u + Real.cos v)]

private lemma pattern1_zero_pi_classify {a b c d : ℝ}
    (hsa : Real.sin a = 0) (hsb : Real.sin b = 0) (hsc : Real.sin c = 0) (hsd : Real.sin d = 0) :
    (∃ u : ℝ, ModTwoPiEq ![0, a, b, 0, c, d] ![0, u, Real.pi, 0, -u, Real.pi]) ∨
    (∃ u : ℝ, ModTwoPiEq ![0, a, b, 0, c, d] ![0, u, Real.pi, 0, u + Real.pi, Real.pi]) ∨
    (∃ u : ℝ, ModTwoPiEq ![0, a, b, 0, c, d] ![0, Real.pi, u, 0, Real.pi, -u]) ∨
    (∃ u : ℝ, ModTwoPiEq ![0, a, b, 0, c, d] ![0, Real.pi, u, 0, Real.pi, u + Real.pi]) ∨
    ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, 0, 0, 0, 0] ∨
    ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, Real.pi, 0, 0, 0] ∨
    ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, 0, 0, 0, Real.pi] ∨
    ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, Real.pi, 0, 0, Real.pi] ∨
    ModTwoPiEq ![0, a, b, 0, c, d] ![0, Real.pi, 0, 0, 0, 0] ∨
    ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, 0, 0, Real.pi, 0] ∨
    ModTwoPiEq ![0, a, b, 0, c, d] ![0, Real.pi, 0, 0, Real.pi, 0] ∨
    ModTwoPiEq ![0, a, b, 0, c, d] ![0, Real.pi, Real.pi, 0, 0, 0] ∨
    ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, Real.pi, 0, Real.pi, 0] ∨
    ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, 0, 0, Real.pi, Real.pi] ∨
    ModTwoPiEq ![0, a, b, 0, c, d] ![0, Real.pi, 0, 0, 0, Real.pi] ∨
    ModTwoPiEq ![0, a, b, 0, c, d]
      ![0, 4 * Real.pi / 3, 2 * Real.pi / 3, 0, 4 * Real.pi / 3, 2 * Real.pi / 3] ∨
    ModTwoPiEq ![0, a, b, 0, c, d]
      ![0, 2 * Real.pi / 3, 4 * Real.pi / 3, 0, 2 * Real.pi / 3, 4 * Real.pi / 3] := by
  rcases modTwoPi_zero_or_pi_of_sin_eq_zero hsa with ha0 | hap <;>
  rcases modTwoPi_zero_or_pi_of_sin_eq_zero hsb with hb0 | hbp <;>
  rcases modTwoPi_zero_or_pi_of_sin_eq_zero hsc with hc0 | hcp <;>
  rcases modTwoPi_zero_or_pi_of_sin_eq_zero hsd with hd0 | hdp
  · (iterate 4 right); exact Or.inl (modTwoPiEq_pattern1 ha0 hb0 hc0 hd0)
  · (iterate 6 right); exact Or.inl (modTwoPiEq_pattern1 ha0 hb0 hc0 hdp)
  · (iterate 9 right); exact Or.inl (modTwoPiEq_pattern1 ha0 hb0 hcp hd0)
  · (iterate 13 right); exact Or.inl (modTwoPiEq_pattern1 ha0 hb0 hcp hdp)
  · (iterate 5 right); exact Or.inl (modTwoPiEq_pattern1 ha0 hbp hc0 hd0)
  · (iterate 7 right); exact Or.inl (modTwoPiEq_pattern1 ha0 hbp hc0 hdp)
  · (iterate 12 right); exact Or.inl (modTwoPiEq_pattern1 ha0 hbp hcp hd0)
  · refine Or.inr <| Or.inl ⟨0, modTwoPiEq_pattern1 ha0 hbp (by simpa using hcp) hdp⟩
  · (iterate 8 right); exact Or.inl (modTwoPiEq_pattern1 hap hb0 hc0 hd0)
  · (iterate 14 right); exact Or.inl (modTwoPiEq_pattern1 hap hb0 hc0 hdp)
  · (iterate 10 right); exact Or.inl (modTwoPiEq_pattern1 hap hb0 hcp hd0)
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨0, modTwoPiEq_pattern1 hap hb0 hcp (by simpa using hdp)⟩
  · (iterate 11 right); exact Or.inl (modTwoPiEq_pattern1 hap hbp hc0 hd0)
  · refine Or.inr <| Or.inl ⟨Real.pi, modTwoPiEq_pattern1 hap hbp ?_ hdp⟩
    obtain ⟨kc, hkc⟩ := hc0; exact ⟨kc - 1, by push_cast; linarith⟩
  · refine Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨Real.pi, modTwoPiEq_pattern1 hap hbp hcp ?_⟩
    obtain ⟨kd, hkd⟩ := hd0; exact ⟨kd - 1, by push_cast; linarith⟩
  · refine Or.inl ⟨Real.pi, modTwoPiEq_pattern1 hap hbp ?_ hdp⟩
    obtain ⟨kc, hkc⟩ := hcp; exact ⟨kc + 1, by push_cast; linarith⟩

/-- Any configuration `![0, a, b, 0, c, d]` with all four sines vanishing is an equilibrium of
`kuramotoG6`. -/
theorem kuramotoG6_zero_pi_eq_zero {a b c d : ℝ}
    (hsa : Real.sin a = 0) (hsb : Real.sin b = 0) (hsc : Real.sin c = 0) (hsd : Real.sin d = 0) :
    kuramotoG6 ![0, a, b, 0, c, d] = 0 := by
  rw [kuramotoG6_pattern1_eq_zero_iff_scalar]
  simp [Real.sin_neg, Real.sin_sub, hsa, hsb, hsc, hsd]

/-- Complete modulo-`2π` classification of critical points of `kuramotoG6` inside
`Fix⟨(14)⟩` (Section 5.2, lines 654–676). -/
theorem kuramotoG6_eq_zero_on_pattern1_iff (a b c d : ℝ) :
    kuramotoG6 ![0, a, b, 0, c, d] = 0 ↔
      (∃ u : ℝ, ModTwoPiEq ![0, a, b, 0, c, d] ![0, u, Real.pi, 0, -u, Real.pi]) ∨
      (∃ u : ℝ, ModTwoPiEq ![0, a, b, 0, c, d] ![0, u, Real.pi, 0, u + Real.pi, Real.pi]) ∨
      (∃ u : ℝ, ModTwoPiEq ![0, a, b, 0, c, d] ![0, Real.pi, u, 0, Real.pi, -u]) ∨
      (∃ u : ℝ, ModTwoPiEq ![0, a, b, 0, c, d] ![0, Real.pi, u, 0, Real.pi, u + Real.pi]) ∨
      ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, 0, 0, 0, 0] ∨
      ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, Real.pi, 0, 0, 0] ∨
      ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, 0, 0, 0, Real.pi] ∨
      ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, Real.pi, 0, 0, Real.pi] ∨
      ModTwoPiEq ![0, a, b, 0, c, d] ![0, Real.pi, 0, 0, 0, 0] ∨
      ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, 0, 0, Real.pi, 0] ∨
      ModTwoPiEq ![0, a, b, 0, c, d] ![0, Real.pi, 0, 0, Real.pi, 0] ∨
      ModTwoPiEq ![0, a, b, 0, c, d] ![0, Real.pi, Real.pi, 0, 0, 0] ∨
      ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, Real.pi, 0, Real.pi, 0] ∨
      ModTwoPiEq ![0, a, b, 0, c, d] ![0, 0, 0, 0, Real.pi, Real.pi] ∨
      ModTwoPiEq ![0, a, b, 0, c, d] ![0, Real.pi, 0, 0, 0, Real.pi] ∨
      ModTwoPiEq ![0, a, b, 0, c, d]
        ![0, 4 * Real.pi / 3, 2 * Real.pi / 3, 0, 4 * Real.pi / 3, 2 * Real.pi / 3] ∨
      ModTwoPiEq ![0, a, b, 0, c, d]
        ![0, 2 * Real.pi / 3, 4 * Real.pi / 3, 0, 2 * Real.pi / 3, 4 * Real.pi / 3] := by
  constructor
  · intro hzero; rw [kuramotoG6_pattern1_eq_zero_iff_vec] at hzero; obtain ⟨h56, h57⟩ := hzero
    have ha : 2 * Real.sin a = (Real.sin b + Real.sin d) * Real.cos a -
        (Real.cos b + Real.cos d) * Real.sin a := by simpa using congrFun h56 0
    have hc : 2 * Real.sin c = (Real.sin b + Real.sin d) * Real.cos c -
        (Real.cos b + Real.cos d) * Real.sin c := by simpa using congrFun h56 1
    have hb : 2 * Real.sin b = (Real.sin a + Real.sin c) * Real.cos b -
        (Real.cos a + Real.cos c) * Real.sin b := by simpa using congrFun h57 0
    have hd : 2 * Real.sin d = (Real.sin a + Real.sin c) * Real.cos d -
        (Real.cos a + Real.cos c) * Real.sin d := by simpa using congrFun h57 1
    by_cases hdet_ac : Real.sin a * Real.cos c - Real.cos a * Real.sin c ≠ 0
    · obtain ⟨hb_pi, hd_pi, hca | hca⟩ := pattern1_lin_indep_case hdet_ac ha hc hb
      · exact Or.inl ⟨a, modTwoPiEq_pattern1 ⟨0, by simp⟩ hb_pi hca hd_pi⟩
      · exact Or.inr <| Or.inl ⟨a, modTwoPiEq_pattern1 ⟨0, by simp⟩ hb_pi hca hd_pi⟩
    · by_cases hdet_bd : Real.sin b * Real.cos d - Real.cos b * Real.sin d ≠ 0
      · obtain ⟨ha_pi, hc_pi, hdb | hdb⟩ := pattern1_lin_indep_case hdet_bd hb hd ha
        · exact Or.inr <| Or.inr <| Or.inl ⟨b, modTwoPiEq_pattern1 ha_pi ⟨0, by simp⟩ hc_pi hdb⟩
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨b, modTwoPiEq_pattern1 ha_pi ⟨0, by simp⟩ hc_pi hdb⟩
      · have hac_zero : Real.sin (a - c) = 0 := by
          rw [Real.sin_sub]; exact Classical.not_not.mp hdet_ac
        have hbd_zero : Real.sin (b - d) = 0 := by
          rw [Real.sin_sub]; exact Classical.not_not.mp hdet_bd
        rcases Real.sin_eq_zero_iff_cos_eq.mp hac_zero with hac_pos | hac_neg <;>
            rcases Real.sin_eq_zero_iff_cos_eq.mp hbd_zero with hbd_pos | hbd_neg
        · obtain ⟨hsc, hcc⟩ := sin_cos_eq_of_sin_sub_zero_pos hac_pos
          obtain ⟨hsd, hcd⟩ := sin_cos_eq_of_sin_sub_zero_pos hbd_pos
          have hac_mod := sin_cos_eq_iff_modTwoPi.mp ⟨hsc, hcc⟩
          have hbd_mod := sin_cos_eq_iff_modTwoPi.mp ⟨hsd, hcd⟩
          have ha' : 2 * Real.sin a = (Real.sin b + Real.sin b) * Real.cos a -
              (Real.cos b + Real.cos b) * Real.sin a := by rw [hsd, hcd] at ha; linarith
          have hb' : 2 * Real.sin b = (Real.sin a + Real.sin a) * Real.cos b -
              (Real.cos a + Real.cos a) * Real.sin b := by rw [hsc, hcc] at hb; linarith
          rcases pattern1_lin_dep_same_case ha' hb' with ⟨hsa0, hsb0⟩ |
            (⟨hsa, hca, hsb, hcb⟩ | ⟨hsa, hca, hsb, hcb⟩)
          · exact pattern1_zero_pi_classify hsa0 hsb0 (by linarith) (by linarith)
          · have ha43 := modTwoPi_four_pi_div_three hsa hca
            have hb23 := modTwoPi_two_pi_div_three hsb hcb
            (iterate 15 right); exact Or.inl <| modTwoPiEq_pattern1 ha43 hb23
              (modTwoPi_add_of_sub hac_mod ha43) (modTwoPi_add_of_sub hbd_mod hb23)
          · have ha23 := modTwoPi_two_pi_div_three hsa hca
            have hb43 := modTwoPi_four_pi_div_three hsb hcb
            (iterate 16 right); exact modTwoPiEq_pattern1 ha23 hb43
              (modTwoPi_add_of_sub hac_mod ha23) (modTwoPi_add_of_sub hbd_mod hb43)
        · obtain ⟨hsc, hcc⟩ := sin_cos_eq_of_sin_sub_zero_pos hac_pos
          obtain ⟨hsd, hcd⟩ := sin_cos_eq_of_sin_sub_zero_neg hbd_neg
          have hac_mod := sin_cos_eq_iff_modTwoPi.mp ⟨hsc, hcc⟩
          have hbd_mod : ∃ k : ℤ, d - (b + Real.pi) = k * (2 * Real.pi) :=
            sin_cos_eq_iff_modTwoPi.mp
              ⟨by rw [Real.sin_add_pi, hsd], by rw [Real.cos_add_pi, hcd]⟩
          have ha0 : 2 * Real.sin a = 0 := by rw [hsd, hcd] at ha; linarith
          have hb' : 2 * Real.sin b = (Real.sin a + Real.sin a) * Real.cos b -
              (Real.cos a + Real.cos a) * Real.sin b := by rw [hsc, hcc] at hb; linarith
          rcases pattern1_lin_dep_mixed_case ha0 hb' with ha_pi | ⟨hsa0, hsb0⟩
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨b, modTwoPiEq_pattern1 ha_pi ⟨0, by simp⟩
              (modTwoPi_add_of_sub hac_mod ha_pi) hbd_mod⟩
          · exact pattern1_zero_pi_classify hsa0 hsb0 (by linarith) (by linarith)
        · obtain ⟨hsc, hcc⟩ := sin_cos_eq_of_sin_sub_zero_neg hac_neg
          obtain ⟨hsd, hcd⟩ := sin_cos_eq_of_sin_sub_zero_pos hbd_pos
          have hac_mod : ∃ k : ℤ, c - (a + Real.pi) = k * (2 * Real.pi) :=
            sin_cos_eq_iff_modTwoPi.mp
              ⟨by rw [Real.sin_add_pi, hsc], by rw [Real.cos_add_pi, hcc]⟩
          have hbd_mod := sin_cos_eq_iff_modTwoPi.mp ⟨hsd, hcd⟩
          have hb0 : 2 * Real.sin b = 0 := by rw [hsc, hcc] at hb; linarith
          have ha' : 2 * Real.sin a = (Real.sin b + Real.sin b) * Real.cos a -
              (Real.cos b + Real.cos b) * Real.sin a := by rw [hsd, hcd] at ha; linarith
          rcases pattern1_lin_dep_mixed_case hb0 ha' with hb_pi | ⟨hsb0, hsa0⟩
          · exact Or.inr <| Or.inl ⟨a, modTwoPiEq_pattern1 ⟨0, by simp⟩ hb_pi hac_mod
              (modTwoPi_add_of_sub hbd_mod hb_pi)⟩
          · exact pattern1_zero_pi_classify hsa0 hsb0 (by linarith) (by linarith)
        · obtain ⟨hsc, hcc⟩ := sin_cos_eq_of_sin_sub_zero_neg hac_neg
          obtain ⟨hsd, hcd⟩ := sin_cos_eq_of_sin_sub_zero_neg hbd_neg
          have hsa0 : Real.sin a = 0 := by rw [hsd, hcd] at ha; linarith
          have hsb0 : Real.sin b = 0 := by rw [hsc, hcc] at hb; linarith
          exact pattern1_zero_pi_classify hsa0 hsb0 (by linarith) (by linarith)
  · intro h
    have hzero_of : ∀ y : Fin 6 → ℝ, ModTwoPiEq ![0, a, b, 0, c, d] y → kuramotoG6 y = 0 →
        kuramotoG6 ![0, a, b, 0, c, d] = 0 := fun y hy hy0 ↦
      (kuramotoG6_congr_modTwoPiEq hy).trans hy0
    have hs43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_three]
    have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    rcases h with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | h0 | h1 | h2 | h3 | h4 | h5 | h6 |
        h7 | h8 | h9 | h10 | h11 | h12
    · refine hzero_of _ hu ?_; rw [kuramotoG6_pattern1_eq_zero_iff_scalar]
      simp only [Real.sin_sub, Real.sin_neg, Real.sin_pi, Real.cos_pi]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · refine hzero_of _ hu ?_; rw [kuramotoG6_pattern1_eq_zero_iff_scalar]
      simp only [Real.sin_sub, Real.sin_add, Real.sin_neg, Real.sin_pi, Real.cos_pi]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · refine hzero_of _ hu ?_; rw [kuramotoG6_pattern1_eq_zero_iff_scalar]
      simp only [Real.sin_sub, Real.sin_neg, Real.sin_pi, Real.cos_pi]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · refine hzero_of _ hu ?_; rw [kuramotoG6_pattern1_eq_zero_iff_scalar]
      simp only [Real.sin_sub, Real.sin_add, Real.sin_neg, Real.sin_pi, Real.cos_pi]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · exact hzero_of _ h0 (kuramotoG6_zero_pi_eq_zero (by simp) (by simp) (by simp) (by simp))
    · exact hzero_of _ h1 (kuramotoG6_zero_pi_eq_zero (by simp) (by simp) (by simp) (by simp))
    · exact hzero_of _ h2 (kuramotoG6_zero_pi_eq_zero (by simp) (by simp) (by simp) (by simp))
    · exact hzero_of _ h3 (kuramotoG6_zero_pi_eq_zero (by simp) (by simp) (by simp) (by simp))
    · exact hzero_of _ h4 (kuramotoG6_zero_pi_eq_zero (by simp) (by simp) (by simp) (by simp))
    · exact hzero_of _ h5 (kuramotoG6_zero_pi_eq_zero (by simp) (by simp) (by simp) (by simp))
    · exact hzero_of _ h6 (kuramotoG6_zero_pi_eq_zero (by simp) (by simp) (by simp) (by simp))
    · exact hzero_of _ h7 (kuramotoG6_zero_pi_eq_zero (by simp) (by simp) (by simp) (by simp))
    · exact hzero_of _ h8 (kuramotoG6_zero_pi_eq_zero (by simp) (by simp) (by simp) (by simp))
    · exact hzero_of _ h9 (kuramotoG6_zero_pi_eq_zero (by simp) (by simp) (by simp) (by simp))
    · exact hzero_of _ h10 (kuramotoG6_zero_pi_eq_zero (by simp) (by simp) (by simp) (by simp))
    · refine hzero_of _ h11 ?_; rw [kuramotoG6_pattern1_eq_zero_iff_scalar]
      rw [show 2 * Real.pi / 3 - 4 * Real.pi / 3 = -(2 * Real.pi / 3) by ring,
        show 4 * Real.pi / 3 - 2 * Real.pi / 3 = 2 * Real.pi / 3 by ring]
      simp only [Real.sin_neg, hs43, hs23]; exact ⟨by ring, by ring, by ring, by ring⟩
    · refine hzero_of _ h12 ?_; rw [kuramotoG6_pattern1_eq_zero_iff_scalar]
      rw [show 4 * Real.pi / 3 - 2 * Real.pi / 3 = 2 * Real.pi / 3 by ring,
        show 2 * Real.pi / 3 - 4 * Real.pi / 3 = -(2 * Real.pi / 3) by ring]
      simp only [Real.sin_neg, hs43, hs23]; exact ⟨by ring, by ring, by ring, by ring⟩

private lemma kuramotoG6_pattern3_coords (a b c : ℝ) :
    kuramotoG6 ![0, 0, a, b, b, c] 0 = Real.sin a + Real.sin b + Real.sin c ∧
    kuramotoG6 ![0, 0, a, b, b, c] 1 = Real.sin a + Real.sin b + Real.sin c ∧
    kuramotoG6 ![0, 0, a, b, b, c] 2 = 2 * Real.sin (-a) + 2 * Real.sin (b - a) ∧
    kuramotoG6 ![0, 0, a, b, b, c] 3 = Real.sin (-b) + Real.sin (a - b) + Real.sin (c - b) ∧
    kuramotoG6 ![0, 0, a, b, b, c] 4 = Real.sin (-b) + Real.sin (a - b) + Real.sin (c - b) ∧
    kuramotoG6 ![0, 0, a, b, b, c] 5 = 2 * Real.sin (-c) + 2 * Real.sin (b - c) := by
  have hk := kuramotoG6_apply_eq_sum_offsets ![0, 0, a, b, b, c]
  exact ⟨by rw [hk 0]; norm_num; ring, by rw [hk 1]; norm_num; ring,
    by rw [hk 2]; norm_num; ring, by rw [hk 3]; norm_num,
    by rw [hk 4]; norm_num; ring, by rw [hk 5]; norm_num; ring⟩

/-- Equivalence of `kuramotoG6 ![0, 0, a, b, b, c] = 0` on `Fix⟨(12)(45)⟩` with the three
scalar equations (lines 680–682). -/
theorem kuramotoG6_pattern3_eq_zero_iff_scalar (a b c : ℝ) :
    kuramotoG6 ![0, 0, a, b, b, c] = 0 ↔
      2 * Real.sin (-a) + 2 * Real.sin (b - a) = 0 ∧
      Real.sin (-b) + Real.sin (a - b) + Real.sin (c - b) = 0 ∧
      2 * Real.sin (-c) + 2 * Real.sin (b - c) = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := kuramotoG6_pattern3_coords a b c
  constructor
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> [rw [← h2, h]; rw [← h3, h]; rw [← h5, h]] <;> rfl
  · rintro ⟨ha, hb, hc⟩
    have hsum : Real.sin a + Real.sin b + Real.sin c = 0 := by
      rw [Real.sin_neg] at ha hb hc
      have hba : Real.sin (b - a) = -Real.sin (a - b) := by rw [← Real.sin_neg, neg_sub]
      have hbc : Real.sin (b - c) = -Real.sin (c - b) := by rw [← Real.sin_neg, neg_sub]
      linarith
    ext i; fin_cases i <;> [exact h0.trans hsum; exact h1.trans hsum; exact h2.trans ha;
      exact h3.trans hb; exact h4.trans hb; exact h5.trans hc]

private lemma pattern3_sin_sq_rel {u b : ℝ} (hcb_ne : 1 + Real.cos b ≠ 0)
    (hprod : Real.sin b * Real.cos u = (1 + Real.cos b) * Real.sin u) :
    2 * Real.sin u ^ 2 = 1 - Real.cos b := by
  have hsq_b := Real.sin_sq_add_cos_sq b; have hsq_u := Real.sin_sq_add_cos_sq u
  have h1 : Real.sin b ^ 2 * Real.cos u ^ 2 = (1 + Real.cos b) ^ 2 * Real.sin u ^ 2 := by
    linear_combination (Real.sin b * Real.cos u + (1 + Real.cos b) * Real.sin u) * hprod
  have h2 : 2 * (1 + Real.cos b) * Real.sin u ^ 2 = Real.sin b ^ 2 := by
    nlinarith [h1, hsq_u, hsq_b]
  have hfac : (1 + Real.cos b) * (2 * Real.sin u ^ 2 - (1 - Real.cos b)) = 0 := by
    nlinarith [h2, hsq_b]
  linarith [(mul_eq_zero.mp hfac).resolve_left hcb_ne]

/-- Complete modulo-`2π` classification of critical points of `kuramotoG6` inside
`Fix⟨(12)(45)⟩` (Section 5.2, lines 678–685). -/
theorem kuramotoG6_eq_zero_on_pattern3_iff (a b c : ℝ) :
    kuramotoG6 ![0, 0, a, b, b, c] = 0 ↔
      (∃ u : ℝ, ModTwoPiEq ![0, 0, a, b, b, c] ![0, 0, u, Real.pi, Real.pi, -u]) ∨
      (∃ u : ℝ, ModTwoPiEq ![0, 0, a, b, b, c] ![0, 0, u, Real.pi, Real.pi, u + Real.pi]) ∨
      ModTwoPiEq ![0, 0, a, b, b, c] ![0, 0, 0, 0, 0, 0] ∨
      ModTwoPiEq ![0, 0, a, b, b, c] ![0, 0, Real.pi, 0, 0, 0] ∨
      ModTwoPiEq ![0, 0, a, b, b, c] ![0, 0, 0, 0, 0, Real.pi] ∨
      ModTwoPiEq ![0, 0, a, b, b, c] ![0, 0, Real.pi, 0, 0, Real.pi] := by
  constructor
  · intro hzero
    rw [kuramotoG6_pattern3_eq_zero_iff_scalar] at hzero
    obtain ⟨ha, hb, hc⟩ := hzero
    have ha' : Real.sin a = Real.sin (b - a) := by rw [Real.sin_neg] at ha; linarith
    have hc' : Real.sin c = Real.sin (b - c) := by rw [Real.sin_neg] at hc; linarith
    have hsum_sin : Real.sin a + Real.sin b + Real.sin c = 0 := by
      rw [Real.sin_neg] at ha hb hc
      have hba : Real.sin (b - a) = -Real.sin (a - b) := by rw [← Real.sin_neg, neg_sub]
      have hbc : Real.sin (b - c) = -Real.sin (c - b) := by rw [← Real.sin_neg, neg_sub]
      linarith
    have hprod_a : Real.sin b * Real.cos a = (1 + Real.cos b) * Real.sin a := by
      rw [Real.sin_sub] at ha'; linarith
    have hprod_c : Real.sin b * Real.cos c = (1 + Real.cos b) * Real.sin c := by
      rw [Real.sin_sub] at hc'; linarith
    by_cases hcb : Real.cos b = -1
    · have hbp := modTwoPi_pi_of_cos_neg_one hcb
      have hsb : Real.sin b = 0 := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inr hcb)
      have hsc_neg : Real.sin c = -Real.sin a := by linarith
      have hcc_sq : Real.cos c ^ 2 = Real.cos a ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq a; have h2 := Real.sin_sq_add_cos_sq c
        rw [hsc_neg] at h2; linarith
      rcases mul_eq_zero.mp (by linarith :
          (Real.cos c - Real.cos a) * (Real.cos c + Real.cos a) = 0) with hcc_eq | hcc_neg
      · exact Or.inl ⟨a, modTwoPiEq_pattern3 ⟨0, by simp⟩ hbp
          (sin_cos_eq_iff_modTwoPi.mp ⟨by rw [Real.sin_neg]; linarith,
            by rw [Real.cos_neg]; linarith⟩)⟩
      · exact Or.inr <| Or.inl ⟨a, modTwoPiEq_pattern3 ⟨0, by simp⟩ hbp
          (sin_cos_eq_iff_modTwoPi.mp ⟨by rw [Real.sin_add_pi]; linarith,
            by rw [Real.cos_add_pi]; linarith⟩)⟩
    · have hcb_ne : 1 + Real.cos b ≠ 0 := fun h ↦ hcb (by linarith)
      have hsq_b := Real.sin_sq_add_cos_sq b
      have h2sa_sq := pattern3_sin_sq_rel hcb_ne hprod_a
      have h2sc_sq := pattern3_sin_sq_rel hcb_ne hprod_c
      have hsc_pm : Real.sin a = Real.sin c ∨ Real.sin a = -Real.sin c := by
        rcases mul_eq_zero.mp (by linear_combination (h2sa_sq - h2sc_sq) / 2 :
          (Real.sin a - Real.sin c) * (Real.sin a + Real.sin c) = 0) with hm | hp
        exacts [Or.inl (by linarith), Or.inr (by linarith)]
      have hb_eq_0 : Real.sin b = 0 := by
        rcases hsc_pm with hpos | hneg
        · have hsb_eq : Real.sin b = -2 * Real.sin a := by linarith
          have hsq1 : Real.sin b ^ 2 = 4 * Real.sin a ^ 2 := by rw [hsb_eq]; ring
          have hcb1 : Real.cos b = 1 := by
            linarith [sq_eq_zero_iff.mp (by linarith [hsq_b, h2sa_sq, hsq1] :
              (1 - Real.cos b) ^ 2 = 0)]
          exact sq_eq_zero_iff.mp (by rw [hcb1] at hsq_b; linarith)
        · linarith
      have hcb1 : Real.cos b = 1 := (Real.sin_eq_zero_iff_cos_eq.mp hb_eq_0).resolve_right hcb
      have hb_zero := modTwoPi_zero_of_cos_one hcb1
      have hsa0 : Real.sin a = 0 := by rw [hcb1] at h2sa_sq; exact sq_eq_zero_iff.mp (by linarith)
      have hsc0 : Real.sin c = 0 := by rw [hcb1] at h2sc_sq; exact sq_eq_zero_iff.mp (by linarith)
      rcases modTwoPi_zero_or_pi_of_sin_eq_zero hsa0 with ha0 | hap <;>
          rcases modTwoPi_zero_or_pi_of_sin_eq_zero hsc0 with hc0 | hcp
      · exact Or.inr <| Or.inr <| Or.inl <| modTwoPiEq_pattern3 ha0 hb_zero hc0
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl <|
          modTwoPiEq_pattern3 ha0 hb_zero hcp
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| modTwoPiEq_pattern3 hap hb_zero hc0
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          modTwoPiEq_pattern3 hap hb_zero hcp
  · intro h
    have hzero_of : ∀ y : Fin 6 → ℝ, ModTwoPiEq ![0, 0, a, b, b, c] y → kuramotoG6 y = 0 →
        kuramotoG6 ![0, 0, a, b, b, c] = 0 := fun y hy hy0 ↦
      (kuramotoG6_congr_modTwoPiEq hy).trans hy0
    rcases h with ⟨u, hu⟩ | ⟨u, hu⟩ | h0 | h1 | h2 | h3
    · refine hzero_of _ hu ?_; rw [kuramotoG6_pattern3_eq_zero_iff_scalar]
      simp only [Real.sin_sub, Real.sin_neg, Real.sin_pi, Real.cos_pi]; exact ⟨by ring, by ring,
        by ring⟩
    · refine hzero_of _ hu ?_; rw [kuramotoG6_pattern3_eq_zero_iff_scalar]
      simp only [Real.sin_sub, Real.sin_add, Real.sin_neg, Real.sin_pi, Real.cos_pi]
      exact ⟨by ring, by ring, by ring⟩
    · exact hzero_of _ h0 (by rw [kuramotoG6_pattern3_eq_zero_iff_scalar]; simp)
    · exact hzero_of _ h1 (by rw [kuramotoG6_pattern3_eq_zero_iff_scalar]; simp)
    · exact hzero_of _ h2 (by rw [kuramotoG6_pattern3_eq_zero_iff_scalar]; simp)
    · exact hzero_of _ h3 (by rw [kuramotoG6_pattern3_eq_zero_iff_scalar]; simp)

end CriticalPointClassification

end Papers.arxiv_2308_09097
