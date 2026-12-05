module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farrokhi Derakhshandeh Ghouchan,
   Ali Akbar Yazdan Pour, "Gr\"obner basis and Krull dimension of Lov\'asz-Saks-Sherijver ideal
   associated to a tree", arXiv:2305.18587, https://arxiv.org/abs/2305.18587. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.HomogeneousInitial
public import PaperLib.RingTheory.StanleyReisner.HilbertSeries
public import Papers.arxiv_2305_18587.Defs
public import Papers.arxiv_2305_18587.GroebnerBasis
public import Papers.arxiv_2305_18587.InitialComplex
public import Papers.arxiv_2305_18587.PendantDecomp

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Boundary Examples for LSS Ideals of Trees

Self-contained mathematical counterexamples on genuine `SimpleGraph`, `MvPolynomial`,
`GradedAlgebra.hilbertSeries`, and `ringKrullDim` carriers documenting boundary hypotheses and
corrected formulations across sections 2 and 3 of arXiv:2305.18587v1, all proved under standard
Lean axioms.

## Main declarations

- `pathFour_origZ_notMem_lssTwoIdeal`, `pathFour_gOddPath_mem_lssTwoIdeal`: on `P_4`, omitting
  `y_{v_2}` from `g_P` produces a polynomial outside `L_{P_4}^ℚ(2)`, whereas `gOddPath` includes
  `y_{v_2}` and belongs to `L_{P_4}^ℚ(2)`.
- `starThree_centerOne_gen_notMem_lssTwoIdeal`: on `S_3` with ascending center label `1`
  (`2` in 1-based indexing), the literal formula `x_0 x_2 + y_0 y_2` does not lie in
  `L_{S_3}^ℚ(2)`.
- `pathOne_ringKrullDim_and_pendants`: on the 1-vertex tree `P_1`, `p(P_1) = 0` while
  `ringKrullDim (ℚ[x_0, y_0] / L_{P_1}^ℚ(2)) = 2`.
- `dim_treeInitialComplex_pathTwo`, `pathTwo_hilbertSeries_mul_sq_ne_remark2`: on `P_2`,
  `Δ(P_2, ℓ)` has maximum face size `3` (simplicial dimension `2`), and the Hilbert series
  numerator relation fails at exponent `d = 2` (requiring `d + 1 = 3`).
- `eightVertTree`, `eightVertTree_isTree`, `literalPendantVertsStep`, `literalAttachStep`,
  `literalRemainStep`, `eightVertTree_literal_peeling_fails`: on an 8-vertex tree, unconditional
  removal of neighbors of step-1 pendant paths terminates in one step with total `10` and a
  degree-1 attachment vertex, whereas the repaired iterative decomposition yields `11`.
-/

public section

namespace Papers.arxiv_2305_18587

/-! ### 1. Four-Vertex Path Odd-Path Generators -/

section PathFourOddGenerators

private def pathFourEvalMap : Fin 4 ⊕ Fin 4 → ℚ
  | Sum.inl 0 => 1
  | Sum.inr 0 => 1
  | Sum.inl 1 => 0
  | Sum.inr 1 => 0
  | Sum.inl 2 => 0
  | Sum.inr 2 => 1
  | Sum.inl 3 => 1
  | Sum.inr 3 => 0

private lemma eval_lssTwoIdeal_pathFour_eq_zero {f : MvPolynomial (Fin 4 ⊕ Fin 4) ℚ}
    (hf : f ∈ lssTwoIdeal (SimpleGraph.pathGraph 4) ℚ) :
    MvPolynomial.eval pathFourEvalMap f = 0 := by
  have hker : lssTwoIdeal (SimpleGraph.pathGraph 4) ℚ ≤
      RingHom.ker (MvPolynomial.eval pathFourEvalMap) := by
    rw [lssTwoIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, hadj, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, lssTwoGen_def, xVar_def, yVar_def]
    simp only [map_add, map_mul, MvPolynomial.eval_X]
    fin_cases u <;> fin_cases v <;>
      simp_all [SimpleGraph.pathGraph_adj, pathFourEvalMap]
  exact RingHom.mem_ker.mp (hker hf)

/-- On `P_4`, the polynomial `(x_0 x_3 + y_0 y_3) y_2` obtained by omitting the even-position
interior variable `y_1` (1-based `y_{v_2}`) does not belong to `L_{P_4}^ℚ(2)`. -/
theorem pathFour_origZ_notMem_lssTwoIdeal :
    (xVar (0 : Fin 4) * xVar 3 + yVar 0 * yVar 3) * yVar 2 ∉
      lssTwoIdeal (SimpleGraph.pathGraph 4) ℚ := by
  intro hmem
  have hev := eval_lssTwoIdeal_pathFour_eq_zero hmem
  simp [xVar_apply, yVar_apply, pathFourEvalMap] at hev

private def pathFourWalk : (SimpleGraph.pathGraph 4).Walk 0 3 :=
  .cons (by decide : (SimpleGraph.pathGraph 4).Adj 0 1)
    (.cons (by decide : (SimpleGraph.pathGraph 4).Adj 1 2)
      (.cons (by decide : (SimpleGraph.pathGraph 4).Adj 2 3) .nil))

private lemma pathFourWalk_isPath : pathFourWalk.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  simp [pathFourWalk]

/-- On `P_4`, there is a unique path `P` from `0` to `3`, of length `3`, and its corrected
odd-path polynomial `gOddPath` equals `(x_0 x_3 + y_0 y_3) (y_1 y_2)` and lies in
`L_{P_4}^ℚ(2)`. -/
theorem pathFour_gOddPath_mem_lssTwoIdeal :
    ∃ P : (SimpleGraph.pathGraph 4).Walk 0 3, P.IsPath ∧ P.length = 3 ∧
      (∀ Q : (SimpleGraph.pathGraph 4).Walk 0 3, Q.IsPath → Q = P) ∧
      gOddPath (SimpleGraph.pathGraph 4) ℚ P =
        (xVar 0 * xVar 3 + yVar 0 * yVar 3) * (yVar 1 * yVar 2) ∧
      gOddPath (SimpleGraph.pathGraph 4) ℚ P ∈ lssTwoIdeal (SimpleGraph.pathGraph 4) ℚ := by
  refine ⟨pathFourWalk, pathFourWalk_isPath, rfl, fun Q hQ ↦ ?_, ?_, ?_⟩
  · have hTree := SimpleGraph.isTree_pathGraph.mpr (by decide : 4 ≠ 0)
    exact congrArg Subtype.val
      ((hTree.isAcyclic.subsingleton_path 0 3).elim ⟨Q, hQ⟩ ⟨pathFourWalk, pathFourWalk_isPath⟩)
  · have hint : interiorVertices pathFourWalk = ({1, 2} : Finset (Fin 4)) := by
      ext w
      rw [mem_interiorVertices]
      fin_cases w <;> simp [pathFourWalk]
    rw [gOddPath_def, hint, Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]
  · exact gOddPath_mem_lssTwoIdeal (SimpleGraph.pathGraph 4) ℚ pathFourWalk_isPath
      (by decide : Odd pathFourWalk.length)

end PathFourOddGenerators

/-! ### 2. Star Graph Ascending Labeling with Center Label 1 (`Fin 3`) -/

section StarThreeAscending

private def starThreeEvalMap : Fin 3 ⊕ Fin 3 → ℚ
  | Sum.inl 0 => 1
  | Sum.inr 0 => 1
  | Sum.inl 1 => 0
  | Sum.inr 1 => 0
  | Sum.inl 2 => 1
  | Sum.inr 2 => 0

/-- The standard labeling on `SimpleGraph.starGraph (1 : Fin 3)` (center labeled `1` in 0-based
indexing, `2` in 1-based indexing) is ascending. -/
theorem starThree_centerOne_isAscendingLabeling :
    IsAscendingLabeling (SimpleGraph.starGraph (1 : Fin 3)) (Equiv.refl (Fin 3)) :=
  isAscendingLabeling_starGraph_one (by decide : 2 ≤ 3)

/-- On `S_3` with central vertex labeled `1` (`2` in 1-based indexing), the literal non-edge
binomial `x_0 x_2 + y_0 y_2` does not belong to `L_{S_3}^ℚ(2)`. -/
theorem starThree_centerOne_gen_notMem_lssTwoIdeal :
    xVar (0 : Fin 3) * xVar 2 + yVar 0 * yVar 2 ∉
      lssTwoIdeal (SimpleGraph.starGraph (1 : Fin 3)) ℚ := by
  intro hmem
  have hker : lssTwoIdeal (SimpleGraph.starGraph (1 : Fin 3)) ℚ ≤
      RingHom.ker (MvPolynomial.eval starThreeEvalMap) := by
    rw [lssTwoIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, hadj, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, lssTwoGen_def, xVar_def, yVar_def]
    simp only [map_add, map_mul, MvPolynomial.eval_X]
    fin_cases u <;> fin_cases v <;>
      simp_all [SimpleGraph.starGraph_adj, starThreeEvalMap]
  have hev := RingHom.mem_ker.mp (hker hmem)
  simp [xVar_apply, yVar_apply, starThreeEvalMap] at hev

end StarThreeAscending

/-! ### 3. Single-Vertex Tree Krull Dimension and Pendants -/

section PathOneKrullDim

/-- On the 1-vertex tree `P_1`, `P_1` is a tree with `0` pendant vertices, while
`ringKrullDim (ℚ[x_0, y_0] / L_{P_1}^ℚ(2)) = 2`. -/
theorem pathOne_ringKrullDim_and_pendants :
    let T := SimpleGraph.pathGraph 1
    T.IsTree ∧
      (Finset.univ.filter fun v : Fin 1 ↦ T.degree v = 1).card = 0 ∧
      ringKrullDim (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ ⧸ lssTwoIdeal T ℚ) = 2 := by
  intro T
  refine ⟨SimpleGraph.isTree_pathGraph.mpr (by decide : 1 ≠ 0), by decide, ?_⟩
  have hbot : lssTwoIdeal T ℚ = ⊥ := by
    rw [lssTwoIdeal_def, eq_bot_iff, Ideal.span_le]
    rintro _ ⟨u, v, hadj, _⟩
    exact absurd (Subsingleton.elim u v) (T.ne_of_adj hadj)
  let e : (MvPolynomial (Fin 1 ⊕ Fin 1) ℚ ⧸ lssTwoIdeal T ℚ) ≃+*
      MvPolynomial (Fin 1 ⊕ Fin 1) ℚ :=
    (Ideal.quotientEquivAlgOfEq ℚ hbot).toRingEquiv.trans (RingEquiv.quotientBot _)
  rw [ringKrullDim_eq_of_ringEquiv e, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add]
  have hcard : Nat.card (Fin 1 ⊕ Fin 1) = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hcard]; rfl

end PathOneKrullDim

/-! ### 4. Two-Vertex Path Initial Complex Dimension and Hilbert Series -/

section PathTwoHilbertSeries

private lemma pathsStarOfSet_pathTwo_empty (A : Finset (Fin 2)) :
    pathsStarOfSet (SimpleGraph.pathGraph 2) A = ∅ := by
  rw [pathsStarOfSet_def, Set.eq_empty_iff_forall_notMem]
  intro S hS
  rcases mem_pathsStarF_iff.mp hS with hE | hP
  · obtain ⟨u, v, _, huv, ⟨a, _, hau, _, _⟩, _⟩ := mem_edgesF_iff.mp hE
    omega
  · obtain ⟨u, v, P, hPr, _⟩ := mem_pathsF_iff.mp hP
    rw [isPathsPrimeF_iff] at hPr
    have hmin_le : walkMinVertex P ≤ u := walkMinVertex_le P P.start_mem_support
    have hu_lt := hPr.2.1
    exact hPr.2.2.2.1 (Fin.ext (by
      change (walkMinVertex P).val ≤ u.val at hmin_le
      change u.val < v.val at hu_lt
      have := v.isLt; omega))

private lemma mem_treeInitialComplex_pathTwo_iff {S : Finset (Fin 2 ⊕ Fin 2)} :
    S ∈ treeInitialComplex (SimpleGraph.pathGraph 2)
        (isAscendingLabeling_pathGraph (by decide : 2 ≠ 0)) ↔
      ¬ (Sum.inl (0 : Fin 2) ∈ S ∧ Sum.inl 1 ∈ S) := by
  rw [mem_treeInitialComplex_iff]
  simp only [pathsStarOfSet_pathTwo_empty, Set.mem_empty_iff_false, false_implies, implies_true,
    and_true, SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe, Finset.mem_toLeft]
  constructor
  · intro hindep ⟨h0, h1⟩
    exact hindep h0 h1 (by decide : (0 : Fin 2) ≠ 1) (by decide : (SimpleGraph.pathGraph 2).Adj 0 1)
  · intro hnot u hu v hv _ hadj
    fin_cases u <;> fin_cases v
    · exact (SimpleGraph.pathGraph 2).loopless.irrefl 0 hadj
    · exact hnot ⟨hu, hv⟩
    · exact hnot ⟨hv, hu⟩
    · exact (SimpleGraph.pathGraph 2).loopless.irrefl 1 hadj

/-- The initial complex `Δ(P_2, ℓ)` has maximum face cardinality `3` (simplicial dimension `2`).
-/
theorem dim_treeInitialComplex_pathTwo :
    (treeInitialComplex (SimpleGraph.pathGraph 2)
        (isAscendingLabeling_pathGraph (by decide : 2 ≠ 0))).facesFinset.sup Finset.card = 3 := by
  let Δ := treeInitialComplex (SimpleGraph.pathGraph 2)
    (isAscendingLabeling_pathGraph (by decide : 2 ≠ 0))
  refine le_antisymm (Finset.sup_le fun S hS ↦ ?_) ?_
  · rw [LowerSet.mem_facesFinset, mem_treeInitialComplex_pathTwo_iff] at hS
    by_cases h0 : Sum.inl (0 : Fin 2) ∈ S
    · have h1 : Sum.inl (1 : Fin 2) ∉ S := fun h1 ↦ hS ⟨h0, h1⟩
      have hsub : S ⊆ ({Sum.inl 0, Sum.inr 0, Sum.inr 1} : Finset (Fin 2 ⊕ Fin 2)) := by
        intro x hx; rcases x with a | a <;> fin_cases a <;> simp_all
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : S ⊆ ({Sum.inl 1, Sum.inr 0, Sum.inr 1} : Finset (Fin 2 ⊕ Fin 2)) := by
        intro x hx; rcases x with a | a <;> fin_cases a <;> simp_all
      exact (Finset.card_le_card hsub).trans (by decide)
  · let S₀ : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 0, Sum.inr 1}
    have hS₀ : S₀ ∈ Δ.facesFinset := by
      rw [LowerSet.mem_facesFinset, mem_treeInitialComplex_pathTwo_iff]
      decide
    exact (by decide : 3 ≤ S₀.card).trans (Finset.le_sup hS₀)

private lemma coeff_three_mul_one_sub_X_eq_two {F : PowerSeries ℤ}
    (hF : F * (1 - PowerSeries.X) = 1 + PowerSeries.X) : PowerSeries.coeff 3 F = 2 := by
  have hc (n : ℕ) : PowerSeries.coeff n (F * (1 - PowerSeries.X)) =
      PowerSeries.coeff n (1 + PowerSeries.X) := congrArg (PowerSeries.coeff n) hF
  have hstep (n : ℕ) : PowerSeries.coeff (n + 1) (F * (1 - PowerSeries.X)) =
      PowerSeries.coeff (n + 1) F - PowerSeries.coeff n F := by
    rw [mul_sub, mul_one, map_sub, mul_comm F PowerSeries.X, PowerSeries.coeff_succ_X_mul]
  have h0 := hc 0
  rw [mul_sub, mul_one, map_sub, map_add, PowerSeries.coeff_zero_one, PowerSeries.coeff_zero_X,
    add_zero, show PowerSeries.coeff 0 (F * PowerSeries.X) = 0 from by
      rw [mul_comm]; exact PowerSeries.coeff_zero_X_mul F, sub_zero] at h0
  have h1 := hc 1
  rw [hstep 0, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X] at h1
  have h2 := hc 2
  rw [hstep 1, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X] at h2
  have h3 := hc 3
  rw [hstep 2, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X] at h3
  simp at h0 h1 h2 h3
  omega

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- On `P_2`, where `dim Δ(P_2, ℓ) = 2` (max face size `3`), the Hilbert series numerator
equality fails at exponent `d = 2`: `Hilb(ℚ[x,y] / L_{P_2}^ℚ(2), t) * (1 - t)^2` has `t^3`
coefficient `2`, whereas the degree-`≤ 2` sum has `t^3` coefficient `0`. -/
theorem pathTwo_hilbertSeries_mul_sq_ne_remark2 :
    let T := SimpleGraph.pathGraph 2
    let hℓ := isAscendingLabeling_pathGraph (by decide : 2 ≠ 0)
    let Δ := treeInitialComplex T hℓ
    GradedAlgebra.hilbertSeries ℚ
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 2 ⊕ Fin 2) ℚ)
          (lssTwoIdeal T ℚ)) * (1 - PowerSeries.X) ^ 2 ≠
      ∑ i ∈ Finset.range 3,
        (Δ.faceCount i : PowerSeries ℤ) * PowerSeries.X ^ i * (1 - PowerSeries.X) ^ (2 - i) := by
  intro T hℓ Δ heq
  let g : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ := lssTwoGen 0 1
  have hg_ideal : lssTwoIdeal T ℚ = Ideal.ofList ([(g, 2)].map Prod.fst) := by
    rw [List.map_cons, List.map_nil, Ideal.ofList_singleton, lssTwoIdeal_def]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨u, v, hadj, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      fin_cases u <;> fin_cases v
      · exact absurd hadj ((SimpleGraph.pathGraph 2).loopless.irrefl 0)
      · exact dvd_rfl
      · rw [lssTwoGen_comm]; exact dvd_rfl
      · exact absurd hadj ((SimpleGraph.pathGraph 2).loopless.irrefl 1)
    · rintro _ hmem
      rw [Set.mem_singleton_iff.mp hmem]
      exact Ideal.subset_span ⟨0, 1, by decide, rfl⟩
  have hg_ne : g ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval fun s : Fin 2 ⊕ Fin 2 ↦
      match s with | Sum.inl _ => (1 : ℚ) | Sum.inr _ => 0) h0
    simp [g, lssTwoGen_def, xVar_apply, yVar_apply] at hev
  have hg_hom : g.IsHomogeneous 2 := by
    rw [show g = MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1) +
        MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) by
      simp [g, lssTwoGen_def, xVar_apply, yVar_apply]]
    exact ((MvPolynomial.isHomogeneous_X ℚ _).mul (MvPolynomial.isHomogeneous_X ℚ _)).add
      ((MvPolynomial.isHomogeneous_X ℚ _).mul (MvPolynomial.isHomogeneous_X ℚ _))
  have hg_reg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ)
      ([(g, 2)].map Prod.fst) := by
    rw [List.map_cons, List.map_nil, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact fun _ _ hab ↦ mul_left_cancel₀ hg_ne hab
  have hhilb := MvPolynomial.hilbertSeries_quotient_idealOfList_mul_one_sub_X_pow [(g, 2)]
    (fun p hp ↦ by simp only [List.mem_singleton] at hp; rw [hp]; exact hg_hom) hg_reg
  rw [← hg_ideal] at hhilb
  have hcard : Nat.card (Fin 2 ⊕ Fin 2) = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hcard] at hhilb
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hhilb
  have h1X_ne : (1 - PowerSeries.X : PowerSeries ℤ) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (PowerSeries.coeff 0) h0
    simp at hcoeff
  have hmul3 : GradedAlgebra.hilbertSeries ℚ
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 2 ⊕ Fin 2) ℚ)
          (lssTwoIdeal T ℚ)) *
        (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X) =
      1 + PowerSeries.X := by
    apply mul_right_cancel₀ h1X_ne
    calc GradedAlgebra.hilbertSeries ℚ
          (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 2 ⊕ Fin 2) ℚ)
            (lssTwoIdeal T ℚ)) * (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X) *
          (1 - PowerSeries.X)
        = GradedAlgebra.hilbertSeries ℚ
            (TauCeti.GradedAlgebra.quotientPiece
              (MvPolynomial.homogeneousSubmodule (Fin 2 ⊕ Fin 2) ℚ) (lssTwoIdeal T ℚ)) *
            (1 - PowerSeries.X) ^ 4 := by ring
      _ = 1 - PowerSeries.X ^ 2 := hhilb
      _ = (1 + PowerSeries.X) * (1 - PowerSeries.X) := by ring
  have hcoeff_lhs : PowerSeries.coeff 3
      (GradedAlgebra.hilbertSeries ℚ
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin 2 ⊕ Fin 2) ℚ)
          (lssTwoIdeal T ℚ)) * (1 - PowerSeries.X) ^ 2) = 2 :=
    coeff_three_mul_one_sub_X_eq_two hmul3
  have hcoeff_rhs : PowerSeries.coeff 3
      (∑ i ∈ Finset.range 3,
        (Δ.faceCount i : PowerSeries ℤ) * PowerSeries.X ^ i *
          (1 - PowerSeries.X) ^ (2 - i)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, pow_zero, pow_one, mul_one]
    have hC (m : ℕ) : (m : PowerSeries ℤ) = PowerSeries.C (m : ℤ) := by
      exact (map_natCast (PowerSeries.C (R := ℤ)) m).symm
    have hexp :
        (Δ.faceCount 0 : PowerSeries ℤ) * (1 - PowerSeries.X) ^ 2 +
          (Δ.faceCount 1 : PowerSeries ℤ) * PowerSeries.X * (1 - PowerSeries.X) +
          (Δ.faceCount 2 : PowerSeries ℤ) * PowerSeries.X ^ 2 =
        PowerSeries.C (Δ.faceCount 0 : ℤ) +
          PowerSeries.C ((Δ.faceCount 1 : ℤ) - 2 * Δ.faceCount 0) * PowerSeries.X +
          PowerSeries.C ((Δ.faceCount 0 : ℤ) - Δ.faceCount 1 + Δ.faceCount 2) *
            PowerSeries.X ^ 2 := by
      rw [hC, hC, hC, map_add, map_sub, map_sub, map_mul, map_ofNat]; ring
    rw [hexp, map_add, map_add, PowerSeries.coeff_C,
      show (3 : ℕ) = 2 + 1 from rfl, mul_comm (PowerSeries.C _ ) PowerSeries.X,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C,
      show (2 + 1 : ℕ) = 1 + 2 from rfl, PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_C]
    simp
  have hcon := congrArg (PowerSeries.coeff 3) heq
  omega

end PathTwoHilbertSeries

/-! ### 5. Eight-Vertex Tree Iterative Peeling Comparison -/

section EightVertexPeeling

/-- An 8-vertex tree with center `0`, leaves `1, 4, 5, 6, 7`, and degree-3 vertices `0, 2, 3`
(`0-1, 0-2, 0-3, 2-4, 2-5, 3-6, 3-7`). -/
def eightVertTree : SimpleGraph (Fin 8) where
  Adj u v :=
    ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
      (u = 2 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨ (u = 3 ∧ v = 6) ∨ (u = 3 ∧ v = 7)) ∨
    ((v = 0 ∧ u = 1) ∨ (v = 0 ∧ u = 2) ∨ (v = 0 ∧ u = 3) ∨
      (v = 2 ∧ u = 4) ∨ (v = 2 ∧ u = 5) ∨ (v = 3 ∧ u = 6) ∨ (v = 3 ∧ u = 7))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> omega⟩

/-- Adjacency characterization for `eightVertTree`. -/
@[simp]
theorem eightVertTree_adj (u v : Fin 8) :
    eightVertTree.Adj u v ↔
      ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
        (u = 2 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨ (u = 3 ∧ v = 6) ∨ (u = 3 ∧ v = 7)) ∨
      ((v = 0 ∧ u = 1) ∨ (v = 0 ∧ u = 2) ∨ (v = 0 ∧ u = 3) ∨
        (v = 2 ∧ u = 4) ∨ (v = 2 ∧ u = 5) ∨ (v = 3 ∧ u = 6) ∨ (v = 3 ∧ u = 7)) :=
  Iff.rfl

/-- Decidable adjacency instance for `eightVertTree`. -/
instance instDecidableRelEightVertTreeAdj : DecidableRel eightVertTree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
      (u = 2 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨ (u = 3 ∧ v = 6) ∨ (u = 3 ∧ v = 7)) ∨
    ((v = 0 ∧ u = 1) ∨ (v = 0 ∧ u = 2) ∨ (v = 0 ∧ u = 3) ∨
      (v = 2 ∧ u = 4) ∨ (v = 2 ∧ u = 5) ∨ (v = 3 ∧ u = 6) ∨ (v = 3 ∧ u = 7))))

/-- `eightVertTree` is a tree on `Fin 8`. -/
theorem eightVertTree_isTree : eightVertTree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hreach0 : ∀ v : Fin 8, eightVertTree.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact .refl 0
    · exact (by decide : eightVertTree.Adj 0 1).reachable
    · exact (by decide : eightVertTree.Adj 0 2).reachable
    · exact (by decide : eightVertTree.Adj 0 3).reachable
    · exact (by decide : eightVertTree.Adj 0 2).reachable.trans
        (by decide : eightVertTree.Adj 2 4).reachable
    · exact (by decide : eightVertTree.Adj 0 2).reachable.trans
        (by decide : eightVertTree.Adj 2 5).reachable
    · exact (by decide : eightVertTree.Adj 0 3).reachable.trans
        (by decide : eightVertTree.Adj 3 6).reachable
    · exact (by decide : eightVertTree.Adj 0 3).reachable.trans
        (by decide : eightVertTree.Adj 3 7).reachable
  refine ⟨⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩, ?_⟩
  have he : Nat.card eightVertTree.edgeSet = eightVertTree.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have he7 : eightVertTree.edgeFinset.card = 7 := by
    have h2 : 2 * eightVertTree.edgeFinset.card = 14 := by
      rw [SimpleGraph.two_mul_card_edgeFinset]; decide
    omega
  have hv8 : Nat.card (Fin 8) = 8 := by rw [Nat.card_eq_fintype_card]; decide
  omega

/-- Vertices belonging to maximal pendant paths of `T[H]`. -/
noncomputable def literalPendantVertsStep {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) : Finset V :=
  (pendantPathsFinset T H).biUnion id

/-- Definitional equation for `literalPendantVertsStep`. -/
theorem literalPendantVertsStep_def {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) :
    literalPendantVertsStep T H = (pendantPathsFinset T H).biUnion id := by rfl

/-- Unconditional single-step neighborhood attachment set `N_{T[H]}(P) \ P`. -/
noncomputable def literalAttachStep {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) : Finset V :=
  H.filter fun q ↦
    q ∉ literalPendantVertsStep T H ∧ ∃ p ∈ literalPendantVertsStep T H, T.Adj p q

/-- Definitional equation for `literalAttachStep`. -/
theorem literalAttachStep_def {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) :
    literalAttachStep T H = H.filter fun q ↦
      q ∉ literalPendantVertsStep T H ∧ ∃ p ∈ literalPendantVertsStep T H, T.Adj p q := by rfl

/-- Membership characterization for `literalAttachStep`. -/
@[simp]
theorem mem_literalAttachStep {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H : Finset V} {q : V} :
    q ∈ literalAttachStep T H ↔
      q ∈ H ∧ q ∉ literalPendantVertsStep T H ∧
        ∃ p ∈ literalPendantVertsStep T H, T.Adj p q := by
  rw [literalAttachStep_def, Finset.mem_filter]

/-- Remaining vertices after one unconditional peeling step on `H`. -/
noncomputable def literalRemainStep {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) : Finset V :=
  H \ (literalPendantVertsStep T H ∪ literalAttachStep T H)

/-- Definitional equation for `literalRemainStep`. -/
theorem literalRemainStep_def {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) :
    literalRemainStep T H = H \ (literalPendantVertsStep T H ∪ literalAttachStep T H) := by rfl

private lemma induce_degree_eq_card_filter_local {V : Type*} {T : SimpleGraph V}
    [DecidableRel T.Adj] {H : Finset V} {v : V} (hv : v ∈ H) :
    (T.induce (H : Set V)).degree ⟨v, hv⟩ = (H.filter (T.Adj v)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1)
    (fun w hw ↦ Finset.mem_filter.mpr
      ⟨w.2, SimpleGraph.induce_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).1⟩,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2, rfl⟩)

private lemma eightVertTree_deg_univ (v : Fin 8) :
    (eightVertTree.induce ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))).degree
        ⟨v, Finset.mem_univ v⟩ =
      ((Finset.univ : Finset (Fin 8)).filter (eightVertTree.Adj v)).card :=
  induce_degree_eq_card_filter_local (Finset.mem_univ v)

private lemma connected_singleton_induce {V : Type*} (T : SimpleGraph V) (v : V) :
    (T.induce (({v} : Finset V) : Set V)).Connected := by
  have : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  have ha : a.1 = v := Finset.mem_singleton.mp a.2
  have hb : b.1 = v := Finset.mem_singleton.mp b.2
  rw [show a = b from Subtype.ext (ha.trans hb.symm)]

private lemma pendantPathsFinset_eightVertTree_univ :
    pendantPathsFinset eightVertTree Finset.univ =
      ({({1} : Finset (Fin 8)), {4}, {5}, {6}, {7}} : Finset (Finset (Fin 8))) := by
  ext C
  rw [mem_pendantPathsFinset]
  constructor
  · intro hC
    have hsub : C ⊆ ({1, 4, 5, 6, 7} : Finset (Fin 8)) := fun v hv ↦ by
      have hle2 := hC.degree_le_two hv
      rw [eightVertTree_deg_univ v] at hle2
      fin_cases v <;> first | decide | exact absurd hle2 (by decide)
    obtain ⟨c₀, hc₀⟩ := hC.nonempty
    have hc₀L : c₀ ∈ ({1, 4, 5, 6, 7} : Finset (Fin 8)) := hsub hc₀
    have hnot_adj : ∀ a ∈ ({1, 4, 5, 6, 7} : Finset (Fin 8)),
        ∀ b ∈ ({1, 4, 5, 6, 7} : Finset (Fin 8)), ¬ eightVertTree.Adj a b := by decide
    have hCeq : C = {c₀} := by
      ext x
      refine ⟨fun hx ↦ Finset.mem_singleton.mpr ?_, fun hx ↦ (Finset.mem_singleton.mp hx) ▸ hc₀⟩
      obtain ⟨w⟩ := hC.connected ⟨c₀, hc₀⟩ ⟨x, hx⟩
      cases w with
      | nil => rfl
      | @cons _ b _ hab _ => exact absurd hab (hnot_adj c₀ hc₀L b.1 (hsub b.2))
    rw [hCeq]
    fin_cases c₀ <;> simp_all
  · intro hC
    have hmem : ∀ v ∈ ({1, 4, 5, 6, 7} : Finset (Fin 8)),
        IsPendantPath eightVertTree Finset.univ {v} := by
      intro v hv
      rw [isPendantPath_def]
      refine ⟨⟨v, Finset.mem_singleton_self v⟩, Finset.subset_univ _,
        connected_singleton_induce eightVertTree v, ?_, ?_, ?_⟩
      · intro u
        have hu : u.1 = v := Finset.mem_singleton.mp u.2
        change (eightVertTree.induce ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))).degree
          ⟨u.1, Finset.mem_univ u.1⟩ ≤ 2
        rw [eightVertTree_deg_univ u.1, hu]
        clear u hu
        fin_cases v <;> first | exact absurd hv (by decide) | decide
      · refine ⟨⟨v, Finset.mem_singleton_self v⟩, ?_⟩
        change (eightVertTree.induce ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))).degree
          ⟨v, Finset.mem_univ v⟩ ≤ 1
        rw [eightVertTree_deg_univ v]
        fin_cases v <;> first | exact absurd hv (by decide) | decide
      · intro c hc w hw hadj
        have hcv : c = v := Finset.mem_singleton.mp hc
        rw [hcv] at hadj
        change 3 ≤ (eightVertTree.induce ((Finset.univ : Finset (Fin 8)) : Set (Fin 8))).degree
          ⟨w, Finset.mem_univ w⟩
        rw [eightVertTree_deg_univ w]
        fin_cases v <;> fin_cases w <;>
          first | exact absurd hv (by decide) | exact absurd hadj (by decide) | decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl <;> exact hmem _ (by decide)

private lemma eightVertTree_repairedAttachStep_univ :
    repairedAttachStep eightVertTree Finset.univ = {2, 3} := by
  ext q
  rw [mem_repairedAttachStep, pendantPathsFinset_eightVertTree_univ]
  have hbi : ({({1} : Finset (Fin 8)), {4}, {5}, {6}, {7}} : Finset (Finset (Fin 8))).biUnion id =
      {1, 4, 5, 6, 7} := by decide
  rw [hbi]
  fin_cases q <;> simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
    Fin.isValue] <;> decide

private lemma eightVertTree_repairedPendantPathsStep_univ :
    repairedPendantPathsStep eightVertTree Finset.univ =
      ({({4} : Finset (Fin 8)), {5}, {6}, {7}} : Finset (Finset (Fin 8))) := by
  ext C
  rw [mem_repairedPendantPathsStep, ← mem_pendantPathsFinset, pendantPathsFinset_eightVertTree_univ]
  simp only [eightVertTree_repairedAttachStep_univ, Finset.mem_insert, Finset.mem_singleton]
  have h4567 : ∀ v ∈ ({4, 5, 6, 7} : Finset (Fin 8)),
      ∀ q : Fin 8, eightVertTree.Adj v q → q = 2 ∨ q = 3 := by decide
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl, hq⟩
    · have h0 := hq 1 (by decide) 0 (by decide) (by decide)
      simp at h0
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), fun c hc q _ hadj ↦
        (Finset.mem_singleton.mp hc ▸ h4567 4 (by decide) q) hadj⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun c hc q _ hadj ↦
        (Finset.mem_singleton.mp hc ▸ h4567 5 (by decide) q) hadj⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun c hc q _ hadj ↦
        (Finset.mem_singleton.mp hc ▸ h4567 6 (by decide) q) hadj⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), fun c hc q _ hadj ↦
        (Finset.mem_singleton.mp hc ▸ h4567 7 (by decide) q) hadj⟩

private lemma eightVertTree_levelH_two :
    pendantDecompLevelH eightVertTree 2 = ({0, 1} : Finset (Fin 8)) := by
  rw [pendantDecompLevelH_succ_eq_repairedRemainStep eightVertTree le_rfl,
    pendantDecompLevelH_one, repairedRemainStep_def, repairedPendantVertsStep_def,
    eightVertTree_repairedPendantPathsStep_univ, eightVertTree_repairedAttachStep_univ]
  decide

private lemma pair01_elem_cases (a : (({0, 1} : Finset (Fin 8)) : Set (Fin 8))) :
    a = ⟨0, by decide⟩ ∨ a = ⟨1, by decide⟩ := by
  rcases a with ⟨a, ha⟩
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl
  all_goals exact absurd ha (by decide)

private lemma pendantPathsFinset_eightVertTree_pair01 :
    pendantPathsFinset eightVertTree ({0, 1} : Finset (Fin 8)) = {({0, 1} : Finset (Fin 8))} := by
  ext C
  rw [mem_pendantPathsFinset, Finset.mem_singleton]
  have hdeg0 : (eightVertTree.induce (({0, 1} : Finset (Fin 8)) : Set (Fin 8))).degree
      ⟨0, by decide⟩ = 1 := by
    rw [induce_degree_eq_card_filter_local (by decide)]; decide
  have hdeg1 : (eightVertTree.induce (({0, 1} : Finset (Fin 8)) : Set (Fin 8))).degree
      ⟨1, by decide⟩ = 1 := by
    rw [induce_degree_eq_card_filter_local (by decide)]; decide
  constructor
  · intro hC
    have hsub : C ⊆ ({0, 1} : Finset (Fin 8)) := hC.subset
    by_contra hne
    have hne_empty := Finset.nonempty_iff_ne_empty.mp hC.nonempty
    have hcases : C = {0} ∨ C = {1} := by
      rcases em (0 ∈ C) with h0 | h0 <;> rcases em (1 ∈ C) with h1 | h1
      · exfalso; apply hne; ext x
        exact ⟨fun hx ↦ hsub hx, fun hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption⟩
      · left; ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ (Finset.mem_singleton.mp hx) ▸ h0⟩
        have hxs := hsub hx; fin_cases x <;> simp_all
      · right; ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ (Finset.mem_singleton.mp hx) ▸ h1⟩
        have hxs := hsub hx; fin_cases x <;> simp_all
      · exfalso; apply hne_empty; ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx; have hxs := hsub hx; fin_cases x <;> simp_all
    rcases hcases with rfl | rfl
    · have h3 := hC.three_le_degree_of_adj (by decide : (0 : Fin 8) ∈ ({0} : Finset (Fin 8)))
        (by decide : (1 : Fin 8) ∈ ({0, 1} : Finset (Fin 8)) \ {0}) (by decide)
      rw [show (⟨1, _⟩ : (({0, 1} : Finset (Fin 8)) : Set (Fin 8))) = ⟨1, by decide⟩ from rfl,
        hdeg1] at h3
      omega
    · have h3 := hC.three_le_degree_of_adj (by decide : (1 : Fin 8) ∈ ({1} : Finset (Fin 8)))
        (by decide : (0 : Fin 8) ∈ ({0, 1} : Finset (Fin 8)) \ {1}) (by decide)
      rw [show (⟨0, _⟩ : (({0, 1} : Finset (Fin 8)) : Set (Fin 8))) = ⟨0, by decide⟩ from rfl,
        hdeg0] at h3
      omega
  · rintro rfl
    rw [isPendantPath_def]
    refine ⟨by decide, Finset.Subset.rfl, ?_, ?_, ⟨⟨0, by decide⟩, by rw [hdeg0]⟩, ?_⟩
    · have : Nonempty (({0, 1} : Finset (Fin 8)) : Set (Fin 8)) := ⟨⟨0, by decide⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      have hadj01 : (eightVertTree.induce (({0, 1} : Finset (Fin 8)) : Set (Fin 8))).Adj
          ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
      rcases pair01_elem_cases a with rfl | rfl <;> rcases pair01_elem_cases b with rfl | rfl
      · exact .refl _
      · exact hadj01.reachable
      · exact hadj01.symm.reachable
      · exact .refl _
    · intro v
      rcases pair01_elem_cases v with rfl | rfl
      · change (eightVertTree.induce (({0, 1} : Finset (Fin 8)) : Set (Fin 8))).degree
          ⟨0, by decide⟩ ≤ 2
        rw [hdeg0]; decide
      · change (eightVertTree.induce (({0, 1} : Finset (Fin 8)) : Set (Fin 8))).degree
          ⟨1, by decide⟩ ≤ 2
        rw [hdeg1]; decide
    · intro c _ w hw; simp at hw

private lemma eightVertTree_repairedAttachStep_pair01 :
    repairedAttachStep eightVertTree ({0, 1} : Finset (Fin 8)) = ∅ := by
  ext q
  rw [mem_repairedAttachStep, pendantPathsFinset_eightVertTree_pair01]
  have hbi : ({({0, 1} : Finset (Fin 8))} : Finset (Finset (Fin 8))).biUnion id = {0, 1} := by
    decide
  rw [hbi]
  fin_cases q <;> decide

private lemma eightVertTree_repairedPendantPathsStep_pair01 :
    repairedPendantPathsStep eightVertTree ({0, 1} : Finset (Fin 8)) =
      {({0, 1} : Finset (Fin 8))} := by
  ext C
  rw [mem_repairedPendantPathsStep, ← mem_pendantPathsFinset,
    pendantPathsFinset_eightVertTree_pair01, Finset.mem_singleton]
  exact ⟨And.left, fun h ↦ ⟨h, fun c hc q hq ↦ absurd hq (by subst h; simp)⟩⟩

private lemma eightVertTree_levelH_ge_three {i : ℕ} (hi : 3 ≤ i) :
    pendantDecompLevelH eightVertTree i = ∅ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  induction k with
  | zero =>
    rw [zero_add, pendantDecompLevelH_succ_eq_repairedRemainStep eightVertTree (by decide),
      eightVertTree_levelH_two, repairedRemainStep_def, repairedPendantVertsStep_def,
      eightVertTree_repairedPendantPathsStep_pair01, eightVertTree_repairedAttachStep_pair01]
    decide
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega,
      pendantDecompLevelH_succ_eq_repairedRemainStep eightVertTree (by omega),
      ih (by omega), repairedRemainStep_def]
    simp

private lemma biUnion_range_nine {α : Type*} [DecidableEq α] (f : ℕ → Finset α)
    (hf0 : f 0 = ∅) (hf3 : ∀ i, 3 ≤ i → f i = ∅) :
    (Finset.range 9).biUnion f = f 1 ∪ f 2 := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨i, _, hxi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi3
    · rw [hf0] at hxi; exact absurd hxi (Finset.notMem_empty _)
    · exact Finset.mem_union_left _ hxi
    · exact Finset.mem_union_right _ hxi
    · rw [hf3 i hi3] at hxi; exact absurd hxi (Finset.notMem_empty _)
  · intro hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact ⟨1, by decide, h1⟩
    · exact ⟨2, by decide, h2⟩

private lemma eightVertTree_pendantDecompPaths :
    pendantDecompPaths eightVertTree =
      ({({4} : Finset (Fin 8)), {5}, {6}, {7}, {0, 1}} : Finset (Finset (Fin 8))) := by
  have h1 : pendantDecompPathsAt eightVertTree 1 = {({4} : Finset (Fin 8)), {5}, {6}, {7}} := by
    rw [pendantDecompPathsAt_succ, pendantDecompLevelH_one,
      eightVertTree_repairedPendantPathsStep_univ]
  have h2 : pendantDecompPathsAt eightVertTree 2 = {({0, 1} : Finset (Fin 8))} := by
    rw [pendantDecompPathsAt_succ, eightVertTree_levelH_two,
      eightVertTree_repairedPendantPathsStep_pair01]
  have hge : ∀ i, 3 ≤ i → pendantDecompPathsAt eightVertTree i = ∅ := fun i hi ↦ by
    cases i with
    | zero => omega
    | succ m =>
      rw [pendantDecompPathsAt_succ, eightVertTree_levelH_ge_three hi,
        Finset.eq_empty_iff_forall_notMem]
      intro C hC
      exact Finset.notMem_empty _ ((mem_repairedPendantPathsStep.mp hC).1.subset
        (mem_repairedPendantPathsStep.mp hC).1.nonempty.choose_spec)
  rw [pendantDecompPaths_def, show Fintype.card (Fin 8) + 1 = 9 from by decide,
    biUnion_range_nine _ (pendantDecompPathsAt_zero _) hge, h1, h2]
  decide

/-- On `eightVertTree`, the literal single-step peeling removes all vertices at step 1
(`literalRemainStep = ∅`) with `5` pendant paths, `5` pendant vertices, total `10`, and
attachment vertex `0` having only `1` pendant-path neighbor; meanwhile the repaired decomposition
achieves `11` (`|P| + |P*| = 6 + 5 = 11`, realized by `dFunc eightVertTree {0, 1, 4, 5, 6, 7}`). -/
theorem eightVertTree_literal_peeling_fails :
    literalRemainStep eightVertTree Finset.univ = ∅ ∧
      (pendantPathsFinset eightVertTree Finset.univ).card = 5 ∧
      (literalPendantVertsStep eightVertTree Finset.univ).card = 5 ∧
      (literalPendantVertsStep eightVertTree Finset.univ).card +
        (pendantPathsFinset eightVertTree Finset.univ).card = 10 ∧
      (0 : Fin 8) ∈ literalAttachStep eightVertTree Finset.univ ∧
      ((literalPendantVertsStep eightVertTree Finset.univ).filter (eightVertTree.Adj 0)).card = 1 ∧
      (pendantDecompVerts eightVertTree).card + (pendantDecompPaths eightVertTree).card = 11 ∧
      dFunc eightVertTree {0, 1, 4, 5, 6, 7} = 11 ∧
      Finset.univ.sup (dFunc eightVertTree) = 11 := by
  have hpall : literalPendantVertsStep eightVertTree Finset.univ = {1, 4, 5, 6, 7} := by
    rw [literalPendantVertsStep_def, pendantPathsFinset_eightVertTree_univ]; decide
  have hatt : literalAttachStep eightVertTree Finset.univ = {0, 2, 3} := by
    ext q
    rw [mem_literalAttachStep, hpall]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]
    fin_cases q <;> decide
  have hrem : literalRemainStep eightVertTree Finset.univ = ∅ := by
    rw [literalRemainStep_def, hpall, hatt]; decide
  have hcardP : (pendantPathsFinset eightVertTree Finset.univ).card = 5 := by
    rw [pendantPathsFinset_eightVertTree_univ]; decide
  have hcardV : (literalPendantVertsStep eightVertTree Finset.univ).card = 5 := by
    rw [hpall]; decide
  have h0_mem : (0 : Fin 8) ∈ literalAttachStep eightVertTree Finset.univ := by
    rw [hatt]; decide
  have h0_deg : ((literalPendantVertsStep eightVertTree Finset.univ).filter
      (eightVertTree.Adj 0)).card = 1 := by
    rw [hpall]; decide
  have hrepPaths : (pendantDecompPaths eightVertTree).card = 5 := by
    rw [eightVertTree_pendantDecompPaths]; decide
  have hrepVertsSet : pendantDecompVerts eightVertTree = {0, 1, 4, 5, 6, 7} := by
    rw [pendantDecompVerts_eq_biUnion_pendantDecompPaths, eightVertTree_pendantDecompPaths]; decide
  have hrepVerts : (pendantDecompVerts eightVertTree).card = 6 := by
    rw [hrepVertsSet]; decide
  have hsum : (pendantDecompVerts eightVertTree).card + (pendantDecompPaths eightVertTree).card =
      11 := by omega
  have hd : dFunc eightVertTree {0, 1, 4, 5, 6, 7} = 11 := by
    rw [← hrepVertsSet, dFunc_pendantDecompVerts, hsum]
  have hsup : Finset.univ.sup (dFunc eightVertTree) = 11 := by
    rw [sup_dFunc_eq_card_pendantDecomp eightVertTree_isTree.isAcyclic, hsum]
  exact ⟨hrem, hcardP, hcardV, by omega, h0_mem, h0_deg, hsum, hd, hsup⟩

end EightVertexPeeling

end Papers.arxiv_2305_18587
