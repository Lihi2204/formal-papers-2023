module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Lin, Shaowei Cai, Mengchuan Zou, and Jinkun Lin, "New Characterizations and Efficient Local
Search for General Integer Linear Programming", arXiv:2305.00188v1,
https://arxiv.org/abs/2305.00188. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_00188.TightMove
public import Papers.arxiv_2305_00188.LiftMove
public import Mathlib.Logic.Relation

import Mathlib.Tactic.Linarith

/-!
# Theoretical Analysis of Boundary Solutions and Local-ILP Operators

This module formalizes Section 8 (*Theoretical Aspects of Our Algorithm*) and Appendix A of
Lin, Cai, Zou, and Lin, *New Characterizations and Efficient Local Search for General Integer
Linear Programming* (`arXiv:2305.00188v1`):

- **Proposition 1**: `isBoundaryILP_of_isOptimal`,
  `sInf_obj_boundarySetILP_eq_feasibleSet`, `isBoundaryBounded_of_isOptimal`,
  `sInf_obj_boundarySetBounded_eq_feasibleSet`.
- **Fact 3**: `mindeltaCounterexampleA`, `mindeltaCounterexampleB`,
  `fact_mindelta_counterexample`, `mindeltaCounterexample_standing_hyps_witness`, and the sharp
  exposed-point repair `isOptimal_and_isBoundary_of_strictly_separated`.
- **Fact 4**: `isBoundaryBounded_of_isBinary`.
- **Proposition 2**: `isBoundary_tightMove_of_isFeasible`.
- **Proposition 3**: `isBoundary_liftMove_of_bddBelow`,
  `isBoundary_liftMove_of_exists_isOptimal`, `liftMoveZeroCoeffInstance`, and
  `liftMove_interior_counterexample_of_c_eq_zero`.
- **Proposition 4**: `LocalILPStep`,
  `not_isFeasible_unitIncMove_of_no_pos_liftScore`, `isBoundary_of_localILPStep`,
  `isBoundary_of_localILPStep_of_exists_isOptimal`, `isBoundary_of_localILPTrajectory`, and
  `sampleTwoVarInstance_liftMove_reaches_optimal`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_00188

open Optimization.IntegerProgramming

/-! ### Proposition 1: Every optimal solution is a boundary solution -/

/-- For any general-form ILP instance with at least one nonzero objective coefficient
($\exists j,\, c_j \ne 0$), every optimal solution is a boundary solution. -/
theorem isBoundaryILP_of_isOptimal {m n : Type*} [Fintype n] (Q : ILPInstance m n)
    (hc : ∃ j : n, Q.c j ≠ 0) {x : n → ℤ} (hopt : Q.IsOptimal x) :
    isBoundaryILP Q x := by
  classical
  rcases hc with ⟨j, hcj⟩
  rw [isBoundaryILP_iff_exists_single]
  refine ⟨hopt.1, j, ?_⟩
  rcases lt_or_gt_of_ne hcj with hneg | hpos
  · left
    intro hfeas
    have hle := hopt.2 (x + Pi.single j 1) hfeas
    rw [Q.obj_add_single] at hle
    linarith
  · right
    intro hfeas
    have hle := hopt.2 (x - Pi.single j 1) hfeas
    rw [Q.obj_sub_single] at hle
    linarith

/-- Whenever an optimal solution exists and at least one objective coefficient is nonzero, the
infimum of the objective value over $\delta(P)$ equals the infimum over $P \cap \mathbb{Z}^n$. -/
theorem sInf_obj_boundarySetILP_eq_feasibleSet {m n : Type*} [Fintype n] (Q : ILPInstance m n)
    (hc : ∃ j : n, Q.c j ≠ 0) (hopt : ∃ x : n → ℤ, Q.IsOptimal x) :
    sInf (Q.obj '' boundarySetILP Q) = sInf (Q.obj '' Q.feasibleSet) := by
  rcases hopt with ⟨x, hx⟩
  have hxb : x ∈ boundarySetILP Q :=
    (mem_boundarySetILP_iff Q).mpr (isBoundaryILP_of_isOptimal Q hc hx)
  have hfeas_eq : sInf (Q.obj '' Q.feasibleSet) = Q.obj x := by
    apply le_antisymm
    · exact csInf_le ⟨Q.obj x, fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hx.2 y hy⟩ ⟨x, hx.1, rfl⟩
    · exact le_csInf ⟨Q.obj x, x, hx.1, rfl⟩ (fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hx.2 y hy)
  have hbd_eq : sInf (Q.obj '' boundarySetILP Q) = Q.obj x := by
    apply le_antisymm
    · exact csInf_le ⟨Q.obj x, fun _ ⟨y, hy, hyEq⟩ ↦
        hyEq ▸ hx.2 y ((isBoundaryILP_def Q y).mp ((mem_boundarySetILP_iff Q).mp hy)).1⟩
        ⟨x, hxb, rfl⟩
    · exact le_csInf ⟨Q.obj x, x, hxb, rfl⟩ (fun _ ⟨y, hy, hyEq⟩ ↦
        hyEq ▸ hx.2 y ((isBoundaryILP_def Q y).mp ((mem_boundarySetILP_iff Q).mp hy)).1)
  rw [hbd_eq, hfeas_eq]

/-- For any bounded ILP instance with at least one nonzero objective coefficient, every optimal
solution is a boundary solution. -/
theorem isBoundaryBounded_of_isOptimal {m n : Type*} [Fintype n] (Q : BoundedILPInstance m n)
    (hc : ∃ j : n, Q.c j ≠ 0) {x : n → ℤ} (hopt : Q.IsOptimal x) :
    isBoundaryBounded Q x := by
  rw [← toFullILP_isBoundary_iff]
  exact isBoundaryILP_of_isOptimal Q.toFullILP hc ((Q.toFullILP_isOptimal_iff x).mpr hopt)

/-- For any bounded ILP instance with a nonzero objective coefficient and an optimal solution, the
infimum of the objective over $\delta(P)$ equals the infimum over the full feasible set. -/
theorem sInf_obj_boundarySetBounded_eq_feasibleSet {m n : Type*} [Fintype n]
    (Q : BoundedILPInstance m n) (hc : ∃ j : n, Q.c j ≠ 0)
    (hopt : ∃ x : n → ℤ, Q.IsOptimal x) :
    sInf (Q.obj '' boundarySetBounded Q) = sInf (Q.obj '' Q.feasibleSet) := by
  have hfeq : Q.toFullILP.feasibleSet = Q.feasibleSet := by
    ext y; simp [ILPInstance.feasibleSet_def, BoundedILPInstance.feasibleSet_def]
  have hbeq : boundarySetILP Q.toFullILP = boundarySetBounded Q := by
    ext y; simp
  have hopt' : ∃ x : n → ℤ, Q.toFullILP.IsOptimal x := by
    rcases hopt with ⟨x, hx⟩
    exact ⟨x, (Q.toFullILP_isOptimal_iff x).mpr hx⟩
  have hobj_eq : Q.toFullILP.obj = Q.obj := funext Q.toFullILP_obj
  have h := sInf_obj_boundarySetILP_eq_feasibleSet Q.toFullILP hc hopt'
  simpa [hfeq, hbeq, hobj_eq] using h

/-- Section 8.1, Remark 1: For any general-form ILP instance with at least one nonzero objective
coefficient, every optimal solution belongs to the boundary set `boundarySetILP Q`. -/
theorem optimalSet_subset_boundarySetILP {m n : Type*} [Fintype n] (Q : ILPInstance m n)
    (hc : ∃ j : n, Q.c j ≠ 0) :
    {x : n → ℤ | Q.IsOptimal x} ⊆ boundarySetILP Q :=
  fun _ hx ↦ (mem_boundarySetILP_iff Q).mpr (isBoundaryILP_of_isOptimal Q hc hx)

/-- Section 8.1, Remark 1 (bounded form): For any bounded ILP instance with at least one nonzero
objective coefficient, every optimal solution belongs to `boundarySetBounded Q`. -/
theorem optimalSet_subset_boundarySetBounded {m n : Type*} [Fintype n] (Q : BoundedILPInstance m n)
    (hc : ∃ j : n, Q.c j ≠ 0) :
    {x : n → ℤ | Q.IsOptimal x} ⊆ boundarySetBounded Q :=
  fun _ hx ↦ (mem_boundarySetBounded_iff Q).mpr (isBoundaryBounded_of_isOptimal Q hc hx)

/-! ### Fact 3: Counterexamples and sharp exposed-point repair -/

/-- Constraint matrix for the 2-variable rational triangle
$P = \{ (x_0, x_1) \in \mathbb{R}^2 \mid -3 x_0 + 2 x_1 \le 1,\; 3 x_0 + x_1 \le 5,\;
-x_1 \le 1 \}$. -/
@[expose] def mindeltaCounterexampleA : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -3
    | 0, 1 => 2
    | 1, 0 => 3
    | 1, 1 => 1
    | 2, 0 => 0
    | 2, 1 => -1

/-- Right-hand side vector for the 2-variable rational triangle
$P = \{ (x_0, x_1) \in \mathbb{R}^2 \mid -3 x_0 + 2 x_1 \le 1,\; 3 x_0 + x_1 \le 5,\;
-x_1 \le 1 \}$. -/
@[expose] def mindeltaCounterexampleB : Fin 3 → ℝ := ![1, 5, 1]

private lemma mindelta_isFeasible_iff (c : Fin 2 → ℝ) (x : Fin 2 → ℤ) :
    (⟨mindeltaCounterexampleA, mindeltaCounterexampleB, c⟩ :
      ILPInstance (Fin 3) (Fin 2)).IsFeasible x ↔
      -3 * x 0 + 2 * x 1 ≤ 1 ∧ 3 * x 0 + x 1 ≤ 5 ∧ -x 1 ≤ 1 := by
  rw [ILPInstance.isFeasible_iff_forall_satisfiesConstraint]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [ILPInstance.satisfiesConstraint_def, mindeltaCounterexampleA,
      mindeltaCounterexampleB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Pi.intCastAddMonoidHom_apply] at h0 h1 h2
    norm_num at h0 h1 h2
    refine ⟨Int.cast_le (R := ℝ).mp (by push_cast; linarith),
      Int.cast_le (R := ℝ).mp (by push_cast; linarith),
      Int.cast_le (R := ℝ).mp (by push_cast; linarith)⟩
  · intro ⟨h0, h1, h2⟩ i
    have h0R : ((-3 * x 0 + 2 * x 1 : ℤ) : ℝ) ≤ (1 : ℤ) := Int.cast_le.mpr h0
    have h1R : ((3 * x 0 + x 1 : ℤ) : ℝ) ≤ (5 : ℤ) := Int.cast_le.mpr h1
    have h2R : ((-x 1 : ℤ) : ℝ) ≤ (1 : ℤ) := Int.cast_le.mpr h2
    push_cast at h0R h1R h2R
    fin_cases i <;>
      · simp only [ILPInstance.satisfiesConstraint_def, mindeltaCounterexampleA,
          mindeltaCounterexampleB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Pi.intCastAddMonoidHom_apply]
        norm_num
        linarith

/-- Refutation of the unrestricted literal statement of Fact 3: on the
rational triangle `mindeltaCounterexampleA` / `mindeltaCounterexampleB`, `(0, 0)` is a boundary
point ($(0, 1) \notin P$), yet optimality of `(0, 0)` forces $c = 0$; hence no nonzero linear
objective makes `(0, 0)` optimal and no linear objective makes `(0, 0)` uniquely optimal. -/
theorem fact_mindelta_counterexample :
    (∀ c : Fin 2 → ℝ,
      let Q : ILPInstance (Fin 3) (Fin 2) :=
        ⟨mindeltaCounterexampleA, mindeltaCounterexampleB, c⟩
      isBoundaryILP Q ![0, 0] ∧ (Q.IsOptimal ![0, 0] → c = 0)) ∧
    (¬ ∃ c : Fin 2 → ℝ, (∃ j : Fin 2, c j ≠ 0) ∧
      (⟨mindeltaCounterexampleA, mindeltaCounterexampleB, c⟩ :
        ILPInstance (Fin 3) (Fin 2)).IsOptimal ![0, 0]) ∧
    (¬ ∃ c : Fin 2 → ℝ,
      let Q : ILPInstance (Fin 3) (Fin 2) :=
        ⟨mindeltaCounterexampleA, mindeltaCounterexampleB, c⟩
      Q.IsOptimal ![0, 0] ∧ ∀ y, Q.IsOptimal y → y = ![0, 0]) := by
  have hmain : ∀ c : Fin 2 → ℝ,
      let Q : ILPInstance (Fin 3) (Fin 2) :=
        ⟨mindeltaCounterexampleA, mindeltaCounterexampleB, c⟩
      isBoundaryILP Q ![0, 0] ∧ (Q.IsOptimal ![0, 0] → c = 0) := by
    intro c
    let Q : ILPInstance (Fin 3) (Fin 2) := ⟨mindeltaCounterexampleA, mindeltaCounterexampleB, c⟩
    have h00 : Q.IsFeasible ![0, 0] := (mindelta_isFeasible_iff c ![0, 0]).mpr (by decide)
    have hbd : isBoundaryILP Q ![0, 0] := by
      rw [isBoundaryILP_iff_exists_single]
      refine ⟨h00, 1, Or.inl ?_⟩
      intro h01
      have h01' := (mindelta_isFeasible_iff c _).mp h01
      simp at h01'
    refine ⟨hbd, fun hopt ↦ ?_⟩
    have ho1 := hopt.2 _ ((mindelta_isFeasible_iff c ![-1, -1]).mpr (by decide))
    have ho2 := hopt.2 _ ((mindelta_isFeasible_iff c ![2, -1]).mpr (by decide))
    have ho3 := hopt.2 _ ((mindelta_isFeasible_iff c ![1, 2]).mpr (by decide))
    simp only [ILPInstance.obj_def, dotProduct, Fin.sum_univ_two,
      Pi.intCastAddMonoidHom_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero,
      Int.cast_one, Int.cast_neg, Int.cast_ofNat] at ho1 ho2 ho3
    ext j
    fin_cases j
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
  refine ⟨hmain, ?_, ?_⟩
  · rintro ⟨c, ⟨j, hcj⟩, hopt⟩
    exact hcj (congrFun ((hmain c).2 hopt) j)
  · rintro ⟨c, hopt, huniq⟩
    have hc0 : c = 0 := (hmain c).2 hopt
    let Q : ILPInstance (Fin 3) (Fin 2) := ⟨mindeltaCounterexampleA, mindeltaCounterexampleB, c⟩
    have hopt_alt : Q.IsOptimal ![-1, -1] := by
      refine ⟨(mindelta_isFeasible_iff c ![-1, -1]).mpr (by decide), fun y _ ↦ ?_⟩
      simp [Q, ILPInstance.obj_def, hc0]
    have h0 : (-1 : ℤ) = 0 := congrFun (huniq ![-1, -1] hopt_alt) 0
    omega

/-- Non-vacuity witness for the Section 8.1 standing assumptions on `mindeltaCounterexampleA` /
`mindeltaCounterexampleB`: every variable appears with a nonzero coefficient in at least one
constraint, and for every $c \in \mathbb{R}^2$ a finite optimal integer solution exists. -/
theorem mindeltaCounterexample_standing_hyps_witness :
    (∀ j : Fin 2, ∃ i : Fin 3, mindeltaCounterexampleA i j ≠ 0) ∧
    (∀ c : Fin 2 → ℝ, ∃ xStar : Fin 2 → ℤ,
      (⟨mindeltaCounterexampleA, mindeltaCounterexampleB, c⟩ :
        ILPInstance (Fin 3) (Fin 2)).IsOptimal xStar) := by
  refine ⟨fun j ↦ ?_, fun c ↦ ?_⟩
  · fin_cases j <;> exact ⟨0, by simp [mindeltaCounterexampleA]⟩
  · let Q : ILPInstance (Fin 3) (Fin 2) := ⟨mindeltaCounterexampleA, mindeltaCounterexampleB, c⟩
    let box : Finset (Fin 2 → ℤ) :=
      ((Finset.Icc (-1 : ℤ) 2) ×ˢ (Finset.Icc (-1 : ℤ) 2)).image (fun p : ℤ × ℤ ↦ ![p.1, p.2])
    let S : Finset (Fin 2 → ℤ) :=
      box.filter (fun y ↦ -3 * y 0 + 2 * y 1 ≤ 1 ∧ 3 * y 0 + y 1 ≤ 5 ∧ -y 1 ≤ 1)
    have hmem_box : ∀ y : Fin 2 → ℤ,
        (-3 * y 0 + 2 * y 1 ≤ 1 ∧ 3 * y 0 + y 1 ≤ 5 ∧ -y 1 ≤ 1) → y ∈ box := by
      intro y ⟨h0, h1, h2⟩
      refine Finset.mem_image.mpr ⟨(y 0, y 1), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      ext k; fin_cases k <;> rfl
    have h00_mem : (![0, 0] : Fin 2 → ℤ) ∈ S :=
      Finset.mem_filter.mpr ⟨hmem_box ![0, 0] (by decide), by decide⟩
    rcases Finset.exists_min_image S Q.obj ⟨![0, 0], h00_mem⟩ with ⟨xStar, hxS, hmin⟩
    refine ⟨xStar, (mindelta_isFeasible_iff c xStar).mpr (Finset.mem_filter.mp hxS).2,
      fun y hy ↦ ?_⟩
    have hyProp := (mindelta_isFeasible_iff c y).mp hy
    exact hmin y (Finset.mem_filter.mpr ⟨hmem_box y hyProp, hyProp⟩)

/-- Sharp exposed-point repair for Fact 3: if a feasible integer point $x$ is
strictly separated from all other feasible integer points by a nonzero linear functional, then that
objective makes $x$ the unique optimal solution and $x$ is a boundary solution. -/
theorem isOptimal_and_isBoundary_of_strictly_separated {m n : Type*} [Fintype n]
    (Q : ILPInstance m n) {x : n → ℤ} (hx : Q.IsFeasible x)
    (hsep : ∃ c : n → ℝ, (∃ j : n, c j ≠ 0) ∧
      ∀ y : n → ℤ, Q.IsFeasible y → y ≠ x →
        c ⬝ᵥ Pi.intCastAddMonoidHom n x < c ⬝ᵥ Pi.intCastAddMonoidHom n y) :
    ∃ c : n → ℝ, (∃ j : n, c j ≠ 0) ∧
      let Q' : ILPInstance m n := ⟨Q.A, Q.b, c⟩
      Q'.IsOptimal x ∧ (∀ y : n → ℤ, Q'.IsOptimal y → y = x) ∧ isBoundaryILP Q x := by
  rcases hsep with ⟨c, hcnz, hstrict⟩
  let Q' : ILPInstance m n := ⟨Q.A, Q.b, c⟩
  have hfeas_iff : ∀ y : n → ℤ, Q'.IsFeasible y ↔ Q.IsFeasible y := fun _ ↦ Iff.rfl
  have hopt : Q'.IsOptimal x := by
    refine ⟨(hfeas_iff x).mpr hx, fun y hy ↦ ?_⟩
    by_cases hyx : y = x
    · subst hyx; exact le_rfl
    · exact (hstrict y ((hfeas_iff y).mp hy) hyx).le
  have huniq : ∀ y : n → ℤ, Q'.IsOptimal y → y = x := by
    intro y hy
    by_contra hne
    have hlt := hstrict y ((hfeas_iff y).mp hy.1) hne
    have hle := hy.2 x ((hfeas_iff x).mpr hx)
    change c ⬝ᵥ Pi.intCastAddMonoidHom n y ≤ c ⬝ᵥ Pi.intCastAddMonoidHom n x at hle
    linarith
  have hbd' : isBoundaryILP Q' x := isBoundaryILP_of_isOptimal Q' hcnz hopt
  have hbd : isBoundaryILP Q x := by
    rw [isBoundaryILP_def] at hbd' ⊢
    rcases hbd' with ⟨hfx, d, hd, hnf⟩
    exact ⟨(hfeas_iff x).mp hfx, d, hd, fun hf ↦ hnf ((hfeas_iff _).mpr hf)⟩
  exact ⟨c, hcnz, hopt, huniq, hbd⟩

/-! ### Fact 4: Binary (0-1) ILP feasibility implies boundary -/

/-- For any $0\text{--}1$ (binary) ILP instance with at least one variable (`Nonempty n`), every
feasible solution is a boundary solution. -/
theorem isBoundaryBounded_of_isBinary {m n : Type*} [Fintype n] [Nonempty n]
    (Q : BoundedILPInstance m n) (hbin : Q.IsBinary) {x : n → ℤ} (hx : Q.IsFeasible x) :
    isBoundaryBounded Q x := by
  classical
  obtain ⟨j⟩ := ‹Nonempty n›
  rw [isBoundaryBounded_iff_exists_single]
  refine ⟨hx, j, ?_⟩
  rcases Q.eq_zero_or_one_of_isBinary hbin hx j with hx0 | hx1
  · right; intro hfeas; have hval := Q.eq_zero_or_one_of_isBinary hbin hfeas j; simp [hx0] at hval
  · left; intro hfeas; have hval := Q.eq_zero_or_one_of_isBinary hbin hfeas j; simp [hx1] at hval

/-- Intended-domain witness for Fact 4: every feasible point of
`binaryUnitCubeInstance` (for example `![0, 1]`) is a boundary solution. -/
theorem binaryUnitCubeInstance_boundary_witness :
    binaryUnitCubeInstance.IsFeasible ![0, 1] ∧
      isBoundaryBounded binaryUnitCubeInstance ![0, 1] := by
  have hfeas : binaryUnitCubeInstance.IsFeasible ![0, 1] := by
    rw [BoundedILPInstance.isFeasible_def]
    refine ⟨?_, ?_⟩
    · rw [ILPInstance.isFeasible_iff_forall_satisfiesConstraint, Fin.forall_fin_one,
        ILPInstance.satisfiesConstraint_def]
      change (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)).mulVec
        (Pi.intCastAddMonoidHom (Fin 2) ![0, 1]) 0 ≤ (![1] : Fin 1 → ℝ) 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro j
      fin_cases j <;>
        exact ⟨WithBot.coe_le_coe.mpr (by decide), WithTop.coe_le_coe.mpr (by decide)⟩
  exact ⟨hfeas, isBoundaryBounded_of_isBinary binaryUnitCubeInstance
    isBinary_binaryUnitCubeInstance hfeas⟩

/-! ### Proposition 2: Tight move produces boundary solutions -/

private lemma update_add_single_eq {n : Type*} [DecidableEq n]
    (x : n → ℤ) (j : n) (v : ℤ) :
    Function.update x j v + Pi.single j 1 = Function.update x j (v + 1) := by
  ext k; by_cases hk : k = j <;> simp [hk]

private lemma update_sub_single_eq {n : Type*} [DecidableEq n]
    (x : n → ℤ) (j : n) (v : ℤ) :
    Function.update x j v - Pi.single j 1 = Function.update x j (v - 1) := by
  ext k; by_cases hk : k = j <;> simp [hk]

private lemma infeasible_neighbor_of_clampAbove {m n : Type*} [Fintype n] [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) (v₀ : ℤ)
    (hv₀ : ¬ Q.IsFeasible (Function.update x j (v₀ + 1)) ∨
      ¬ Q.IsFeasible (Function.update x j (v₀ - 1))) :
    let y := Function.update x j (clampAbove v₀ (Q.ub j))
    ¬ Q.IsFeasible (y + Pi.single j 1) ∨ ¬ Q.IsFeasible (y - Pi.single j 1) := by
  intro y
  rcases clampAbove_eq_or_eq_ub v₀ (Q.ub j) with hunclamped | ⟨u, hu, heq⟩
  · have hy : y = Function.update x j v₀ := by simp [y, hunclamped]
    simpa [hy, update_add_single_eq, update_sub_single_eq] using hv₀
  · left
    have hy : y + Pi.single j 1 = Function.update x j (u + 1) := by
      simp [y, heq, update_add_single_eq]
    intro hstep; rw [hy] at hstep
    have hub := ((Q.satisfiesVarBounds_iff j _).mp (hstep.2 j)).2 u hu
    simp at hub

private lemma infeasible_neighbor_of_clampBelow {m n : Type*} [Fintype n] [DecidableEq n]
    (Q : BoundedILPInstance m n) (j : n) (x : n → ℤ) (v₀ : ℤ)
    (hv₀ : ¬ Q.IsFeasible (Function.update x j (v₀ + 1)) ∨
      ¬ Q.IsFeasible (Function.update x j (v₀ - 1))) :
    let y := Function.update x j (clampBelow v₀ (Q.lb j))
    ¬ Q.IsFeasible (y + Pi.single j 1) ∨ ¬ Q.IsFeasible (y - Pi.single j 1) := by
  intro y
  rcases clampBelow_eq_or_eq_lb v₀ (Q.lb j) with hunclamped | ⟨l, hl, heq⟩
  · have hy : y = Function.update x j v₀ := by simp [y, hunclamped]
    simpa [hy, update_add_single_eq, update_sub_single_eq] using hv₀
  · right
    have hy : y - Pi.single j 1 = Function.update x j (l - 1) := by
      simp [y, heq, update_sub_single_eq]
    intro hstep; rw [hy] at hstep
    have hlb := ((Q.satisfiesVarBounds_iff j _).mp (hstep.2 j)).1 l hl
    simp at hlb

/-- If $A_{ij} \ne 0$ and the tight move result $x' = \phi_{ji}(x) = tm(x_j, con_i, x)$ is
feasible, then $x'$ is a boundary solution ($x' \in \delta(P)$). -/
theorem isBoundary_tightMove_of_isFeasible {m n : Type*} [Fintype n] [DecidableEq n]
    (Q : BoundedILPInstance m n) {j : n} {i : m} {x : n → ℤ}
    (hA : Q.A i j ≠ 0) (hfeas : Q.IsFeasible (tightMove Q j i x)) :
    isBoundaryBounded Q (tightMove Q j i x) := by
  rw [isBoundaryBounded_iff_exists_single]
  refine ⟨hfeas, j, ?_⟩
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · set v₀ : ℤ := x j + ⌈Q.slack i x / Q.A i j⌉
    have hv₀ : ¬ Q.IsFeasible (Function.update x j (v₀ - 1)) := by
      intro hstep
      have hsat := (Q.satisfiesConstraint_iff_slack_nonneg i _).mp (hstep.1 i)
      rw [Q.slack_update] at hsat
      have hlt : ((⌈Q.slack i x / Q.A i j⌉ : ℤ) : ℝ) - 1 < Q.slack i x / Q.A i j := by
        linarith [Int.ceil_lt_add_one (Q.slack i x / Q.A i j)]
      have hmul : Q.slack i x < Q.A i j * (((⌈Q.slack i x / Q.A i j⌉ : ℤ) : ℝ) - 1) := by
        have := mul_lt_mul_of_neg_left hlt hneg
        rwa [mul_div_cancel₀ _ hA] at this
      have hcast : ((v₀ - 1 : ℤ) : ℝ) - (x j : ℝ) =
          ((⌈Q.slack i x / Q.A i j⌉ : ℤ) : ℝ) - 1 := by simp [v₀]; ring
      rw [hcast] at hsat; linarith
    by_cases hΔ : Q.slack i x < 0
    · have htm : tightMove Q j i x = Function.update x j (clampAbove v₀ (Q.ub j)) := by
        simp [tightMove_def, tightMoveVal_def, hΔ, hneg, v₀]
      rw [htm]; exact infeasible_neighbor_of_clampAbove Q j x v₀ (Or.inr hv₀)
    · have htm : tightMove Q j i x = Function.update x j (clampBelow v₀ (Q.lb j)) := by
        simp [tightMove_def, tightMoveVal_def, hΔ, hneg, v₀]
      rw [htm]; exact infeasible_neighbor_of_clampBelow Q j x v₀ (Or.inr hv₀)
  · set v₀ : ℤ := x j + ⌊Q.slack i x / Q.A i j⌋
    have hv₀ : ¬ Q.IsFeasible (Function.update x j (v₀ + 1)) := by
      intro hstep
      have hsat := (Q.satisfiesConstraint_iff_slack_nonneg i _).mp (hstep.1 i)
      rw [Q.slack_update] at hsat
      have hgt : Q.slack i x / Q.A i j < ((⌊Q.slack i x / Q.A i j⌋ : ℤ) : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hmul : Q.slack i x < Q.A i j * (((⌊Q.slack i x / Q.A i j⌋ : ℤ) : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_left hgt hpos
        rwa [mul_div_cancel₀ _ hA] at this
      have hcast : ((v₀ + 1 : ℤ) : ℝ) - (x j : ℝ) =
          ((⌊Q.slack i x / Q.A i j⌋ : ℤ) : ℝ) + 1 := by simp [v₀]; ring
      rw [hcast] at hsat; linarith
    by_cases hΔ : Q.slack i x < 0
    · have htm : tightMove Q j i x = Function.update x j (clampBelow v₀ (Q.lb j)) := by
        simp [tightMove_def, tightMoveVal_def, hΔ, not_lt.mpr hpos.le, hpos, v₀]
      rw [htm]; exact infeasible_neighbor_of_clampBelow Q j x v₀ (Or.inl hv₀)
    · have htm : tightMove Q j i x = Function.update x j (clampAbove v₀ (Q.ub j)) := by
        simp [tightMove_def, tightMoveVal_def, hΔ, not_lt.mpr hpos.le, hpos, v₀]
      rw [htm]; exact infeasible_neighbor_of_clampAbove Q j x v₀ (Or.inl hv₀)

/-! ### Proposition 3: Lift move maps feasible solutions to boundary solutions -/

/-- If `x` is feasible, $c_j \ne 0$, and the feasible objective values of `Q` are bounded below,
then the lift move $\chi_j(x) = lm(x_j, x)$ produces a boundary solution. -/
theorem isBoundary_liftMove_of_bddBelow {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ}
    (hbdd : BddBelow (Q.obj '' Q.feasibleSet)) (hx : Q.IsFeasible x) (hcj : Q.c j ≠ 0) :
    isBoundaryBounded Q (liftMove Q j x) := by
  rw [isBoundaryBounded_iff_exists_single]
  refine ⟨isFeasible_liftMove Q j hx, j, ?_⟩
  rcases lt_or_gt_of_ne hcj with hneg | hpos
  · left
    have hne := localFeasibleUpper_ne_top_of_bddBelow Q j hbdd hx hneg
    cases hu : localFeasibleUpper Q j x with
    | top => exact False.elim (hne hu)
    | coe u =>
      have hval : liftMoveVal Q j x = u := by simp [liftMoveVal_def, hneg, hu]
      intro hstep
      have hupd : liftMove Q j x + Pi.single j 1 = Function.update x j (u + 1) := by
        rw [liftMove_def, hval, update_add_single_eq]
      rw [hupd, ← mem_localFeasibleDomain_iff Q j x] at hstep
      have hle := ((localFeasibleUpper_eq_coe_iff Q j hx u).mp hu).2 hstep
      omega
  · right
    have hne := localFeasibleLower_ne_bot_of_bddBelow Q j hbdd hx hpos
    cases hl : localFeasibleLower Q j x with
    | bot => exact False.elim (hne hl)
    | coe l =>
      have hval : liftMoveVal Q j x = l := by
        simp [liftMoveVal_def, not_lt.mpr hpos.le, hpos, hl]
      intro hstep
      have hupd : liftMove Q j x - Pi.single j 1 = Function.update x j (l - 1) := by
        rw [liftMove_def, hval, update_sub_single_eq]
      rw [hupd, ← mem_localFeasibleDomain_iff Q j x] at hstep
      have hle := ((localFeasibleLower_eq_coe_iff Q j hx l).mp hl).2 hstep
      omega

/-- If `x` is feasible, $c_j \ne 0$, and `Q` admits an optimal solution, then `liftMove Q j x` is
a boundary solution. -/
theorem isBoundary_liftMove_of_exists_isOptimal {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ}
    (hx : Q.IsFeasible x) (hcj : Q.c j ≠ 0) (hopt : ∃ xStar : n → ℤ, Q.IsOptimal xStar) :
    isBoundaryBounded Q (liftMove Q j x) := by
  rcases hopt with ⟨xStar, hxStar⟩
  have hbdd : BddBelow (Q.obj '' Q.feasibleSet) :=
    ⟨Q.obj xStar, fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hxStar.2 y hy⟩
  exact isBoundary_liftMove_of_bddBelow Q j hbdd hx hcj

/-- A bounded 2-variable ILP instance $\min (-x_0)$ subject to $x_0 + x_1 \le 4$ and
$0 \le x_0, x_1 \le 2$, witnessing that $c_j \ne 0$ is necessary in Proposition 3. -/
@[expose] def liftMoveZeroCoeffInstance : BoundedILPInstance (Fin 1) (Fin 2) where
  A := Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => 1
  b := ![4]
  c := ![-1, 0]
  lb := fun _ ↦ (0 : ℤ)
  ub := fun _ ↦ (2 : ℤ)

/-- Definitional equality for `liftMoveZeroCoeffInstance`. -/
lemma liftMoveZeroCoeffInstance_def :
    liftMoveZeroCoeffInstance =
      { A := Matrix.of fun _ j ↦ match j with | 0 => 1 | 1 => 1
        b := ![4]
        c := ![-1, 0]
        lb := fun _ ↦ (0 : ℤ)
        ub := fun _ ↦ (2 : ℤ) } :=
  rfl

/-- `liftMoveZeroCoeffInstance` satisfies every Section 8.1 standing assumption (a nonzero objective
coefficient, no free variable, and existence of a finite optimal solution) and admits the feasible
interior point `(1, 1)` on which `liftMove liftMoveZeroCoeffInstance 1 ![1, 1]` (where $c_1 = 0$)
remains a non-boundary solution. -/
theorem liftMove_interior_counterexample_of_c_eq_zero :
    (∃ j : Fin 2, liftMoveZeroCoeffInstance.c j ≠ 0) ∧
    (∀ j : Fin 2, (∃ i : Fin 1, liftMoveZeroCoeffInstance.A i j ≠ 0) ∧
      liftMoveZeroCoeffInstance.lb j ≠ ⊥ ∧ liftMoveZeroCoeffInstance.ub j ≠ ⊤) ∧
    (∃ xStar : Fin 2 → ℤ, liftMoveZeroCoeffInstance.IsOptimal xStar) ∧
    liftMoveZeroCoeffInstance.IsFeasible ![1, 1] ∧
    ¬ isBoundaryBounded liftMoveZeroCoeffInstance
      (liftMove liftMoveZeroCoeffInstance 1 ![1, 1]) := by
  have hfeas : ∀ x : Fin 2 → ℤ,
      liftMoveZeroCoeffInstance.IsFeasible x ↔
        x 0 + x 1 ≤ 4 ∧ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 := by
    intro x
    simp only [BoundedILPInstance.isFeasible_def,
      ILPInstance.isFeasible_iff_forall_satisfiesConstraint, ILPInstance.satisfiesConstraint_def,
      BoundedILPInstance.toILP_A, BoundedILPInstance.toILP_b, liftMoveZeroCoeffInstance,
      BoundedILPInstance.satisfiesBounds_def, BoundedILPInstance.satisfiesVarBounds_iff,
      Fin.forall_fin_one, Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Pi.intCastAddMonoidHom_apply, Matrix.cons_val_zero, WithBot.coe_inj,
      WithTop.coe_inj]
    constructor
    · intro ⟨h0, ⟨hl0, hu0⟩, ⟨hl1, hu1⟩⟩
      exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; linarith),
        hl0 0 rfl, hu0 2 rfl, hl1 0 rfl, hu1 2 rfl⟩
    · intro ⟨h0, hl0, hu0, hl1, hu1⟩
      have h0R : ((x 0 + x 1 : ℤ) : ℝ) ≤ (4 : ℤ) := Int.cast_le.mpr h0
      push_cast at h0R
      exact ⟨by linarith,
        ⟨fun l hl ↦ by subst hl; exact hl0, fun u hu ↦ by subst hu; exact hu0⟩,
        ⟨fun l hl ↦ by subst hl; exact hl1, fun u hu ↦ by subst hu; exact hu1⟩⟩
  have hcnz : ∃ j : Fin 2, liftMoveZeroCoeffInstance.c j ≠ 0 :=
    ⟨0, by simp [liftMoveZeroCoeffInstance]⟩
  have hnofree : ∀ j : Fin 2, (∃ i : Fin 1, liftMoveZeroCoeffInstance.A i j ≠ 0) ∧
      liftMoveZeroCoeffInstance.lb j ≠ ⊥ ∧ liftMoveZeroCoeffInstance.ub j ≠ ⊤ := by
    intro j
    fin_cases j <;> simp [liftMoveZeroCoeffInstance]
  have hopt : ∃ xStar : Fin 2 → ℤ, liftMoveZeroCoeffInstance.IsOptimal xStar := by
    refine ⟨![2, 0], (hfeas ![2, 0]).mpr (by decide), fun y hy ↦ ?_⟩
    have hy' := (hfeas y).mp hy
    simp only [BoundedILPInstance.obj_def, ILPInstance.obj_def, BoundedILPInstance.toILP_c,
      liftMoveZeroCoeffInstance, dotProduct, Fin.sum_univ_two, Pi.intCastAddMonoidHom_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hy0 : (y 0 : ℝ) ≤ (2 : ℤ) := Int.cast_le.mpr hy'.2.2.1
    push_cast at hy0 ⊢
    linarith
  have h11 : liftMoveZeroCoeffInstance.IsFeasible ![1, 1] := (hfeas ![1, 1]).mpr (by decide)
  have hlm : liftMove liftMoveZeroCoeffInstance 1 ![1, 1] = ![1, 1] := by
    ext k
    fin_cases k
    · simp
    · simp [liftMoveVal_def, liftMoveZeroCoeffInstance]
  refine ⟨hcnz, hnofree, hopt, h11, ?_⟩
  rw [hlm, isBoundaryBounded_iff_exists_single]
  rintro ⟨_, j, hj⟩
  fin_cases j <;> rcases hj with h | h <;> exact h ((hfeas _).mpr (by decide))

/-! ### Proposition 4: Every feasible solution visited by Local-ILP is a
boundary solution -/

/-- The four assignment-generation rules of Local-ILP mapping a current assignment `x` to a next
assignment `x'`:
1. `tightMoveStep`: apply a tight move $tm(x_j, con_i, x)$ with $A_{ij} \ne 0$ to an infeasible
   solution `x`.
2. `liftMoveStep`: apply a lift move $lm(x_j, x)$ with $c_j \ne 0$ to a feasible solution `x`.
3. `unitIncEscape`: when `x` is feasible and has no positive lift move (`∀ k, liftScore Q k x ≤ 0`),
   apply a unit incremental move on a variable `j` with $c_j \ne 0$.
4. `moveToLowerBound` / `moveToUpperBound`: move a variable `x_j` directly to its finite global
   lower bound `lb j` or finite global upper bound `ub j`. -/
inductive LocalILPStep {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) : (n → ℤ) → (n → ℤ) → Prop
  | tightMoveStep (x : n → ℤ) (j : n) (i : m) (hinf : ¬ Q.IsFeasible x) (hA : Q.A i j ≠ 0) :
      LocalILPStep Q x (tightMove Q j i x)
  | liftMoveStep (x : n → ℤ) (j : n) (hfeas : Q.IsFeasible x) (hcj : Q.c j ≠ 0) :
      LocalILPStep Q x (liftMove Q j x)
  | unitIncEscape (x : n → ℤ) (j : n) (hfeas : Q.IsFeasible x) (hcj : Q.c j ≠ 0)
      (hno_pos : ∀ k : n, liftScore Q k x ≤ 0) :
      LocalILPStep Q x (unitIncMove Q j x)
  | moveToLowerBound (x : n → ℤ) (j : n) (l : ℤ) (hlb : Q.lb j = (l : WithBot ℤ)) :
      LocalILPStep Q x (Function.update x j l)
  | moveToUpperBound (x : n → ℤ) (j : n) (u : ℤ) (hub : Q.ub j = (u : WithTop ℤ)) :
      LocalILPStep Q x (Function.update x j u)

/-- When a feasible solution `x` admits no positive lift move on variable `j` with $c_j \ne 0$ and
feasible objective values of `Q` are bounded below, `unitIncMove Q j x` is infeasible. -/
theorem not_isFeasible_unitIncMove_of_no_pos_liftScore {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) (j : n) {x : n → ℤ}
    (hbdd : BddBelow (Q.obj '' Q.feasibleSet)) (hx : Q.IsFeasible x) (hcj : Q.c j ≠ 0)
    (hno_pos : liftScore Q j x ≤ 0) :
    ¬ Q.IsFeasible (unitIncMove Q j x) := by
  intro hfeas_inc
  have hobj_lt : Q.obj (unitIncMove Q j x) < Q.obj x :=
    (obj_unitIncMove_of_ne_zero Q j x hcj).2
  have hpos_lift : 0 < liftScore Q j x := by
    rw [liftScore_pos_iff_exists_feasible_better_single Q j hbdd hx]
    by_cases hneg : Q.c j < 0
    · refine ⟨x j + 1, by simpa only [unitIncMove_def, hneg, ↓reduceIte] using hfeas_inc,
        by simpa only [unitIncMove_def, hneg, ↓reduceIte] using hobj_lt⟩
    · refine ⟨x j - 1, by simpa only [unitIncMove_def, hneg, ↓reduceIte] using hfeas_inc,
        by simpa only [unitIncMove_def, hneg, ↓reduceIte] using hobj_lt⟩
  linarith

/-- On any bounded ILP instance whose feasible objective values are bounded below, every feasible
solution `x'` generated by `LocalILPStep Q x x'` is a boundary solution. -/
theorem isBoundary_of_localILPStep {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) {x x' : n → ℤ} (hstep : LocalILPStep Q x x')
    (hbdd : BddBelow (Q.obj '' Q.feasibleSet)) (hfeas : Q.IsFeasible x') :
    isBoundaryBounded Q x' := by
  cases hstep with
  | tightMoveStep j i _ hA => exact isBoundary_tightMove_of_isFeasible Q hA hfeas
  | liftMoveStep j hx hcj => exact isBoundary_liftMove_of_bddBelow Q j hbdd hx hcj
  | unitIncEscape j hx hcj hno_pos =>
    exact False.elim
      (not_isFeasible_unitIncMove_of_no_pos_liftScore Q j hbdd hx hcj (hno_pos j) hfeas)
  | moveToLowerBound j l hlb =>
    rw [isBoundaryBounded_iff_exists_single]
    refine ⟨hfeas, j, Or.inr ?_⟩
    intro hbad
    have hlb_step := ((Q.satisfiesVarBounds_iff j _).mp (hbad.2 j)).1 l hlb
    simp at hlb_step
  | moveToUpperBound j u hub =>
    rw [isBoundaryBounded_iff_exists_single]
    refine ⟨hfeas, j, Or.inl ?_⟩
    intro hbad
    have hub_step := ((Q.satisfiesVarBounds_iff j _).mp (hbad.2 j)).2 u hub
    simp at hub_step

/-- On any bounded ILP instance admitting an optimal solution, every feasible solution `x'`
generated by `LocalILPStep Q x x'` is a boundary solution. -/
theorem isBoundary_of_localILPStep_of_exists_isOptimal
    {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) {x x' : n → ℤ} (hstep : LocalILPStep Q x x')
    (hfeas : Q.IsFeasible x') (hopt : ∃ xStar : n → ℤ, Q.IsOptimal xStar) :
    isBoundaryBounded Q x' := by
  rcases hopt with ⟨xStar, hxStar⟩
  have hbdd : BddBelow (Q.obj '' Q.feasibleSet) :=
    ⟨Q.obj xStar, fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hxStar.2 y hy⟩
  exact isBoundary_of_localILPStep Q hstep hbdd hfeas

/-- On any bounded ILP instance admitting an optimal solution, every feasible solution `x` reached
after an arbitrary $\ge 1$-step trajectory `Relation.TransGen (LocalILPStep Q) x₀ x` is a
boundary solution. -/
theorem isBoundary_of_localILPTrajectory
    {m n : Type*} [DecidableEq n] [Fintype n]
    (Q : BoundedILPInstance m n) {x₀ x : n → ℤ}
    (htraj : Relation.TransGen (LocalILPStep Q) x₀ x)
    (hfeas : Q.IsFeasible x) (hopt : ∃ xStar : n → ℤ, Q.IsOptimal xStar) :
    isBoundaryBounded Q x := by
  induction htraj with
  | single hstep => exact isBoundary_of_localILPStep_of_exists_isOptimal Q hstep hfeas hopt
  | tail _ hstep => exact isBoundary_of_localILPStep_of_exists_isOptimal Q hstep hfeas hopt

/-! ### Joint intended-domain non-vacuity witness across Propositions 1–4 -/

/-- Joint intended-domain witness on `sampleTwoVarInstance`: starting from the interior feasible
point `(1, 1)` (which is not a boundary solution), applying the lift move on variable `0` moves
directly to the boundary optimal solution `(3, 1)`. -/
theorem sampleTwoVarInstance_liftMove_reaches_optimal :
    liftMove sampleTwoVarInstance 0 ![1, 1] = ![3, 1] ∧
    LocalILPStep sampleTwoVarInstance ![1, 1] ![3, 1] ∧
    sampleTwoVarInstance.IsOptimal ![3, 1] ∧
    isBoundaryBounded sampleTwoVarInstance ![3, 1] := by
  have h11 : sampleTwoVarInstance.IsFeasible ![1, 1] := sampleTwoVarInstance_interior_witness.1
  have h31 : sampleTwoVarInstance.IsOptimal ![3, 1] :=
    sampleTwoVarInstance_optimal_boundary_witness.1
  have h31b : isBoundaryBounded sampleTwoVarInstance ![3, 1] :=
    sampleTwoVarInstance_optimal_boundary_witness.2
  have hupper : localFeasibleUpper sampleTwoVarInstance 0 ![1, 1] = ((3 : ℤ) : WithTop ℤ) := by
    rw [localFeasibleUpper_eq_coe_iff sampleTwoVarInstance 0 h11 3]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [mem_localFeasibleDomain_iff sampleTwoVarInstance 0 ![1, 1] 3]
      have hupd : Function.update (![1, 1] : Fin 2 → ℤ) 0 3 = ![3, 1] := by
        ext k; fin_cases k <;> rfl
      rw [hupd]
      exact h31.1
    · rw [mem_localFeasibleDomain_iff sampleTwoVarInstance 0 ![1, 1] v,
        sampleTwoVarInstance_isFeasible_iff] at hv
      simp at hv
      omega
  have hval : liftMoveVal sampleTwoVarInstance 0 ![1, 1] = 3 := by
    simp [liftMoveVal_def, hupper]
  have hlm : liftMove sampleTwoVarInstance 0 ![1, 1] = ![3, 1] := by
    ext k; fin_cases k <;> simp [hval]
  have hstep : LocalILPStep sampleTwoVarInstance ![1, 1] ![3, 1] := by
    rw [← hlm]
    exact LocalILPStep.liftMoveStep ![1, 1] 0 h11 (by simp)
  exact ⟨hlm, hstep, h31, h31b⟩

end Papers.arxiv_2305_00188
