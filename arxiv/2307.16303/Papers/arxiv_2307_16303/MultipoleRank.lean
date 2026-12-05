module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V A Kandappan, Vaishnavi Gujjula, Sivaram
   Ambikasaran, "HODLR3D: Hierarchical matrices for $N$-body problems in three dimensions",
   arXiv:2307.16303 (v1), https://arxiv.org/abs/2307.16303. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Multipole
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import Papers.arxiv_2307_16303.InteractionList

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Multipole Kernel Matrices, Octree Cell Assignments, and Block-Decomposition Tools

Formalizes kernel interaction matrices (`\eqref{eq:Laplace3D}`), relative singular-value numerical
rank (Section 3.1 footnote), the 3D Laplace multipole expansion lemma (`\label{tm:multipole}`,
`\eqref{eq:multipole}`), the repaired low-rank multipole matrix approximation (`\label{tm:prank}`,
`\eqref{eq:vapp}`), octree cell assignments and quasi-uniform charge distributions, and the
level-switch block decomposition and rigid-isometry tools used in the proof of `\label{tm:ranks3D}`.

## Main declarations

- `kernelMatrix`, `kernelBlock`, `laplacePotential`, `numericalRank_rel_eq_card_ratio_gt`,
  `numericalRank_rel_eq_zero_of_one_le`: interaction kernel matrices, 3D Laplace potential, and
  relative numerical $\varepsilon$-rank.
- `multipoleModeIndex`, `multipoleU`, `multipoleV`, `laplace_multipole_lemma`, `multipoleOrder`,
  `laplace_multipole_rank_approx`: multipole truncation lemma (`\label{tm:multipole}`) and
  rank-$(p + 1)^2$ matrix factorization (`\label{tm:prank}`).
- `octreeCell`, `mem_subcube_octreeCell`, `parentCoord_octreeCell`, `ancCoord_octreeCell`,
  `IsQuasiUniformInCube`, `card_octreeCell_le_of_isQuasiUniform`: hierarchical cell assignment and
  quasi-uniform charge distributions.
- `canonCube`, `multipoleBlockMatrix`, `exactBlockMatrix`, `cube_proj_dist_ge`,
  `level_switch_partition`, `rank_decomp_error`, `cubeIso`, `cubeIso_vertex_setup`,
  `cubeIso_edge_setup`, `cubeIso_face_setup`: block-masking and Euclidean isometry infrastructure.

## Source correspondence

- `mainArticle.tex`: `\label{sec:rankGrowth}`,
  `\eqref{eq:Laplace3D}`, `\label{sec:Proof}`, `\label{tm:multipole}`, `\eqref{eq:multipole}`,
  `\label{tm:prank}`, `\eqref{eq:vapp}`.

## Formalization notes

In `\label{tm:prank}` (line 444), the statement asserts error `< \varepsilon` "for any $p$", which
fails for small $p$ and holds for sufficiently large $p \ge \mathrm{multipoleOrder}(Q, a, r_{\min},
\varepsilon)$. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16303

open scoped Matrix

/-! ### 1. Interaction Kernel Matrices and Relative Numerical Rank -/

section KernelAndNumericalRank

/-- Interaction kernel matrix (`\eqref{eq:Laplace3D}`) with zero diagonal and off-diagonal
entries `f (dist (r i) (r j))`. -/
noncomputable def kernelMatrix {ι : Type*} [DecidableEq ι] (f : ℝ → ℝ)
    (r : ι → EuclideanSpace ℝ (Fin 3)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else f (dist (r i) (r j))

/-- Definitional expansion of `kernelMatrix`. -/
theorem kernelMatrix_def {ι : Type*} [DecidableEq ι] (f : ℝ → ℝ)
    (r : ι → EuclideanSpace ℝ (Fin 3)) :
    kernelMatrix f r = Matrix.of fun i j ↦ if i = j then 0 else f (dist (r i) (r j)) := rfl

@[simp, grind =]
theorem kernelMatrix_apply {ι : Type*} [DecidableEq ι] (f : ℝ → ℝ)
    (r : ι → EuclideanSpace ℝ (Fin 3)) (i j : ι) :
    kernelMatrix f r i j = if i = j then 0 else f (dist (r i) (r j)) := rfl

/-- Off-diagonal kernel block matrix `f (dist (r₁ i) (r₂ j))` between target points `r₁` and
source points `r₂`. -/
noncomputable def kernelBlock {ι₁ ι₂ : Type*} (f : ℝ → ℝ) (r₁ : ι₁ → EuclideanSpace ℝ (Fin 3))
    (r₂ : ι₂ → EuclideanSpace ℝ (Fin 3)) : Matrix ι₁ ι₂ ℝ :=
  Matrix.of fun i j ↦ f (dist (r₁ i) (r₂ j))

/-- Definitional expansion of `kernelBlock`. -/
theorem kernelBlock_def {ι₁ ι₂ : Type*} (f : ℝ → ℝ) (r₁ : ι₁ → EuclideanSpace ℝ (Fin 3))
    (r₂ : ι₂ → EuclideanSpace ℝ (Fin 3)) :
    kernelBlock f r₁ r₂ = Matrix.of fun i j ↦ f (dist (r₁ i) (r₂ j)) := rfl

@[simp, grind =]
theorem kernelBlock_apply {ι₁ ι₂ : Type*} (f : ℝ → ℝ) (r₁ : ι₁ → EuclideanSpace ℝ (Fin 3))
    (r₂ : ι₂ → EuclideanSpace ℝ (Fin 3)) (i : ι₁) (j : ι₂) :
    kernelBlock f r₁ r₂ i j = f (dist (r₁ i) (r₂ j)) := rfl

/-- Off-diagonal block of `kernelMatrix` on a disjoint union `ι₁ ⊕ ι₂` coincides with
`kernelBlock`. -/
theorem kernelMatrix_sum_inl_inr {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (f : ℝ → ℝ) (r₁ : ι₁ → EuclideanSpace ℝ (Fin 3)) (r₂ : ι₂ → EuclideanSpace ℝ (Fin 3))
    (i : ι₁) (j : ι₂) :
    kernelMatrix f (Sum.elim r₁ r₂) (Sum.inl i) (Sum.inr j) = kernelBlock f r₁ r₂ i j := by
  simp

/-- 3D Laplace potential $\phi(w) = \sum_{j=1}^N q_j / \|w - z_j\|_2$. -/
noncomputable def laplacePotential {N : ℕ} (q : Fin N → ℝ) (z : Fin N → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin N, q j * (dist w (z j))⁻¹

/-- Definitional expansion of `laplacePotential`. -/
theorem laplacePotential_def {N : ℕ} (q : Fin N → ℝ) (z : Fin N → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3)) :
    laplacePotential q z w = ∑ j : Fin N, q j * (dist w (z j))⁻¹ := rfl

/-- Matrix-vector evaluation of the 3D Laplace kernel block recovers `laplacePotential`. -/
@[simp, grind =]
theorem kernelBlock_laplace_mulVec {M N : ℕ} (q : Fin N → ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin M) :
    (kernelBlock (fun r ↦ r⁻¹) w z *ᵥ q) i = laplacePotential q z (w i) := by
  simp only [Matrix.mulVec, dotProduct, kernelBlock_apply, laplacePotential_def, mul_comm]

/-- Equivalence between `Matrix.numericalRank` at absolute threshold `ε * σ₀(K)` and the Section
3.1 relative singular-value rank $\max\{k : \sigma_k / \sigma_1 > \epsilon\}$. -/
theorem numericalRank_rel_eq_card_ratio_gt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (K : Matrix m n ℝ)
    (hσ : 0 < (Matrix.toEuclideanLin K).singularValues 0) {ε : ℝ} (hε : 0 ≤ ε) :
    let σ₀ := (Matrix.toEuclideanLin K).singularValues 0
    K.numericalRank (ε * σ₀) =
      (Finset.univ.filter (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
        ε < (Matrix.toEuclideanLin K).singularValues j / σ₀)).card := by
  intro σ₀
  rw [Matrix.numericalRank_eq_card_singularValues_gt K (mul_nonneg hε hσ.le)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (lt_div_iff₀ hσ).symm

/-- For `1 ≤ ε`, the relative numerical `ε`-rank of `K` vanishes. -/
theorem numericalRank_rel_eq_zero_of_one_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (K : Matrix m n ℝ) {ε : ℝ} (hε : 1 ≤ ε) :
    K.numericalRank (ε * (Matrix.toEuclideanLin K).singularValues 0) = 0 := by
  have hσ0 : 0 ≤ (Matrix.toEuclideanLin K).singularValues 0 := LinearMap.singularValues_nonneg _ 0
  rw [← Nat.le_zero,
    Matrix.numericalRank_le_iff K (mul_nonneg (zero_le_one.trans hε) hσ0) 0]
  exact le_mul_of_one_le_left hσ0 hε

end KernelAndNumericalRank

/-! ### 2. Multipole Lemma and Rank-$(p+1)^2$ Matrix Factorization -/

section MultipoleFactorization

/-- Degree-ordered index type `(n, k)` with `0 ≤ n ≤ p` and `0 ≤ k < 2n + 1` (representing order
`m = k - n`) for the $(p + 1)^2$ real multipole expansion terms. -/
abbrev multipoleModeIndex (p : ℕ) : Type := (n : Fin (p + 1)) × Fin (2 * n.val + 1)

private lemma sum_two_mul_add_one (p : ℕ) :
    ∑ n ∈ Finset.range (p + 1), (2 * n + 1) = (p + 1) ^ 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The number of multipole modes of degree at most `p` equals `(p + 1)^2`. -/
theorem card_multipoleModeIndex (p : ℕ) :
    Fintype.card (multipoleModeIndex p) = (p + 1) ^ 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ 2 * n + 1)]
  exact sum_two_mul_add_one p

/-- Target factor `U ∈ ℝ^{M × (p+1)²}` in the multipole matrix factorization `\eqref{eq:vapp}`. -/
noncomputable def multipoleU {M : ℕ} (center : EuclideanSpace ℝ (Fin 3))
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) (p : ℕ) :
    Matrix (Fin M) (multipoleModeIndex p) ℝ :=
  Matrix.of fun i mode ↦
    let ang := SphericalHarmonic.sphericalAngles (w i - center)
    let m : ℤ := (mode.2.val : ℤ) - (mode.1.val : ℤ)
    SphericalHarmonic.realSemiNormHarmonic mode.1.val m ang.1 ang.2 /
      dist (w i) center ^ (mode.1.val + 1)

/-- Source factor `V ∈ ℝ^{(p+1)² × N}` in the multipole matrix factorization `\eqref{eq:vapp}`. -/
noncomputable def multipoleV {N : ℕ} (center : EuclideanSpace ℝ (Fin 3))
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) (p : ℕ) :
    Matrix (multipoleModeIndex p) (Fin N) ℝ :=
  Matrix.of fun mode j ↦
    let ang := SphericalHarmonic.sphericalAngles (z j - center)
    let m : ℤ := (mode.2.val : ℤ) - (mode.1.val : ℤ)
    dist (z j) center ^ mode.1.val *
      SphericalHarmonic.realSemiNormHarmonic mode.1.val m ang.1 ang.2

private lemma sum_Icc_neg_eq_sum_fin (n : ℕ) (f : ℤ → ℝ) :
    ∑ m ∈ Finset.Icc (-(n : ℤ)) n, f m =
      ∑ k : Fin (2 * n + 1), f ((k.val : ℤ) - (n : ℤ)) := by
  let e : Fin (2 * n + 1) ≃ {m : ℤ // m ∈ Finset.Icc (-(n : ℤ)) n} :=
    { toFun := fun k ↦ ⟨(k.val : ℤ) - (n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      invFun := fun m ↦ ⟨(m.1 + n).toNat, by
        have hm := Finset.mem_Icc.mp m.2; omega⟩
      left_inv := fun k ↦ Fin.ext (by
        dsimp only
        have h := Int.toNat_of_nonneg (show 0 ≤ ((k.val : ℤ) - (n : ℤ)) + (n : ℤ) by omega)
        omega)
      right_inv := fun m ↦ Subtype.ext (by
        have hm := Finset.mem_Icc.mp m.2
        have h := Int.toNat_of_nonneg (show 0 ≤ m.1 + (n : ℤ) by omega)
        dsimp only; omega) }
  rw [← Finset.sum_coe_sort (Finset.Icc (-(n : ℤ)) n)]
  exact (Fintype.sum_equiv e (fun k ↦ f ((k.val : ℤ) - (n : ℤ))) (fun m ↦ f m.1)
    (fun _ ↦ rfl)).symm

/-- Multiplying the factored matrix `multipoleU * multipoleV` by `q` evaluates the degree-`p`
real multipole expansion. -/
theorem multipoleU_mul_multipoleV_mulVec {M N : ℕ} (center : EuclideanSpace ℝ (Fin 3))
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3))
    (q : Fin N → ℝ) (p : ℕ) (i : Fin M) :
    ((multipoleU center w p * multipoleV center z p) *ᵥ q) i =
      let angP := SphericalHarmonic.sphericalAngles (w i - center)
      let angZ := fun j ↦ SphericalHarmonic.sphericalAngles (z j - center)
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (SphericalHarmonic.realMultipoleMoment Finset.univ q (fun j ↦ dist (z j) center)
          (fun j ↦ (angZ j).1) (fun j ↦ (angZ j).2) n m / dist (w i) center ^ (n + 1)) *
          SphericalHarmonic.realSemiNormHarmonic n m angP.1 angP.2 := by
  dsimp only
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, multipoleU, multipoleV, Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_sigma]
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ ∑ y : Fin (2 * n + 1), ∑ x_1 : Fin N,
    SphericalHarmonic.realSemiNormHarmonic n ((y.val : ℤ) - (n : ℤ))
      (SphericalHarmonic.sphericalAngles (w i - center)).1
      (SphericalHarmonic.sphericalAngles (w i - center)).2 /
      dist (w i) center ^ (n + 1) *
      (dist (z x_1) center ^ n *
        SphericalHarmonic.realSemiNormHarmonic n ((y.val : ℤ) - (n : ℤ))
          (SphericalHarmonic.sphericalAngles (z x_1 - center)).1
          (SphericalHarmonic.sphericalAngles (z x_1 - center)).2) *
      q x_1)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sum_Icc_neg_eq_sum_fin n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [SphericalHarmonic.realMultipoleMoment_def, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Rank of `multipoleU center w p * multipoleV center z p` is at most `(p + 1)^2`. -/
theorem rank_multipoleU_mul_multipoleV_le {M N : ℕ} (center : EuclideanSpace ℝ (Fin 3))
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3)) (p : ℕ) :
    (multipoleU center w p * multipoleV center z p).rank ≤ (p + 1) ^ 2 := by
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  exact (Matrix.rank_le_card_width _).trans_eq (card_multipoleModeIndex p)

/-- **Multipole Expansion Lemma (`\label{tm:multipole}`, `\eqref{eq:multipole}`)**:
for charges `q` inside `Metric.closedBall center a` (`0 < a`) and `P` with `a < dist P center`,
the infinite multipole series converges to `laplacePotential q z P` and the degree-`p` truncation
satisfies both equivalent error bounds in `\eqref{eq:multipole}`. -/
theorem laplace_multipole_lemma {N : ℕ} (q : Fin N → ℝ) (z : Fin N → EuclideanSpace ℝ (Fin 3))
    (center P : EuclideanSpace ℝ (Fin 3)) {a : ℝ} (ha : 0 < a) (haP : a < dist P center)
    (hz : ∀ j : Fin N, z j ∈ Metric.closedBall center a) (p : ℕ) :
    let angP := SphericalHarmonic.sphericalAngles (P - center)
    let angZ := fun j ↦ SphericalHarmonic.sphericalAngles (z j - center)
    let Q := ∑ j : Fin N, |q j|
    let r := dist P center
    let c := r / a
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (SphericalHarmonic.realMultipoleMoment Finset.univ q (fun j ↦ dist (z j) center)
          (fun j ↦ (angZ j).1) (fun j ↦ (angZ j).2) n m / r ^ (n + 1)) *
          SphericalHarmonic.realSemiNormHarmonic n m angP.1 angP.2)
        (laplacePotential q z P) ∧
      |laplacePotential q z P -
          ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
            (SphericalHarmonic.realMultipoleMoment Finset.univ q (fun j ↦ dist (z j) center)
              (fun j ↦ (angZ j).1) (fun j ↦ (angZ j).2) n m / r ^ (n + 1)) *
              SphericalHarmonic.realSemiNormHarmonic n m angP.1 angP.2| ≤
        (Q / (r - a)) * (a / r) ^ (p + 1) ∧
      (Q / (r - a)) * (a / r) ^ (p + 1) = (Q / a) * (1 / (c - 1)) * (1 / c) ^ (p + 1) := by
  intro angP angZ Q r c
  have hlt : ∀ j ∈ (Finset.univ : Finset (Fin N)), ‖z j - center‖ < ‖P - center‖ := fun j _ ↦ by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (Metric.mem_closedBall.mp (hz j)).trans_lt haP
  have hsum := SphericalHarmonic.realMultipole_potential_hasSum Finset.univ q
    (fun j ↦ z j - center) (P - center) hlt
  have hshift : ∀ j, ‖(P - center) - (z j - center)‖ = dist P (z j) := fun j ↦ by
    rw [dist_eq_norm]; congr 1; abel
  have hsum' : HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      (SphericalHarmonic.realMultipoleMoment Finset.univ q (fun j ↦ dist (z j) center)
        (fun j ↦ (angZ j).1) (fun j ↦ (angZ j).2) n m / r ^ (n + 1)) *
        SphericalHarmonic.realSemiNormHarmonic n m angP.1 angP.2)
      (laplacePotential q z P) := by
    simpa only [angP, angZ, r, dist_eq_norm, hshift, laplacePotential_def] using hsum
  have hbd := SphericalHarmonic.realMultipole_truncation_bound_closedBall Finset.univ q z center P
    haP (fun j _ ↦ hz j) p
  have hbd' : |laplacePotential q z P -
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (SphericalHarmonic.realMultipoleMoment Finset.univ q (fun j ↦ dist (z j) center)
          (fun j ↦ (angZ j).1) (fun j ↦ (angZ j).2) n m / r ^ (n + 1)) *
          SphericalHarmonic.realSemiNormHarmonic n m angP.1 angP.2| ≤
      (Q / (r - a)) * (a / r) ^ (p + 1) := by
    dsimp only [angP, angZ, Q, r]
    simp_rw [laplacePotential_def, dist_eq_norm]
    exact hbd
  have heq := SphericalHarmonic.multipole_error_bound_eq Q ha haP p
  exact ⟨hsum', hbd', heq⟩

/-- Choice of multipole expansion order `p` achieving strict truncation error `< ε`. -/
noncomputable def multipoleOrder (Q a rmin ε : ℝ) : ℕ :=
  if Q ≤ 0 then 0
  else Nat.floor (max 0 (Real.log (Q / ((rmin - a) * ε)) / Real.log (rmin / a))) + 1

/-- Definitional expansion of `multipoleOrder`. -/
theorem multipoleOrder_def (Q a rmin ε : ℝ) :
    multipoleOrder Q a rmin ε =
      if Q ≤ 0 then 0
      else Nat.floor (max 0 (Real.log (Q / ((rmin - a) * ε)) / Real.log (rmin / a))) + 1 := rfl

/-- When `Q ≤ 0`, `multipoleOrder Q a rmin ε = 0`. -/
@[simp, grind =]
theorem multipoleOrder_of_nonpos {Q a rmin ε : ℝ} (hQ : Q ≤ 0) :
    multipoleOrder Q a rmin ε = 0 := by
  simp [multipoleOrder_def, hQ]

/-- Upper bound `(multipoleOrder Q a rmin ε : ℝ) ≤ 1 + max 0 (...)` for asymptotic estimates. -/
theorem multipoleOrder_cast_le {Q a rmin ε : ℝ} :
    (multipoleOrder Q a rmin ε : ℝ) ≤
      1 + max 0 (Real.log (Q / ((rmin - a) * ε)) / Real.log (rmin / a)) := by
  by_cases hQ : Q ≤ 0
  · simp only [multipoleOrder_of_nonpos hQ, Nat.cast_zero]
    linarith [le_max_left (0 : ℝ) (Real.log (Q / ((rmin - a) * ε)) / Real.log (rmin / a))]
  · simp only [multipoleOrder_def, hQ, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hfl := Nat.floor_le (le_max_left (0 : ℝ)
      (Real.log (Q / ((rmin - a) * ε)) / Real.log (rmin / a)))
    linarith

private lemma multipole_bound_lt_of_order_le {Q a rmin ε : ℝ} (hQ : 0 < Q)
    (ha : 0 < a) (har : a < rmin) (hε : 0 < ε) {p : ℕ}
    (hp : multipoleOrder Q a rmin ε ≤ p) :
    (Q / (rmin - a)) * (a / rmin) ^ (p + 1) < ε := by
  have hc_gt : 1 < rmin / a := (one_lt_div ha).mpr har
  have hlog_pos : 0 < Real.log (rmin / a) := Real.log_pos hc_gt
  have horder : multipoleOrder Q a rmin ε =
      Nat.floor (max 0 (Real.log (Q / ((rmin - a) * ε)) / Real.log (rmin / a))) + 1 := by
    simp [multipoleOrder, not_le.mpr hQ]
  have hlt_real : Real.log (Q / ((rmin - a) * ε)) / Real.log (rmin / a) < ((p + 1 : ℕ) : ℝ) := by
    have hfl : max 0 (Real.log (Q / ((rmin - a) * ε)) / Real.log (rmin / a)) <
        (multipoleOrder Q a rmin ε : ℝ) := by
      rw [horder]; push_cast; exact Nat.lt_floor_add_one _
    have hp_real : (multipoleOrder Q a rmin ε : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h1 : Real.log (Q / ((rmin - a) * ε)) / Real.log (rmin / a) ≤
        max 0 (Real.log (Q / ((rmin - a) * ε)) / Real.log (rmin / a)) := le_max_right _ _
    push_cast
    linarith
  have hlog_lt : Real.log (Q / ((rmin - a) * ε)) < ((p + 1 : ℕ) : ℝ) * Real.log (rmin / a) :=
    (div_lt_iff₀ hlog_pos).mp hlt_real
  have hexp_lt : Q / ((rmin - a) * ε) < (rmin / a) ^ (p + 1) := by
    have harg_pos : 0 < Q / ((rmin - a) * ε) := div_pos hQ (mul_pos (sub_pos.mpr har) hε)
    have hpow_pos : 0 < (rmin / a) ^ (p + 1) := pow_pos (zero_lt_one.trans hc_gt) _
    rw [← Real.exp_log harg_pos, ← Real.exp_log hpow_pos]
    apply Real.exp_lt_exp.mpr
    rwa [Real.log_pow]
  have hinv_lt : (a / rmin) ^ (p + 1) < ((rmin - a) * ε) / Q := by
    have hinv_eq : (a / rmin) ^ (p + 1) = ((rmin / a) ^ (p + 1))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv_eq]
    have hpos1 : 0 < Q / ((rmin - a) * ε) := div_pos hQ (mul_pos (sub_pos.mpr har) hε)
    have hinv := inv_strictAnti₀ hpos1 hexp_lt
    rwa [inv_div] at hinv
  have hqra : 0 < Q / (rmin - a) := div_pos hQ (sub_pos.mpr har)
  calc (Q / (rmin - a)) * (a / rmin) ^ (p + 1)
      < (Q / (rmin - a)) * (((rmin - a) * ε) / Q) := mul_lt_mul_of_pos_left hinv_lt hqra
    _ = ε := by
        have hQne : Q ≠ 0 := hQ.ne'
        have hrane : rmin - a ≠ 0 := (sub_pos.mpr har).ne'
        field_simp

/-- **Repaired Corollary (`\label{tm:prank}`)**:
for charges `q` inside `Metric.closedBall center a` (`0 < a`) and targets `w` at distance
`rmin ≤ dist (w i) center` (`a < rmin`), for every `ε > 0` and every degree
`p ≥ multipoleOrder Q a rmin ε`, the rank-at-most-`(p+1)^2` matrix `multipoleU * multipoleV`
approximates `laplacePotential q z (w i)` within `< ε`. (Generalized to arbitrary `M, N`.) -/
theorem laplace_multipole_rank_approx {M N : ℕ} (q : Fin N → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    (center : EuclideanSpace ℝ (Fin 3)) {a rmin ε : ℝ} (ha : 0 < a) (har : a < rmin)
    (hε : 0 < ε) (hz : ∀ j : Fin N, z j ∈ Metric.closedBall center a)
    (hw : ∀ i : Fin M, rmin ≤ dist (w i) center)
    {p : ℕ} (hp : multipoleOrder (∑ j : Fin N, |q j|) a rmin ε ≤ p) :
    let Atilde := multipoleU center w p * multipoleV center z p
    Atilde.rank ≤ (p + 1) ^ 2 ∧
      ∀ i : Fin M, |laplacePotential q z (w i) - (Atilde *ᵥ q) i| < ε := by
  intro Atilde
  refine ⟨rank_multipoleU_mul_multipoleV_le center w z p, fun i ↦ ?_⟩
  set Q : ℝ := ∑ j : Fin N, |q j|
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases eq_or_lt_of_le hQ_nn with hQ0 | hQpos
  · have hq0 : ∀ j : Fin N, q j = 0 := fun j ↦ by
      have hle : |q j| ≤ Q :=
        Finset.single_le_sum (f := fun x ↦ |q x|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      exact abs_eq_zero.mp (le_antisymm (hQ0 ▸ hle) (abs_nonneg _))
    have hpot0 : laplacePotential q z (w i) = 0 := by simp [laplacePotential_def, hq0]
    have hmul0 : (Atilde *ᵥ q) i = 0 := by
      have hqz : q = 0 := funext hq0
      rw [hqz, Matrix.mulVec_zero, Pi.zero_apply]
    simpa [hpot0, hmul0] using hε
  · have hri : a < dist (w i) center := har.trans_le (hw i)
    have hml := (laplace_multipole_lemma q z center (w i) ha hri hz p).2.1
    rw [← multipoleU_mul_multipoleV_mulVec center w z q p i] at hml
    have hmono : (Q / (dist (w i) center - a)) * (a / dist (w i) center) ^ (p + 1) ≤
        (Q / (rmin - a)) * (a / rmin) ^ (p + 1) := by
      have hrmin_pos : 0 < rmin := ha.trans har
      have hwi_pos : 0 < dist (w i) center := hrmin_pos.trans_le (hw i)
      refine mul_le_mul (div_le_div_of_nonneg_left hQ_nn (sub_pos.mpr har) (by linarith [hw i]))
        (pow_le_pow_left₀ (div_nonneg ha.le hwi_pos.le)
          (div_le_div_of_nonneg_left ha.le hrmin_pos (hw i)) (p + 1))
        (by positivity) (by positivity)
    exact (hml.trans hmono).trans_lt (multipole_bound_lt_of_order_le hQpos ha har hε hp)

end MultipoleFactorization

/-! ### 3. Octree Cell Assignment and Quasi-Uniform Distributions -/

section OctreeCells

private lemma floor_two_mul_div_two {t : ℝ} (ht : 0 ≤ t) :
    Nat.floor (2 * t) / 2 = Nat.floor t := by
  let q := Nat.floor (2 * t) / 2
  let r := Nat.floor (2 * t) % 2
  have hdiv : Nat.floor (2 * t) = 2 * q + r := by omega
  have hr : r ≤ 1 := by omega
  have hle : ((2 * q + r : ℕ) : ℝ) ≤ 2 * t := by
    rw [← hdiv]; exact Nat.floor_le (by linarith)
  have hlt : 2 * t < ((2 * q + r : ℕ) : ℝ) + 1 := by
    rw [← hdiv]; exact Nat.lt_floor_add_one (2 * t)
  push_cast at hle hlt
  have hq_le : (q : ℝ) ≤ t := by
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have ht_lt : t < (q : ℝ) + 1 := by
    have : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    linarith
  exact ((Nat.floor_eq_iff ht).mpr ⟨hq_le, ht_lt⟩).symm

/-- Canonical assignment of a point `x : EuclideanSpace ℝ (Fin 3)` to a level-`l` octree
coordinate inside `B`. Boundary points between adjacent subcubes are assigned deterministically. -/
noncomputable def octreeCell (B : Cube3D) (l : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    OctreeCoord l :=
  fun d ↦
    ⟨min (Nat.floor ((x d - B.origin d) / (B.side / 2 ^ l))) (2 ^ l - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
        (Nat.sub_lt (Nat.one_le_pow l 2 (by decide)) zero_lt_one)⟩

/-- Definitional characterization of `octreeCell`. -/
theorem octreeCell_apply (B : Cube3D) (l : ℕ) (x : EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    (octreeCell B l x d).val =
      min (Nat.floor ((x d - B.origin d) / (B.side / 2 ^ l))) (2 ^ l - 1) := rfl

/-- Every point `x ∈ B.toSet` lies in the subcube `B.subcube l (octreeCell B l x)`. -/
theorem mem_subcube_octreeCell {B : Cube3D} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ B.toSet) (l : ℕ) :
    x ∈ (B.subcube l (octreeCell B l x)).toSet := by
  intro d
  have hs : 0 < B.side / 2 ^ l := div_pos B.side_pos (pow_pos zero_lt_two l)
  have hxd := hx d
  have hdiv_nn : 0 ≤ (x d - B.origin d) / (B.side / 2 ^ l) :=
    div_nonneg (sub_nonneg.mpr hxd.1) hs.le
  have hdiv_le : (x d - B.origin d) / (B.side / 2 ^ l) ≤ (2 ^ l : ℕ) := by
    rw [div_le_iff₀ hs]
    have hmul : ((2 ^ l : ℕ) : ℝ) * (B.side / 2 ^ l) = B.side := by
      push_cast; field_simp
    linarith [hxd.2]
  have hfloor_le := Nat.floor_le hdiv_nn
  have hlo : ((octreeCell B l x d).val : ℝ) ≤ (x d - B.origin d) / (B.side / 2 ^ l) := by
    rw [octreeCell_apply]
    exact le_trans (by exact_mod_cast Nat.min_le_left _ _) hfloor_le
  have hhi : (x d - B.origin d) / (B.side / 2 ^ l) ≤ ((octreeCell B l x d).val : ℝ) + 1 := by
    by_cases hlt : Nat.floor ((x d - B.origin d) / (B.side / 2 ^ l)) ≤ 2 ^ l - 1
    · rw [octreeCell_apply, Nat.min_eq_left hlt]
      exact (Nat.lt_floor_add_one _).le
    · rw [octreeCell_apply, Nat.min_eq_right (by omega)]
      have hpow_ge : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
      have hcast : ((2 ^ l - 1 : ℕ) : ℝ) + 1 = ((2 ^ l : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hpow_ge
      rwa [hcast]
  simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side]
  constructor
  · rw [le_div_iff₀ hs] at hlo; linarith
  · rw [div_le_iff₀ hs] at hhi; linarith

/-- Hierarchical parent consistency of `octreeCell` across all points of `B.toSet`. -/
@[simp]
theorem parentCoord_octreeCell (B : Cube3D) (l : ℕ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ B.toSet) :
    parentCoord (octreeCell B (l + 1) x) = octreeCell B l x := by
  ext d
  simp only [parentCoord_apply, octreeCell_apply]
  set t : ℝ := (x d - B.origin d) / (B.side / 2 ^ l)
  have ht_nn : 0 ≤ t :=
    div_nonneg (sub_nonneg.mpr (hx d).1) (div_pos B.side_pos (pow_pos zero_lt_two l)).le
  have ht' : (x d - B.origin d) / (B.side / 2 ^ (l + 1)) = 2 * t := by
    dsimp only [t]; rw [pow_succ']; field_simp
  rw [ht']
  have hdiv2 : min (Nat.floor (2 * t)) (2 ^ (l + 1) - 1) / 2 =
      min (Nat.floor (2 * t) / 2) ((2 ^ (l + 1) - 1) / 2) := by
    rcases le_total (Nat.floor (2 * t)) (2 ^ (l + 1) - 1) with hle | hge
    · rw [Nat.min_eq_left hle, Nat.min_eq_left (Nat.div_le_div_right hle)]
    · rw [Nat.min_eq_right hge, Nat.min_eq_right (Nat.div_le_div_right hge)]
  have hpow : (2 ^ (l + 1) - 1) / 2 = 2 ^ l - 1 := by
    have hp : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
    rw [pow_succ']; omega
  rw [hdiv2, floor_two_mul_div_two ht_nn, hpow]

private lemma ancCoord_parentCoord {k l : ℕ} (hk : k ≤ l) (i : OctreeCoord (l + 1)) :
    ancCoord k hk (parentCoord i) = ancCoord k (Nat.le_succ_of_le hk) i := by
  ext d
  simp only [ancCoord_apply, parentCoord_apply, Nat.div_div_eq_div_mul]
  have hexp : l - k + 1 = l + 1 - k := by omega
  rw [← pow_succ', hexp]

/-- Ancestor consistency of `octreeCell` for every `k ≤ l`. -/
@[simp]
theorem ancCoord_octreeCell (B : Cube3D) {k l : ℕ} (hk : k ≤ l)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ B.toSet) :
    ancCoord k hk (octreeCell B l x) = octreeCell B k x := by
  induction l with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hk; simp
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · simp
    · have hk' : k ≤ l := Nat.lt_succ_iff.mp hlt
      rw [← ancCoord_parentCoord hk' (octreeCell B (l + 1) x),
        parentCoord_octreeCell B l hx, ih hk']

/-- Quasi-uniform particle distribution at depth `L` inside `B`: every level-`L` subcube
contains at most `C₀` points of `z`. For Footnote 3 (`N = 8^L`), `C₀ = 1`. -/
def IsQuasiUniformInCube {N : ℕ} (B : Cube3D) (L C₀ : ℕ)
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ j : Fin N, z j ∈ B.toSet) ∧
    ∀ c : OctreeCoord L, Nat.card {j : Fin N // z j ∈ (B.subcube L c).toSet} ≤ C₀

/-- Definitional expansion of `IsQuasiUniformInCube`. -/
theorem isQuasiUniformInCube_def {N : ℕ} (B : Cube3D) (L C₀ : ℕ)
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) :
    IsQuasiUniformInCube B L C₀ z ↔
      (∀ j : Fin N, z j ∈ B.toSet) ∧
        ∀ c : OctreeCoord L, Nat.card {j : Fin N // z j ∈ (B.subcube L c).toSet} ≤ C₀ := Iff.rfl

/-- Under `IsQuasiUniformInCube B L C₀ z`, every level-`L` `octreeCell` also has at most `C₀`
charges. -/
theorem card_octreeCell_le_of_isQuasiUniform {N : ℕ} {B : Cube3D} {L C₀ : ℕ}
    {z : Fin N → EuclideanSpace ℝ (Fin 3)} (hz : IsQuasiUniformInCube B L C₀ z)
    (c : OctreeCoord L) :
    (Finset.univ.filter (fun j : Fin N ↦ octreeCell B L (z j) = c)).card ≤ C₀ := by
  classical
  have h1 : (Finset.univ.filter (fun j : Fin N ↦ octreeCell B L (z j) = c)).card =
      Nat.card {j : Fin N // octreeCell B L (z j) = c} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : Nat.card {j : Fin N // octreeCell B L (z j) = c} ≤
      Nat.card {j : Fin N // z j ∈ (B.subcube L c).toSet} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_le_of_injective
      (fun j ↦ ⟨j.1, by
        have hmem := mem_subcube_octreeCell (hz.1 j.1) L
        rwa [j.2] at hmem⟩) ?_
    intro a b hab
    dsimp only at hab
    exact Subtype.ext (Subtype.mk.inj hab)
  exact h1.trans_le (h2.trans (hz.2 c))

end OctreeCells

/-! ### 4. Block-Masking, Level-Switch Partitions, and Rigid Cube Isometries -/

section BlockHelpers

/-- Canonical cube `[0, l]^3` with `origin = 0` and side length `l > 0`. -/
def canonCube (l : ℝ) (hl : 0 < l) : Cube3D where
  origin := 0
  side := l
  side_pos := hl

@[simp, grind =]
theorem canonCube_origin (l : ℝ) (hl : 0 < l) : (canonCube l hl).origin = 0 := rfl

@[simp, grind =]
theorem canonCube_side (l : ℝ) (hl : 0 < l) : (canonCube l hl).side = l := rfl

/-- Column-masked low-rank multipole approximation restricted to source index finset `S`. -/
noncomputable def multipoleBlockMatrix {M N : ℕ} (center : EuclideanSpace ℝ (Fin 3))
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin N)) (p : ℕ) : Matrix (Fin M) (Fin N) ℝ :=
  multipoleU center w p *
    Matrix.of (fun mode j ↦ if j ∈ S then multipoleV center z p mode j else 0)

/-- Rank of `multipoleBlockMatrix` is at most `(p + 1)^2`. -/
theorem rank_multipoleBlockMatrix_le {M N : ℕ} (center : EuclideanSpace ℝ (Fin 3))
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin N)) (p : ℕ) :
    (multipoleBlockMatrix center w z S p).rank ≤ (p + 1) ^ 2 := by
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  exact (Matrix.rank_le_card_width _).trans_eq (card_multipoleModeIndex p)

/-- Matrix-vector evaluation of `multipoleBlockMatrix` computes the multipole truncation for
sources in `S`. -/
theorem multipoleBlockMatrix_mulVec {M N : ℕ} (center : EuclideanSpace ℝ (Fin 3))
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) (z : Fin N → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin N)) (q : Fin N → ℝ) (p : ℕ) (i : Fin M) :
    (multipoleBlockMatrix center w z S p *ᵥ q) i =
      let angP := SphericalHarmonic.sphericalAngles (w i - center)
      let angZ := fun j ↦ SphericalHarmonic.sphericalAngles (z j - center)
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        (SphericalHarmonic.realMultipoleMoment S q (fun j ↦ dist (z j) center)
          (fun j ↦ (angZ j).1) (fun j ↦ (angZ j).2) n m / dist (w i) center ^ (n + 1)) *
          SphericalHarmonic.realSemiNormHarmonic n m angP.1 angP.2 := by
  let q' : Fin N → ℝ := fun j ↦ if j ∈ S then q j else 0
  have hmv : (multipoleBlockMatrix center w z S p *ᵥ q) i =
      ((multipoleU center w p * multipoleV center z p) *ᵥ q') i := by
    simp only [multipoleBlockMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S <;> simp [q', hj]
  rw [hmv, multipoleU_mul_multipoleV_mulVec]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hmom : SphericalHarmonic.realMultipoleMoment Finset.univ q' (fun j ↦ dist (z j) center)
      (fun j ↦ (SphericalHarmonic.sphericalAngles (z j - center)).1)
      (fun j ↦ (SphericalHarmonic.sphericalAngles (z j - center)).2) n m =
      SphericalHarmonic.realMultipoleMoment S q (fun j ↦ dist (z j) center)
        (fun j ↦ (SphericalHarmonic.sphericalAngles (z j - center)).1)
        (fun j ↦ (SphericalHarmonic.sphericalAngles (z j - center)).2) n m := by
    simp only [SphericalHarmonic.realMultipoleMoment_def, q']
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hj])]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  dsimp only
  rw [hmom]

/-- Strict `< ε` potential approximation error for a masked source block `S` enclosed in
`Metric.closedBall center a` with target distance at least `rmin > a`. -/
theorem multipoleBlockMatrix_error {M N : ℕ} (q : Fin N → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin N)) (center : EuclideanSpace ℝ (Fin 3)) {a rmin ε : ℝ} (ha : 0 < a)
    (har : a < rmin) (hε : 0 < ε) (hz : ∀ j ∈ S, z j ∈ Metric.closedBall center a)
    (hw : ∀ i : Fin M, rmin ≤ dist (w i) center)
    {p : ℕ} (hp : multipoleOrder (∑ j : Fin N, |q j|) a rmin ε ≤ p) (i : Fin M) :
    |(∑ j ∈ S, q j * (dist (w i) (z j))⁻¹) - (multipoleBlockMatrix center w z S p *ᵥ q) i| <
      ε := by
  set Q : ℝ := ∑ j : Fin N, |q j|
  set Qs : ℝ := ∑ j ∈ S, |q j|
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hQs_nn : 0 ≤ Qs := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hQs_le : Qs ≤ Q := Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ abs_nonneg _)
  rcases eq_or_lt_of_le hQs_nn with hQ0 | hQpos
  · have hq0 : ∀ j ∈ S, q j = 0 := fun j hj ↦ by
      have hle : |q j| ≤ Qs := Finset.single_le_sum (f := fun x ↦ |q x|) (fun _ _ ↦ abs_nonneg _) hj
      exact abs_eq_zero.mp (le_antisymm (hQ0 ▸ hle) (abs_nonneg _))
    have h1 : ∑ j ∈ S, q j * (dist (w i) (z j))⁻¹ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hq0 j hj]
    have h2 : (multipoleBlockMatrix center w z S p *ᵥ q) i = 0 := by
      rw [multipoleBlockMatrix_mulVec]
      refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      have hm0 :
          SphericalHarmonic.realMultipoleMoment S q (fun j ↦ dist (z j) center)
            (fun j ↦ (SphericalHarmonic.sphericalAngles (z j - center)).1)
            (fun j ↦ (SphericalHarmonic.sphericalAngles (z j - center)).2) n m = 0 := by
        rw [SphericalHarmonic.realMultipoleMoment_def]
        exact Finset.sum_eq_zero fun j hj ↦ by simp [hq0 j hj]
      simp [hm0]
    simpa [h1, h2] using hε
  · have hri : a < dist (w i) center := har.trans_le (hw i)
    have hbd := SphericalHarmonic.realMultipole_truncation_bound_closedBall S q z center (w i)
      hri hz p
    have hbd' : |(∑ j ∈ S, q j * (dist (w i) (z j))⁻¹) -
        (multipoleBlockMatrix center w z S p *ᵥ q) i| ≤
        (Qs / (dist (w i) center - a)) * (a / dist (w i) center) ^ (p + 1) := by
      simpa only [multipoleBlockMatrix_mulVec, dist_eq_norm] using hbd
    have hQpos' : 0 < ∑ x : Fin N, |q x| := hQpos.trans_le hQs_le
    have hrmin_pos : 0 < rmin := ha.trans har
    have hwi_pos : 0 < dist (w i) center := hrmin_pos.trans_le (hw i)
    have hdiv_num : Qs / (dist (w i) center - a) ≤ Q / (rmin - a) :=
      (div_le_div_of_nonneg_right hQs_le (sub_pos.mpr hri).le).trans
        (div_le_div_of_nonneg_left hQ_nn (sub_pos.mpr har) (by linarith [hw i]))
    have hmono : (Qs / (dist (w i) center - a)) * (a / dist (w i) center) ^ (p + 1) ≤
        (Q / (rmin - a)) * (a / rmin) ^ (p + 1) :=
      mul_le_mul hdiv_num
        (pow_le_pow_left₀ (div_nonneg ha.le hwi_pos.le)
          (div_le_div_of_nonneg_left ha.le hrmin_pos (hw i)) (p + 1))
        (by positivity) (by positivity)
    exact (hbd'.trans hmono).trans_lt (multipole_bound_lt_of_order_le hQpos' ha har hε hp)

/-- Exact column-masked matrix on remainder indices `S`. -/
def exactBlockMatrix {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (S : Finset (Fin N)) :
    Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if j ∈ S then A i j else 0

/-- Definitional expansion of `exactBlockMatrix`. -/
theorem exactBlockMatrix_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (S : Finset (Fin N)) :
    exactBlockMatrix A S = Matrix.of fun i j ↦ if j ∈ S then A i j else 0 := rfl

@[simp, grind =]
theorem exactBlockMatrix_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (S : Finset (Fin N))
    (i : Fin M) (j : Fin N) :
    exactBlockMatrix A S i j = if j ∈ S then A i j else 0 := rfl

/-- Rank of `exactBlockMatrix A S` is at most `S.card`. -/
theorem rank_exactBlockMatrix_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (S : Finset (Fin N)) :
    (exactBlockMatrix A S).rank ≤ S.card := by
  let L : Matrix (Fin M) {j : Fin N // j ∈ S} ℝ := Matrix.of fun i j ↦ A i j.1
  let R : Matrix {j : Fin N // j ∈ S} (Fin N) ℝ :=
    Matrix.of fun k j ↦ if k.1 = j then 1 else 0
  have hLR : exactBlockMatrix A S = L * R := by
    ext i j
    simp only [exactBlockMatrix, Matrix.of_apply, Matrix.mul_apply, L, R]
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨j, hj⟩ : {k : Fin N // k ∈ S})]
      · simp
      · intro k _ hk
        have hne : k.1 ≠ j := fun h ↦ hk (Subtype.ext h)
        simp [hne]
      · simp
    · simp only [hj, ↓reduceIte]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      have hne : k.1 ≠ j := fun h ↦ hj (h ▸ k.2)
      simp [hne]
  rw [hLR]
  refine (Matrix.rank_mul_le_right L R).trans ?_
  exact (Matrix.rank_le_card_height R).trans_eq (Fintype.card_coe S)

/-- Matrix-vector evaluation of `exactBlockMatrix A S` restricts summation to `S`. -/
theorem exactBlockMatrix_mulVec {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (S : Finset (Fin N)) (q : Fin N → ℝ) (i : Fin M) :
    (exactBlockMatrix A S *ᵥ q) i = ∑ j ∈ S, A i j * q j := by
  simp only [Matrix.mulVec, dotProduct, exactBlockMatrix, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter]

private lemma rank_sum_le {m n ι : Type*} [Fintype n] (s : Finset ι)
    (M : ι → Matrix m n ℝ) :
    (∑ a ∈ s, M a).rank ≤ ∑ a ∈ s, (M a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma sum_vec_mulVec {M N ι : Type*} [Fintype N] (s : Finset ι)
    (A : ι → Matrix M N ℝ) (q : N → ℝ) :
    ((∑ a ∈ s, A a) *ᵥ q) = fun i ↦ ∑ a ∈ s, (A a *ᵥ q) i := by
  classical
  ext i
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.add_mulVec, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma dist_three_sq_add_two {a b c : ℝ} :
    Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ≤ |a| + |b| + |c| := by
  have h1 : a ^ 2 + b ^ 2 + c ^ 2 ≤ (|a| + |b| + |c|) ^ 2 := by
    have ha := sq_abs a; have hb := sq_abs b; have hc := sq_abs c
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩

/-- If a point `P` is at set-distance at least `B1.side` from `B1.toSet`, then `P` is at
Euclidean distance at least `3 * B1.side / 2` from `B1.center`. -/
theorem cube_proj_dist_ge {B1 : Cube3D} {P : EuclideanSpace ℝ (Fin 3)}
    (hdist : B1.side ≤ setDist {P} B1.toSet) :
    3 * B1.side / 2 ≤ dist P B1.center := by
  set l := B1.side
  have hl : 0 < l := B1.side_pos
  let proj : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun d ↦ max (B1.origin d) (min (P d) (B1.origin d + l)))
  have hproj_apply : ∀ d : Fin 3,
      proj d = max (B1.origin d) (min (P d) (B1.origin d + l)) := fun _ ↦ rfl
  have hproj_mem : proj ∈ B1.toSet := fun d ↦ by
    rw [hproj_apply d]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hP_proj : l ≤ dist P proj := by
    refine hdist.trans (csInf_le ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ dist_nonneg⟩ ?_)
    exact ⟨P, rfl, proj, hproj_mem, rfl⟩
  have hsq_proj : l ^ 2 ≤ ∑ d : Fin 3, (P d - proj d) ^ 2 := by
    have hpow := pow_le_pow_left₀ hl.le hP_proj 2
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hpow
    simpa [Real.dist_eq, sq_abs] using hpow
  have hl1_proj : l ≤ ∑ d : Fin 3, |P d - proj d| := by
    refine hP_proj.trans ?_
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simpa only [Real.dist_eq, sq_abs, Fin.sum_univ_three] using
      (dist_three_sq_add_two (a := P 0 - proj 0) (b := P 1 - proj 1) (c := P 2 - proj 2))
  have hex_ne : ∃ d₀ : Fin 3, P d₀ ≠ proj d₀ := by
    by_contra hnot
    push Not at hnot
    have h0 : ∑ d : Fin 3, (P d - proj d) ^ 2 = 0 := Finset.sum_eq_zero fun d _ ↦ by
      simp [hnot d]
    nlinarith
  have hcoord : ∀ d : Fin 3,
      (P d - proj d) ^ 2 + l * |P d - proj d| ≤ (P d - B1.center d) ^ 2 := fun d ↦ by
    rw [hproj_apply d, Cube3D.center_apply]
    change (P d - max (B1.origin d) (min (P d) (B1.origin d + l))) ^ 2 +
        l * |P d - max (B1.origin d) (min (P d) (B1.origin d + l))| ≤
      (P d - (B1.origin d + l / 2)) ^ 2
    rcases lt_trichotomy (P d) (B1.origin d) with hlt | heq | hgt
    · rw [min_eq_left (by linarith), max_eq_left hlt.le, abs_of_neg (sub_neg.mpr hlt)]
      linarith [sq_nonneg (l / 2)]
    · rw [heq]; simp; nlinarith
    · rcases le_total (P d) (B1.origin d + l) with hle2 | hgt2
      · rw [min_eq_left hle2, max_eq_right hgt.le, sub_self, abs_zero]
        nlinarith [sq_nonneg (P d - (B1.origin d + l / 2))]
      · rw [min_eq_right hgt2, max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr hgt2)]
        linarith [sq_nonneg (l / 2)]
  have hcoord_ne : ∀ d : Fin 3, P d ≠ proj d →
      (P d - proj d) ^ 2 + l * |P d - proj d| + l ^ 2 / 4 ≤ (P d - B1.center d) ^ 2 := by
    intro d hne
    rw [hproj_apply d] at hne ⊢
    rw [Cube3D.center_apply]
    change (P d - max (B1.origin d) (min (P d) (B1.origin d + l))) ^ 2 +
        l * |P d - max (B1.origin d) (min (P d) (B1.origin d + l))| + l ^ 2 / 4 ≤
      (P d - (B1.origin d + l / 2)) ^ 2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : P d < B1.origin d := by
        by_contra hge
        push Not at hge
        rcases le_total (P d) (B1.origin d + l) with hle2 | hgt2
        · have heq : max (B1.origin d) (min (P d) (B1.origin d + l)) = P d := by
            rw [min_eq_left hle2, max_eq_right hge]
          exact hne heq.symm
        · have heq : max (B1.origin d) (min (P d) (B1.origin d + l)) = B1.origin d + l := by
            rw [min_eq_right hgt2, max_eq_right (by linarith)]
          linarith
      rw [min_eq_left (by linarith), max_eq_left h1.le, abs_of_neg (sub_neg.mpr h1)]
      linarith
    · have h1 : B1.origin d + l < P d := by
        by_contra hle
        push Not at hle
        rcases le_total (B1.origin d) (P d) with hge0 | hlt0
        · have heq : max (B1.origin d) (min (P d) (B1.origin d + l)) = P d := by
            rw [min_eq_left hle, max_eq_right hge0]
          exact hne heq.symm
        · have heq : max (B1.origin d) (min (P d) (B1.origin d + l)) = B1.origin d := by
            rw [min_eq_left hle, max_eq_left hlt0]
          linarith
      rw [min_eq_right h1.le, max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr h1.le)]
      linarith
  obtain ⟨d₀, hd₀⟩ := hex_ne
  have hsum_bd : (3 * l / 2) ^ 2 ≤ dist P B1.center ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsum_split : ∑ d : Fin 3, (P d - B1.center d) ^ 2 =
        (P d₀ - B1.center d₀) ^ 2 + ∑ d ∈ Finset.univ.erase d₀, (P d - B1.center d) ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ d₀)).symm
    have hsum_rhs : (∑ d : Fin 3, (P d - proj d) ^ 2) + l * (∑ d : Fin 3, |P d - proj d|) +
        l ^ 2 / 4 ≤ ∑ d : Fin 3, (P d - B1.center d) ^ 2 := by
      have h2 := hcoord_ne d₀ hd₀
      have h3 : ∑ d ∈ Finset.univ.erase d₀, ((P d - proj d) ^ 2 + l * |P d - proj d|) ≤
          ∑ d ∈ Finset.univ.erase d₀, (P d - B1.center d) ^ 2 :=
        Finset.sum_le_sum (fun d _ ↦ hcoord d)
      have h4 := (Finset.add_sum_erase Finset.univ
        (fun d ↦ (P d - proj d) ^ 2 + l * |P d - proj d|) (Finset.mem_univ d₀)).symm
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
      linarith
    have h5 : l ^ 2 + l * l + l ^ 2 / 4 ≤
        (∑ d : Fin 3, (P d - proj d) ^ 2) + l * (∑ d : Fin 3, |P d - proj d|) + l ^ 2 / 4 := by
      nlinarith
    have h6 : ∑ d : Fin 3, dist (P d) (B1.center d) ^ 2 =
        ∑ d : Fin 3, (P d - B1.center d) ^ 2 := by
      refine Finset.sum_congr rfl fun d _ ↦ by rw [Real.dist_eq, sq_abs]
    rw [h6]
    linarith
  exact le_of_sq_le_sq hsum_bd dist_nonneg

/-- Hierarchical level-switch partition of `Fin N` under any downward-closed boundary predicate
`P`. -/
theorem level_switch_partition {N L : ℕ} (P : ∀ k : ℕ, OctreeCoord k → Prop)
    [∀ k, DecidablePred (P k)] (P0 : ∀ c : OctreeCoord 0, P 0 c)
    (Pdown : ∀ k (c : OctreeCoord (k + 1)), P (k + 1) c → P k (parentCoord c))
    (cell : Fin N → OctreeCoord L) :
    let Srem : Finset (Fin N) := Finset.univ.filter (fun j ↦ P L (cell j))
    let Slvl : Fin L → Finset (Fin N) := fun k ↦
      Finset.univ.filter (fun j ↦
        P k.val (ancCoord k.val k.isLt.le (cell j)) ∧
          ¬ P (k.val + 1) (ancCoord (k.val + 1) k.isLt (cell j)))
    Srem ∪ Finset.univ.biUnion Slvl = Finset.univ ∧
      Disjoint Srem (Finset.univ.biUnion Slvl) ∧
      Set.PairwiseDisjoint (Finset.univ : Finset (Fin L)) Slvl := by
  intro Srem Slvl
  have hmono : ∀ a b (hb : b ≤ L) (hab : a ≤ b) (c : OctreeCoord L),
      P b (ancCoord b hb c) → P a (ancCoord a (hab.trans hb) c) := by
    intro a b hb hab c hPb
    induction b with
    | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact hPb
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact hPb
      · have hp := Pdown b (ancCoord (b + 1) hb c) hPb
        rw [parentCoord_ancCoord hb c] at hp
        exact ih (Nat.le_of_succ_le hb) (Nat.lt_succ_iff.mp hlt) hp
  refine ⟨?_, ?_, ?_⟩
  · ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Finset.mem_biUnion,
      true_and, iff_true, Srem, Slvl]
    by_cases hL : P L (cell j)
    · exact Or.inl hL
    · right
      let Q : ℕ → Prop := fun k ↦ if hk : k ≤ L then P k (ancCoord k hk (cell j)) else True
      have hex : ∃ m ≤ L, ¬ Q m := ⟨L, le_rfl, by simp [Q, hL]⟩
      classical
      let m := Nat.find hex
      have hm : m ≤ L ∧ ¬ Q m := Nat.find_spec hex
      have hm0 : 0 < m := by
        by_contra hle
        have : m = 0 := by omega
        rw [this] at hm
        simp [Q, P0] at hm
      let k : Fin L := ⟨m - 1, by omega⟩
      have hk1 : k.val + 1 = m := Nat.sub_add_cancel hm0
      have hPk : P k.val (ancCoord k.val k.isLt.le (cell j)) := by
        by_contra hnot
        exact Nat.find_min hex (show k.val < m by omega) ⟨by omega, by simp [Q, k.isLt.le, hnot]⟩
      have hnPk1 : ¬ P (k.val + 1) (ancCoord (k.val + 1) k.isLt (cell j)) := by
        have hm2 := hm.2
        simp only [Q, hm.1, ↓reduceDIte] at hm2
        have hP_cast : ∀ {a b : ℕ} (_hab : a = b) (ha : a ≤ L) (hb : b ≤ L),
            P a (ancCoord a ha (cell j)) → P b (ancCoord b hb (cell j)) := by
          rintro a _ rfl ha hb h; exact h
        exact fun hP ↦ hm2 (hP_cast hk1 k.isLt hm.1 hP)
      exact ⟨k, hPk, hnPk1⟩
  · rw [Finset.disjoint_left]
    intro j hjS hjU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Srem] at hjS
    rcases Finset.mem_biUnion.mp hjU with ⟨k, _, hjk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slvl] at hjk
    have hanc := hmono (k.val + 1) L le_rfl k.isLt (cell j) (by simpa using hjS)
    exact hjk.2 hanc
  · intro k₁ _ k₂ _ hne
    change Disjoint (Slvl k₁) (Slvl k₂)
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Slvl] at hj1 hj2
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · exact hj1.2 (hmono (k₁.val + 1) k₂.val k₂.isLt.le hlt (cell j) hj2.1)
    · exact hj2.2 (hmono (k₂.val + 1) k₁.val k₁.isLt.le hgt (cell j) hj1.1)

/-- Combines an exact remainder column mask `Srem` with disjoint blockwise approximants `Bblk`
to bound both total matrix rank and total `mulVec` error `< ε`. -/
theorem rank_decomp_error {M N : ℕ} {ι : Type*}
    (A : Matrix (Fin M) (Fin N) ℝ) (q : Fin N → ℝ) (Srem : Finset (Fin N))
    (blocks : Finset ι) (Sblk : ι → Finset (Fin N)) (Bblk : ι → Matrix (Fin M) (Fin N) ℝ)
    (hpart : Srem ∪ blocks.biUnion Sblk = Finset.univ)
    (hdisjR : Disjoint Srem (blocks.biUnion Sblk))
    (hdisjB : Set.PairwiseDisjoint (blocks : Set ι) Sblk)
    (ε : ℝ) (epsBlk : ι → ℝ)
    (herr_eps : ∀ a ∈ blocks, ∀ i : Fin M,
      |(∑ j ∈ Sblk a, A i j * q j) - (Bblk a *ᵥ q) i| < epsBlk a)
    (heps_sum : ∑ a ∈ blocks, epsBlk a ≤ ε) (hε : 0 < ε) :
    let Atilde := exactBlockMatrix A Srem + ∑ a ∈ blocks, Bblk a
    Atilde.rank ≤ Srem.card + ∑ a ∈ blocks, (Bblk a).rank ∧
      ∀ i : Fin M, |(A *ᵥ q) i - (Atilde *ᵥ q) i| < ε := by
  intro Atilde
  refine ⟨?_, fun i ↦ ?_⟩
  · exact (Matrix.rank_add_le _ _).trans
      (Nat.add_le_add (rank_exactBlockMatrix_le A Srem) (rank_sum_le blocks Bblk))
  · have hA_sum : (A *ᵥ q) i = (∑ j ∈ Srem, A i j * q j) +
        ∑ a ∈ blocks, ∑ j ∈ Sblk a, A i j * q j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← hpart, Finset.sum_union hdisjR, Finset.sum_biUnion hdisjB]
    have hAt_sum : (Atilde *ᵥ q) i =
        (∑ j ∈ Srem, A i j * q j) + ∑ a ∈ blocks, (Bblk a *ᵥ q) i := by
      dsimp only [Atilde]
      rw [Matrix.add_mulVec, Pi.add_apply, exactBlockMatrix_mulVec, sum_vec_mulVec]
    rw [hA_sum, hAt_sum]
    have hdiff : ((∑ j ∈ Srem, A i j * q j) + ∑ a ∈ blocks, ∑ j ∈ Sblk a, A i j * q j) -
        ((∑ j ∈ Srem, A i j * q j) + ∑ a ∈ blocks, (Bblk a *ᵥ q) i) =
        ∑ a ∈ blocks, ((∑ j ∈ Sblk a, A i j * q j) - (Bblk a *ᵥ q) i) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [hdiff]
    rcases blocks.eq_empty_or_nonempty with rfl | hne
    · simpa using hε
    · calc |∑ a ∈ blocks, ((∑ j ∈ Sblk a, A i j * q j) - (Bblk a *ᵥ q) i)|
          ≤ ∑ a ∈ blocks, |(∑ j ∈ Sblk a, A i j * q j) - (Bblk a *ᵥ q) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ a ∈ blocks, epsBlk a :=
            Finset.sum_lt_sum_of_nonempty hne (fun a ha ↦ herr_eps a ha i)
        _ ≤ ε := heps_sum

end BlockHelpers

section RigidIsometry

/-- Signed coordinate permutation and translation sending an octree cube `B1` onto `[0, l]^3`. -/
def cubeIso (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun d ↦ s d * (x (σ d) - v (σ d)))

@[simp, grind =]
theorem cubeIso_apply (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (v x : EuclideanSpace ℝ (Fin 3)) (d : Fin 3) :
    cubeIso σ s v x d = s d * (x (σ d) - v (σ d)) := rfl

/-- Euclidean distances are invariant under `cubeIso` when every sign is `±1`. -/
theorem dist_cubeIso {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → ℝ}
    (hs : ∀ d, s d = 1 ∨ s d = -1) (v x y : EuclideanSpace ℝ (Fin 3)) :
    dist (cubeIso σ s v x) (cubeIso σ s v y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  have hsq : ∀ d, dist (cubeIso σ s v x d) (cubeIso σ s v y d) ^ 2 =
      dist (x (σ d)) (y (σ d)) ^ 2 := fun d ↦ by
    simp only [Real.dist_eq, cubeIso_apply]
    have hdiff : s d * (x (σ d) - v (σ d)) - s d * (y (σ d) - v (σ d)) =
        s d * (x (σ d) - y (σ d)) := by ring
    rw [hdiff, abs_mul, mul_pow, sq_abs, sq_abs]
    rcases hs d with h | h <;> simp [h]
  simp_rw [hsq]
  exact Equiv.sum_comp σ (fun e ↦ dist (x e) (y e) ^ 2)

/-- The 3D Laplace potential is invariant under signed coordinate permutations `cubeIso`. -/
theorem laplacePotential_cubeIso {N : ℕ} {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → ℝ}
    (hs : ∀ d, s d = 1 ∨ s d = -1) (v : EuclideanSpace ℝ (Fin 3)) (q : Fin N → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    laplacePotential q (fun j ↦ cubeIso σ s v (z j)) (cubeIso σ s v x) =
      laplacePotential q z x := by
  simp only [laplacePotential_def, dist_cubeIso hs v]

private noncomputable def octreeIsoCoord {L : ℕ} (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (c : OctreeCoord L) : OctreeCoord L :=
  fun d ↦
    if s d = 1 then c (σ d)
    else ⟨2 ^ L - 1 - (c (σ d)).val, by
      have hp : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
      omega⟩

private lemma octreeIsoCoord_bijective {L : ℕ} (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) :
    Function.Bijective (octreeIsoCoord (L := L) σ s) := by
  classical
  let inv : OctreeCoord L → OctreeCoord L := fun c e ↦
    if s (σ.symm e) = 1 then c (σ.symm e)
    else ⟨2 ^ L - 1 - (c (σ.symm e)).val, by
      have hp : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
      omega⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun c ↦ ?_, fun c ↦ ?_⟩
  · ext e
    simp only [octreeIsoCoord, inv, Equiv.apply_symm_apply]
    split_ifs with h
    · rfl
    · have : (c e).val < 2 ^ L := (c e).isLt
      simp only
      omega
  · ext d
    simp only [octreeIsoCoord, inv, Equiv.symm_apply_apply]
    split_ifs with h
    · rfl
    · have : (c d).val < 2 ^ L := (c d).isLt
      simp only
      omega

private lemma cubeIso_mem_subcube_iff {B1 : Cube3D} {l : ℝ} (hl : B1.side = l)
    {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → ℝ} (hs : ∀ d, s d = 1 ∨ s d = -1)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ d, v (σ d) = if s d = 1 then B1.origin (σ d) else B1.origin (σ d) + l)
    {L : ℕ} (c : OctreeCoord L) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ (B1.subcube L c).toSet ↔
      cubeIso σ s v x ∈ ((canonCube l (hl ▸ B1.side_pos)).subcube L
        (octreeIsoCoord σ s c)).toSet := by
  have hp : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
  have h2L : (0 : ℝ) < 2 ^ L := pow_pos zero_lt_two L
  have hneg : (-1 : ℝ) ≠ 1 := by norm_num
  constructor
  · intro hx d
    have hxd := hx (σ d)
    simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side, hl] at hxd
    simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side, canonCube_origin, canonCube_side,
      PiLp.zero_apply, zero_add, cubeIso_apply, octreeIsoCoord, hv d]
    rcases hs d with h1 | hm1
    · simp only [h1, ↓reduceIte, one_mul]
      constructor <;> linarith
    · simp only [hm1, hneg, ↓reduceIte]
      have hcast_d : ((2 ^ L - 1 - (c (σ d)).val : ℕ) : ℝ) =
          (2 ^ L : ℝ) - 1 - ((c (σ d)).val : ℝ) := by
        have hc : (c (σ d)).val < 2 ^ L := (c (σ d)).isLt
        rw [Nat.cast_sub (by omega), Nat.cast_sub hp]; push_cast; rfl
      rw [hcast_d]
      have hmul : (2 ^ L : ℝ) * (l / 2 ^ L) = l := by field_simp
      constructor <;> nlinarith
  · intro hx e
    have hxd := hx (σ.symm e)
    simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side, canonCube_origin, canonCube_side,
      PiLp.zero_apply, zero_add, cubeIso_apply, octreeIsoCoord, Equiv.apply_symm_apply,
      hv (σ.symm e)] at hxd
    simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side, hl]
    rcases hs (σ.symm e) with h1 | hm1
    · simp only [h1, ↓reduceIte, one_mul] at hxd
      constructor <;> linarith
    · simp only [hm1, hneg, ↓reduceIte] at hxd
      have hcast_d : ((2 ^ L - 1 - (c e).val : ℕ) : ℝ) =
          (2 ^ L : ℝ) - 1 - ((c e).val : ℝ) := by
        have hc : (c e).val < 2 ^ L := (c e).isLt
        rw [Nat.cast_sub (by omega), Nat.cast_sub hp]; push_cast; rfl
      rw [hcast_d] at hxd
      have hmul : (2 ^ L : ℝ) * (l / 2 ^ L) = l := by field_simp
      constructor <;> nlinarith

private lemma cubeIso_mem_root_iff {B1 : Cube3D} {l : ℝ} (hl : B1.side = l)
    {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → ℝ} (hs : ∀ d, s d = 1 ∨ s d = -1)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ d, v (σ d) = if s d = 1 then B1.origin (σ d) else B1.origin (σ d) + l)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ B1.toSet ↔ cubeIso σ s v x ∈ (canonCube l (hl ▸ B1.side_pos)).toSet := by
  have h := cubeIso_mem_subcube_iff hl hs hv (L := 0) (fun _ ↦ 0) x
  simpa only [Cube3D.subcube_zero] using h

/-- Quasi-uniformity in `B1` transfers under `cubeIso` to `canonCube`. -/
theorem cubeIso_isQuasiUniform {N L C₀ : ℕ} {B1 : Cube3D} {l : ℝ} (hl : B1.side = l)
    {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → ℝ} (hs : ∀ d, s d = 1 ∨ s d = -1)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ d, v (σ d) = if s d = 1 then B1.origin (σ d) else B1.origin (σ d) + l)
    {z : Fin N → EuclideanSpace ℝ (Fin 3)} (hz : IsQuasiUniformInCube B1 L C₀ z) :
    IsQuasiUniformInCube (canonCube l (hl ▸ B1.side_pos)) L C₀ (fun j ↦ cubeIso σ s v (z j)) := by
  classical
  refine ⟨fun j ↦ (cubeIso_mem_root_iff hl hs hv (z j)).mp (hz.1 j), fun c' ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (octreeIsoCoord_bijective (L := L) σ s).2 c'
  have hsub : Nat.card {j : Fin N //
        cubeIso σ s v (z j) ∈ ((canonCube l (hl ▸ B1.side_pos)).subcube L
          (octreeIsoCoord σ s c)).toSet} ≤
      Nat.card {j : Fin N // z j ∈ (B1.subcube L c).toSet} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_le_of_injective
      (fun j ↦ ⟨j.1, (cubeIso_mem_subcube_iff hl hs hv c (z j.1)).mpr j.2⟩) ?_
    intro a b hab
    dsimp only at hab
    exact Subtype.ext (Subtype.mk.inj hab)
  exact hsub.trans (hz.2 c)

private lemma subcube_neighbor_step_ge {B : Cube3D} {d : ℕ} {c1 c2 : OctreeCoord d} {e : Fin 3}
    (hdiff : coordAbsDiff c1 c2 e = 1)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ (B.subcube d c2).toSet) :
    let B1 := B.subcube d c1
    let l := B1.side
    let s : ℝ := if (c1 e).val < (c2 e).val then 1 else -1
    let v0 := if s = 1 then B1.origin e else B1.origin e + l
    l ≤ s * (y e - v0) ∧ s * (y e - v0) ≤ 2 * l := by
  intro B1 l s v0
  have hye := hy e
  have hside2 : (B.subcube d c2).side = l := rfl
  rw [hside2] at hye
  have hsh : (B.subcube d c2).origin e = B1.origin e +
      (((c2 e).val : ℤ) - ((c1 e).val : ℤ) : ℤ) * l := by
    simp only [B1, l, Cube3D.subcube_origin_apply, Cube3D.subcube_side]
    push_cast
    ring
  rw [coordAbsDiff_def] at hdiff
  have hdiff' : ((c1 e).val : ℤ) - ((c2 e).val : ℤ) = 1 ∨
      ((c1 e).val : ℤ) - ((c2 e).val : ℤ) = -1 := by
    change Int.natAbs (((c1 e).val : ℤ) - ((c2 e).val : ℤ)) = 1 at hdiff
    exact Int.natAbs_eq_iff.mp hdiff
  dsimp only [s, v0]
  by_cases hlt : (c1 e).val < (c2 e).val
  · have hstep : ((c2 e).val : ℤ) - ((c1 e).val : ℤ) = 1 := by
      rcases hdiff' with h | h <;> omega
    rw [hstep, Int.cast_one, one_mul] at hsh
    simp only [hlt, ↓reduceIte, one_mul]
    constructor <;> linarith
  · have hstep : ((c2 e).val : ℤ) - ((c1 e).val : ℤ) = -1 := by
      rcases hdiff' with h | h <;> omega
    rw [hstep, Int.cast_neg, Int.cast_one, neg_one_mul] at hsh
    have hneg : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [hlt, ↓reduceIte, hneg]
    constructor <;> linarith

private lemma subcube_neighbor_step_eq {B : Cube3D} {d : ℕ} {c1 c2 : OctreeCoord d} {e : Fin 3}
    (heq : c1 e = c2 e) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ (B.subcube d c2).toSet) :
    let B1 := B.subcube d c1
    0 ≤ y e - B1.origin e ∧ y e - B1.origin e ≤ B1.side := by
  have hye := hy e
  have horig : (B.subcube d c2).origin e = (B.subcube d c1).origin e := by
    simp [Cube3D.subcube_origin_apply, heq]
  have hside2 : (B.subcube d c2).side = (B.subcube d c1).side := rfl
  rw [horig, hside2] at hye
  constructor <;> linarith

private noncomputable def cubeIsoV (B1 : Cube3D) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun f ↦ if s (σ.symm f) = 1 then B1.origin f else B1.origin f + B1.side)

private lemma cubeIsoV_apply (B1 : Cube3D) (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) (e : Fin 3) :
    cubeIsoV B1 σ s (σ e) =
      if s e = 1 then B1.origin (σ e) else B1.origin (σ e) + B1.side := by
  change (if s (σ.symm (σ e)) = 1 then B1.origin (σ e) else B1.origin (σ e) + B1.side) = _
  rw [Equiv.symm_apply_apply]

/-- Rigid coordinate transformation aligning two vertex-sharing subcubes into `[0, l]^3` and
`[l, 2l]^3`. -/
theorem cubeIso_vertex_setup {B : Cube3D} {d : ℕ} {c1 c2 : OctreeCoord d}
    (hcl : classify c1 c2 = .vertex) :
    ∃ σ s v, ((∀ e, s e = 1 ∨ s e = -1) ∧
        ∀ e, v (σ e) = if s e = 1 then (B.subcube d c1).origin (σ e)
          else (B.subcube d c1).origin (σ e) + (B.subcube d c1).side) ∧
      ∀ y ∈ (B.subcube d c2).toSet, ∀ e,
        (B.subcube d c1).side ≤ cubeIso σ s v y e ∧
          cubeIso σ s v y e ≤ 2 * (B.subcube d c1).side := by
  have hall1 := (classify_eq_vertex_iff_forall c1 c2).mp hcl
  let s : Fin 3 → ℝ := fun e ↦ if (c1 e).val < (c2 e).val then 1 else -1
  refine ⟨1, s, cubeIsoV (B.subcube d c1) 1 s,
    ⟨fun e ↦ by simp only [s]; split_ifs <;> simp, cubeIsoV_apply (B.subcube d c1) 1 s⟩,
    fun y hy e ↦ ?_⟩
  rw [cubeIso_apply, cubeIsoV_apply]
  exact subcube_neighbor_step_ge (hall1 e) hy

/-- Rigid coordinate transformation aligning two edge-sharing subcubes into `[0, l]^3` and
`[l, 2l]^2 × [0, l]`. -/
theorem cubeIso_edge_setup {B : Cube3D} {d : ℕ} {c1 c2 : OctreeCoord d}
    (hcl : classify c1 c2 = .edge) :
    ∃ σ s v, ((∀ e, s e = 1 ∨ s e = -1) ∧
        ∀ e, v (σ e) = if s e = 1 then (B.subcube d c1).origin (σ e)
          else (B.subcube d c1).origin (σ e) + (B.subcube d c1).side) ∧
      ∀ y ∈ (B.subcube d c2).toSet,
        ((B.subcube d c1).side ≤ cubeIso σ s v y 0 ∧
          cubeIso σ s v y 0 ≤ 2 * (B.subcube d c1).side) ∧
        ((B.subcube d c1).side ≤ cubeIso σ s v y 1 ∧
          cubeIso σ s v y 1 ≤ 2 * (B.subcube d c1).side) ∧
        (0 ≤ cubeIso σ s v y 2 ∧ cubeIso σ s v y 2 ≤ (B.subcube d c1).side) := by
  obtain ⟨d₀, ⟨hd₀, hother⟩, _⟩ := (classify_eq_edge_iff_existsUnique c1 c2).mp hcl
  let σ : Equiv.Perm (Fin 3) := Equiv.swap d₀ 2
  let s : Fin 3 → ℝ := fun e ↦
    if e = 2 then 1 else if (c1 (σ e)).val < (c2 (σ e)).val then 1 else -1
  refine ⟨σ, s, cubeIsoV (B.subcube d c1) σ s,
    ⟨fun e ↦ by simp only [s]; split_ifs <;> simp, cubeIsoV_apply (B.subcube d c1) σ s⟩,
    fun y hy ↦ ?_⟩
  have hax : ∀ e : Fin 3, e ≠ 2 →
      (B.subcube d c1).side ≤ cubeIso σ s (cubeIsoV (B.subcube d c1) σ s) y e ∧
        cubeIso σ s (cubeIsoV (B.subcube d c1) σ s) y e ≤ 2 * (B.subcube d c1).side :=
    fun e he2 ↦ by
      have hσne : σ e ≠ d₀ := by
        intro heq
        have hsub := (Equiv.eq_symm_apply σ).mpr heq
        rw [Equiv.symm_swap, Equiv.swap_apply_left] at hsub
        exact he2 hsub
      rw [cubeIso_apply, cubeIsoV_apply]
      simp only [s, he2, ↓reduceIte]
      exact subcube_neighbor_step_ge (hother (σ e) hσne) hy
  refine ⟨hax 0 (by decide), hax 1 (by decide), ?_⟩
  have hσ2 : σ 2 = d₀ := Equiv.swap_apply_right d₀ 2
  simpa only [cubeIso_apply, cubeIsoV_apply, s, ↓reduceIte, one_mul, hσ2] using
    subcube_neighbor_step_eq hd₀ hy

/-- Rigid coordinate transformation aligning two face-sharing subcubes into `[0, l]^3` and
`[l, 2l] × [0, l]^2`. -/
theorem cubeIso_face_setup {B : Cube3D} {d : ℕ} {c1 c2 : OctreeCoord d}
    (hcl : classify c1 c2 = .face) :
    ∃ σ s v, ((∀ e, s e = 1 ∨ s e = -1) ∧
        ∀ e, v (σ e) = if s e = 1 then (B.subcube d c1).origin (σ e)
          else (B.subcube d c1).origin (σ e) + (B.subcube d c1).side) ∧
      ∀ y ∈ (B.subcube d c2).toSet,
        ((B.subcube d c1).side ≤ cubeIso σ s v y 0 ∧
          cubeIso σ s v y 0 ≤ 2 * (B.subcube d c1).side) ∧
        (0 ≤ cubeIso σ s v y 1 ∧ cubeIso σ s v y 1 ≤ (B.subcube d c1).side) ∧
        (0 ≤ cubeIso σ s v y 2 ∧ cubeIso σ s v y 2 ≤ (B.subcube d c1).side) := by
  obtain ⟨d₀, ⟨hd₀, hother⟩, _⟩ := (classify_eq_face_iff_existsUnique c1 c2).mp hcl
  let σ : Equiv.Perm (Fin 3) := Equiv.swap d₀ 0
  let s : Fin 3 → ℝ := fun e ↦
    if e = 0 then (if (c1 d₀).val < (c2 d₀).val then 1 else -1) else 1
  refine ⟨σ, s, cubeIsoV (B.subcube d c1) σ s,
    ⟨fun e ↦ by simp only [s]; split_ifs <;> simp, cubeIsoV_apply (B.subcube d c1) σ s⟩,
    fun y hy ↦ ?_⟩
  have h0 : (B.subcube d c1).side ≤ cubeIso σ s (cubeIsoV (B.subcube d c1) σ s) y 0 ∧
      cubeIso σ s (cubeIsoV (B.subcube d c1) σ s) y 0 ≤ 2 * (B.subcube d c1).side := by
    have hσ0 : σ 0 = d₀ := Equiv.swap_apply_right d₀ 0
    simpa only [cubeIso_apply, cubeIsoV_apply, hσ0, s, ↓reduceIte] using
      subcube_neighbor_step_ge hd₀ hy
  have hax : ∀ e : Fin 3, e ≠ 0 →
      0 ≤ cubeIso σ s (cubeIsoV (B.subcube d c1) σ s) y e ∧
        cubeIso σ s (cubeIsoV (B.subcube d c1) σ s) y e ≤ (B.subcube d c1).side :=
    fun e he0 ↦ by
      have hσne : σ e ≠ d₀ := by
        intro heq
        have hsub := (Equiv.eq_symm_apply σ).mpr heq
        rw [Equiv.symm_swap, Equiv.swap_apply_left] at hsub
        exact he0 hsub
      simpa only [cubeIso_apply, cubeIsoV_apply, s, he0, ↓reduceIte, one_mul] using
        subcube_neighbor_step_eq (hother (σ e) hσne) hy
  exact ⟨h0, hax 1 (by decide), hax 2 (by decide)⟩

end RigidIsometry

end Papers.arxiv_2307_16303
