module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ramin Fakhimi, Hamidreza Validi,
Illya V. Hicks, Tamás Terlaky, Luis F. Zuluaga,
"On relaxations of the max k-cut problem formulations", arXiv:2308.01361 (v1),
https://arxiv.org/abs/2308.01361v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2308_01361.Defs

import Mathlib.Order.Sym2

/-!
# Semidefinite Relaxations of Max $k$-Cut: $\mathrm{BQO}$ vs. $\mathrm{MISDO}$

Formalization of Section 3.4 of Fakhimi, Validi, Hicks, Terlaky, and Zuluaga
(`arXiv:2308.01361v1`), comparing the continuous relaxation of the binary quadratic optimization
($\mathrm{BQO}$) formulation of max $k$-cut against the continuous relaxations of the mixed
integer semidefinite optimization formulations $\mathrm{MISDO\text{-}I}$ and
$\mathrm{MISDO\text{-}II}$, together with a
concrete strictness witness on three vertices for $k = 2$, proved under standard Lean axioms.

## Main declarations

- **Lagrange pairwise-difference identity and semidefinite building blocks**:
  `sym2SqDiff`, `mul_sum_sq_sub_sq_sum_eq_sum_offDiagSym2`,
  `dotProduct_mulVec_smul_sum_vecMulVec_sub_allOnesMatrix`,
  `sum_sq_le_one_of_mem_bqoRelaxation`, `posSemidef_bqoDiagMatrix_of_mem_bqoRelaxation`,
  `posSemidef_smul_sum_vecMulVec_sub_allOnesMatrix_of_mem_bqoRelaxation`,
  `bqoZMatrix_mem_Icc_of_mem_bqoRelaxation`, `bqoZMatrix_mem_misdoIRelaxation_of_mem_bqoRelaxation`.
- **$\mathrm{BQO}$ vs. $\mathrm{MISDO\text{-}I}$ and Loewner-order characterization**:
  `snd_image_bqoZLift_subset_misdoIRelaxation`, `allOnesMatrix_le_smul_iff`,
  `mem_misdoIRelaxation_iff_allOnesMatrix_le_smul`, `isSymm_of_mem_misdoIRelaxation`.
- **$\mathrm{BQO}$ vs. $\mathrm{MISDO\text{-}II}$ and objective compatibility**:
  `bqoZBarMatrix_mem_misdoIIRelaxation_of_mem_bqoRelaxation`,
  `snd_image_bqoZBarLift_subset_misdoIIRelaxation`, `misdoIIObj_bqoZBarMatrix`,
  `isSymm_of_mem_misdoIIRelaxation`.
- **Strictness witness for $n = 3$, $k = 2$**:
  `misdoIStrictWitnessFin3`, `misdoIStrictWitnessFin3_mem_misdoIRelaxation`,
  `misdoIStrictWitnessFin3_notMem_snd_image_bqoZLift`,
  `snd_image_bqoZLift_ssubset_misdoIRelaxation_fin3_two`,
  `misdoIToII_misdoIStrictWitnessFin3_mem_misdoIIRelaxation`,
  `misdoIToII_misdoIStrictWitnessFin3_notMem_snd_image_bqoZBarLift`,
  `snd_image_bqoZBarLift_ssubset_misdoIIRelaxation_fin3_two`.

## Source correspondence

- Section 3.4 (`article.tex`, lines 838–934):
  - Pairwise squared-difference decomposition (`\label{eq:defOne}`, `\label{eq:defTwo}`,
    lines 885–916): `sym2SqDiff`, `mul_sum_sq_sub_sq_sum_eq_sum_offDiagSym2`,
    `dotProduct_mulVec_smul_sum_vecMulVec_sub_allOnesMatrix`.
  - Theorem 4 (`\label{proposition: bqo relaxation vs misdo}`, lines 869–919):
    `bqoZMatrix_mem_misdoIRelaxation_of_mem_bqoRelaxation`,
    `snd_image_bqoZLift_subset_misdoIRelaxation`.
  - Unlabelled corollary on $\mathrm{MISDO\text{-}II}$ (lines 925–933):
    `bqoZBarMatrix_mem_misdoIIRelaxation_of_mem_bqoRelaxation`,
    `snd_image_bqoZBarLift_subset_misdoIIRelaxation`.
-/

@[expose] public section

namespace Papers.«arxiv_2308_01361»

namespace SimpleGraph.MaxKCut

open scoped MatrixOrder

/-! ### 1. Lagrange Pairwise-Difference Identity and Semidefinite Building Blocks -/

section PairwiseDifference

/-- Squared difference $(\beta_i - \beta_j)^2$ evaluated on an unordered pair $\{i, j\}$ in
`Sym2 ι`. -/
noncomputable def sym2SqDiff {ι : Type*} (β : ι → ℝ) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun i j ↦ (β i - β j) ^ 2, fun i j ↦ by ring⟩

lemma sym2SqDiff_def {ι : Type*} (β : ι → ℝ) :
    sym2SqDiff β = Sym2.lift ⟨fun i j ↦ (β i - β j) ^ 2, fun i j ↦ by ring⟩ := rfl

@[simp, grind =] lemma sym2SqDiff_mk {ι : Type*} (β : ι → ℝ) (i j : ι) :
    sym2SqDiff β s(i, j) = (β i - β j) ^ 2 := rfl

/-- `sym2SqDiff β e` is nonnegative for every unordered pair `e`. -/
lemma sym2SqDiff_nonneg {ι : Type*} (β : ι → ℝ) (e : Sym2 ι) : 0 ≤ sym2SqDiff β e := by
  induction e using Sym2.ind with
  | _ i j => rw [sym2SqDiff_mk]; exact sq_nonneg _

/-- `sym2SqDiff β` vanishes on diagonal pairs. -/
lemma sym2SqDiff_eq_zero_of_isDiag {ι : Type*} (β : ι → ℝ) {e : Sym2 ι} (he : e.IsDiag) :
    sym2SqDiff β e = 0 := by
  induction e using Sym2.ind with
  | _ i j => rw [Sym2.mk_isDiag_iff.mp he, sym2SqDiff_mk, sub_self, sq, mul_zero]

private def offDiagSortEquiv (k : ℕ) :
    OffDiagSym2 (Fin k) ≃ {p : Fin k × Fin k // p.1 < p.2} where
  toFun e := ⟨(e.1.inf, e.1.sup), by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp hs
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · simpa only [Sym2.inf_mk, Sym2.sup_mk, inf_eq_left.mpr hlt.le, sup_eq_right.mpr hlt.le]
          using hlt
      · simpa only [Sym2.inf_mk, Sym2.sup_mk, inf_eq_right.mpr hgt.le, sup_eq_left.mpr hgt.le]
          using hgt⟩
  invFun p := offDiagMk p.2.ne
  left_inv e := Subtype.ext ((Sym2.sortEquiv (α := Fin k)).left_inv e.1)
  right_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    exact Subtype.ext (Prod.ext (by simp [hij.le]) (by simp [hij.le]))

/-- Lagrange's pairwise squared-difference identity
$k \sum_{j=1}^k \beta_j^2 - \left(\sum_{j=1}^k \beta_j\right)^2 =
\sum_{\{i, j\} \in \binom{P}{2}} (\beta_i - \beta_j)^2$ on `Fin k`. -/
theorem mul_sum_sq_sub_sq_sum_eq_sum_offDiagSym2 {k : ℕ} (β : Fin k → ℝ) :
    (k : ℝ) * ∑ j : Fin k, (β j) ^ 2 - (∑ j : Fin k, β j) ^ 2 =
      ∑ e : OffDiagSym2 (Fin k), sym2SqDiff β e.1 := by
  have hoff : ∑ e : OffDiagSym2 (Fin k), sym2SqDiff β e.1 =
      ∑ i : Fin k, ∑ j : Fin k, if i < j then (β i - β j) ^ 2 else 0 := by
    rw [← (offDiagSortEquiv k).symm.sum_comp (fun e ↦ sym2SqDiff β e.1)]
    simp only [offDiagSortEquiv, Equiv.coe_fn_symm_mk, offDiagMk_val, sym2SqDiff_mk]
    rw [← (Finset.sum_subtype (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2)
      (fun _ ↦ by simp) (fun p ↦ (β p.1 - β p.2) ^ 2)), Finset.sum_filter,
      ← Finset.sum_product', Finset.univ_product_univ]
  have hswap : (∑ i : Fin k, ∑ j : Fin k, if j < i then (β i - β j) ^ 2 else 0) =
      ∑ i : Fin k, ∑ j : Fin k, if i < j then (β i - β j) ^ 2 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : i < j
      · simp only [h, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte]
  have hdouble : 2 * ∑ e : OffDiagSym2 (Fin k), sym2SqDiff β e.1 =
      ∑ i : Fin k, ∑ j : Fin k, (β i - β j) ^ 2 := by
    calc 2 * ∑ e : OffDiagSym2 (Fin k), sym2SqDiff β e.1
      _ = (∑ i : Fin k, ∑ j : Fin k, if i < j then (β i - β j) ^ 2 else 0) +
            ∑ i : Fin k, ∑ j : Fin k, if j < i then (β i - β j) ^ 2 else 0 := by
          rw [two_mul, hoff, hswap]
      _ = ∑ i : Fin k, ∑ j : Fin k, (β i - β j) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rcases lt_trichotomy i j with hij | rfl | hji
          · rw [ite_eq_left hij, ite_eq_right (asymm hij), add_zero]
          · rw [ite_eq_right (lt_irrefl i), add_zero, sub_self, sq, mul_zero]
          · rw [ite_eq_right (asymm hji), ite_eq_left hji, zero_add]
  have hexpand : ∑ i : Fin k, ∑ j : Fin k, (β i - β j) ^ 2 =
      2 * ((k : ℝ) * ∑ j : Fin k, (β j) ^ 2 - (∑ j : Fin k, β j) ^ 2) := by
    rw [show (∑ i : Fin k, ∑ j : Fin k, (β i - β j) ^ 2) =
      ∑ i : Fin k, ∑ j : Fin k, ((β i) ^ 2 - 2 * (β i * β j) + (β j) ^ 2) from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

/-- On a finite vertex type `V`, when every row of `x` sums to `1`, the quadratic form of
$k \sum_{j=1}^k \mathbf{x}_j \mathbf{x}_j^T - e e^T$ at $b \in \mathbb{R}^V$ equals
$\sum_{\{i, j\} \in \binom{P}{2}} (b^T \mathbf{x}_i - b^T \mathbf{x}_j)^2$. -/
theorem dotProduct_mulVec_smul_sum_vecMulVec_sub_allOnesMatrix {V : Type*} [Fintype V] {k : ℕ}
    {x : V → Fin k → ℝ} (hxsum : ∀ v : V, ∑ j : Fin k, x v j = 1) (b : V → ℝ) :
    b ⬝ᵥ (((k : ℝ) • ∑ j : Fin k, Matrix.vecMulVec (fun v ↦ x v j) (fun v ↦ x v j) -
        allOnesMatrix V).mulVec b) =
      ∑ e : OffDiagSym2 (Fin k), sym2SqDiff (fun j ↦ b ⬝ᵥ fun v ↦ x v j) e.1 := by
  let β : Fin k → ℝ := fun j ↦ b ⬝ᵥ fun v ↦ x v j
  have hsumβ : ∑ j : Fin k, β j = ∑ u : V, b u := by
    dsimp only [β, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum, hxsum u, mul_one]
  rw [← mul_sum_sq_sub_sq_sum_eq_sum_offDiagSym2 β, hsumβ, show
    b ⬝ᵥ (((k : ℝ) • ∑ j : Fin k, Matrix.vecMulVec (fun v ↦ x v j) (fun v ↦ x v j) -
      allOnesMatrix V).mulVec b) =
    ∑ u : V, ∑ v : V, ((k : ℝ) * (∑ j : Fin k, (b u * x u j) * (b v * x v j)) - b u * b v) from by
      dsimp only [dotProduct, Matrix.mulVec]
      refine (Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _).trans
        (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
        allOnesMatrix_apply, smul_eq_mul]
      calc b u * (((k : ℝ) * ∑ j : Fin k, x u j * x v j - 1) * b v)
        _ = (k : ℝ) * (b u * (∑ j : Fin k, x u j * x v j) * b v) - b u * b v := by ring
        _ = (k : ℝ) * (∑ j : Fin k, (b u * x u j) * (b v * x v j)) - b u * b v := by
            congr 1; congr 1
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1
    calc (∑ u : V, ∑ v : V, ∑ j : Fin k, (b u * x u j) * (b v * x v j))
      _ = ∑ u : V, ∑ j : Fin k, ∑ v : V, (b u * x u j) * (b v * x v j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : Fin k, ∑ u : V, ∑ v : V, (b u * x u j) * (b v * x v j) :=
          Finset.sum_comm
      _ = ∑ j : Fin k, (β j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [β, dotProduct]
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  · rw [sq, Finset.sum_mul]

end PairwiseDifference

section SemidefiniteBuildingBlocks
variable {V : Type*} {k : ℕ}

/-- Every fractional $\mathrm{BQO}$ point $x \in \mathcal{R}_{\mathrm{BQO}}$ satisfies
$\sum_{j=1}^k x_{vj}^2 \le 1$ at each vertex $v$. -/
theorem sum_sq_le_one_of_mem_bqoRelaxation {x : V → Fin k → ℝ} (hx : x ∈ bqoRelaxation V k)
    (v : V) : ∑ j : Fin k, (x v j) ^ 2 ≤ 1 := by
  rw [mem_bqoRelaxation_iff] at hx
  obtain ⟨hIcc, hsum⟩ := hx
  calc ∑ j : Fin k, (x v j) ^ 2
    _ ≤ ∑ j : Fin k, x v j := Finset.sum_le_sum fun j _ ↦ by
        rw [sq]; exact mul_le_of_le_one_right (hIcc v j).1 (hIcc v j).2
    _ = 1 := hsum v

/-- For any $x \in \mathcal{R}_{\mathrm{BQO}}$, the diagonal matrix $D^x$ is positive
semidefinite. -/
theorem posSemidef_bqoDiagMatrix_of_mem_bqoRelaxation {x : V → Fin k → ℝ}
    (hx : x ∈ bqoRelaxation V k) : (bqoDiagMatrix x).PosSemidef := by
  classical
  have hdiag : bqoDiagMatrix x = Matrix.diagonal fun v ↦ 1 - ∑ j : Fin k, (x v j) ^ 2 := by
    ext u v
    by_cases h : u = v
    · subst h; rw [bqoDiagMatrix_apply_same, Matrix.diagonal_apply_eq]
    · rw [bqoDiagMatrix_apply_of_ne x h, Matrix.diagonal_apply_ne _ h]
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun v ↦ sub_nonneg.mpr (sum_sq_le_one_of_mem_bqoRelaxation hx v)

/-- For any $x \in \mathcal{R}_{\mathrm{BQO}}$, the matrix
$k \sum_{j=1}^k \mathbf{x}_j \mathbf{x}_j^T - e e^T$ is positive semidefinite. -/
theorem posSemidef_smul_sum_vecMulVec_sub_allOnesMatrix_of_mem_bqoRelaxation {x : V → Fin k → ℝ}
    (hx : x ∈ bqoRelaxation V k) :
    ((k : ℝ) • ∑ j : Fin k, Matrix.vecMulVec (fun v ↦ x v j) (fun v ↦ x v j) -
      allOnesMatrix V).PosSemidef := by
  rw [mem_bqoRelaxation_iff] at hx
  let M : Matrix V V ℝ :=
    (k : ℝ) • ∑ j : Fin k, Matrix.vecMulVec (fun v ↦ x v j) (fun v ↦ x v j) - allOnesMatrix V
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by
    ext u v; simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]), fun y ↦ ?_⟩
  let β : Fin k → ℝ := fun j ↦ ∑ u ∈ y.support, y u * x u j
  let α : ℝ := ∑ u ∈ y.support, y u
  have hα : ∑ j : Fin k, β j = α := by
    dsimp only [β, α]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum, hx.2 u, mul_one]
  have hquad : (y.sum fun u yu ↦ y.sum fun v yv ↦ star yu * M u v * yv) =
      (k : ℝ) * ∑ j : Fin k, (β j) ^ 2 - α ^ 2 := by
    dsimp only [Finsupp.sum]
    rw [show (∑ u ∈ y.support, ∑ v ∈ y.support, star (y u) * M u v * y v) =
      ∑ u ∈ y.support, ∑ v ∈ y.support,
        ((k : ℝ) * (∑ j : Fin k, (y u * x u j) * (y v * x v j)) - y u * y v) from
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        simp only [star_trivial, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.vecMulVec_apply, allOnesMatrix_apply, smul_eq_mul, sub_mul, mul_sub,
          Finset.mul_sum, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · ring]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      calc (∑ u ∈ y.support, ∑ v ∈ y.support, ∑ j : Fin k, (y u * x u j) * (y v * x v j))
        _ = ∑ u ∈ y.support, ∑ j : Fin k, ∑ v ∈ y.support, (y u * x u j) * (y v * x v j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j : Fin k, ∑ u ∈ y.support, ∑ v ∈ y.support, (y u * x u j) * (y v * x v j) :=
            Finset.sum_comm
        _ = ∑ j : Fin k, (β j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [β]; rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    · dsimp only [α]; rw [sq, Finset.sum_mul]
  rw [hquad, ← hα, mul_sum_sq_sub_sq_sum_eq_sum_offDiagSym2]
  exact Finset.sum_nonneg fun e _ ↦ sym2SqDiff_nonneg β e.1

/-- For any $x \in \mathcal{R}_{\mathrm{BQO}}$, every entry of the lifted matrix `bqoZMatrix x`
lies in $[0, 1]$. -/
theorem bqoZMatrix_mem_Icc_of_mem_bqoRelaxation {x : V → Fin k → ℝ} (hx : x ∈ bqoRelaxation V k)
    (u v : V) : bqoZMatrix x u v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mem_bqoRelaxation_iff] at hx
  obtain ⟨hIcc, hsum⟩ := hx
  by_cases huv : u = v
  · subst huv; rw [bqoZMatrix_apply_same]; exact ⟨zero_le_one, le_rfl⟩
  · rw [bqoZMatrix_apply_of_ne x huv]
    refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hIcc u j).1 (hIcc v j).1, ?_⟩
    calc ∑ j : Fin k, x u j * x v j
      _ ≤ ∑ j : Fin k, x u j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hIcc u j).1 (hIcc v j).2
      _ = 1 := hsum u

/-- Every fractional $\mathrm{BQO}$ solution $x \in \mathcal{R}_{\mathrm{BQO}}$ maps under
`bqoZMatrix` into the semidefinite relaxation $\mathcal{R}_{\mathrm{MISDO\text{-}I}}$. -/
theorem bqoZMatrix_mem_misdoIRelaxation_of_mem_bqoRelaxation {x : V → Fin k → ℝ}
    (hx : x ∈ bqoRelaxation V k) : bqoZMatrix x ∈ misdoIRelaxation V k := by
  rw [mem_misdoIRelaxation_iff]
  refine ⟨fun u v ↦ bqoZMatrix_mem_Icc_of_mem_bqoRelaxation hx u v,
    fun v ↦ bqoZMatrix_apply_same x v, ?_⟩
  rw [bqoZMatrix_def, smul_add, add_sub_assoc]
  exact ((posSemidef_bqoDiagMatrix_of_mem_bqoRelaxation hx).smul (Nat.cast_nonneg k)).add
    (posSemidef_smul_sum_vecMulVec_sub_allOnesMatrix_of_mem_bqoRelaxation hx)

end SemidefiniteBuildingBlocks

/-! ### 2. $\mathrm{BQO}$ vs. $\mathrm{MISDO\text{-}I}$ and Loewner-Order Characterization -/

/-- The projection onto $Z$ of the lifted $\mathrm{BQO}$ continuous relaxation
$\mathcal{R}^Z_{\mathrm{BQO}}$ is contained in the semidefinite continuous relaxation
$\mathcal{R}_{\mathrm{MISDO\text{-}I}}$. -/
theorem snd_image_bqoZLift_subset_misdoIRelaxation (V : Type*) (k : ℕ) :
    Prod.snd '' bqoZLift V k ⊆ misdoIRelaxation V k := by
  rw [image_snd_bqoZLift]
  rintro _ ⟨x, hx, rfl⟩
  exact bqoZMatrix_mem_misdoIRelaxation_of_mem_bqoRelaxation hx

/-- Loewner-order characterization of the semidefinite constraint $k Z \succeq e e^T$:
`allOnesMatrix V ≤ (k : ℝ) • Z` holds if and only if `(k : ℝ) • Z - allOnesMatrix V` is positive
semidefinite. -/
theorem allOnesMatrix_le_smul_iff {V : Type*} (k : ℕ) (Z : Matrix V V ℝ) :
    allOnesMatrix V ≤ (k : ℝ) • Z ↔ ((k : ℝ) • Z - allOnesMatrix V).PosSemidef :=
  Matrix.le_iff

/-- Membership in $\mathcal{R}_{\mathrm{MISDO\text{-}I}}$ expressed directly via the Loewner
order `allOnesMatrix V ≤ (k : ℝ) • Z`. -/
theorem mem_misdoIRelaxation_iff_allOnesMatrix_le_smul {V : Type*} {k : ℕ} {Z : Matrix V V ℝ} :
    Z ∈ misdoIRelaxation V k ↔
      (∀ u v, Z u v ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ v, Z v v = 1) ∧ allOnesMatrix V ≤ (k : ℝ) • Z := by
  rw [mem_misdoIRelaxation_iff, allOnesMatrix_le_smul_iff]

/-- Every matrix in $\mathcal{R}_{\mathrm{MISDO\text{-}I}}$ is symmetric whenever $1 \le k$. -/
theorem isSymm_of_mem_misdoIRelaxation {V : Type*} {k : ℕ} (hk : 1 ≤ k) {Z : Matrix V V ℝ}
    (hZ : Z ∈ misdoIRelaxation V k) : Z.IsSymm := by
  rw [mem_misdoIRelaxation_iff] at hZ
  exact isSymm_of_posSemidef_smul_sub_allOnesMatrix hk hZ.2.2

/-! ### 3. $\mathrm{BQO}$ vs. $\mathrm{MISDO\text{-}II}$ and Objective Compatibility -/

/-- For $2 \le k$, every fractional $\mathrm{BQO}$ solution $x \in \mathcal{R}_{\mathrm{BQO}}$
maps under `bqoZBarMatrix` into $\mathcal{R}_{\mathrm{MISDO\text{-}II}}$. -/
theorem bqoZBarMatrix_mem_misdoIIRelaxation_of_mem_bqoRelaxation {V : Type*} {k : ℕ} (hk : 2 ≤ k)
    {x : V → Fin k → ℝ} (hx : x ∈ bqoRelaxation V k) :
    bqoZBarMatrix x ∈ misdoIIRelaxation V k := by
  rw [bqoZBarMatrix_eq_misdoIToII, mem_misdoIIRelaxation_misdoIToII_iff hk]
  exact bqoZMatrix_mem_misdoIRelaxation_of_mem_bqoRelaxation hx

/-- For $2 \le k$, the projection onto $\bar{Z}$ of the lifted $\mathrm{BQO}$ continuous
relaxation $\mathcal{R}^{\bar{Z}}_{\mathrm{BQO}}$ is contained in
$\mathcal{R}_{\mathrm{MISDO\text{-}II}}$. -/
theorem snd_image_bqoZBarLift_subset_misdoIIRelaxation {V : Type*} {k : ℕ} (hk : 2 ≤ k) :
    Prod.snd '' bqoZBarLift V k ⊆ misdoIIRelaxation V k := by
  rw [image_snd_bqoZBarLift]
  rintro _ ⟨x, hx, rfl⟩
  exact bqoZBarMatrix_mem_misdoIIRelaxation_of_mem_bqoRelaxation hk hx

/-- For $2 \le k$ on a finite vertex type `V`, evaluating the $\mathrm{MISDO\text{-}II}$ objective
on `bqoZBarMatrix x` recovers `bqoObj G w x`. -/
theorem misdoIIObj_bqoZBarMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (hk : 2 ≤ k) (x : V → Fin k → ℝ) :
    misdoIIObj G w k (bqoZBarMatrix x) = bqoObj G w x := by
  rw [bqoZBarMatrix_eq_misdoIToII, misdoIIObj_misdoIToII G w hk, misdoIObj_bqoZMatrix]

/-- Every matrix in $\mathcal{R}_{\mathrm{MISDO\text{-}II}}$ is symmetric. -/
theorem isSymm_of_mem_misdoIIRelaxation {V : Type*} {k : ℕ} {ZBar : Matrix V V ℝ}
    (hZBar : ZBar ∈ misdoIIRelaxation V k) : ZBar.IsSymm := by
  rw [mem_misdoIIRelaxation_iff] at hZBar
  exact Matrix.isHermitian_iff_isSymm.mp hZBar.2.2.isHermitian

/-! ### 4. Strictness Witness on Three Vertices for $k = 2$ -/

/-- Symmetric $3 \times 3$ matrix with unit diagonal and off-diagonal entries $1 / 4$, witnessing
strictness of the $\mathrm{BQO}$ vs. $\mathrm{MISDO\text{-}I}$ relaxation inclusion on `Fin 3`
for $k = 2$. -/
noncomputable def misdoIStrictWitnessFin3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun u v ↦ if u = v then 1 else 1 / 4

lemma misdoIStrictWitnessFin3_def :
    misdoIStrictWitnessFin3 = Matrix.of fun u v ↦ if u = v then 1 else 1 / 4 := rfl

@[simp, grind =] lemma misdoIStrictWitnessFin3_apply (u v : Fin 3) :
    misdoIStrictWitnessFin3 u v = if u = v then 1 else 1 / 4 := rfl

/-- `misdoIStrictWitnessFin3` belongs to the semidefinite continuous relaxation
`misdoIRelaxation (Fin 3) 2`. -/
theorem misdoIStrictWitnessFin3_mem_misdoIRelaxation :
    misdoIStrictWitnessFin3 ∈ misdoIRelaxation (Fin 3) 2 := by
  rw [mem_misdoIRelaxation_iff]
  refine ⟨fun u v ↦ ?_, fun v ↦ by simp, ?_⟩
  · by_cases h : u = v <;>
      simp only [misdoIStrictWitnessFin3_apply, h, ↓reduceIte, Set.mem_Icc] <;> norm_num
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr ?_)
      fun b ↦ ?_
    · ext u v
      by_cases h : u = v
      · subst h; rfl
      · simp [Matrix.transpose_apply, h, Ne.symm h]
    · have hsq :
          star b ⬝ᵥ
            ((((2 : ℕ) : ℝ) • misdoIStrictWitnessFin3 - allOnesMatrix (Fin 3)).mulVec b) =
            ((b 0 - b 1) ^ 2 + (b 1 - b 2) ^ 2 + (b 2 - b 0) ^ 2) / 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat,
          misdoIStrictWitnessFin3_apply, allOnesMatrix_apply, ↓reduceIte,
          (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
          (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2),
          (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)]
        ring
      rw [hsq]
      positivity

/-- `misdoIStrictWitnessFin3` does not lie in the projected $\mathrm{BQO}$ continuous relaxation
`Prod.snd '' bqoZLift (Fin 3) 2`. -/
theorem misdoIStrictWitnessFin3_notMem_snd_image_bqoZLift :
    misdoIStrictWitnessFin3 ∉ Prod.snd '' bqoZLift (Fin 3) 2 := by
  rw [image_snd_bqoZLift]
  rintro ⟨x, hx, hZ⟩
  rw [mem_bqoRelaxation_iff] at hx
  have hrow : ∀ u : Fin 3, x u 1 = 1 - x u 0 := fun u ↦ by
    have hsum := hx.2 u
    rw [Fin.sum_univ_two] at hsum
    linarith
  have hoff : ∀ {u v : Fin 3}, u ≠ v →
      x u 0 * x v 0 + (1 - x u 0) * (1 - x v 0) = 1 / 4 := fun {u v} huv ↦ by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M u v) hZ
    rw [bqoZMatrix_apply_of_ne x huv, Fin.sum_univ_two, hrow u, hrow v,
      misdoIStrictWitnessFin3_apply, ite_eq_right huv] at hentry
    exact hentry
  have h01 := hoff (by decide : (0 : Fin 3) ≠ 1)
  have h02 := hoff (by decide : (0 : Fin 3) ≠ 2)
  have h12 := hoff (by decide : (1 : Fin 3) ≠ 2)
  have hfac : (2 * x 0 0 - 1) * (x 1 0 - x 2 0) = 0 := by
    calc (2 * x 0 0 - 1) * (x 1 0 - x 2 0)
      _ = (x 0 0 * x 1 0 + (1 - x 0 0) * (1 - x 1 0)) -
            (x 0 0 * x 2 0 + (1 - x 0 0) * (1 - x 2 0)) := by ring
      _ = 1 / 4 - 1 / 4 := by rw [h01, h02]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hfac with ha0 | ha12
  · have hx0 : x 0 0 = 1 / 2 := by linarith
    rw [hx0] at h01
    linarith
  · have hx12 : x 2 0 = x 1 0 := by linarith
    rw [hx12] at h12
    have hsq : 0 ≤ (x 1 0 - 1 / 2) ^ 2 := sq_nonneg _
    linarith [show (x 1 0 - 1 / 2) ^ 2 =
      (x 1 0 * x 1 0 + (1 - x 1 0) * (1 - x 1 0) - 1 / 2) / 2 by ring]

/-- Strictness of the $\mathrm{BQO}$ vs. $\mathrm{MISDO\text{-}I}$ relaxation inclusion on
`Fin 3` for $k = 2$: `Prod.snd '' bqoZLift (Fin 3) 2 ⊂ misdoIRelaxation (Fin 3) 2`. -/
theorem snd_image_bqoZLift_ssubset_misdoIRelaxation_fin3_two :
    Prod.snd '' bqoZLift (Fin 3) 2 ⊂ misdoIRelaxation (Fin 3) 2 :=
  (Set.ssubset_iff_of_subset (snd_image_bqoZLift_subset_misdoIRelaxation (Fin 3) 2)).mpr
    ⟨misdoIStrictWitnessFin3, misdoIStrictWitnessFin3_mem_misdoIRelaxation,
      misdoIStrictWitnessFin3_notMem_snd_image_bqoZLift⟩

/-- Image of `misdoIStrictWitnessFin3` under `misdoIToII 2` belongs to
`misdoIIRelaxation (Fin 3) 2`. -/
theorem misdoIToII_misdoIStrictWitnessFin3_mem_misdoIIRelaxation :
    misdoIToII 2 misdoIStrictWitnessFin3 ∈ misdoIIRelaxation (Fin 3) 2 :=
  (mem_misdoIIRelaxation_misdoIToII_iff (by decide : 2 ≤ 2)).mpr
    misdoIStrictWitnessFin3_mem_misdoIRelaxation

/-- Image of `misdoIStrictWitnessFin3` under `misdoIToII 2` does not lie in the projected
$\mathrm{BQO}$ continuous relaxation `Prod.snd '' bqoZBarLift (Fin 3) 2`. -/
theorem misdoIToII_misdoIStrictWitnessFin3_notMem_snd_image_bqoZBarLift :
    misdoIToII 2 misdoIStrictWitnessFin3 ∉ Prod.snd '' bqoZBarLift (Fin 3) 2 := by
  rw [image_snd_bqoZBarLift]
  rintro ⟨x, hx, hZBar⟩
  rw [bqoZBarMatrix_eq_misdoIToII] at hZBar
  have hZ : bqoZMatrix x = misdoIStrictWitnessFin3 :=
    (misdoEquiv (V := Fin 3) (by decide : 2 ≤ 2)).injective hZBar
  exact misdoIStrictWitnessFin3_notMem_snd_image_bqoZLift
    (by rw [image_snd_bqoZLift]; exact ⟨x, hx, hZ⟩)

/-- Strictness of the $\mathrm{BQO}$ vs. $\mathrm{MISDO\text{-}II}$ relaxation inclusion on
`Fin 3` for $k = 2$: `Prod.snd '' bqoZBarLift (Fin 3) 2 ⊂ misdoIIRelaxation (Fin 3) 2`. -/
theorem snd_image_bqoZBarLift_ssubset_misdoIIRelaxation_fin3_two :
    Prod.snd '' bqoZBarLift (Fin 3) 2 ⊂ misdoIIRelaxation (Fin 3) 2 :=
  (Set.ssubset_iff_of_subset
    (snd_image_bqoZBarLift_subset_misdoIIRelaxation (by decide : 2 ≤ 2))).mpr
    ⟨misdoIToII 2 misdoIStrictWitnessFin3,
      misdoIToII_misdoIStrictWitnessFin3_mem_misdoIIRelaxation,
      misdoIToII_misdoIStrictWitnessFin3_notMem_snd_image_bqoZBarLift⟩

end SimpleGraph.MaxKCut

end Papers.«arxiv_2308_01361»
