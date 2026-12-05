module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Assanova, Elmira Bakirova, Roza
   Uteshova, "Novel approach for solving multipoint boundary value problem for
   integro-differential equation", arXiv:2309.15805, https://arxiv.org/abs/2309.15805. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15805.KernelApprox

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Multipoint Boundary Value Problems, Partitions, and Parameterization Operators

Core structures, solution predicates, well-posedness definitions, interval partitions, piecewise
continuous function spaces, special Cauchy problems, and parameterization block matrices and
vectors for Fredholm integro-differential equations on `[0, T]`:

1. **Multipoint boundary value problems**: the general Fredholm integro-differential problem
   (1.1)–(1.2) and its degenerate-kernel counterpart (2.1)–(2.2) on `C(Set.Icc 0 T, Fin n → ℝ)`,
   together with well-posedness (Definition 2.3).
2. **Partitions and piecewise continuous spaces**: strictly increasing partitions
   `Δ_m : 0 = t_0 < t_1 < ⋯ < t_m = T`, uniform partitions, and the piecewise continuous space
   `C([0, T], Δ_m, ℝ^{nm})` equipped with its supremum norm `‖u[·]‖₂`.
3. **Special Cauchy problem and parameterization operators**: the parameterized subinterval Cauchy
   problem (2.3)–(2.4), unique solvability (Definition 2.2), fundamental matrix invariance,
   regularity `Δ_m ∈ σ(k, [0, T])` (Definition 2.1), and the operators `E_{*,r}`, `G(Δ_m)`,
   `V(Δ_m)`, `g(f, Δ_m)`, `D_{r,i}(Δ_m)`, `F_r(Δ_m)`, `Q_*(Δ_m)`, and `F_*(Δ_m)` from
   Equations (2.10)–(2.22) and (3.2).

## Main declarations

* `Papers.arxiv_2309_15805.Partition`, `Papers.arxiv_2309_15805.Partition.left`,
  `Papers.arxiv_2309_15805.Partition.right`, `Papers.arxiv_2309_15805.Partition.step`,
  `Papers.arxiv_2309_15805.Partition.mesh`, `Papers.arxiv_2309_15805.Partition.uniform`:
  strictly increasing partitions of `[0, T]` into `m ≥ 1` subintervals.
* `Papers.arxiv_2309_15805.fredholmRhs`, `Papers.arxiv_2309_15805.IsSolution`,
  `Papers.arxiv_2309_15805.degenerateKernel`, `Papers.arxiv_2309_15805.IsDegenerateSolution`,
  `Papers.arxiv_2309_15805.IsWellPosed`, `Papers.arxiv_2309_15805.IsGeneralWellPosed`:
  solutions and well-posedness for (1.1)–(1.2) and (2.1)–(2.2).
* `Papers.arxiv_2309_15805.PiecewiseCont`, `Papers.arxiv_2309_15805.PiecewiseCont.norm`:
  the space `C([0, T], Δ_m, ℝ^{nm})` of subinterval continuous functions with finite left limits.
* `Papers.arxiv_2309_15805.IsSpecialCauchySolution`,
  `Papers.arxiv_2309_15805.IsSpecialCauchyUniquelySolvable`,
  `Papers.arxiv_2309_15805.IsRegularPartition`: special Cauchy problem (2.3)–(2.4) and regular
  partitions `Δ_m ∈ σ(k, [0, T])`.
* `Papers.arxiv_2309_15805.cauchyOp`, `Papers.arxiv_2309_15805.cauchyVecOp`,
  `Papers.arxiv_2309_15805.blockG`, `Papers.arxiv_2309_15805.matrixG`,
  `Papers.arxiv_2309_15805.blockV`, `Papers.arxiv_2309_15805.blockg`,
  `Papers.arxiv_2309_15805.blockD`, `Papers.arxiv_2309_15805.blockF`,
  `Papers.arxiv_2309_15805.matrixQStar`, `Papers.arxiv_2309_15805.vecFStar`:
  parameterization matrices and vectors of Sections 2–3.

## Source correspondence

- Section 1, Equations (1.1)–(1.2) (`main.tex`, lines 64–72):
  `Papers.arxiv_2309_15805.fredholmRhs`, `Papers.arxiv_2309_15805.IsSolution`.
- Section 2, Equations (2.1)–(2.6), Definitions 2.1–2.3, and Equations (2.10)–(2.22)
  (`main.tex`, lines 94–265, 398–399):
  `Papers.arxiv_2309_15805.Partition`, `Papers.arxiv_2309_15805.degenerateKernel`,
  `Papers.arxiv_2309_15805.IsDegenerateSolution`, `Papers.arxiv_2309_15805.PiecewiseCont`,
  `Papers.arxiv_2309_15805.IsSpecialCauchySolution`,
  `Papers.arxiv_2309_15805.IsSpecialCauchyUniquelySolvable`,
  `Papers.arxiv_2309_15805.IsRegularPartition`,
  `Papers.arxiv_2309_15805.blockG`, `Papers.arxiv_2309_15805.matrixG`,
  `Papers.arxiv_2309_15805.blockV`, `Papers.arxiv_2309_15805.blockg`,
  `Papers.arxiv_2309_15805.blockD`, `Papers.arxiv_2309_15805.blockF`,
  `Papers.arxiv_2309_15805.matrixQStar`, `Papers.arxiv_2309_15805.vecFStar`,
  `Papers.arxiv_2309_15805.IsWellPosed`.
- Section 3, Equations (3.1)–(3.2) (`main.tex`, lines 428–436):
  `Papers.arxiv_2309_15805.cauchyOp`, `Papers.arxiv_2309_15805.cauchyVecOp`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2309_15805

/-! ### Block Matrix Operator Norm Bound -/

section BlockMatrixNorm

/-- The `L∞` operator norm of a block matrix `M : Matrix (ι × Fin n) (κ × Fin n) ℝ` is bounded
by the maximum block row-sum `max_p ∑_l ‖block M p l‖`. -/
theorem norm_blockMatrix_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {n : ℕ} (M : Matrix (ι × Fin n) (κ × Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ p : ι, (∑ l : κ, ‖Matrix.of fun i j : Fin n ↦ M (p, i) (l, j)‖) ≤ C) :
    ‖M‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  let c : NNReal := ⟨C, hC⟩
  have hsup : ((Finset.univ : Finset (ι × Fin n)).sup fun q ↦ ∑ r : κ × Fin n, ‖M q r‖₊) ≤ c := by
    refine Finset.sup_le fun ⟨p, i⟩ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have hblock (l : κ) : (∑ j : Fin n, ‖M (p, i) (l, j)‖₊) ≤
        ‖Matrix.of fun a b : Fin n ↦ M (p, a) (l, b)‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun a : Fin n ↦ ∑ b : Fin n, ‖M (p, a) (l, b)‖₊)
        (Finset.mem_univ i)
    have hcoe : (↑(∑ l : κ, ‖Matrix.of fun a b : Fin n ↦ M (p, a) (l, b)‖₊) : ℝ) ≤ C := by
      push_cast
      exact hrow p
    calc (∑ l : κ, ∑ j : Fin n, ‖M (p, i) (l, j)‖₊)
        ≤ ∑ l : κ, ‖Matrix.of fun a b : Fin n ↦ M (p, a) (l, b)‖₊ :=
          Finset.sum_le_sum fun l _ ↦ hblock l
      _ ≤ c := NNReal.coe_le_coe.mp hcoe
  exact NNReal.coe_le_coe.mpr hsup

/-- Extracting the `(p, l)`-th `n × n` block from a block matrix
`M : Matrix (ι × Fin n) (κ × Fin n) ℝ`. -/
def blockEntry {ι κ : Type*} {n : ℕ} (M : Matrix (ι × Fin n) (κ × Fin n) ℝ)
    (p : ι) (l : κ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ M (p, i) (l, j)

@[simp]
theorem blockEntry_apply {ι κ : Type*} {n : ℕ} (M : Matrix (ι × Fin n) (κ × Fin n) ℝ)
    (p : ι) (l : κ) (i j : Fin n) : blockEntry M p l i j = M (p, i) (l, j) := by
  rw [blockEntry, Matrix.of_apply]

/-- The `L∞` operator norm of each `n × n` block `blockEntry M p l` is at most `‖M‖`. -/
theorem norm_blockEntry_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {n : ℕ} (M : Matrix (ι × Fin n) (κ × Fin n) ℝ) (p : ι) (l : κ) :
    ‖blockEntry M p l‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
  calc (∑ j : Fin n, ‖M (p, i) (l, j)‖₊)
      ≤ ∑ l' : κ, ∑ j : Fin n, ‖M (p, i) (l', j)‖₊ :=
        Finset.single_le_sum (f := fun l' : κ ↦ ∑ j : Fin n, ‖M (p, i) (l', j)‖₊)
          (fun _ _ ↦ zero_le) (Finset.mem_univ l)
    _ = ∑ r : κ × Fin n, ‖M (p, i) r‖₊ :=
        (Fintype.sum_prod_type fun r : κ × Fin n ↦ ‖M (p, i) r‖₊).symm
    _ ≤ Finset.univ.sup fun q : ι × Fin n ↦ ∑ r : κ × Fin n, ‖M q r‖₊ :=
        Finset.le_sup (f := fun q : ι × Fin n ↦ ∑ r : κ × Fin n, ‖M q r‖₊)
          (Finset.mem_univ (p, i))

/-- Assembling `n × n` blocks `B p l` into a single block matrix
`Matrix (ι × Fin n) (κ × Fin n) ℝ`. -/
def ofBlocks {ι κ : Type*} {n : ℕ} (B : ι → κ → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (ι × Fin n) (κ × Fin n) ℝ :=
  Matrix.of fun q r ↦ B q.1 r.1 q.2 r.2

@[simp]
theorem ofBlocks_apply {ι κ : Type*} {n : ℕ} (B : ι → κ → Matrix (Fin n) (Fin n) ℝ)
    (p : ι) (i : Fin n) (l : κ) (j : Fin n) :
    ofBlocks B (p, i) (l, j) = B p l i j := by
  rw [ofBlocks, Matrix.of_apply]

@[simp]
theorem blockEntry_ofBlocks {ι κ : Type*} {n : ℕ} (B : ι → κ → Matrix (Fin n) (Fin n) ℝ)
    (p : ι) (l : κ) : blockEntry (ofBlocks B) p l = B p l := by
  ext i j
  simp

/-- Block-matrix-vector multiplication splits into `n`-dimensional block sums. -/
theorem ofBlocks_mulVec_apply {ι κ : Type*} [Fintype κ] {n : ℕ}
    (B : ι → κ → Matrix (Fin n) (Fin n) ℝ) (v : κ → Fin n → ℝ) (p : ι) :
    (fun i : Fin n ↦ (ofBlocks B *ᵥ fun r : κ × Fin n ↦ v r.1 r.2) (p, i)) =
      ∑ l : κ, B p l *ᵥ v l := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ofBlocks_apply, Finset.sum_apply]

end BlockMatrixNorm

/-! ### Partitions of `[0, T]` -/

section Partition

/-- A strictly increasing partition `Δ_m : 0 = t_0 < t_1 < ⋯ < t_m = T` of `[0, T]` into
`m ≥ 1` subintervals. -/
@[ext]
structure Partition (T : ℝ) where
  /-- Number of subintervals `m ≥ 1`. -/
  m : ℕ
  /-- Positivity of the subinterval count `m`. -/
  hm : 0 < m
  /-- Strictly increasing partition nodes `0 = t_0 < t_1 < ⋯ < t_m = T`. -/
  nodes : Fin (m + 1) → ℝ
  /-- Strict monotonicity of the partition nodes. -/
  strictMono : StrictMono nodes
  /-- Left endpoint `t_0 = 0`. -/
  left_eq : nodes 0 = 0
  /-- Right endpoint `t_m = T`. -/
  right_eq : nodes ⟨m, Nat.lt_succ_self m⟩ = T

namespace Partition

/-- Left endpoint `t_{r-1}` of the `r`-th subinterval (`r : Fin Δ.m`). -/
def left {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) : ℝ := Δ.nodes r.castSucc

/-- Right endpoint `t_r` of the `r`-th subinterval (`r : Fin Δ.m`). -/
def right {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) : ℝ := Δ.nodes r.succ

/-- Width `ω_r = t_r - t_{r-1}` of the `r`-th subinterval. -/
def step {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) : ℝ := Δ.right r - Δ.left r

theorem left_def {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) :
    Δ.left r = Δ.nodes r.castSucc := by rw [left]

theorem right_def {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) :
    Δ.right r = Δ.nodes r.succ := by rw [right]

theorem step_def {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) :
    Δ.step r = Δ.right r - Δ.left r := by rw [step]

theorem left_lt_right {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) : Δ.left r < Δ.right r :=
  Δ.strictMono Fin.castSucc_lt_succ

theorem left_le_right {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) : Δ.left r ≤ Δ.right r :=
  (Δ.left_lt_right r).le

theorem step_pos {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) : 0 < Δ.step r :=
  sub_pos.mpr (Δ.left_lt_right r)

theorem zero_lt_T {T : ℝ} (Δ : Partition T) : 0 < T := by
  calc (0 : ℝ) = Δ.nodes 0 := Δ.left_eq.symm
    _ < Δ.nodes ⟨Δ.m, Nat.lt_succ_self Δ.m⟩ :=
        Δ.strictMono (Fin.mk_lt_mk.mpr Δ.hm)
    _ = T := Δ.right_eq

theorem zero_le_T {T : ℝ} (Δ : Partition T) : 0 ≤ T := Δ.zero_lt_T.le

theorem zero_le_left {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) : 0 ≤ Δ.left r := by
  calc (0 : ℝ) = Δ.nodes 0 := Δ.left_eq.symm
    _ ≤ Δ.nodes r.castSucc := Δ.strictMono.monotone (Fin.zero_le _)

theorem right_le_T {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) : Δ.right r ≤ T := by
  calc Δ.right r = Δ.nodes r.succ := Δ.right_def r
    _ ≤ Δ.nodes ⟨Δ.m, Nat.lt_succ_self Δ.m⟩ := Δ.strictMono.monotone (Fin.le_last _)
    _ = T := Δ.right_eq

theorem node_mem_Icc {T : ℝ} (Δ : Partition T) (i : Fin (Δ.m + 1)) :
    Δ.nodes i ∈ Set.Icc 0 T := by
  constructor
  · calc (0 : ℝ) = Δ.nodes 0 := Δ.left_eq.symm
      _ ≤ Δ.nodes i := Δ.strictMono.monotone (Fin.zero_le i)
  · calc Δ.nodes i ≤ Δ.nodes ⟨Δ.m, Nat.lt_succ_self Δ.m⟩ :=
        Δ.strictMono.monotone (Fin.le_last i)
      _ = T := Δ.right_eq

theorem left_mem_Icc {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) : Δ.left r ∈ Set.Icc 0 T :=
  Δ.node_mem_Icc r.castSucc

theorem right_mem_Icc {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) : Δ.right r ∈ Set.Icc 0 T :=
  Δ.node_mem_Icc r.succ

theorem Icc_subset {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) :
    Set.Icc (Δ.left r) (Δ.right r) ⊆ Set.Icc 0 T :=
  Set.Icc_subset_Icc (Δ.zero_le_left r) (Δ.right_le_T r)

/-- Maximum subinterval width `ω̄ = max_{r=1,…,m} (t_r - t_{r-1})`. -/
def mesh {T : ℝ} (Δ : Partition T) : ℝ :=
  Finset.univ.sup' ⟨⟨0, Δ.hm⟩, Finset.mem_univ _⟩ Δ.step

theorem mesh_def {T : ℝ} (Δ : Partition T) :
    Δ.mesh = Finset.univ.sup' ⟨⟨0, Δ.hm⟩, Finset.mem_univ _⟩ Δ.step := by rw [mesh]

theorem step_le_mesh {T : ℝ} (Δ : Partition T) (r : Fin Δ.m) : Δ.step r ≤ Δ.mesh :=
  Finset.le_sup' Δ.step (Finset.mem_univ r)

theorem mesh_pos {T : ℝ} (Δ : Partition T) : 0 < Δ.mesh :=
  (Δ.step_pos ⟨0, Δ.hm⟩).trans_le (Δ.step_le_mesh ⟨0, Δ.hm⟩)

theorem mesh_le_T {T : ℝ} (Δ : Partition T) : Δ.mesh ≤ T := by
  refine Finset.sup'_le _ _ fun r _ ↦ ?_
  have h1 := Δ.zero_le_left r
  have h2 := Δ.right_le_T r
  simp only [step_def]
  linarith

/-- Every `t ∈ [0, T]` belongs to at least one closed subinterval `[t_{r-1}, t_r]`. -/
theorem exists_mem_Icc {T : ℝ} (Δ : Partition T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∃ r : Fin Δ.m, t ∈ Set.Icc (Δ.left r) (Δ.right r) := by
  have h0 : Δ.nodes 0 ≤ t := by simpa [Δ.left_eq] using ht.1
  have hm : t ≤ Δ.nodes ⟨Δ.m, Nat.lt_succ_self Δ.m⟩ := by simpa [Δ.right_eq] using ht.2
  suffices ∀ k (hk : k ≤ Δ.m), t ≤ Δ.nodes ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ r : Fin Δ.m, t ∈ Set.Icc (Δ.left r) (Δ.right r) from this Δ.m le_rfl hm
  intro k hk htk
  induction k with
  | zero =>
    have hteq : t = Δ.nodes 0 := le_antisymm htk h0
    refine ⟨⟨0, Δ.hm⟩, ?_⟩
    rw [hteq]
    exact ⟨le_rfl, Δ.left_le_right ⟨0, Δ.hm⟩⟩
  | succ k ih =>
    by_cases hprev : t ≤ Δ.nodes ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
    · exact ih (Nat.le_of_succ_le hk) hprev
    · push Not at hprev
      refine ⟨⟨k, hk⟩, hprev.le, htk⟩

/-- Every `t ∈ [0, T)` belongs to a unique half-open subinterval `[t_{r-1}, t_r)`. -/
theorem existsUnique_mem_Ico {T : ℝ} (Δ : Partition T) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    ∃! r : Fin Δ.m, t ∈ Set.Ico (Δ.left r) (Δ.right r) := by
  have h0 : Δ.nodes 0 ≤ t := by simpa [Δ.left_eq] using ht.1
  have hm : t < Δ.nodes ⟨Δ.m, Nat.lt_succ_self Δ.m⟩ := by simpa [Δ.right_eq] using ht.2
  have hex : ∃ r : Fin Δ.m, t ∈ Set.Ico (Δ.left r) (Δ.right r) := by
    suffices ∀ k (hk : k ≤ Δ.m), t < Δ.nodes ⟨k, Nat.lt_succ_of_le hk⟩ →
        ∃ r : Fin Δ.m, t ∈ Set.Ico (Δ.left r) (Δ.right r) from this Δ.m le_rfl hm
    intro k hk htk
    induction k with
    | zero =>
      have h0' : t < Δ.nodes 0 := htk
      linarith
    | succ k ih =>
      by_cases hprev : t < Δ.nodes ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
      · exact ih (Nat.le_of_succ_le hk) hprev
      · push Not at hprev
        refine ⟨⟨k, hk⟩, hprev, htk⟩
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, hr, fun r' hr' ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : Δ.right r' ≤ Δ.left r :=
      Δ.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    linarith [hr'.2, hr.1]
  · have hle : Δ.right r ≤ Δ.left r' :=
      Δ.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
    linarith [hr.2, hr'.1]

/-- Uniform partition of `[0, T]` (`0 < T`) into `m ≥ 1` subintervals of equal length `T / m`. -/
noncomputable def uniform {T : ℝ} (hT : 0 < T) (m : ℕ) (hm : 0 < m) : Partition T where
  m := m
  hm := hm
  nodes i := (i.val : ℝ) / (m : ℝ) * T
  strictMono i j hij := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hm') hT
  left_eq := by simp
  right_eq := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp [div_self hm']

@[simp]
theorem uniform_m {T : ℝ} (hT : 0 < T) (m : ℕ) (hm : 0 < m) :
    (uniform hT m hm).m = m := by rw [uniform]

theorem uniform_nodes {T : ℝ} (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (i : Fin ((uniform hT m hm).m + 1)) :
    (uniform hT m hm).nodes i = (i.val : ℝ) / (m : ℝ) * T := by
  dsimp [uniform]

theorem uniform_step {T : ℝ} (hT : 0 < T) (m : ℕ) (hm : 0 < m)
    (r : Fin (uniform hT m hm).m) :
    (uniform hT m hm).step r = T / (m : ℝ) := by
  rw [step_def, right_def, left_def, uniform_nodes, uniform_nodes, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]
  ring

theorem uniform_mesh {T : ℝ} (hT : 0 < T) (m : ℕ) (hm : 0 < m) :
    (uniform hT m hm).mesh = T / (m : ℝ) := by
  rw [mesh_def]
  refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ (uniform_step hT m hm r).le) ?_
  have h0 : (uniform hT m hm).step ⟨0, by rw [uniform_m]; exact hm⟩ = T / (m : ℝ) :=
    uniform_step hT m hm _
  rw [← h0]
  exact Finset.le_sup' (uniform hT m hm).step (Finset.mem_univ _)

end Partition

end Partition

/-! ### Continuous Extensions, Fredholm RHS, Solutions, and Well-Posedness -/

section BVPDefinitions

private theorem continuous_finset_sum_aux {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuous extension of `A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)` to `ℝ` via
`Set.projIcc`. -/
noncomputable def extendMatrix {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A (Set.projIcc 0 T hT t)

theorem extendMatrix_def {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (t : ℝ) :
    extendMatrix hT A t = A (Set.projIcc 0 T hT t) := by rw [extendMatrix]

@[simp]
theorem extendMatrix_apply_mem {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    extendMatrix hT A t = A ⟨t, ht⟩ := by
  simp [extendMatrix, Set.projIcc_of_mem hT ht]

theorem continuous_extendMatrix {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) :
    Continuous (extendMatrix hT A) :=
  A.continuous.comp continuous_projIcc

/-- Continuous extension of `f : C(Set.Icc 0 T, Fin n → ℝ)` to `ℝ` via `Set.projIcc`. -/
noncomputable def extendVec {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (t : ℝ) : Fin n → ℝ :=
  f (Set.projIcc 0 T hT t)

theorem extendVec_def {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (t : ℝ) :
    extendVec hT f t = f (Set.projIcc 0 T hT t) := by rw [extendVec]

@[simp]
theorem extendVec_apply_mem {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    extendVec hT f t = f ⟨t, ht⟩ := by
  simp [extendVec, Set.projIcc_of_mem hT ht]

theorem continuous_extendVec {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) :
    Continuous (extendVec hT f) :=
  f.continuous.comp continuous_projIcc

/-- Right-hand side `A(t) x(t) + ∫_0^T K(t, τ) x(τ) dτ + f(t)` of the Fredholm
integro-differential equation (1.1). -/
noncomputable def fredholmRhs {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (x : C(Set.Icc 0 T, Fin n → ℝ)) (t : ℝ) : Fin n → ℝ :=
  let t' := Set.projIcc 0 T hT t
  A t' *ᵥ x t' + (∫ τ in (0 : ℝ)..T, K (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x τ) + f t'

theorem fredholmRhs_def {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (x : C(Set.Icc 0 T, Fin n → ℝ)) (t : ℝ) :
    fredholmRhs hT A K f x t =
      let t' := Set.projIcc 0 T hT t
      A t' *ᵥ x t' + (∫ τ in (0 : ℝ)..T, K (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x τ) +
        f t' := by rw [fredholmRhs]

theorem continuous_fredholmRhs {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (x : C(Set.Icc 0 T, Fin n → ℝ)) :
    Continuous (fredholmRhs hT A K f x) := by
  have h1 : Continuous fun t : ℝ ↦ A (Set.projIcc 0 T hT t) *ᵥ x (Set.projIcc 0 T hT t) := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum_aux Finset.univ fun j _ ↦ ?_
    exact ((continuous_apply j).comp ((continuous_apply i).comp
      (A.continuous.comp continuous_projIcc))).mul
        ((continuous_apply j).comp (x.continuous.comp continuous_projIcc))
  have hkern : Continuous fun q : ℝ × ℝ ↦
      K (Set.projIcc 0 T hT q.1, Set.projIcc 0 T hT q.2) *ᵥ extendVec hT x q.2 := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum_aux Finset.univ fun j _ ↦ ?_
    have hKij : Continuous fun q : ℝ × ℝ ↦
        K (Set.projIcc 0 T hT q.1, Set.projIcc 0 T hT q.2) i j :=
      (continuous_apply j).comp ((continuous_apply i).comp (K.continuous.comp
        ((continuous_projIcc.comp continuous_fst).prodMk
          (continuous_projIcc.comp continuous_snd))))
    exact hKij.mul ((continuous_apply j).comp ((continuous_extendVec hT x).comp continuous_snd))
  have h2 : Continuous fun t : ℝ ↦
      ∫ τ in (0 : ℝ)..T, K (Set.projIcc 0 T hT t, Set.projIcc 0 T hT τ) *ᵥ extendVec hT x τ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hkern 0 T
  exact (h1.add h2).add (f.continuous.comp continuous_projIcc)

/-- Predicate stating that `x : C(Set.Icc 0 T, Fin n → ℝ)` is a classical solution of the
multipoint Fredholm integro-differential boundary value problem (1.1)–(1.2):
`dx/dt = A(t)x + ∫_0^T K(t, τ)x(τ) dτ + f(t)` on `(0, T)` and `∑_{i=0}^m B_i x(t_i) = d`. -/
def IsSolution {n : ℕ} {T : ℝ} (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ)
    (x : C(Set.Icc 0 T, Fin n → ℝ)) : Prop :=
  (∀ t ∈ Set.Ioo 0 T,
    HasDerivAt (extendVec Δ.zero_le_T x) (fredholmRhs Δ.zero_le_T A K f x t) t) ∧
    (∑ i : Fin (Δ.m + 1), B i *ᵥ x ⟨Δ.nodes i, Δ.node_mem_Icc i⟩) = d

theorem isSolution_def {n : ℕ} {T : ℝ} (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ)
    (x : C(Set.Icc 0 T, Fin n → ℝ)) :
    IsSolution A K Δ B f d x =
      ((∀ t ∈ Set.Ioo 0 T,
        HasDerivAt (extendVec Δ.zero_le_T x) (fredholmRhs Δ.zero_le_T A K f x t) t) ∧
        (∑ i : Fin (Δ.m + 1), B i *ᵥ x ⟨Δ.nodes i, Δ.node_mem_Icc i⟩) = d) := by
  rw [IsSolution]

/-- Any classical solution `x` of (1.1)–(1.2) is automatically `C¹` on `(0, T)` because the
right-hand side `fredholmRhs` is continuous. -/
theorem contDiffOn_of_isSolution {n : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {f : C(Set.Icc 0 T, Fin n → ℝ)} {d : Fin n → ℝ}
    {x : C(Set.Icc 0 T, Fin n → ℝ)} (hx : IsSolution A K Δ B f d x) :
    ContDiffOn ℝ 1 (extendVec Δ.zero_le_T x) (Set.Ioo 0 T) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun t ht ↦ (hx.1 t ht).differentiableAt.differentiableWithinAt, ?_⟩
  have heq : Set.EqOn (derivWithin (extendVec Δ.zero_le_T x) (Set.Ioo 0 T))
      (fredholmRhs Δ.zero_le_T A K f x) (Set.Ioo 0 T) := by
    intro t ht
    rw [(hx.1 t ht).differentiableAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht),
      (hx.1 t ht).deriv]
  exact (continuous_fredholmRhs Δ.zero_le_T A K f x).continuousOn.congr heq

/-- Degenerate matrix kernel `∑_{j=1}^k φ_j(t) ψ_j(τ)` on `[0, T] × [0, T]` (Eq. (2.1)). -/
def degenerateKernel {n k : ℕ} {T : ℝ}
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) :
    C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ) where
  toFun p := ∑ j : Fin k, φ j p.1 * ψ j p.2
  continuous_toFun := by
    refine continuous_finset_sum_aux Finset.univ fun j _ ↦ ?_
    exact ((φ j).continuous.comp continuous_fst).mul ((ψ j).continuous.comp continuous_snd)

@[simp]
theorem degenerateKernel_apply {n k : ℕ} {T : ℝ}
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (p : Set.Icc 0 T × Set.Icc 0 T) :
    degenerateKernel φ ψ p = ∑ j : Fin k, φ j p.1 * ψ j p.2 := by
  rw [degenerateKernel, ContinuousMap.coe_mk]

/-- Solution predicate for the degenerate-kernel multipoint boundary value problem (2.1)–(2.2). -/
def IsDegenerateSolution {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ)
    (x : C(Set.Icc 0 T, Fin n → ℝ)) : Prop :=
  IsSolution A (degenerateKernel φ ψ) Δ B f d x

theorem isDegenerateSolution_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ)
    (x : C(Set.Icc 0 T, Fin n → ℝ)) :
    IsDegenerateSolution A φ ψ Δ B f d x =
      IsSolution A (degenerateKernel φ ψ) Δ B f d x := by
  rw [IsDegenerateSolution]

/-- **Definition 2.3 (Well-posedness of the degenerate-kernel problem (2.1)–(2.2)).**
There exists a constant `K ≥ 0` independent of `f` and `d` such that for every
`f ∈ C([0, T], ℝ^n)` and `d ∈ ℝ^n`, problem (2.1)–(2.2) has a unique solution `x` and
`‖x‖₁ ≤ K * max ‖f‖₁ ‖d‖`. -/
def IsWellPosed {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ),
    (∃! x : C(Set.Icc 0 T, Fin n → ℝ), IsDegenerateSolution A φ ψ Δ B f d x) ∧
    (∀ x : C(Set.Icc 0 T, Fin n → ℝ), IsDegenerateSolution A φ ψ Δ B f d x →
      ‖x‖ ≤ K * max ‖f‖ ‖d‖)

theorem isWellPosed_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    IsWellPosed A φ ψ Δ B =
      (∃ K : ℝ, 0 ≤ K ∧ ∀ (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ),
        (∃! x : C(Set.Icc 0 T, Fin n → ℝ), IsDegenerateSolution A φ ψ Δ B f d x) ∧
        (∀ x : C(Set.Icc 0 T, Fin n → ℝ), IsDegenerateSolution A φ ψ Δ B f d x →
          ‖x‖ ≤ K * max ‖f‖ ‖d‖)) := by
  rw [IsWellPosed]

/-- **Well-posedness of the general Fredholm integro-differential problem (1.1)–(1.2)**
(Definitions 2.3 and Section 4, Theorems 4.2–4.3). -/
def IsGeneralWellPosed {n : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ),
    (∃! x : C(Set.Icc 0 T, Fin n → ℝ), IsSolution A K Δ B f d x) ∧
    (∀ x : C(Set.Icc 0 T, Fin n → ℝ), IsSolution A K Δ B f d x →
      ‖x‖ ≤ C * max ‖f‖ ‖d‖)

theorem isGeneralWellPosed_def {n : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    IsGeneralWellPosed A K Δ B =
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ),
        (∃! x : C(Set.Icc 0 T, Fin n → ℝ), IsSolution A K Δ B f d x) ∧
        (∀ x : C(Set.Icc 0 T, Fin n → ℝ), IsSolution A K Δ B f d x →
          ‖x‖ ≤ C * max ‖f‖ ‖d‖)) := by
  rw [IsGeneralWellPosed]

end BVPDefinitions

/-! ### Piecewise Continuous Space `C([0, T], Δ_m, ℝ^{nm})` and Special Cauchy Problem -/

section PiecewiseAndSpecialCauchy

/-- The space `C([0, T], Δ_m, ℝ^{nm})` of subinterval function systems
`u[t] = (u_1(t), …, u_m(t))` where each `u_r` is continuous on `[t_{r-1}, t_r)` with finite
left-hand limit at `t_r`, equivalently represented as continuous functions on `[t_{r-1}, t_r]`. -/
abbrev PiecewiseCont (n : ℕ) {T : ℝ} (Δ : Partition T) : Type :=
  ∀ r : Fin Δ.m, C(Set.Icc (Δ.left r) (Δ.right r), Fin n → ℝ)

/-- Norm `‖u[·]‖₂ = max_{r=1,…,m} max_{t ∈ [t_{r-1}, t_r]} ‖u_r(t)‖` on `C([0, T], Δ_m, ℝ^{nm})`. -/
noncomputable def piecewiseNorm {n : ℕ} {T : ℝ} {Δ : Partition T}
    (u : PiecewiseCont n Δ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, Δ.hm⟩, Finset.mem_univ _⟩ fun r : Fin Δ.m ↦ ‖u r‖

theorem piecewiseNorm_nonneg {n : ℕ} {T : ℝ} {Δ : Partition T} (u : PiecewiseCont n Δ) :
    0 ≤ piecewiseNorm u :=
  (norm_nonneg (u ⟨0, Δ.hm⟩)).trans (Finset.le_sup' (fun r : Fin Δ.m ↦ ‖u r‖)
    (Finset.mem_univ ⟨0, Δ.hm⟩))

theorem norm_subinterval_le_piecewiseNorm {n : ℕ} {T : ℝ} {Δ : Partition T}
    (u : PiecewiseCont n Δ) (r : Fin Δ.m) :
    ‖u r‖ ≤ piecewiseNorm u :=
  Finset.le_sup' (fun r' : Fin Δ.m ↦ ‖u r'‖) (Finset.mem_univ r)

/-- Evaluation of `u_r` extended to `ℝ` via `Set.projIcc (Δ.left r) (Δ.right r)`. -/
noncomputable def extendSubinterval {n : ℕ} {T : ℝ} {Δ : Partition T} (r : Fin Δ.m)
    (ur : C(Set.Icc (Δ.left r) (Δ.right r), Fin n → ℝ)) (t : ℝ) : Fin n → ℝ :=
  ur (Set.projIcc (Δ.left r) (Δ.right r) (Δ.left_le_right r) t)

theorem extendSubinterval_def {n : ℕ} {T : ℝ} {Δ : Partition T} (r : Fin Δ.m)
    (ur : C(Set.Icc (Δ.left r) (Δ.right r), Fin n → ℝ)) (t : ℝ) :
    extendSubinterval r ur t =
      ur (Set.projIcc (Δ.left r) (Δ.right r) (Δ.left_le_right r) t) := by
  rw [extendSubinterval]

@[simp]
theorem extendSubinterval_apply_mem {n : ℕ} {T : ℝ} {Δ : Partition T} (r : Fin Δ.m)
    (ur : C(Set.Icc (Δ.left r) (Δ.right r), Fin n → ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc (Δ.left r) (Δ.right r)) :
    extendSubinterval r ur t = ur ⟨t, ht⟩ := by
  simp [extendSubinterval, Set.projIcc_of_mem (Δ.left_le_right r) ht]

/-- Solution predicate for the special Cauchy problem with parameters (2.3)–(2.4):
on each subinterval `(t_{r-1}, t_r)`,
`du_r/dt = A(t)(u_r(t) + λ_r) + ∑_s ∑_j ∫_{t_{s-1}}^{t_s} φ_j(t) ψ_j(τ) (u_s(τ) + λ_s) dτ + f(t)`
with `u_r(t_{r-1}) = 0`. -/
def IsSpecialCauchySolution {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ))
    (lam : Fin Δ.m → Fin n → ℝ) (u : PiecewiseCont n Δ) : Prop :=
  (∀ r : Fin Δ.m, u r ⟨Δ.left r, Set.left_mem_Icc.mpr (Δ.left_le_right r)⟩ = 0) ∧
    (∀ r : Fin Δ.m, ∀ t ∈ Set.Ioo (Δ.left r) (Δ.right r),
      HasDerivAt (extendSubinterval r (u r))
        (extendMatrix Δ.zero_le_T A t *ᵥ (extendSubinterval r (u r) t + lam r) +
          (∑ s : Fin Δ.m, ∑ j : Fin k,
            ∫ τ in Δ.left s..Δ.right s,
              (extendMatrix Δ.zero_le_T (φ j) t * extendMatrix Δ.zero_le_T (ψ j) τ) *ᵥ
                (extendSubinterval s (u s) τ + lam s)) +
          extendVec Δ.zero_le_T f t) t)

theorem isSpecialCauchySolution_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ))
    (lam : Fin Δ.m → Fin n → ℝ) (u : PiecewiseCont n Δ) :
    IsSpecialCauchySolution A φ ψ Δ f lam u =
      ((∀ r : Fin Δ.m, u r ⟨Δ.left r, Set.left_mem_Icc.mpr (Δ.left_le_right r)⟩ = 0) ∧
        (∀ r : Fin Δ.m, ∀ t ∈ Set.Ioo (Δ.left r) (Δ.right r),
          HasDerivAt (extendSubinterval r (u r))
            (extendMatrix Δ.zero_le_T A t *ᵥ (extendSubinterval r (u r) t + lam r) +
              (∑ s : Fin Δ.m, ∑ j : Fin k,
                ∫ τ in Δ.left s..Δ.right s,
                  (extendMatrix Δ.zero_le_T (φ j) t * extendMatrix Δ.zero_le_T (ψ j) τ) *ᵥ
                    (extendSubinterval s (u s) τ + lam s)) +
              extendVec Δ.zero_le_T f t) t)) := by
  rw [IsSpecialCauchySolution]

/-- **Definition 2.2 (Unique solvability of the special Cauchy problem (2.3)–(2.4)).**
For every `λ ∈ ℝ^{nm}` and `f ∈ C([0, T], ℝ^n)`, there exists a unique
`u[·] ∈ C([0, T], Δ_m, ℝ^{nm})` solving (2.3)–(2.4). -/
def IsSpecialCauchyUniquelySolvable {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) : Prop :=
  ∀ (f : C(Set.Icc 0 T, Fin n → ℝ)) (lam : Fin Δ.m → Fin n → ℝ),
    ∃! u : PiecewiseCont n Δ, IsSpecialCauchySolution A φ ψ Δ f lam u

theorem isSpecialCauchyUniquelySolvable_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) :
    IsSpecialCauchyUniquelySolvable A φ ψ Δ =
      (∀ (f : C(Set.Icc 0 T, Fin n → ℝ)) (lam : Fin Δ.m → Fin n → ℝ),
        ∃! u : PiecewiseCont n Δ, IsSpecialCauchySolution A φ ψ Δ f lam u) := by
  rw [IsSpecialCauchyUniquelySolvable]

end PiecewiseAndSpecialCauchy

/-! ### Fundamental Matrix Invariance and Parameterization Operators (Eqs. 2.10–2.22, 3.2) -/

section ParameterizationOperators

/-- **Fundamental matrix invariance (lines 204–211).** For any matrix trajectory
`X : ℝ → Matrix (Fin n) (Fin n) ℝ` solving `dX/dt = A(t) X(t)` with `X(a)` invertible,
`X(t) * X(τ)⁻¹ = TauCeti.linearPropagator (extendMatrix hT A) t τ` for all `t, τ : ℝ`. -/
theorem fundamentalMatrix_mul_inv_eq_linearPropagator {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (extendMatrix hT A t * X t) t)
    {a : ℝ} (ha : IsUnit (X a)) (t τ : ℝ) :
    X t * (X τ)⁻¹ = TauCeti.linearPropagator (extendMatrix hT A) t τ := by
  have hAcont := continuous_extendMatrix hT A
  have hXt : X t = TauCeti.linearPropagator (extendMatrix hT A) t a * X a :=
    TauCeti.eq_linearPropagator_mul hAcont hX t a
  have hXτ : X τ = TauCeti.linearPropagator (extendMatrix hT A) τ a * X a :=
    TauCeti.eq_linearPropagator_mul hAcont hX τ a
  have hprop : IsUnit (TauCeti.linearPropagator (extendMatrix hT A) τ a) :=
    TauCeti.isUnit_linearPropagator hAcont τ a
  have hXτ_unit : IsUnit (X τ) := hXτ ▸ hprop.mul ha
  have hXτ_det : IsUnit (X τ).det := (Matrix.isUnit_iff_isUnit_det _).mp hXτ_unit
  calc X t * (X τ)⁻¹
      = (TauCeti.linearPropagator (extendMatrix hT A) t τ * X τ) * (X τ)⁻¹ := by
        rw [hXt, hXτ, ← Matrix.mul_assoc,
          TauCeti.linearPropagator_mul_linearPropagator hAcont t τ a]
    _ = TauCeti.linearPropagator (extendMatrix hT A) t τ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (X τ) hXτ_det, Matrix.mul_one]

/-- Matrix Cauchy solution operator `E_{*,r}(A(·), P(·), t) = ∫_a^t Φ_A(t, τ) P(τ) dτ`
solving `dY/dt = A(t) Y + P(t)`, `Y(a) = 0` (Equation (3.2), line 434). -/
noncomputable def cauchyOp {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (a t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ τ in a..t, TauCeti.linearPropagator (extendMatrix hT A) t τ * P τ

theorem cauchyOp_def {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (a t : ℝ) :
    cauchyOp hT A P a t =
      ∫ τ in a..t, TauCeti.linearPropagator (extendMatrix hT A) t τ * P τ := by rw [cauchyOp]

/-- Vector Cauchy solution operator `∫_a^t Φ_A(t, τ) g(τ) dτ` solving `dy/dt = A(t) y + g(t)`,
`y(a) = 0` (Equation (3.1), line 428). -/
noncomputable def cauchyVecOp {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (g : ℝ → (Fin n → ℝ)) (a t : ℝ) : Fin n → ℝ :=
  ∫ τ in a..t, TauCeti.linearPropagator (extendMatrix hT A) t τ *ᵥ g τ

theorem cauchyVecOp_def {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (g : ℝ → (Fin n → ℝ)) (a t : ℝ) :
    cauchyVecOp hT A g a t =
      ∫ τ in a..t, TauCeti.linearPropagator (extendMatrix hT A) t τ *ᵥ g τ := by rw [cauchyVecOp]

/-- `(p, l)`-th `n × n` block `G_{p,l}(Δ_m)` of the degenerate-kernel Fredholm matrix
(Equation (2.10), line 178). -/
noncomputable def blockG {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (p l : Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ r : Fin Δ.m, ∫ τ in Δ.left r..Δ.right r,
    extendMatrix Δ.zero_le_T (ψ p) τ *
      cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ l)) (Δ.left r) τ

theorem blockG_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (p l : Fin k) :
    blockG A φ ψ Δ p l = ∑ r : Fin Δ.m, ∫ τ in Δ.left r..Δ.right r,
      extendMatrix Δ.zero_le_T (ψ p) τ *
        cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ l)) (Δ.left r) τ := by rw [blockG]

/-- The `nk × nk` matrix `G(Δ_m) = (G_{p,l}(Δ_m))_{p,l=1,…,k}` (line 194). -/
noncomputable def matrixG {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) : Matrix (Fin k × Fin n) (Fin k × Fin n) ℝ :=
  ofBlocks (blockG A φ ψ Δ)

theorem matrixG_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) :
    matrixG A φ ψ Δ = ofBlocks (blockG A φ ψ Δ) := by rw [matrixG]

/-- **Definition 2.1 (Regular partition `Δ_m ∈ σ(k, [0, T])`, line 202).**
The partition `Δ_m` is regular if the `nk × nk` matrix `I - G(Δ_m)` is invertible. -/
def IsRegularPartition {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) : Prop :=
  IsUnit (1 - matrixG A φ ψ Δ)

theorem isRegularPartition_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) :
    IsRegularPartition A φ ψ Δ = IsUnit (1 - matrixG A φ ψ Δ) := by
  rw [IsRegularPartition]

/-- `(p, r)`-th `n × n` block `V_{p,r}(Δ_m)` (Equation (2.11), line 182). -/
noncomputable def blockV {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (p : Fin k) (r : Fin Δ.m) : Matrix (Fin n) (Fin n) ℝ :=
  (∫ τ in Δ.left r..Δ.right r,
    extendMatrix Δ.zero_le_T (ψ p) τ *
      cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ) +
    ∑ j : Fin k, blockG A φ ψ Δ p j *
      ∫ τ₂ in Δ.left r..Δ.right r, extendMatrix Δ.zero_le_T (ψ j) τ₂

theorem blockV_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (p : Fin k) (r : Fin Δ.m) :
    blockV A φ ψ Δ p r =
      (∫ τ in Δ.left r..Δ.right r,
        extendMatrix Δ.zero_le_T (ψ p) τ *
          cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) τ) +
        ∑ j : Fin k, blockG A φ ψ Δ p j *
          ∫ τ₂ in Δ.left r..Δ.right r, extendMatrix Δ.zero_le_T (ψ j) τ₂ := by rw [blockV]

/-- `p`-th `n`-vector block `g_p(f, Δ_m)` (Equation (2.12), line 189). -/
noncomputable def blockg {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ)) (p : Fin k) : Fin n → ℝ :=
  ∑ r : Fin Δ.m, ∫ τ in Δ.left r..Δ.right r,
    extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
      cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ

theorem blockg_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ)) (p : Fin k) :
    blockg A ψ Δ f p = ∑ r : Fin Δ.m, ∫ τ in Δ.left r..Δ.right r,
      extendMatrix Δ.zero_le_T (ψ p) τ *ᵥ
        cauchyVecOp Δ.zero_le_T A (extendVec Δ.zero_le_T f) (Δ.left r) τ := by rw [blockg]

/-- `(j, p)`-th `n × n` block `M_{j,p}(Δ_m)` of `[I - G(Δ_m)]⁻¹` (line 222). -/
noncomputable def blockM {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (j p : Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  blockEntry (1 - matrixG A φ ψ Δ)⁻¹ j p

theorem blockM_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (j p : Fin k) :
    blockM A φ ψ Δ j p = blockEntry (1 - matrixG A φ ψ Δ)⁻¹ j p := by rw [blockM]

/-- `(r, i)`-th `n × n` block `D_{r,i}(Δ_m)` (Equations (2.16)–(2.17), lines 241–247). -/
noncomputable def blockD {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (r i : Fin Δ.m) : Matrix (Fin n) (Fin n) ℝ :=
  (∑ j : Fin k,
    cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) (Δ.right r) *
      (∑ p : Fin k, blockM A φ ψ Δ j p * blockV A φ ψ Δ p i +
        ∫ τ₁ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ j) τ₁)) +
    if i = r then cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) (Δ.right r)
    else 0

theorem blockD_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (r i : Fin Δ.m) :
    blockD A φ ψ Δ r i =
      (∑ j : Fin k,
        cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T (φ j)) (Δ.left r) (Δ.right r) *
          (∑ p : Fin k, blockM A φ ψ Δ j p * blockV A φ ψ Δ p i +
            ∫ τ₁ in Δ.left i..Δ.right i, extendMatrix Δ.zero_le_T (ψ j) τ₁)) +
        if i = r then cauchyOp Δ.zero_le_T A (extendMatrix Δ.zero_le_T A) (Δ.left r) (Δ.right r)
        else 0 := by rw [blockD]

/-- `r`-th `n`-vector `F_r(Δ_m)` (Equation (2.18), line 248). -/
noncomputable def blockF {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ)) (r : Fin Δ.m) : Fin n → ℝ :=
  cauchyVecOp Δ.zero_le_T A
    (fun τ ↦ ∑ j : Fin k, extendMatrix Δ.zero_le_T (φ j) τ *ᵥ
      (∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ f p) + extendVec Δ.zero_le_T f τ)
    (Δ.left r) (Δ.right r)

theorem blockF_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (f : C(Set.Icc 0 T, Fin n → ℝ)) (r : Fin Δ.m) :
    blockF A φ ψ Δ f r =
      cauchyVecOp Δ.zero_le_T A
        (fun τ ↦ ∑ j : Fin k, extendMatrix Δ.zero_le_T (φ j) τ *ᵥ
          (∑ p : Fin k, blockM A φ ψ Δ j p *ᵥ blockg A ψ Δ f p) + extendVec Δ.zero_le_T f τ)
        (Δ.left r) (Δ.right r) := by rw [blockF]

/-- `(q, i)`-th `n × n` block of the `nm × nm` system matrix `Q_*(Δ_m)`
(Equations (2.20)–(2.22), lines 257–262). -/
noncomputable def blockQStar {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (q i : Fin Δ.m) : Matrix (Fin n) (Fin n) ℝ :=
  if hq : q.val = 0 then
    let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩;
    B i.castSucc + B m'.succ * blockD A φ ψ Δ m' i + (if i = m' then B m'.succ else 0)
  else
    let p : Fin Δ.m := ⟨q.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hq) zero_lt_one).trans q.isLt⟩;
    blockD A φ ψ Δ p i + (if i = p then 1 else 0) -
      (if i.val = q.val then 1 else 0)

theorem blockQStar_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (q i : Fin Δ.m) :
    blockQStar A φ ψ Δ B q i =
      if hq : q.val = 0 then
        let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩;
        B i.castSucc + B m'.succ * blockD A φ ψ Δ m' i + (if i = m' then B m'.succ else 0)
      else
        let p : Fin Δ.m :=
          ⟨q.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hq) zero_lt_one).trans q.isLt⟩;
        blockD A φ ψ Δ p i + (if i = p then 1 else 0) -
          (if i.val = q.val then 1 else 0) := by rw [blockQStar]

/-- The `nm × nm` system matrix `Q_*(Δ_m)` of Equation (2.22). -/
noncomputable def matrixQStar {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin Δ.m × Fin n) (Fin Δ.m × Fin n) ℝ :=
  ofBlocks (blockQStar A φ ψ Δ B)

theorem matrixQStar_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    matrixQStar A φ ψ Δ B = ofBlocks (blockQStar A φ ψ Δ B) := by rw [matrixQStar]

/-- `q`-th `n`-vector block of `F_*(Δ_m) = (-d + B_m F_m(Δ_m), F_1(Δ_m), …, F_{m-1}(Δ_m))`
(Equation (2.22), line 264). -/
noncomputable def blockFStar {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) (q : Fin Δ.m) : Fin n → ℝ :=
  if hq : q.val = 0 then
    let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩;
    (-d) + B m'.succ *ᵥ blockF A φ ψ Δ f m'
  else
    let p : Fin Δ.m := ⟨q.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hq) zero_lt_one).trans q.isLt⟩;
    blockF A φ ψ Δ f p

theorem blockFStar_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) (q : Fin Δ.m) :
    blockFStar A φ ψ Δ B f d q =
      if hq : q.val = 0 then
        let m' : Fin Δ.m := ⟨Δ.m - 1, Nat.sub_lt Δ.hm zero_lt_one⟩;
        (-d) + B m'.succ *ᵥ blockF A φ ψ Δ f m'
      else
        let p : Fin Δ.m :=
          ⟨q.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hq) zero_lt_one).trans q.isLt⟩;
        blockF A φ ψ Δ f p := by rw [blockFStar]

/-- The `nm`-vector `F_*(Δ_m)` of Equation (2.22). -/
noncomputable def vecFStar {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) : Fin Δ.m × Fin n → ℝ :=
  fun r ↦ blockFStar A φ ψ Δ B f d r.1 r.2

theorem vecFStar_def {n k : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
    vecFStar A φ ψ Δ B f d = fun r ↦ blockFStar A φ ψ Δ B f d r.1 r.2 := by
  ext r
  rw [vecFStar]

end ParameterizationOperators

end Papers.arxiv_2309_15805
