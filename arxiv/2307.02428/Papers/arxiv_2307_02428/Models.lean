module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miles Bakenhus, Sonja Petrović, "Sampling
   lattice points in a polytope: a Bayesian biased algorithm with random updates",
   arXiv:2307.02428 (v1), https://arxiv.org/abs/2307.02428, DOI:
   https://doi.org/10.2140/astat.2024.15.61. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02428.Fiber
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Benchmark Models, Lattice Bases, and Segmented Fibers

Under standard Lean axioms, this module formalizes the three benchmark statistical and polyhedral
models studied in Section 3 of `arXiv:2307.02428v1` (*Sampling
lattice points in a polytope: a Bayesian biased algorithm with random updates*, by Miles Bakenhus
and Sonja Petrović):

- **Two-way independence model and Diaconis–Sturmfels $4 \times 4$ table**: the marginal
  configuration matrix `indepMatrix R C`, the $(R - 1)(C - 1)$ minimal lattice basis
  `indepLatticeBasis R C` of basic $2 \times 2$ tetrad moves rooted at $(0, 0)$
  (`isMinimalLatticeBasis_indepLatticeBasis`), unconditional fiber finiteness
  (`finite_fiber_indepMatrix`), and the $4 \times 4$ Diaconis–Sturmfels table `ds98Table` in the
  fiber over `ds98Marginal` (`ds98Table_mem_fiber`).
- **No-three-factor interaction model on $Q \times Q \times Q$ tables**: the block configuration
  matrix `noThreeFactorMatrix Q` ($\Lambda^{(Q)}(A^*)$), the block lattice basis construction
  `noThreeFactorLatticeBasis Q Bstar` (`isLatticeBasis_noThreeFactorLatticeBasis`,
  `isMinimalLatticeBasis_noThreeFactorLatticeBasis`), and unconditional fiber finiteness
  (`finite_fiber_noThreeFactorMatrix`).
- **Hemmecke–Windisch segmented fiber family $A_k$**: the $(2k + 1) \times (4k + 2)$ matrix
  `hwMatrix k`, right-hand side `hwTarget k`, bridge move `hwBridgeMove k`, canonical segment
  representatives `hwPointZero k` and `hwPointOne k`, disjoint two-segment fiber decomposition
  (`mem_fiber_hwMatrix_iff`), explicit bijection with `Bool × (Fin k → Bool)` (`fiberHwEquiv`),
  exact fiber cardinality $2^{k+1}$ (`card_fiber_hwMatrix`, specializing to `2048` at $k = 10$ in
  `card_fiber_hwMatrix_ten`), minimal lattice basis `hwLatticeBasis k`
  (`isMinimalLatticeBasis_hwLatticeBasis`), and uniqueness of the single bottleneck bridge edge
  between segments (`hwBridgeMove_unique_between_segments`, `hwFiberGraph_bridge_unique`).

## Main declarations

- `indepMatrix`, `indepLatticeBasis`, `isMinimalLatticeBasis_indepLatticeBasis`,
  `finite_fiber_indepMatrix`, `ds98Table`, `ds98Marginal`, `ds98Table_mem_fiber`
- `noThreeFactorMatrix`, `noThreeFactorLatticeBasis`,
  `isLatticeBasis_noThreeFactorLatticeBasis`, `isMinimalLatticeBasis_noThreeFactorLatticeBasis`,
  `finite_fiber_noThreeFactorMatrix`
- `HwRow`, `HwCol`, `hwMatrix`, `hwTarget`, `hwBridgeMove`, `hwPointZero`, `hwPointOne`,
  `hwPointZero_mem_fiber`, `hwPointOne_mem_fiber`, `hwPointZero_add_hwBridgeMove_eq_hwPointOne`,
  `hwSegmentZero`, `hwSegmentOne`, `mem_fiber_hwMatrix_iff`, `fiberHwEquiv`,
  `card_fiber_hwMatrix`, `card_fiber_hwMatrix_ten`, `hwBridgeMove_unique_between_segments`,
  `hwLatticeBasis`, `isMinimalLatticeBasis_hwLatticeBasis`, `hwFiberGraph_bridge_unique`

## Source correspondence

Formalizes the mathematical models, lattice-basis constructions, and fiber characterizations from
Section 3 (Simulations and experiments, `\label{section:simulations}`: Subsection 3.1
`\label{section: ds98 table example}`, Subsection 3.2, and Subsection 3.3
`\label{section: HW fibers}`) of `arXiv:2307.02428v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_02428

open Matrix

/-! ### Two-way independence model and Diaconis–Sturmfels $4 \times 4$ table -/

/-- Configuration matrix $A^* \in \mathbb{Z}^{(R + C) \times (R \times C)}$ for the two-way
independence model on $R \times C$ contingency tables, computing row sums at `Sum.inl r` and
column sums at `Sum.inr c`. -/
def indepMatrix (R C : ℕ) : Matrix (Fin R ⊕ Fin C) (Fin R × Fin C) ℤ :=
  Matrix.of fun i j ↦ match i with
    | Sum.inl r => if j.1 = r then 1 else 0
    | Sum.inr c => if j.2 = c then 1 else 0

/-- Definitional equality for `indepMatrix`. -/
lemma indepMatrix_def (R C : ℕ) :
    indepMatrix R C = Matrix.of (fun i (j : Fin R × Fin C) ↦ match i with
      | Sum.inl r => if j.1 = r then 1 else 0
      | Sum.inr c => if j.2 = c then 1 else 0) :=
  rfl

/-- Row-marginal entry of `indepMatrix R C *ᵥ x`. -/
@[simp, grind =]
lemma indepMatrix_mulVec_inl (R C : ℕ) (x : Fin R × Fin C → ℤ) (r : Fin R) :
    (indepMatrix R C *ᵥ x) (Sum.inl r) = ∑ c : Fin C, x (r, c) := by
  simp only [mulVec, dotProduct, indepMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'
    simp [hr']
  · simp

/-- Column-marginal entry of `indepMatrix R C *ᵥ x`. -/
@[simp, grind =]
lemma indepMatrix_mulVec_inr (R C : ℕ) (x : Fin R × Fin C → ℤ) (c : Fin C) :
    (indepMatrix R C *ᵥ x) (Sum.inr c) = ∑ r : Fin R, x (r, c) := by
  simp only [mulVec, dotProduct, indepMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    simp [hc']
  · simp

/-- One-dimensional tetrad coordinate weight: `1` at `coord = idx + 1`, `-1` at `coord = 0`, and
`0` elsewhere. -/
def tetradFactor (idx coord : ℕ) : ℤ :=
  if coord = idx + 1 then 1 else if coord = 0 then -1 else 0

private lemma tetradFactor_sum_succ (n : ℕ) (i : Fin n) :
    ∑ r : Fin (n + 1), tetradFactor i.1 r.1 = 0 := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]
  have h0 : tetradFactor i.1 0 = -1 := by simp [tetradFactor]
  have hs : ∑ r : Fin n, tetradFactor i.1 (r.1 + 1) = 1 := by
    have hterm : ∀ r : Fin n, tetradFactor i.1 (r.1 + 1) = if r = i then 1 else 0 := by
      intro r
      simp [tetradFactor, Fin.ext_iff]
    simp [hterm]
  rw [h0, hs]
  ring

private lemma tetradFactor_mul_sum_zero (n : ℕ) (y : Fin n → ℤ) :
    ∑ i : Fin n, tetradFactor i.1 0 * y i = - ∑ i : Fin n, y i := by
  have hterm : ∀ i : Fin n, tetradFactor i.1 0 * y i = -y i := fun i ↦ by
    simp [tetradFactor]
  simp [hterm]

private lemma tetradFactor_mul_sum_succ (n : ℕ) (r : Fin n) (y : Fin n → ℤ) :
    ∑ i : Fin n, tetradFactor i.1 r.succ.1 * y i = y r := by
  simp only [Fin.val_succ]
  have hterm : ∀ i : Fin n, tetradFactor i.1 (r.1 + 1) * y i = if i = r then y i else 0 := by
    intro i
    by_cases hir : i = r
    · subst hir
      simp [tetradFactor]
    · have hne : (r : ℕ) ≠ (i : ℕ) := fun h ↦ hir (Fin.ext h.symm)
      simp [tetradFactor, hne, hir]
  simp [hterm]

/-- Minimal lattice basis for the two-way independence model on $R \times C$ contingency tables,
consisting of the $(R - 1)(C - 1)$ basic $2 \times 2$ tetrad moves
$e_{(i + 1, j + 1)} - e_{(i + 1, 0)} - e_{(0, j + 1)} + e_{(0, 0)}$ rooted at $(0, 0)$. -/
def indepLatticeBasis (R C : ℕ) :
    Matrix (Fin R × Fin C) (Fin (R - 1) × Fin (C - 1)) ℤ :=
  Matrix.of fun rc ij ↦ tetradFactor ij.1.1 rc.1.1 * tetradFactor ij.2.1 rc.2.1

/-- Entry characterization for `indepLatticeBasis`. -/
lemma indepLatticeBasis_apply (R C : ℕ) (rc : Fin R × Fin C)
    (ij : Fin (R - 1) × Fin (C - 1)) :
    indepLatticeBasis R C rc ij =
      tetradFactor ij.1.1 rc.1.1 * tetradFactor ij.2.1 rc.2.1 :=
  rfl

private lemma indepLatticeBasis_mulVec_eq (R' C' : ℕ) (y : Fin R' × Fin C' → ℤ)
    (r : Fin (R' + 1)) (c : Fin (C' + 1)) :
    (indepLatticeBasis (R' + 1) (C' + 1) *ᵥ y) (r, c) =
      ∑ i : Fin R', tetradFactor i.1 r.1 *
        ∑ j : Fin C', tetradFactor j.1 c.1 * y (i, j) := by
  simp only [mulVec, dotProduct, indepLatticeBasis, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For positive dimensions $R > 0$ and $C > 0$, `indepLatticeBasis R C` is a minimal lattice
basis for `indepMatrix R C`. -/
theorem isMinimalLatticeBasis_indepLatticeBasis (R C : ℕ) (hR : 0 < R) (hC : 0 < C) :
    IsMinimalLatticeBasis (indepMatrix R C) (indepLatticeBasis R C) := by
  cases R with
  | zero => omega
  | succ R' =>
    cases C with
    | zero => omega
    | succ C' =>
      refine ⟨⟨fun ⟨i, j⟩ ↦ ?_, fun z hz ↦ ?_⟩, fun y₁ y₂ hy ↦ ?_⟩
      · rw [LinearMap.mem_ker, mulVecLin_apply]
        ext row
        rcases row with r | c
        · simp only [indepMatrix_mulVec_inl, indepLatticeBasis, Matrix.of_apply, Pi.zero_apply]
          rw [← Finset.mul_sum, tetradFactor_sum_succ, mul_zero]
        · simp only [indepMatrix_mulVec_inr, indepLatticeBasis, Matrix.of_apply, Pi.zero_apply]
          rw [← Finset.sum_mul, tetradFactor_sum_succ, zero_mul]
      · rw [LinearMap.mem_ker, mulVecLin_apply] at hz
        have hz_row : ∀ r : Fin (R' + 1), z (r, 0) + ∑ j : Fin C', z (r, j.succ) = 0 := by
          intro r
          have hr := congr_fun hz (Sum.inl r)
          rw [indepMatrix_mulVec_inl, Fin.sum_univ_succ] at hr
          exact hr
        have hz_col : ∀ c : Fin (C' + 1), z (0, c) + ∑ i : Fin R', z (i.succ, c) = 0 := by
          intro c
          have hc := congr_fun hz (Sum.inr c)
          rw [indepMatrix_mulVec_inr, Fin.sum_univ_succ] at hc
          exact hc
        refine ⟨fun ij ↦ z (ij.1.succ, ij.2.succ), ?_⟩
        ext ⟨r, c⟩
        rw [indepLatticeBasis_mulVec_eq]
        induction r using Fin.cases with
        | zero =>
          induction c using Fin.cases with
          | zero =>
            have h1 : ∀ i : Fin R',
                (∑ j : Fin C', tetradFactor j.1 (0 : Fin (C' + 1)).1 *
                  z (i.succ, j.succ)) = z (i.succ, 0) := by
              intro i
              rw [Fin.val_zero, tetradFactor_mul_sum_zero]
              linarith [hz_row i.succ]
            simp_rw [h1]
            rw [Fin.val_zero, tetradFactor_mul_sum_zero]
            linarith [hz_col 0]
          | succ c' =>
            have h1 : ∀ i : Fin R',
                (∑ j : Fin C', tetradFactor j.1 c'.succ.1 *
                  z (i.succ, j.succ)) = z (i.succ, c'.succ) :=
              fun i ↦ tetradFactor_mul_sum_succ C' c' fun j ↦ z (i.succ, j.succ)
            simp_rw [h1]
            rw [Fin.val_zero, tetradFactor_mul_sum_zero]
            linarith [hz_col c'.succ]
        | succ r' =>
          induction c using Fin.cases with
          | zero =>
            rw [tetradFactor_mul_sum_succ R' r' fun i ↦
              ∑ j : Fin C', tetradFactor j.1 (0 : Fin (C' + 1)).1 * z (i.succ, j.succ)]
            rw [Fin.val_zero, tetradFactor_mul_sum_zero]
            linarith [hz_row r'.succ]
          | succ c' =>
            rw [tetradFactor_mul_sum_succ R' r' fun i ↦
              ∑ j : Fin C', tetradFactor j.1 c'.succ.1 * z (i.succ, j.succ)]
            exact tetradFactor_mul_sum_succ C' c' fun j ↦ z (r'.succ, j.succ)
      · ext ⟨i, j⟩
        have hij := congr_fun hy (i.succ, j.succ)
        simp only [mulVecLin_apply, indepLatticeBasis_mulVec_eq] at hij
        rw [tetradFactor_mul_sum_succ R' i fun i' ↦
          ∑ j' : Fin C', tetradFactor j'.1 j.succ.1 * y₁ (i', j')] at hij
        rw [tetradFactor_mul_sum_succ C' j fun j' ↦ y₁ (i, j')] at hij
        rw [tetradFactor_mul_sum_succ R' i fun i' ↦
          ∑ j' : Fin C', tetradFactor j'.1 j.succ.1 * y₂ (i', j')] at hij
        rw [tetradFactor_mul_sum_succ C' j fun j' ↦ y₂ (i, j')] at hij
        exact hij

/-- Every fiber `fiber (indepMatrix R C) u` of the two-way independence model is finite. -/
theorem finite_fiber_indepMatrix (R C : ℕ) (u : Fin R ⊕ Fin C → ℤ) :
    (fiber (indepMatrix R C) u).Finite := by
  refine finite_fiber_of_ker_inter_nonneg_eq_zero fun z hz hnonneg ↦ ?_
  ext ⟨r, c⟩
  have hrow : ∑ c' : Fin C, z (r, c') = 0 := by
    simpa [indepMatrix_mulVec_inl] using congr_fun hz (Sum.inl r)
  have hle : z (r, c) ≤ ∑ c' : Fin C, z (r, c') :=
    Finset.single_le_sum (fun c' _ ↦ hnonneg (r, c')) (Finset.mem_univ c)
  change z (r, c) = 0
  linarith [hnonneg (r, c)]

/-- The $4 \times 4$ eye-color by hair-color contingency table from Diaconis and Sturmfels,
used as the benchmark starting table $x_0$ for the two-way independence model. -/
def ds98Table : Fin 4 × Fin 4 → ℤ
  | (0, 0) => 68  | (0, 1) => 119 | (0, 2) => 26 | (0, 3) => 7
  | (1, 0) => 20  | (1, 1) => 84  | (1, 2) => 17 | (1, 3) => 94
  | (2, 0) => 15  | (2, 1) => 54  | (2, 2) => 14 | (2, 3) => 10
  | (3, 0) => 5   | (3, 1) => 29  | (3, 2) => 14 | (3, 3) => 16

/-- Row and column marginal vector $u = (220, 215, 93, 64, 108, 286, 71, 127)$ for `ds98Table`
under `indepMatrix 4 4`. -/
def ds98Marginal : Fin 4 ⊕ Fin 4 → ℤ
  | Sum.inl 0 => 220 | Sum.inl 1 => 215 | Sum.inl 2 => 93 | Sum.inl 3 => 64
  | Sum.inr 0 => 108 | Sum.inr 1 => 286 | Sum.inr 2 => 71 | Sum.inr 3 => 127

/-- Verification that `ds98Table` belongs to the independence-model fiber over `ds98Marginal`. -/
theorem ds98Table_mem_fiber : ds98Table ∈ fiber (indepMatrix 4 4) ds98Marginal := by
  refine ⟨?_, fun j ↦ ?_⟩
  · ext i
    fin_cases i <;> decide
  · rcases j with ⟨r, c⟩
    fin_cases r <;> fin_cases c <;> decide

/-! ### No-three-factor interaction model on $Q \times Q \times Q$ contingency tables -/

/-- Configuration matrix $\Lambda^{(Q)}(A^*) \in \mathbb{Z}^{(2Q^2 + Q^2) \times Q^3}$ for the
no-three-factor interaction model on $Q \times Q \times Q$ contingency tables, arranged as $Q$
diagonal copies of `indepMatrix Q Q` above $Q$ horizontal copies of $I_{Q^2}$. -/
def noThreeFactorMatrix (Q : ℕ) :
    Matrix (Fin Q × (Fin Q ⊕ Fin Q) ⊕ (Fin Q × Fin Q)) (Fin Q × (Fin Q × Fin Q)) ℤ :=
  Matrix.of fun row col ↦ match row with
    | Sum.inl (q, i) => if col.1 = q then indepMatrix Q Q i col.2 else 0
    | Sum.inr rc => if col.2 = rc then 1 else 0

/-- Definitional equality for `noThreeFactorMatrix`. -/
lemma noThreeFactorMatrix_def (Q : ℕ) :
    noThreeFactorMatrix Q =
      Matrix.of (fun row (col : Fin Q × (Fin Q × Fin Q)) ↦ match row with
        | Sum.inl (q, i) => if col.1 = q then indepMatrix Q Q i col.2 else 0
        | Sum.inr rc => if col.2 = rc then 1 else 0) :=
  rfl

/-- Slice-marginal entry of `noThreeFactorMatrix Q *ᵥ x`. -/
@[simp, grind =]
lemma noThreeFactorMatrix_mulVec_inl (Q : ℕ) (x : Fin Q × (Fin Q × Fin Q) → ℤ)
    (q : Fin Q) (i : Fin Q ⊕ Fin Q) :
    (noThreeFactorMatrix Q *ᵥ x) (Sum.inl (q, i)) =
      (indepMatrix Q Q *ᵥ fun rc ↦ x (q, rc)) i := by
  simp only [mulVec, dotProduct, noThreeFactorMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'
    simp [hq']
  · simp

/-- Vertical-marginal entry of `noThreeFactorMatrix Q *ᵥ x`. -/
@[simp, grind =]
lemma noThreeFactorMatrix_mulVec_inr (Q : ℕ) (x : Fin Q × (Fin Q × Fin Q) → ℤ)
    (rc : Fin Q × Fin Q) :
    (noThreeFactorMatrix Q *ᵥ x) (Sum.inr rc) = ∑ q : Fin Q, x (q, rc) := by
  simp only [mulVec, dotProduct, noThreeFactorMatrix, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_eq_single rc]
  · simp
  · intro rc' _ hrc'
    simp [hrc']
  · simp

/-- Block lattice basis matrix for `noThreeFactorMatrix Q` constructed from a lattice basis
`Bstar` of `indepMatrix Q Q`, placing `Bstar` in block row `q` (`Fin.castSucc q`) and `-Bstar`
in the last block row (`Fin.last (Q - 1)` when `0 < Q`) for each `q : Fin (Q - 1)`. -/
def noThreeFactorLatticeBasis {k : Type*} (Q : ℕ)
    (Bstar : Matrix (Fin Q × Fin Q) k ℤ) :
    Matrix (Fin Q × (Fin Q × Fin Q)) (Fin (Q - 1) × k) ℤ :=
  Matrix.of fun row col ↦
    if row.1.1 = col.1.1 then Bstar row.2 col.2
    else if row.1.1 = Q - 1 then -Bstar row.2 col.2
    else 0

/-- Entry characterization for `noThreeFactorLatticeBasis`. -/
lemma noThreeFactorLatticeBasis_apply {k : Type*} (Q : ℕ)
    (Bstar : Matrix (Fin Q × Fin Q) k ℤ)
    (row : Fin Q × (Fin Q × Fin Q)) (col : Fin (Q - 1) × k) :
    noThreeFactorLatticeBasis Q Bstar row col =
      if row.1.1 = col.1.1 then Bstar row.2 col.2
      else if row.1.1 = Q - 1 then -Bstar row.2 col.2
      else 0 :=
  rfl

private lemma noThreeFactorLatticeBasis_mulVec_castSucc {k : Type*} [Fintype k] (Q' : ℕ)
    (Bstar : Matrix (Fin (Q' + 1) × Fin (Q' + 1)) k ℤ)
    (y : Fin Q' × k → ℤ) (q₀ : Fin Q') (rc : Fin (Q' + 1) × Fin (Q' + 1)) :
    (noThreeFactorLatticeBasis (Q' + 1) Bstar *ᵥ y) (q₀.castSucc, rc) =
      (Bstar *ᵥ fun j ↦ y (q₀, j)) rc := by
  have hne_last : (q₀.castSucc : Fin (Q' + 1)).1 ≠ (Q' + 1) - 1 := by
    simp only [Fin.val_castSucc, Nat.add_sub_cancel]
    exact Nat.ne_of_lt q₀.isLt
  simp only [mulVec, dotProduct, noThreeFactorLatticeBasis, Matrix.of_apply, hne_last, ite_false]
  rw [Fintype.sum_prod_type]
  have hcast : ∀ x : Fin Q', (q₀.1 = x.1) ↔ x = ⟨q₀.1, q₀.isLt⟩ := fun x ↦ by
    simp [Fin.ext_iff, eq_comm]
  simp [hcast]

private lemma noThreeFactorLatticeBasis_mulVec_last {k : Type*} [Fintype k] (Q' : ℕ)
    (Bstar : Matrix (Fin (Q' + 1) × Fin (Q' + 1)) k ℤ)
    (y : Fin Q' × k → ℤ) (rc : Fin (Q' + 1) × Fin (Q' + 1)) :
    (noThreeFactorLatticeBasis (Q' + 1) Bstar *ᵥ y) (Fin.last Q', rc) =
      - ∑ q₀ : Fin Q', (Bstar *ᵥ fun j ↦ y (q₀, j)) rc := by
  simp only [mulVec, dotProduct, noThreeFactorLatticeBasis, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.val_last, Nat.add_sub_cancel, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
  have hne : Q' ≠ q₀.1 := Nat.ne_of_gt q₀.isLt
  simp [hne]

/-- If `Bstar` is a lattice basis for `indepMatrix Q Q` and `0 < Q`, then
`noThreeFactorLatticeBasis Q Bstar` is a lattice basis for `noThreeFactorMatrix Q`. -/
theorem isLatticeBasis_noThreeFactorLatticeBasis {k : Type*} [Fintype k]
    (Q : ℕ) (hQ : 0 < Q) {Bstar : Matrix (Fin Q × Fin Q) k ℤ}
    (hB : IsLatticeBasis (indepMatrix Q Q) Bstar) :
    IsLatticeBasis (noThreeFactorMatrix Q) (noThreeFactorLatticeBasis Q Bstar) := by
  cases Q with
  | zero => omega
  | succ Q' =>
    refine ⟨fun ⟨q₀, j₀⟩ ↦ ?_, fun z hz ↦ ?_⟩
    · rw [LinearMap.mem_ker, mulVecLin_apply]
      ext row
      rcases row with ⟨q, i⟩ | rc
      · rw [noThreeFactorMatrix_mulVec_inl]
        have hcol :
            (fun rc ↦ noThreeFactorLatticeBasis (Q' + 1) Bstar (q, rc) (q₀, j₀)) =
              if q.1 = q₀.1 then (fun rc ↦ Bstar rc j₀)
              else if q.1 = Q' then -(fun rc ↦ Bstar rc j₀)
              else 0 := by
          ext rc
          simp only [noThreeFactorLatticeBasis, Matrix.of_apply, Nat.add_sub_cancel]
          split_ifs <;> rfl
        rw [hcol]
        have hi := congr_fun (hB.1 j₀) i
        simp only [mulVecLin_apply, Pi.zero_apply] at hi
        split_ifs
        · exact hi
        · simp [mulVec_neg, hi]
        · simp
      · rw [noThreeFactorMatrix_mulVec_inr, Fin.sum_univ_castSucc]
        have hhead : ∑ q : Fin Q',
            noThreeFactorLatticeBasis (Q' + 1) Bstar (q.castSucc, rc) (q₀, j₀) =
            Bstar rc j₀ := by
          simp only [noThreeFactorLatticeBasis, Matrix.of_apply, Fin.val_castSucc,
            Nat.add_sub_cancel]
          let q₀' : Fin Q' := ⟨q₀.1, q₀.isLt⟩
          rw [Finset.sum_eq_single q₀']
          · simp [q₀']
          · intro q' _ hq'
            have hne1 : q'.1 ≠ q₀.1 := fun h ↦ hq' (Fin.ext h)
            have hne2 : q'.1 ≠ Q' := Nat.ne_of_lt q'.isLt
            simp [hne1, hne2]
          · simp
        have hlast : noThreeFactorLatticeBasis (Q' + 1) Bstar (Fin.last Q', rc) (q₀, j₀) =
            -Bstar rc j₀ := by
          have hne : Q' ≠ q₀.1 := Nat.ne_of_gt q₀.isLt
          simp [noThreeFactorLatticeBasis, hne]
        rw [hhead, hlast, add_neg_cancel, Pi.zero_apply]
    · rw [LinearMap.mem_ker, mulVecLin_apply] at hz
      have hslice : ∀ q₀ : Fin Q',
          (fun rc ↦ z (q₀.castSucc, rc)) ∈
            LinearMap.ker (indepMatrix (Q' + 1) (Q' + 1)).mulVecLin := by
        intro q₀
        rw [LinearMap.mem_ker, mulVecLin_apply]
        ext i
        simpa [noThreeFactorMatrix_mulVec_inl] using congr_fun hz (Sum.inl (q₀.castSucc, i))
      choose y_slice hy_slice using fun q₀ : Fin Q' ↦ hB.2 _ (hslice q₀)
      refine ⟨fun ⟨q₀, j⟩ ↦ y_slice q₀ j, ?_⟩
      ext ⟨q, rc⟩
      induction q using Fin.lastCases with
      | last =>
        rw [noThreeFactorLatticeBasis_mulVec_last]
        have hsum : (∑ q₀ : Fin Q', z (q₀.castSucc, rc)) + z (Fin.last Q', rc) = 0 := by
          have hr := congr_fun hz (Sum.inr rc)
          rw [noThreeFactorMatrix_mulVec_inr, Fin.sum_univ_castSucc] at hr
          exact hr
        have hrew : ∀ q₀ : Fin Q', (Bstar *ᵥ y_slice q₀) rc = z (q₀.castSucc, rc) :=
          fun q₀ ↦ congr_fun (hy_slice q₀) rc
        simp_rw [hrew]
        linarith
      | cast q₀ =>
        rw [noThreeFactorLatticeBasis_mulVec_castSucc]
        exact congr_fun (hy_slice q₀) rc

/-- If `Bstar` is a minimal lattice basis for `indepMatrix Q Q` and `0 < Q`, then
`noThreeFactorLatticeBasis Q Bstar` is a minimal lattice basis for `noThreeFactorMatrix Q`. -/
theorem isMinimalLatticeBasis_noThreeFactorLatticeBasis {k : Type*} [Fintype k]
    (Q : ℕ) (hQ : 0 < Q) {Bstar : Matrix (Fin Q × Fin Q) k ℤ}
    (hB : IsMinimalLatticeBasis (indepMatrix Q Q) Bstar) :
    IsMinimalLatticeBasis (noThreeFactorMatrix Q) (noThreeFactorLatticeBasis Q Bstar) := by
  refine ⟨isLatticeBasis_noThreeFactorLatticeBasis Q hQ hB.1, fun y₁ y₂ hy ↦ ?_⟩
  cases Q with
  | zero => omega
  | succ Q' =>
    ext ⟨q₀, j₀⟩
    have hslice : Bstar *ᵥ (fun j ↦ y₁ (q₀, j)) = Bstar *ᵥ (fun j ↦ y₂ (q₀, j)) := by
      ext rc
      have hrc := congr_fun hy (q₀.castSucc, rc)
      simp only [mulVecLin_apply, noThreeFactorLatticeBasis_mulVec_castSucc] at hrc
      exact hrc
    exact congr_fun (hB.2 hslice) j₀

/-- Every fiber `fiber (noThreeFactorMatrix Q) u` of the no-three-factor interaction model is
finite. -/
theorem finite_fiber_noThreeFactorMatrix (Q : ℕ)
    (u : Fin Q × (Fin Q ⊕ Fin Q) ⊕ (Fin Q × Fin Q) → ℤ) :
    (fiber (noThreeFactorMatrix Q) u).Finite := by
  refine finite_fiber_of_ker_inter_nonneg_eq_zero fun z hz hnonneg ↦ ?_
  ext ⟨q, rc⟩
  have hsum : ∑ q' : Fin Q, z (q', rc) = 0 := by
    simpa [noThreeFactorMatrix_mulVec_inr] using congr_fun hz (Sum.inr rc)
  have hle : z (q, rc) ≤ ∑ q' : Fin Q, z (q', rc) :=
    Finset.single_le_sum (fun q' _ ↦ hnonneg (q', rc)) (Finset.mem_univ q)
  change z (q, rc) = 0
  linarith [hnonneg (q, rc)]

/-! ### Hemmecke–Windisch segmented fiber family $A_k$ -/

/-- Row index type `Fin k ⊕ Fin k ⊕ Unit` for the $(2k + 1) \times (4k + 2)$ Hemmecke–Windisch
segmented fiber matrix. -/
abbrev HwRow (k : ℕ) := Fin k ⊕ Fin k ⊕ Unit

/-- Column index type `Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Unit ⊕ Unit` for the
$(2k + 1) \times (4k + 2)$ Hemmecke–Windisch segmented fiber matrix. -/
abbrev HwCol (k : ℕ) := Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Unit ⊕ Unit

/-- Block vector constructor for `HwCol k → ℤ` from four `Fin k → ℤ` blocks and two scalar
entries. -/
def hwVec {k : ℕ} (x₁ x₂ x₃ x₄ : Fin k → ℤ) (x₅ x₆ : ℤ) : HwCol k → ℤ
  | Sum.inl i => x₁ i
  | Sum.inr (Sum.inl i) => x₂ i
  | Sum.inr (Sum.inr (Sum.inl i)) => x₃ i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => x₄ i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => x₅
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => x₆

private lemma hwCol_sum {k : ℕ} (f : HwCol k → ℤ) :
    ∑ j : HwCol k, f j =
      (∑ i : Fin k, f (Sum.inl i)) +
      (∑ i : Fin k, f (Sum.inr (Sum.inl i))) +
      (∑ i : Fin k, f (Sum.inr (Sum.inr (Sum.inl i)))) +
      (∑ i : Fin k, f (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) +
      f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) +
      f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, add_assoc]

/-- The $(2k + 1) \times (4k + 2)$ Hemmecke–Windisch configuration matrix $A_k$ with block
structure `[[I_k, I_k, 0, 0, -1_k, 0], [0, 0, I_k, I_k, 0, -1_k], [0, 0, 0, 0, 1, 1]]`. -/
def hwMatrix (k : ℕ) : Matrix (HwRow k) (HwCol k) ℤ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl r, Sum.inl i => if i = r then 1 else 0
    | Sum.inl r, Sum.inr (Sum.inl i) => if i = r then 1 else 0
    | Sum.inl _, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => -1
    | Sum.inl _, _ => 0
    | Sum.inr (Sum.inl r), Sum.inr (Sum.inr (Sum.inl i)) => if i = r then 1 else 0
    | Sum.inr (Sum.inl r), Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => if i = r then 1 else 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => -1
    | Sum.inr (Sum.inl _), _ => 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 1
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))) => 1
    | Sum.inr (Sum.inr _), _ => 0

/-- First `Fin k` row-block entry of `hwMatrix k *ᵥ x`. -/
@[simp, grind =]
lemma hwMatrix_mulVec_inl (k : ℕ) (x : HwCol k → ℤ) (r : Fin k) :
    (hwMatrix k *ᵥ x) (Sum.inl r) =
      x (Sum.inl r) + x (Sum.inr (Sum.inl r)) -
        x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) := by
  simp only [mulVec, dotProduct, hwCol_sum, hwMatrix, Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero, add_zero, neg_mul]
  ring

/-- Second `Fin k` row-block entry of `hwMatrix k *ᵥ x`. -/
@[simp, grind =]
lemma hwMatrix_mulVec_inr_inl (k : ℕ) (x : HwCol k → ℤ) (r : Fin k) :
    (hwMatrix k *ᵥ x) (Sum.inr (Sum.inl r)) =
      x (Sum.inr (Sum.inr (Sum.inl r))) + x (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))) -
        x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) := by
  simp only [mulVec, dotProduct, hwCol_sum, hwMatrix, Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero, zero_add, add_zero, neg_mul]
  ring

/-- Final `Unit` row entry of `hwMatrix k *ᵥ x`. -/
@[simp, grind =]
lemma hwMatrix_mulVec_inr_inr (k : ℕ) (x : HwCol k → ℤ) :
    (hwMatrix k *ᵥ x) (Sum.inr (Sum.inr ())) =
      x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) +
        x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) := by
  simp only [mulVec, dotProduct, hwCol_sum, hwMatrix, Matrix.of_apply]
  simp

/-- Unit right-hand-side vector $e_{2k + 1}$ for the Hemmecke–Windisch segmented fiber,
vanishing on both `Fin k` blocks and equal to `1` on the final `Unit` row. -/
def hwTarget (k : ℕ) : HwRow k → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

/-- Unique bridge move $b^* = (0_k, -1_k, 0_k, 1_k, -1, 1)$ connecting Segment 0 and Segment 1
in the Hemmecke–Windisch fiber over `hwTarget k`. -/
def hwBridgeMove (k : ℕ) : HwCol k → ℤ :=
  hwVec 0 (-1) 0 1 (-1) 1

/-- Canonical starting point $x_0 = (0_k, 1_k, 0_k, 0_k, 1, 0)$ in Segment 0 of the
Hemmecke–Windisch fiber over `hwTarget k`. -/
def hwPointZero (k : ℕ) : HwCol k → ℤ :=
  hwVec 0 1 0 0 1 0

/-- Canonical starting point $x_1 = (0_k, 0_k, 0_k, 1_k, 0, 1)$ in Segment 1 of the
Hemmecke–Windisch fiber over `hwTarget k`. -/
def hwPointOne (k : ℕ) : HwCol k → ℤ :=
  hwVec 0 0 0 1 0 1

/-- Adding the bridge move `hwBridgeMove k` to `hwPointZero k` yields `hwPointOne k`. -/
theorem hwPointZero_add_hwBridgeMove_eq_hwPointOne (k : ℕ) :
    hwPointZero k + hwBridgeMove k = hwPointOne k := by
  ext j
  rcases j with i | i | i | i | u | u
  · simp [hwPointZero, hwBridgeMove, hwPointOne, hwVec]
  · simp [hwPointZero, hwBridgeMove, hwPointOne, hwVec]
  · simp [hwPointZero, hwBridgeMove, hwPointOne, hwVec]
  · simp [hwPointZero, hwBridgeMove, hwPointOne, hwVec]
  · cases u; simp [hwPointZero, hwBridgeMove, hwPointOne, hwVec]
  · cases u; simp [hwPointZero, hwBridgeMove, hwPointOne, hwVec]

/-- Segment 0 of the Hemmecke–Windisch fiber over `hwTarget k`: vectors whose last two
coordinates are `(1, 0)`, whose first two `Fin k` blocks are binary complements in `{0, 1}`, and
whose third and fourth `Fin k` blocks vanish. -/
def hwSegmentZero (k : ℕ) : Set (HwCol k → ℤ) :=
  {x | (∀ i, (x (Sum.inl i) = 0 ∨ x (Sum.inl i) = 1) ∧
          x (Sum.inr (Sum.inl i)) = 1 - x (Sum.inl i)) ∧
    (∀ i, x (Sum.inr (Sum.inr (Sum.inl i))) = 0) ∧
    (∀ i, x (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) = 0) ∧
    x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = 1 ∧
    x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 0}

/-- Membership characterization for `hwSegmentZero`. -/
@[simp, grind =]
lemma mem_hwSegmentZero_iff (k : ℕ) (x : HwCol k → ℤ) :
    x ∈ hwSegmentZero k ↔
      (∀ i, (x (Sum.inl i) = 0 ∨ x (Sum.inl i) = 1) ∧
        x (Sum.inr (Sum.inl i)) = 1 - x (Sum.inl i)) ∧
      (∀ i, x (Sum.inr (Sum.inr (Sum.inl i))) = 0) ∧
      (∀ i, x (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) = 0) ∧
      x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = 1 ∧
      x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 0 :=
  Iff.rfl

/-- Segment 1 of the Hemmecke–Windisch fiber over `hwTarget k`: vectors whose last two
coordinates are `(0, 1)`, whose first two `Fin k` blocks vanish, and whose third and fourth
`Fin k` blocks are binary complements in `{0, 1}`. -/
def hwSegmentOne (k : ℕ) : Set (HwCol k → ℤ) :=
  {x | (∀ i, x (Sum.inl i) = 0) ∧
    (∀ i, x (Sum.inr (Sum.inl i)) = 0) ∧
    (∀ i, (x (Sum.inr (Sum.inr (Sum.inl i))) = 0 ∨
          x (Sum.inr (Sum.inr (Sum.inl i))) = 1) ∧
        x (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) =
          1 - x (Sum.inr (Sum.inr (Sum.inl i)))) ∧
    x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = 0 ∧
    x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 1}

/-- Membership characterization for `hwSegmentOne`. -/
@[simp, grind =]
lemma mem_hwSegmentOne_iff (k : ℕ) (x : HwCol k → ℤ) :
    x ∈ hwSegmentOne k ↔
      (∀ i, x (Sum.inl i) = 0) ∧
      (∀ i, x (Sum.inr (Sum.inl i)) = 0) ∧
      (∀ i, (x (Sum.inr (Sum.inr (Sum.inl i))) = 0 ∨
            x (Sum.inr (Sum.inr (Sum.inl i))) = 1) ∧
          x (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) =
            1 - x (Sum.inr (Sum.inr (Sum.inl i)))) ∧
      x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = 0 ∧
      x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 1 :=
  Iff.rfl

/-- `hwSegmentZero k` and `hwSegmentOne k` are disjoint. -/
theorem disjoint_hwSegmentZero_hwSegmentOne (k : ℕ) :
    Disjoint (hwSegmentZero k) (hwSegmentOne k) := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  have h1 := hx0.2.2.2.1
  have h0 := hx1.2.2.2.1
  omega

/-- The Hemmecke–Windisch fiber `fiber (hwMatrix k) (hwTarget k)` is the disjoint union of
`hwSegmentZero k` and `hwSegmentOne k`. -/
theorem mem_fiber_hwMatrix_iff (k : ℕ) (x : HwCol k → ℤ) :
    x ∈ fiber (hwMatrix k) (hwTarget k) ↔ x ∈ hwSegmentZero k ∨ x ∈ hwSegmentOne k := by
  constructor
  · rintro ⟨hmul, hnonneg⟩
    have hrow1 : ∀ r : Fin k,
        x (Sum.inl r) + x (Sum.inr (Sum.inl r)) -
          x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = 0 := fun r ↦ by
      simpa [hwTarget] using congr_fun hmul (Sum.inl r)
    have hrow2 : ∀ r : Fin k,
        x (Sum.inr (Sum.inr (Sum.inl r))) + x (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))) -
          x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 0 := fun r ↦ by
      simpa [hwTarget] using congr_fun hmul (Sum.inr (Sum.inl r))
    have hrow3 :
        x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) +
          x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 1 := by
      simpa [hwTarget] using congr_fun hmul (Sum.inr (Sum.inr ()))
    have hx5 := hnonneg (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
    have hx6 := hnonneg (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
    have hcases :
        (x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = 1 ∧
          x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 0) ∨
        (x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = 0 ∧
          x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 1) := by
      omega
    rcases hcases with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · left
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, h5, h6⟩
      · have hi1 := hnonneg (Sum.inl i)
        have hi2 := hnonneg (Sum.inr (Sum.inl i))
        have hr := hrow1 i
        omega
      · have hi3 := hnonneg (Sum.inr (Sum.inr (Sum.inl i)))
        have hi4 := hnonneg (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
        have hr := hrow2 i
        omega
      · have hi3 := hnonneg (Sum.inr (Sum.inr (Sum.inl i)))
        have hi4 := hnonneg (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
        have hr := hrow2 i
        omega
    · right
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, h5, h6⟩
      · have hi1 := hnonneg (Sum.inl i)
        have hi2 := hnonneg (Sum.inr (Sum.inl i))
        have hr := hrow1 i
        omega
      · have hi1 := hnonneg (Sum.inl i)
        have hi2 := hnonneg (Sum.inr (Sum.inl i))
        have hr := hrow1 i
        omega
      · have hi3 := hnonneg (Sum.inr (Sum.inr (Sum.inl i)))
        have hi4 := hnonneg (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
        have hr := hrow2 i
        omega
  · rintro (hx | hx)
    · rcases hx with ⟨h12, h3, h4, h5, h6⟩
      refine ⟨?_, fun j ↦ ?_⟩
      · ext row
        rcases row with r | r | u
        · have hr := h12 r
          simp only [hwMatrix_mulVec_inl, hwTarget]
          omega
        · simp [h3 r, h4 r, h6, hwTarget]
        · cases u
          simp [h5, h6, hwTarget]
      · rcases j with i | i | i | i | u | u
        · have hi := (h12 i).1; omega
        · have hi := h12 i; omega
        · simp [h3 i]
        · simp [h4 i]
        · cases u; simp [h5]
        · cases u; simp [h6]
    · rcases hx with ⟨h1, h2, h34, h5, h6⟩
      refine ⟨?_, fun j ↦ ?_⟩
      · ext row
        rcases row with r | r | u
        · simp [h1 r, h2 r, h5, hwTarget]
        · have hr := h34 r
          simp only [hwMatrix_mulVec_inr_inl, hwTarget]
          omega
        · cases u
          simp [h5, h6, hwTarget]
      · rcases j with i | i | i | i | u | u
        · simp [h1 i]
        · simp [h2 i]
        · have hi := (h34 i).1; omega
        · have hi := h34 i; omega
        · cases u; simp [h5]
        · cases u; simp [h6]

/-- `hwPointZero k` lies in `fiber (hwMatrix k) (hwTarget k)`. -/
theorem hwPointZero_mem_fiber (k : ℕ) :
    hwPointZero k ∈ fiber (hwMatrix k) (hwTarget k) := by
  rw [mem_fiber_hwMatrix_iff]
  left
  simp [hwPointZero, hwVec]

/-- `hwPointOne k` lies in `fiber (hwMatrix k) (hwTarget k)`. -/
theorem hwPointOne_mem_fiber (k : ℕ) :
    hwPointOne k ∈ fiber (hwMatrix k) (hwTarget k) := by
  rw [mem_fiber_hwMatrix_iff]
  right
  simp [hwPointOne, hwVec]

/-- Signed indicator `1` for `true` and `0` for `false` in `ℤ`. -/
def hwBit (b : Bool) : ℤ :=
  if b then 1 else 0

private lemma decide_hwBit_eq_one (b : Bool) : decide (hwBit b = 1) = b := by
  cases b <;> rfl

/-- Explicit bijection between `fiber (hwMatrix k) (hwTarget k)` and `Bool × (Fin k → Bool)`,
sending Segment 0 to `(false, ·)` and Segment 1 to `(true, ·)`. -/
def fiberHwEquiv (k : ℕ) :
    {x // x ∈ fiber (hwMatrix k) (hwTarget k)} ≃ Bool × (Fin k → Bool) where
  toFun x :=
    if decide (x.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 1) then
      (true, fun i ↦ decide (x.1 (Sum.inr (Sum.inr (Sum.inl i))) = 1))
    else
      (false, fun i ↦ decide (x.1 (Sum.inl i) = 1))
  invFun bf :=
    if bf.1 then
      ⟨hwVec 0 0 (fun i ↦ hwBit (bf.2 i)) (fun i ↦ 1 - hwBit (bf.2 i)) 0 1, by
        rw [mem_fiber_hwMatrix_iff]
        right
        refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ ⟨?_, rfl⟩, rfl, rfl⟩
        cases h : bf.2 i <;> simp [hwVec, hwBit, h]⟩
    else
      ⟨hwVec (fun i ↦ hwBit (bf.2 i)) (fun i ↦ 1 - hwBit (bf.2 i)) 0 0 1 0, by
        rw [mem_fiber_hwMatrix_iff]
        left
        refine ⟨fun i ↦ ⟨?_, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl⟩
        cases h : bf.2 i <;> simp [hwVec, hwBit, h]⟩
  left_inv x := by
    ext j
    rcases (mem_fiber_hwMatrix_iff k x.1).mp x.2 with hx0 | hx1
    · rcases hx0 with ⟨h12, h3, h4, h5, h6⟩
      have hseg :
          decide (x.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 1) = false := by
        simp [h6]
      simp only [hseg, Bool.false_eq_true, ite_false]
      rcases j with i | i | i | i | u | u
      · rcases (h12 i).1 with hi | hi <;> simp [hwVec, hwBit, hi]
      · rcases (h12 i).1 with hi | hi <;> simp [hwVec, hwBit, hi, (h12 i).2]
      · simp [hwVec, h3 i]
      · simp [hwVec, h4 i]
      · cases u; simp [hwVec, h5]
      · cases u; simp [hwVec, h6]
    · rcases hx1 with ⟨h1, h2, h34, h5, h6⟩
      have hseg :
          decide (x.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 1) = true := by
        simp [h6]
      simp only [hseg, ite_true]
      rcases j with i | i | i | i | u | u
      · simp [hwVec, h1 i]
      · simp [hwVec, h2 i]
      · rcases (h34 i).1 with hi | hi <;> simp [hwVec, hwBit, hi]
      · rcases (h34 i).1 with hi | hi <;> simp [hwVec, hwBit, hi, (h34 i).2]
      · cases u; simp [hwVec, h5]
      · cases u; simp [hwVec, h6]
  right_inv bf := by
    rcases bf with ⟨b, f⟩
    cases b
    · simp [hwVec, decide_hwBit_eq_one]
    · simp [hwVec, decide_hwBit_eq_one]

/-- Finite type instance for the Hemmecke–Windisch fiber via `fiberHwEquiv`. -/
instance instFintypeFiberHw (k : ℕ) :
    Fintype {x // x ∈ fiber (hwMatrix k) (hwTarget k)} :=
  Fintype.ofEquiv (Bool × (Fin k → Bool)) (fiberHwEquiv k).symm

/-- The Hemmecke–Windisch fiber over `hwTarget k` has cardinality $2^{k + 1}$. -/
theorem card_fiber_hwMatrix (k : ℕ) :
    Fintype.card {x // x ∈ fiber (hwMatrix k) (hwTarget k)} = 2 ^ (k + 1) := by
  rw [Fintype.card_congr (fiberHwEquiv k)]
  simp [Fintype.card_prod]
  ring

/-- For $k = 10$, the Hemmecke–Windisch fiber over `hwTarget 10` has cardinality $2048$. -/
theorem card_fiber_hwMatrix_ten :
    Fintype.card {x // x ∈ fiber (hwMatrix 10) (hwTarget 10)} = 2048 := by
  rw [card_fiber_hwMatrix]
  norm_num

/-- Between Segment 0 and Segment 1 of the Hemmecke–Windisch fiber, the difference `y - x`
equals `hwBridgeMove k` if and only if `x = hwPointZero k` and `y = hwPointOne k`. -/
theorem hwBridgeMove_unique_between_segments (k : ℕ) {x y : HwCol k → ℤ}
    (hx : x ∈ hwSegmentZero k) (hy : y ∈ hwSegmentOne k) :
    y - x = hwBridgeMove k ↔ x = hwPointZero k ∧ y = hwPointOne k := by
  constructor
  · intro hsub
    rcases hx with ⟨hx12, hx3, hx4, hx5, hx6⟩
    rcases hy with ⟨hy1, hy2, hy34, hy5, hy6⟩
    have hx1 : ∀ i, x (Sum.inl i) = 0 := fun i ↦ by
      have hi := congr_fun hsub (Sum.inl i)
      have hyi := hy1 i
      simp only [Pi.sub_apply, hwBridgeMove, hwVec, Pi.zero_apply] at hi
      omega
    have hy3 : ∀ i, y (Sum.inr (Sum.inr (Sum.inl i))) = 0 := fun i ↦ by
      have hi := congr_fun hsub (Sum.inr (Sum.inr (Sum.inl i)))
      have hxi := hx3 i
      simp only [Pi.sub_apply, hwBridgeMove, hwVec, Pi.zero_apply] at hi
      omega
    refine ⟨?_, ?_⟩
    · ext j
      rcases j with i | i | i | i | u | u
      · simp [hx1 i, hwPointZero, hwVec]
      · have h2 := (hx12 i).2
        simp [hx1 i, hwPointZero, hwVec, h2]
      · simp [hx3 i, hwPointZero, hwVec]
      · simp [hx4 i, hwPointZero, hwVec]
      · cases u; simp [hx5, hwPointZero, hwVec]
      · cases u; simp [hx6, hwPointZero, hwVec]
    · ext j
      rcases j with i | i | i | i | u | u
      · simp [hy1 i, hwPointOne, hwVec]
      · simp [hy2 i, hwPointOne, hwVec]
      · simp [hy3 i, hwPointOne, hwVec]
      · have h4 := (hy34 i).2
        simp [hy3 i, hwPointOne, hwVec, h4]
      · cases u; simp [hy5, hwPointOne, hwVec]
      · cases u; simp [hy6, hwPointOne, hwVec]
  · rintro ⟨rfl, rfl⟩
    ext j
    rcases j with i | i | i | i | u | u
    · simp [hwPointZero, hwPointOne, hwBridgeMove, hwVec]
    · simp [hwPointZero, hwPointOne, hwBridgeMove, hwVec]
    · simp [hwPointZero, hwPointOne, hwBridgeMove, hwVec]
    · simp [hwPointZero, hwPointOne, hwBridgeMove, hwVec]
    · cases u; simp [hwPointZero, hwPointOne, hwBridgeMove, hwVec]
    · cases u; simp [hwPointZero, hwPointOne, hwBridgeMove, hwVec]

/-- Minimal lattice basis for `hwMatrix k`, consisting of `k` intra-segment-0 moves
$e_i - e_{k + i}$, `k` intra-segment-1 moves $e_{2k + i} - e_{3k + i}$, and the bridge move
`hwBridgeMove k`. -/
def hwLatticeBasis (k : ℕ) : Matrix (HwCol k) (Fin k ⊕ Fin k ⊕ Unit) ℤ :=
  Matrix.of fun row col ↦ match col with
    | Sum.inl j =>
        hwVec (fun i ↦ if i = j then 1 else 0) (fun i ↦ if i = j then -1 else 0) 0 0 0 0 row
    | Sum.inr (Sum.inl j) =>
        hwVec 0 0 (fun i ↦ if i = j then 1 else 0) (fun i ↦ if i = j then -1 else 0) 0 0 row
    | Sum.inr (Sum.inr _) => hwBridgeMove k row

private lemma hwLatticeBasis_mulVec_blocks (k : ℕ) (y : Fin k ⊕ Fin k ⊕ Unit → ℤ) :
    (hwLatticeBasis k *ᵥ y) =
      hwVec
        (fun i ↦ y (Sum.inl i))
        (fun i ↦ -y (Sum.inl i) - y (Sum.inr (Sum.inr ())))
        (fun i ↦ y (Sum.inr (Sum.inl i)))
        (fun i ↦ -y (Sum.inr (Sum.inl i)) + y (Sum.inr (Sum.inr ())))
        (-y (Sum.inr (Sum.inr ())))
        (y (Sum.inr (Sum.inr ()))) := by
  ext row
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    PUnit.default_eq_unit, hwLatticeBasis, Matrix.of_apply]
  rcases row with i | i | i | i | u | u
  · simp [hwVec, hwBridgeMove]
  · simp [hwVec, hwBridgeMove]
    ring
  · simp [hwVec, hwBridgeMove]
  · simp [hwVec, hwBridgeMove]
  · cases u; simp [hwVec, hwBridgeMove]
  · cases u; simp [hwVec, hwBridgeMove]

/-- `hwLatticeBasis k` is a minimal lattice basis for `hwMatrix k`. -/
theorem isMinimalLatticeBasis_hwLatticeBasis (k : ℕ) :
    IsMinimalLatticeBasis (hwMatrix k) (hwLatticeBasis k) := by
  refine ⟨⟨fun col ↦ ?_, fun z hz ↦ ?_⟩, fun y₁ y₂ hy ↦ ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply]
    ext row
    rcases col with j | j | u <;> rcases row with r | r | v
    · simp only [hwMatrix_mulVec_inl, hwLatticeBasis, Matrix.of_apply, hwVec, Pi.zero_apply]
      by_cases hr : r = j <;> simp [hr]
    · simp [hwLatticeBasis, hwVec]
    · cases v; simp [hwLatticeBasis, hwVec]
    · simp [hwLatticeBasis, hwVec]
    · simp only [hwMatrix_mulVec_inr_inl, hwLatticeBasis, Matrix.of_apply, hwVec, Pi.zero_apply]
      by_cases hr : r = j <;> simp [hr]
    · cases v; simp [hwLatticeBasis, hwVec]
    · cases u; simp [hwLatticeBasis, hwBridgeMove, hwVec]
    · cases u; simp [hwLatticeBasis, hwBridgeMove, hwVec]
    · cases u; cases v; simp [hwLatticeBasis, hwBridgeMove, hwVec]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hz
    have h1 : ∀ i : Fin k,
        z (Sum.inl i) + z (Sum.inr (Sum.inl i)) -
          z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = 0 := fun i ↦ by
      simpa using congr_fun hz (Sum.inl i)
    have h2 : ∀ i : Fin k,
        z (Sum.inr (Sum.inr (Sum.inl i))) + z (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) -
          z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 0 := fun i ↦ by
      simpa using congr_fun hz (Sum.inr (Sum.inl i))
    have h3 :
        z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) +
          z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) = 0 := by
      simpa using congr_fun hz (Sum.inr (Sum.inr ()))
    let y : Fin k ⊕ Fin k ⊕ Unit → ℤ := fun col ↦ match col with
      | Sum.inl i => z (Sum.inl i)
      | Sum.inr (Sum.inl i) => z (Sum.inr (Sum.inr (Sum.inl i)))
      | Sum.inr (Sum.inr _) => z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
    refine ⟨y, ?_⟩
    rw [hwLatticeBasis_mulVec_blocks]
    ext row
    rcases row with i | i | i | i | u | u
    · rfl
    · have hi := h1 i
      simp only [hwVec, y]
      omega
    · rfl
    · have hi := h2 i
      simp only [hwVec, y]
      omega
    · cases u
      change -z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) =
        z (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
      omega
    · cases u
      rfl
  · simp only [mulVecLin_apply, hwLatticeBasis_mulVec_blocks] at hy
    ext col
    rcases col with i | i | u
    · simpa [hwVec] using congr_fun hy (Sum.inl i)
    · simpa [hwVec] using congr_fun hy (Sum.inr (Sum.inr (Sum.inl i)))
    · cases u
      simpa [hwVec] using
        congr_fun hy (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))

/-- In the Hemmecke–Windisch fiber graph over `hwTarget k` using the columns of
`hwLatticeBasis k` as moves, a vertex `x` in Segment 0 and a vertex `y` in Segment 1 are adjacent
if and only if `x.1 = hwPointZero k` and `y.1 = hwPointOne k`. -/
theorem hwFiberGraph_bridge_unique (k : ℕ)
    (x y : {z : HwCol k → ℤ // z ∈ fiber (hwMatrix k) (hwTarget k)})
    (hx : x.1 ∈ hwSegmentZero k) (hy : y.1 ∈ hwSegmentOne k) :
    (fiberGraph (hwMatrix k) (hwTarget k)
      (Set.range fun r i ↦ hwLatticeBasis k i r)).Adj x y ↔
      x.1 = hwPointZero k ∧ y.1 = hwPointOne k := by
  have hx5 : x.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = 1 := hx.2.2.2.1
  have hy5 : y.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) = 0 := hy.2.2.2.1
  have hne : x ≠ y := by
    intro hxy
    have hval := congr_fun (congr_arg Subtype.val hxy)
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
    omega
  constructor
  · rintro ⟨_, ⟨r, hr⟩ | ⟨r, hr⟩⟩
    · have h5 := congr_fun hr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
      rcases r with j | j | u
      · simp [hwLatticeBasis, hwVec, hx5, hy5] at h5
      · simp [hwLatticeBasis, hwVec, hx5, hy5] at h5
      · cases u; simp [hwLatticeBasis, hwBridgeMove, hwVec, hx5, hy5] at h5
    · rcases r with j | j | u
      · have h5 := congr_fun hr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
        simp [hwLatticeBasis, hwVec, hx5, hy5] at h5
      · have h5 := congr_fun hr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
        simp [hwLatticeBasis, hwVec, hx5, hy5] at h5
      · cases u
        have hsub : y.1 - x.1 = hwBridgeMove k := by
          ext i
          exact (congr_fun hr i).symm
        exact (hwBridgeMove_unique_between_segments k hx hy).mp hsub
  · intro hpt
    refine ⟨hne, Or.inr ⟨Sum.inr (Sum.inr ()), ?_⟩⟩
    exact ((hwBridgeMove_unique_between_segments k hx hy).mpr hpt).symm

end Papers.arxiv_2307_02428
