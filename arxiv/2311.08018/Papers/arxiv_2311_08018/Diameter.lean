module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Dolžan, "The unitary Cayley graph of
   a semiring", arXiv:2311.08018v1, https://arxiv.org/abs/2311.08018v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.AntiringMatrix
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2311_08018.AdjoinZero

/-!
# Diameter of Unitary Cayley Graphs of Semirings, Matrix Semirings, and Examples

This module is Part 1 of the diameter formalization for David Dolžan, *The unitary Cayley graph
of a semiring* (`arXiv:2311.08018v1`), covering Section 2 Theorem 2.1, Examples 3.1–3.3,
Theorem 3.4, and Remark 3.5 (Note #1). Matrix diameter bounds and sharpness examples (Example 3.6,
Theorem 3.7 including Note #2, and Example 3.8) live in `Papers.arxiv_2311_08018.MatrixDiameter`.

1. **Theorem 2.1**:
   `Matrix.isUnit_iff_exists_isDiag_isUnit_orthogonal_permMatrix` characterizing invertible matrices
   over a commutative zero-sum-free semiring as `D * ∑ σ, a σ • σ.permMatrix S` with `D.IsDiag`,
   `IsUnit D`, pairwise orthogonal `a`, and `∑ σ, a σ = 1`.
2. **Example 3.1**: `SimpleGraph.not_isRegularOfDegree_unitaryCayley_nat`.
3. **Example 3.2**: Truncated natural semiring `TruncatedNat n` on `Fin (n + 1)`
   with `a ⊕ b = min (a + b) n` and `a ⊙ b = min (a * b) n`, proving `CommSemiring`,
   `IsZeroSumFree`, `Units = {1}`, connectedness, `edist 0 (top n) = n`, `ediam = n`, `diam = n`
   for `1 ≤ n`, and non-regularity for `2 ≤ n` (exact threshold since `n = 1` gives 1-regular `K₂`).
4. **Example 3.3**: Boolean dual numbers `BoolDualNumbers` as the polynomial
   quotient `RingQuot (fun p q : Polynomial BoolSemifield ↦ p = X ^ 2 ∧ q = 0)`, proving
   `IsUnit u ↔ u = 1`, `¬ Reachable 1 x`, `edist 1 x = ⊤`, disconnectedness, and `ediam = ⊤`.
5. **Theorem 3.4**: Over any semiring `S` with `(unitaryCayley S).Connected`:
   (1) if `m • (1 : S) = n • 1` with `0 < m < n`, then `ediam ≤ 2 * (n - 1) * ENat.card Sˣ`;
   (2) if units are closed under `+`, then `ediam ≤ 2` (`diam ≤ 2`).
6. **Remark 3.5 (Note #1)**:
   - *Disproof*: On `ZMod 2` and `AdjoinZero (ZMod 2)` with `m = 1, n = 3`,
     `0 + γ ≠ 1 + γ` for `γ = ∑ u : Sˣ, (3 - 1) • (u : S)`.
   - *Sharp repaired statement*: Strengthening to `(n - 1) • 1 = n • 1` (`2 ≤ n`) yields
     `x + γ = y + γ` with distances at most `(n - 1) * Fintype.card Sˣ` to `x + γ`.

## Main declarations

* `Matrix.isUnit_iff_exists_isDiag_isUnit_orthogonal_permMatrix`
* `SimpleGraph.not_isRegularOfDegree_unitaryCayley_nat`
* `TruncatedNat`, `TruncatedNat.top`, `TruncatedNat.connected_unitaryCayley`,
  `TruncatedNat.ediam_unitaryCayley`, `TruncatedNat.diam_unitaryCayley`,
  `TruncatedNat.not_isRegularOfDegree_unitaryCayley`
* `BoolDualNumbers`, `BoolDualNumbers.x`, `BoolDualNumbers.equivPair`,
  `BoolDualNumbers.isUnit_iff_eq_one`, `BoolDualNumbers.not_reachable_one_x`,
  `BoolDualNumbers.edist_one_x`, `BoolDualNumbers.not_connected_unitaryCayley`,
  `BoolDualNumbers.ediam_unitaryCayley`
* `SimpleGraph.ediam_unitaryCayley_le_of_nsmul_one_eq`,
  `SimpleGraph.diam_unitaryCayley_le_of_nsmul_one_eq`,
  `SimpleGraph.ediam_unitaryCayley_le_two_of_isUnit_add`,
  `SimpleGraph.diam_unitaryCayley_le_two_of_isUnit_add`
* `SimpleGraph.not_forall_add_gamma_eq_zmod_two`,
  `SimpleGraph.not_forall_add_gamma_eq_adjoinZero_zmod_two`,
  `SimpleGraph.edist_common_gamma_of_pred_nsmul_one_eq`
* `SimpleGraph.list_of_mult_spec`

## Source correspondence

* `arXiv:2311.08018v1`:
  * Theorem 2.1 (lines 159 & 168–174):
    `Matrix.isUnit_iff_exists_isDiag_isUnit_orthogonal_permMatrix`.
  * Example 3.1 (lines 189–192 & 208):
    `SimpleGraph.not_isRegularOfDegree_unitaryCayley_nat`.
  * Example 3.2 (lines 195–198 & 208):
    `TruncatedNat`, `TruncatedNat.connected_unitaryCayley`, `TruncatedNat.ediam_unitaryCayley`,
    `TruncatedNat.diam_unitaryCayley`, `TruncatedNat.not_isRegularOfDegree_unitaryCayley`.
  * Example 3.3 (lines 201–204):
    `BoolDualNumbers`, `BoolDualNumbers.x`, `BoolDualNumbers.isUnit_iff_eq_one`,
    `BoolDualNumbers.not_reachable_one_x`, `BoolDualNumbers.edist_one_x`,
    `BoolDualNumbers.not_connected_unitaryCayley`, `BoolDualNumbers.ediam_unitaryCayley`.
  * Theorem 3.4 (lines 214–223):
    `SimpleGraph.ediam_unitaryCayley_le_of_nsmul_one_eq`,
    `SimpleGraph.diam_unitaryCayley_le_of_nsmul_one_eq`,
    `SimpleGraph.ediam_unitaryCayley_le_two_of_isUnit_add`,
    `SimpleGraph.diam_unitaryCayley_le_two_of_isUnit_add`.
  * Remark 3.5 (lines 241–244):
    `SimpleGraph.not_forall_add_gamma_eq_zmod_two`,
    `SimpleGraph.not_forall_add_gamma_eq_adjoinZero_zmod_two`,
    `SimpleGraph.edist_common_gamma_of_pred_nsmul_one_eq`.

## Formalization notes

* **Note #1 — Remark 3.5 (lines 241–244)**:
  Remark 3.5 states that in case (1) of Theorem 3.4 ($m \cdot 1 = n \cdot 1$ with $0 < m < n$),
  for every $x, y \in S$ there exist paths from $x$ and $y$ to $x + \gamma = y + \gamma$ where
  $\gamma = \sum_{u \in S^*} (n - 1) u$. This fails for period $n - m \ge 2$, e.g. $m = 1, n = 3$
  on $S = \mathbb{Z}/2\mathbb{Z}$ (where $\gamma = 2 \cdot 1 = 0$, so
  $0 + \gamma = 0 \ne 1 = 1 + \gamma$) and on the finite entire antiring
  $S = \mathrm{AdjoinZero}(\mathbb{Z}/2\mathbb{Z})$ (where $1 \cdot 1 = 3 \cdot 1$,
  $\gamma = \mathrm{of}(0)$, and $0 + \gamma = \mathrm{of}(0) \ne \mathrm{of}(1) = 1 + \gamma$).
  Strengthening the hypothesis to $(n - 1) \cdot 1 = n \cdot 1$ ($n \ge 2$) repairs the identity
  $x + \gamma = y + \gamma$ (`SimpleGraph.edist_common_gamma_of_pred_nsmul_one_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2311_08018

/-! ### 1. Matrix Invertibility Over Commutative Antirings (Section 2) -/

section MatrixInvertibility

/-- Over a commutative zero-sum-free semiring `S`, a square matrix `A : Matrix n n S` is a unit
if and only if `A = D * ∑ σ, a σ • σ.permMatrix S` for an invertible diagonal matrix `D` and
pairwise orthogonal coefficients `a : Equiv.Perm n → S` summing to `1`. -/
theorem Matrix.isUnit_iff_exists_isDiag_isUnit_orthogonal_permMatrix
    {n S : Type*} [Fintype n] [DecidableEq n] [CommSemiring S] [IsZeroSumFree S]
    (A : Matrix n n S) :
    IsUnit A ↔
      ∃ (D : Matrix n n S) (a : Equiv.Perm n → S),
        D.IsDiag ∧ IsUnit D ∧
          (∀ σ τ : Equiv.Perm n, σ ≠ τ → a σ * a τ = 0) ∧
          ∑ σ : Equiv.Perm n, a σ = 1 ∧
          A = D * ∑ σ : Equiv.Perm n, a σ • σ.permMatrix S := by
  rw [Matrix.isUnit_iff_exists_completeOrthogonalIdempotents_permMatrix]
  constructor
  · rintro ⟨d, a, ha, hA⟩
    refine ⟨Matrix.diagonal (fun i ↦ (d i : S)), a, Matrix.isDiag_diagonal _, ?_,
      fun σ τ hστ ↦ ha.ortho hστ, ha.complete, hA⟩
    simpa using Matrix.isUnit_diagonal_mul_permMatrix d (1 : Equiv.Perm n)
  · rintro ⟨D, a, hD_diag, hD_unit, ha_ortho, ha_sum, hA⟩
    have hD_eq : Matrix.diagonal (Matrix.diag D) = D := hD_diag.diagonal_diag
    obtain ⟨U, hU⟩ := hD_unit
    have hdiag_unit : ∀ i : n, IsUnit (Matrix.diag D i) := fun i ↦ by
      have h1 : (D * U.inv) i i = 1 := by simpa [hU] using congr_fun₂ U.val_inv i i
      rw [← hD_eq, Matrix.diagonal_mul] at h1
      have hmul : D i i * U.inv i i = 1 := by simpa using h1
      exact ⟨⟨D i i, U.inv i i, hmul, mul_comm (U.inv i i) (D i i) ▸ hmul⟩, rfl⟩
    let d : n → Sˣ := fun i ↦ (hdiag_unit i).unit
    have ha_coi : CompleteOrthogonalIdempotents a :=
      CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨fun _ _ h ↦ ha_ortho _ _ h, ha_sum⟩
    refine ⟨d, a, ha_coi, ?_⟩
    have hd_eq : (fun i ↦ (d i : S)) = Matrix.diag D := funext fun i ↦ (hdiag_unit i).unit_spec
    simpa [hd_eq, hD_eq] using hA

end MatrixInvertibility

/-! ### 2. Illustrative Examples and Non-Regularity (Examples 3.1–3.3) -/

section ExamplesOneToThree

/-- The unitary Cayley graph of `ℕ` is not regular of any degree `d : ℕ`: `0` has unique neighbor
`1` whereas `1` is adjacent to both `0` and `2`. -/
theorem SimpleGraph.not_isRegularOfDegree_unitaryCayley_nat :
    ∀ (d : ℕ) (hfin : (SimpleGraph.unitaryCayley ℕ).LocallyFinite),
      @SimpleGraph.IsRegularOfDegree ℕ (SimpleGraph.unitaryCayley ℕ) hfin d → False := by
  classical
  intro d hfin hreg
  let _ := hfin
  have h0_sub : (SimpleGraph.unitaryCayley ℕ).neighborFinset 0 ⊆ {1} := by
    intro y hy
    have hadj : (SimpleGraph.unitaryCayley ℕ).Adj 0 y := by simpa using hy
    have h1 : y = 1 := by
      rcases SimpleGraph.unitaryCayley_nat_adj.mp hadj with h | h <;> omega
    simp [h1]
  have h0_deg : (SimpleGraph.unitaryCayley ℕ).degree 0 ≤ 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card h0_sub).trans (by decide)
  have h10 : (0 : ℕ) ∈ (SimpleGraph.unitaryCayley ℕ).neighborFinset 1 := by
    rw [SimpleGraph.mem_neighborFinset]
    exact SimpleGraph.unitaryCayley_nat_adj.mpr (Or.inr rfl)
  have h12 : (2 : ℕ) ∈ (SimpleGraph.unitaryCayley ℕ).neighborFinset 1 := by
    rw [SimpleGraph.mem_neighborFinset]
    exact SimpleGraph.unitaryCayley_nat_adj.mpr (Or.inl rfl)
  have h1_sub : ({0, 2} : Finset ℕ) ⊆ (SimpleGraph.unitaryCayley ℕ).neighborFinset 1 := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy2
    · exact h10
    · rcases Finset.mem_singleton.mp hy2 with rfl
      exact h12
  have h1_deg : 2 ≤ (SimpleGraph.unitaryCayley ℕ).degree 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (by decide : 2 ≤ ({0, 2} : Finset ℕ).card).trans (Finset.card_le_card h1_sub)
  have hd0 : (SimpleGraph.unitaryCayley ℕ).degree 0 = d := hreg.degree_eq 0
  have hd1 : (SimpleGraph.unitaryCayley ℕ).degree 1 = d := hreg.degree_eq 1
  omega

/-- The truncated natural-number semiring `{0, 1, ..., n}` with `a ⊕ b = min (a + b) n` and
`a ⊙ b = min (a * b) n`, represented on `Fin (n + 1)`. -/
@[ext]
structure TruncatedNat (n : ℕ) : Type where
  /-- Underlying element of `Fin (n + 1)`. -/
  val : Fin (n + 1)
  deriving DecidableEq, Fintype

namespace TruncatedNat

/-- Canonical element `n` (top element) of `TruncatedNat n`. -/
def top (n : ℕ) : TruncatedNat n := ⟨⟨n, Nat.lt_succ_self n⟩⟩

/-- Zero element `0` of `TruncatedNat n`. -/
instance instZero (n : ℕ) : Zero (TruncatedNat n) := ⟨⟨0⟩⟩

/-- `TruncatedNat n` is inhabited by `0`. -/
instance instInhabited (n : ℕ) : Inhabited (TruncatedNat n) := ⟨0⟩

/-- Multiplicative identity `min 1 n` in `TruncatedNat n` (`1` when `1 ≤ n`, `0` when `n = 0`). -/
instance instOne (n : ℕ) : One (TruncatedNat n) :=
  ⟨⟨⟨min 1 n, Nat.lt_succ_of_le (min_le_right 1 n)⟩⟩⟩

/-- Truncated addition `a + b = min (a + b) n` on `TruncatedNat n`. -/
instance instAdd (n : ℕ) : Add (TruncatedNat n) :=
  ⟨fun a b ↦ ⟨⟨min ((a.val : ℕ) + b.val) n, Nat.lt_succ_of_le (min_le_right _ n)⟩⟩⟩

/-- Truncated multiplication `a * b = min (a * b) n` on `TruncatedNat n`. -/
instance instMul (n : ℕ) : Mul (TruncatedNat n) :=
  ⟨fun a b ↦ ⟨⟨min ((a.val : ℕ) * b.val) n, Nat.lt_succ_of_le (min_le_right _ n)⟩⟩⟩

/-- Definitional expansion of `0 : TruncatedNat n`. -/
theorem zero_def (n : ℕ) : (0 : TruncatedNat n) = ⟨0⟩ := rfl

/-- Definitional expansion of `1 : TruncatedNat n`. -/
theorem one_def (n : ℕ) :
    (1 : TruncatedNat n) = ⟨⟨min 1 n, Nat.lt_succ_of_le (min_le_right 1 n)⟩⟩ := rfl

/-- Definitional expansion of addition on `TruncatedNat n`. -/
theorem add_def {n : ℕ} (a b : TruncatedNat n) :
    a + b = ⟨⟨min ((a.val : ℕ) + b.val) n, Nat.lt_succ_of_le (min_le_right _ n)⟩⟩ := rfl

/-- Definitional expansion of multiplication on `TruncatedNat n`. -/
theorem mul_def {n : ℕ} (a b : TruncatedNat n) :
    a * b = ⟨⟨min ((a.val : ℕ) * b.val) n, Nat.lt_succ_of_le (min_le_right _ n)⟩⟩ := rfl

/-- Definitional expansion of `TruncatedNat.top n`. -/
theorem top_def (n : ℕ) : top n = ⟨⟨n, Nat.lt_succ_self n⟩⟩ := rfl

@[simp, grind =]
theorem val_zero (n : ℕ) : ((0 : TruncatedNat n).val : ℕ) = 0 := rfl

@[simp, grind =]
theorem val_one (n : ℕ) : ((1 : TruncatedNat n).val : ℕ) = min 1 n := rfl

@[simp, grind =]
theorem val_add {n : ℕ} (a b : TruncatedNat n) :
    ((a + b).val : ℕ) = min ((a.val : ℕ) + b.val) n := rfl

@[simp, grind =]
theorem val_mul {n : ℕ} (a b : TruncatedNat n) :
    ((a * b).val : ℕ) = min ((a.val : ℕ) * b.val) n := rfl

@[simp, grind =]
theorem val_top (n : ℕ) : ((top n).val : ℕ) = n := rfl

@[simp]
theorem card (n : ℕ) : Fintype.card (TruncatedNat n) = n + 1 := by
  rw [Fintype.card_congr ⟨TruncatedNat.val, TruncatedNat.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Fintype.card_fin]

private lemma ext_nat {n : ℕ} {a b : TruncatedNat n} (h : (a.val : ℕ) = (b.val : ℕ)) :
    a = b :=
  TruncatedNat.ext (Fin.ext h)

private lemma trunc_left_distrib_nat (n a b c : ℕ) :
    min (a * min (b + c) n) n = min (min (a * b) n + min (a * c) n) n := by
  by_cases ha : a = 0
  · simp [ha]
  · have hapos : 1 ≤ a := Nat.pos_of_ne_zero ha
    by_cases hbc : b + c ≤ n
    · rw [min_eq_left hbc]
      by_cases habn : a * b ≤ n <;> by_cases hacn : a * c ≤ n
      · rw [min_eq_left habn, min_eq_left hacn, mul_add]
      · have hgt : n < a * c := by omega
        have hsum : n ≤ a * (b + c) := by rw [mul_add]; omega
        rw [min_eq_right hgt.le, min_eq_right hsum]; omega
      · have hgt : n < a * b := by omega
        have hsum : n ≤ a * (b + c) := by rw [mul_add]; omega
        rw [min_eq_right hgt.le, min_eq_right hsum]; omega
      · have hgt1 : n < a * b := by omega
        have hgt2 : n < a * c := by omega
        have hsum : n ≤ a * (b + c) := by rw [mul_add]; omega
        rw [min_eq_right hgt1.le, min_eq_right hgt2.le, min_eq_right hsum]; omega
    · have hgt : n < b + c := by omega
      rw [min_eq_right hgt.le]
      have h1 : n ≤ a * n := Nat.le_mul_of_pos_left n hapos
      rw [min_eq_right h1]
      have h2 : n < a * b + a * c := by
        calc n < b + c := hgt
          _ ≤ a * (b + c) := Nat.le_mul_of_pos_left _ hapos
          _ = a * b + a * c := mul_add _ _ _
      by_cases habn : a * b ≤ n <;> by_cases hacn : a * c ≤ n
      · rw [min_eq_left habn, min_eq_left hacn]; omega
      · rw [min_eq_left habn, min_eq_right (by omega : n ≤ a * c)]; omega
      · rw [min_eq_right (by omega : n ≤ a * b), min_eq_left hacn]; omega
      · rw [min_eq_right (by omega : n ≤ a * b), min_eq_right (by omega : n ≤ a * c)]; omega

/-- `TruncatedNat n` forms a commutative semiring under truncated addition and multiplication. -/
@[no_expose] instance instCommSemiring (n : ℕ) : CommSemiring (TruncatedNat n) where
  add := (· + ·)
  add_assoc a b c := by
    apply ext_nat
    have ha := Nat.le_of_lt_succ a.val.isLt
    have hb := Nat.le_of_lt_succ b.val.isLt
    have hc := Nat.le_of_lt_succ c.val.isLt
    simp only [val_add]; omega
  zero := 0
  zero_add a := by apply ext_nat; simp [Nat.min_eq_left (Nat.le_of_lt_succ a.val.isLt)]
  add_zero a := by apply ext_nat; simp [Nat.min_eq_left (Nat.le_of_lt_succ a.val.isLt)]
  nsmul := nsmulRec
  add_comm a b := by apply ext_nat; simp [add_comm]
  mul := (· * ·)
  left_distrib a b c := by
    apply ext_nat
    exact trunc_left_distrib_nat n a.val b.val c.val
  right_distrib a b c := by
    apply ext_nat
    change min ((min ((a.val : ℕ) + b.val) n) * (c.val : ℕ)) n =
      min (min ((a.val : ℕ) * c.val) n + min ((b.val : ℕ) * c.val) n) n
    rw [mul_comm, mul_comm (a.val : ℕ) (c.val : ℕ), mul_comm (b.val : ℕ) (c.val : ℕ)]
    exact trunc_left_distrib_nat n c.val a.val b.val
  zero_mul a := by apply ext_nat; simp
  mul_zero a := by apply ext_nat; simp
  mul_assoc a b c := by
    apply ext_nat
    simp only [val_mul]
    have hleft :
        min (min ((a.val : ℕ) * b.val) n * (c.val : ℕ)) n =
          min ((a.val : ℕ) * b.val * c.val) n := by
      by_cases hcn : (c.val : ℕ) = 0
      · simp [hcn]
      · by_cases hab : (a.val : ℕ) * b.val ≤ n
        · rw [min_eq_left hab]
        · have hgt : n < (a.val : ℕ) * b.val := by omega
          rw [min_eq_right hgt.le]
          have hcpos : 1 ≤ (c.val : ℕ) := Nat.pos_of_ne_zero hcn
          have h1 : n ≤ n * (c.val : ℕ) := Nat.le_mul_of_pos_right n hcpos
          have h2 : n ≤ (a.val : ℕ) * b.val * c.val :=
            h1.trans (Nat.mul_le_mul_right _ hgt.le)
          rw [min_eq_right h1, min_eq_right h2]
    have hright :
        min ((a.val : ℕ) * min ((b.val : ℕ) * c.val) n) n =
          min ((a.val : ℕ) * ((b.val : ℕ) * c.val)) n := by
      by_cases han : (a.val : ℕ) = 0
      · simp [han]
      · by_cases hbc : (b.val : ℕ) * c.val ≤ n
        · rw [min_eq_left hbc]
        · have hgt : n < (b.val : ℕ) * c.val := by omega
          rw [min_eq_right hgt.le]
          have hapos : 1 ≤ (a.val : ℕ) := Nat.pos_of_ne_zero han
          have h1 : n ≤ (a.val : ℕ) * n := Nat.le_mul_of_pos_left n hapos
          have h2 : n ≤ (a.val : ℕ) * ((b.val : ℕ) * c.val) :=
            h1.trans (Nat.mul_le_mul_left _ hgt.le)
          rw [min_eq_right h1, min_eq_right h2]
    rw [hleft, hright, mul_assoc]
  one := 1
  one_mul a := by
    apply ext_nat
    have ha := Nat.le_of_lt_succ a.val.isLt
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [val_mul, val_one, Nat.min_zero, zero_mul, min_self]
      omega
    · simp [Nat.min_eq_left hn, Nat.min_eq_left ha]
  mul_one a := by
    apply ext_nat
    have ha := Nat.le_of_lt_succ a.val.isLt
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [val_mul, val_one, Nat.min_zero, mul_zero, min_self]
      omega
    · simp [Nat.min_eq_left hn, Nat.min_eq_left ha]
  npow := npowRec
  mul_comm a b := by
    apply ext_nat
    simp [mul_comm]

/-- `TruncatedNat n` is zero-sum-free. -/
instance instIsZeroSumFree (n : ℕ) : IsZeroSumFree (TruncatedNat n) where
  eq_zero_of_add_eq_zero_left {a b} hab := by
    apply ext_nat
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := a.val.isLt; omega
    · have hval := congrArg (fun x : TruncatedNat n ↦ (x.val : ℕ)) hab
      change min ((a.val : ℕ) + b.val) n = 0 at hval
      simp only [val_zero]
      omega
  eq_zero_of_add_eq_zero_right {a b} hab := by
    apply ext_nat
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := b.val.isLt; omega
    · have hval := congrArg (fun x : TruncatedNat n ↦ (x.val : ℕ)) hab
      change min ((a.val : ℕ) + b.val) n = 0 at hval
      simp only [val_zero]
      omega

/-- When `1 ≤ n`, `TruncatedNat n` is nontrivial. -/
theorem nontrivial_of_one_le {n : ℕ} (hn : 1 ≤ n) : Nontrivial (TruncatedNat n) :=
  ⟨⟨0, 1, fun h ↦ by
    have hv := congrArg (fun x : TruncatedNat n ↦ (x.val : ℕ)) h
    simp only [val_zero, val_one] at hv
    omega⟩⟩

/-- When `1 ≤ n`, the only unit in `TruncatedNat n` is `1`. -/
@[simp]
theorem isUnit_iff_eq_one {n : ℕ} (hn : 1 ≤ n) {u : TruncatedNat n} :
    IsUnit u ↔ u = 1 := by
  constructor
  · rintro ⟨⟨a, b, hab, -⟩, rfl⟩
    apply ext_nat
    have h1 := congrArg (fun x : TruncatedNat n ↦ (x.val : ℕ)) hab
    change min ((a.val : ℕ) * b.val) n = min 1 n at h1
    have hmul1 : (a.val : ℕ) * b.val = 1 := by
      rcases eq_or_ne n 1 with rfl | hn2
      · have ha1 : (a.val : ℕ) ≤ 1 := Nat.le_of_lt_succ a.val.isLt
        have hb1 : (b.val : ℕ) ≤ 1 := Nat.le_of_lt_succ b.val.isLt
        have hmin1 : min ((a.val : ℕ) * b.val) 1 = 1 := by simpa using h1
        rcases Nat.eq_zero_or_pos (a.val : ℕ) with ha0 | ha0
        · simp [ha0] at hmin1
        · rcases Nat.eq_zero_or_pos (b.val : ℕ) with hb0 | hb0
          · simp [hb0] at hmin1
          · have ha_eq : (a.val : ℕ) = 1 := by omega
            have hb_eq : (b.val : ℕ) = 1 := by omega
            simp [ha_eq, hb_eq]
      · have hn2' : 2 ≤ n := by omega
        have : min 1 n = 1 := by omega
        rw [this] at h1
        omega
    have ha1 : (a.val : ℕ) = 1 := Nat.eq_one_of_mul_eq_one_right hmul1
    simp [ha1, Nat.min_eq_left hn]
  · rintro rfl
    exact @isUnit_one (TruncatedNat n) _

private theorem adj_iff {n : ℕ} (hn : 1 ≤ n) {a b : TruncatedNat n} :
    (SimpleGraph.unitaryCayley (TruncatedNat n)).Adj a b ↔
      a ≠ b ∧ ((a.val : ℕ) + 1 = b.val ∨ (b.val : ℕ) + 1 = a.val) := by
  rw [SimpleGraph.unitaryCayley_adj]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hu, h | h⟩
    · rw [(isUnit_iff_eq_one hn).mp hu] at h
      have hv := congrArg (fun x : TruncatedNat n ↦ (x.val : ℕ)) h
      simp only [val_add, val_one, Nat.min_eq_left hn] at hv
      have ha : (a.val : ℕ) ≤ n := Nat.le_of_lt_succ a.val.isLt
      have ha_ne_n : (a.val : ℕ) ≠ n := by
        intro ha_eq
        apply hne
        apply ext_nat
        omega
      left; omega
    · rw [(isUnit_iff_eq_one hn).mp hu] at h
      have hv := congrArg (fun x : TruncatedNat n ↦ (x.val : ℕ)) h
      simp only [val_add, val_one, Nat.min_eq_left hn] at hv
      have hb : (b.val : ℕ) ≤ n := Nat.le_of_lt_succ b.val.isLt
      have hb_ne_n : (b.val : ℕ) ≠ n := by
        intro hb_eq
        apply hne
        apply ext_nat
        omega
      right; omega
  · rintro (h | h)
    · refine ⟨1, @isUnit_one (TruncatedNat n) _, Or.inl (ext_nat ?_)⟩
      have hb : (b.val : ℕ) ≤ n := Nat.le_of_lt_succ b.val.isLt
      simp [Nat.min_eq_left hn]; omega
    · refine ⟨1, @isUnit_one (TruncatedNat n) _, Or.inr (ext_nat ?_)⟩
      have ha : (a.val : ℕ) ≤ n := Nat.le_of_lt_succ a.val.isLt
      simp [Nat.min_eq_left hn]; omega

private theorem reachable_of_nat {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n) :
    (SimpleGraph.unitaryCayley (TruncatedNat n)).Reachable 0 ⟨⟨k, Nat.lt_succ_of_le hk⟩⟩ := by
  induction k with
  | zero => exact SimpleGraph.Reachable.refl 0
  | succ k ih =>
    have hk_le : k ≤ n := by omega
    refine (ih hk_le).trans (SimpleGraph.Adj.reachable ?_)
    exact (adj_iff hn).mpr ⟨fun h ↦ by
      have hv := congrArg (fun x : TruncatedNat n ↦ (x.val : ℕ)) h
      simp at hv, Or.inl rfl⟩

/-- When `1 ≤ n`, `SimpleGraph.unitaryCayley (TruncatedNat n)` is connected. -/
theorem connected_unitaryCayley {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.unitaryCayley (TruncatedNat n)).Connected := by
  have h0 : ∀ x : TruncatedNat n, (SimpleGraph.unitaryCayley (TruncatedNat n)).Reachable 0 x := by
    intro x
    have hx : (x.val : ℕ) ≤ n := Nat.le_of_lt_succ x.val.isLt
    have hrx : (⟨⟨x.val, Nat.lt_succ_of_le hx⟩⟩ : TruncatedNat n) = x := ext_nat rfl
    simpa [hrx] using reachable_of_nat hn x.val hx
  exact ⟨fun x y ↦ (h0 x).symm.trans (h0 y)⟩

private theorem walk_val_le {n : ℕ} (hn : 1 ≤ n) {a b : TruncatedNat n}
    (w : (SimpleGraph.unitaryCayley (TruncatedNat n)).Walk a b) :
    (b.val : ℕ) ≤ (a.val : ℕ) + w.length := by
  induction w with
  | nil => simp
  | @cons x y z hxy w ih =>
    have hxy' := (adj_iff hn).mp hxy
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- When `1 ≤ n`, the distance between `0` and `TruncatedNat.top n` equals `n`. -/
theorem edist_zero_top {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.unitaryCayley (TruncatedNat n)).edist 0 (top n) = n := by
  refine le_antisymm ?_ ?_
  · have hwalk : ∀ k (hk : k ≤ n),
        (SimpleGraph.unitaryCayley (TruncatedNat n)).edist 0 ⟨⟨k, Nat.lt_succ_of_le hk⟩⟩ ≤ k := by
      intro k hk
      induction k with
      | zero => simp [zero_def]
      | succ k ih =>
        have hadj : (SimpleGraph.unitaryCayley (TruncatedNat n)).Adj
            ⟨⟨k, Nat.lt_succ_of_le (by omega)⟩⟩ ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩⟩ :=
          (adj_iff hn).mpr ⟨fun h ↦ by
            have hv := congrArg (fun x : TruncatedNat n ↦ (x.val : ℕ)) h
            simp at hv, Or.inl rfl⟩
        calc
          (SimpleGraph.unitaryCayley (TruncatedNat n)).edist 0 ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩⟩
            ≤ (SimpleGraph.unitaryCayley (TruncatedNat n)).edist 0
                ⟨⟨k, Nat.lt_succ_of_le (by omega)⟩⟩ +
              (SimpleGraph.unitaryCayley (TruncatedNat n)).edist
                ⟨⟨k, Nat.lt_succ_of_le (by omega)⟩⟩ ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩⟩ :=
              (SimpleGraph.unitaryCayley (TruncatedNat n)).edist_triangle
          _ ≤ (k : ℕ∞) + 1 := add_le_add (ih (by omega))
              (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
          _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    exact hwalk n le_rfl
  · refine le_iInf fun w ↦ ?_
    have hw := walk_val_le hn w
    simp only [val_top, val_zero, zero_add] at hw
    exact_mod_cast hw

private theorem edist_le_diff {n : ℕ} (hn : 1 ≤ n) (a b : TruncatedNat n)
    (hab : (a.val : ℕ) ≤ b.val) :
    (SimpleGraph.unitaryCayley (TruncatedNat n)).edist a b ≤ ((b.val : ℕ) - a.val : ℕ) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
  have hwalk : ∀ m : ℕ, ∀ hm : (a.val : ℕ) + m ≤ n,
      (SimpleGraph.unitaryCayley (TruncatedNat n)).edist a
        ⟨⟨a.val + m, Nat.lt_succ_of_le hm⟩⟩ ≤ m := by
    intro m
    induction m with
    | zero =>
      intro hm
      have ha_eq : (⟨⟨a.val + 0, Nat.lt_succ_of_le hm⟩⟩ : TruncatedNat n) = a := ext_nat (by simp)
      rw [ha_eq, SimpleGraph.edist_self]
      simp
    | succ m ih =>
      intro hm
      have hadj : (SimpleGraph.unitaryCayley (TruncatedNat n)).Adj
          ⟨⟨a.val + m, Nat.lt_succ_of_le (by omega)⟩⟩
          ⟨⟨a.val + (m + 1), Nat.lt_succ_of_le hm⟩⟩ :=
        (adj_iff hn).mpr ⟨fun h ↦ by
          have hv := congrArg (fun x : TruncatedNat n ↦ (x.val : ℕ)) h
          simp at hv, Or.inl (by simp; omega)⟩
      calc
        (SimpleGraph.unitaryCayley (TruncatedNat n)).edist a
            ⟨⟨a.val + (m + 1), Nat.lt_succ_of_le hm⟩⟩
          ≤ (SimpleGraph.unitaryCayley (TruncatedNat n)).edist a
              ⟨⟨a.val + m, Nat.lt_succ_of_le (by omega)⟩⟩ +
            (SimpleGraph.unitaryCayley (TruncatedNat n)).edist
              ⟨⟨a.val + m, Nat.lt_succ_of_le (by omega)⟩⟩
              ⟨⟨a.val + (m + 1), Nat.lt_succ_of_le hm⟩⟩ :=
            (SimpleGraph.unitaryCayley (TruncatedNat n)).edist_triangle
        _ ≤ (m : ℕ∞) + 1 := add_le_add (ih (by omega))
            (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
        _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hbn : (b.val : ℕ) ≤ n := Nat.le_of_lt_succ b.val.isLt
  have hk_eq : ((b.val : ℕ) - a.val : ℕ) = k := by omega
  rw [hk_eq]
  have hb_eq : (⟨⟨a.val + k, Nat.lt_succ_of_le (hk ▸ hbn)⟩⟩ : TruncatedNat n) = b :=
    ext_nat hk.symm
  simpa [hb_eq] using hwalk k (hk ▸ hbn)

/-- When `1 ≤ n`, `SimpleGraph.unitaryCayley (TruncatedNat n)` has extended diameter `n`. -/
theorem ediam_unitaryCayley {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.unitaryCayley (TruncatedNat n)).ediam = n := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.ediam_le_of_edist_le fun a b ↦ ?_
    have ha : (a.val : ℕ) ≤ n := Nat.le_of_lt_succ a.val.isLt
    have hb : (b.val : ℕ) ≤ n := Nat.le_of_lt_succ b.val.isLt
    rcases le_total (a.val : ℕ) b.val with hab | hba
    · exact (edist_le_diff hn a b hab).trans
        (by exact_mod_cast (by omega : (b.val : ℕ) - a.val ≤ n))
    · rw [SimpleGraph.edist_comm]
      exact (edist_le_diff hn b a hba).trans
        (by exact_mod_cast (by omega : (a.val : ℕ) - b.val ≤ n))
  · rw [← edist_zero_top hn]
    exact SimpleGraph.edist_le_ediam

/-- When `1 ≤ n`, `SimpleGraph.unitaryCayley (TruncatedNat n)` has `ℕ`-valued diameter `n`. -/
theorem diam_unitaryCayley {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.unitaryCayley (TruncatedNat n)).diam = n := by
  simp [SimpleGraph.diam, ediam_unitaryCayley hn]

/-- When `2 ≤ n`, `SimpleGraph.unitaryCayley (TruncatedNat n)` is not regular of any degree:
`0` has degree `1` whereas `1` has degree `2`. -/
theorem not_isRegularOfDegree_unitaryCayley {n : ℕ} (hn : 2 ≤ n) :
    ∀ (d : ℕ) (hfin : (SimpleGraph.unitaryCayley (TruncatedNat n)).LocallyFinite),
      @SimpleGraph.IsRegularOfDegree (TruncatedNat n)
        (SimpleGraph.unitaryCayley (TruncatedNat n)) hfin d → False := by
  classical
  intro d hfin hreg
  let _ := hfin
  have hn1 : 1 ≤ n := by omega
  have h0_sub : (SimpleGraph.unitaryCayley (TruncatedNat n)).neighborFinset 0 ⊆ {1} := by
    intro y hy
    have hadj : (SimpleGraph.unitaryCayley (TruncatedNat n)).Adj 0 y := by simpa using hy
    have hy' := (adj_iff hn1).mp hadj
    have hy1 : y = 1 := ext_nat <| by
      simp only [val_zero, zero_add] at hy'
      simp only [val_one, Nat.min_eq_left hn1]
      omega
    simp [hy1]
  have h0_deg : (SimpleGraph.unitaryCayley (TruncatedNat n)).degree 0 ≤ 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card h0_sub).trans (Finset.card_singleton (1 : TruncatedNat n)).le
  let two : TruncatedNat n := ⟨⟨2, Nat.lt_succ_of_le hn⟩⟩
  have h0_ne_two : (0 : TruncatedNat n) ≠ two := fun h ↦ by
    have hv := congrArg (fun x : TruncatedNat n ↦ (x.val : ℕ)) h
    simp [two] at hv
  have h10 :
      (0 : TruncatedNat n) ∈ (SimpleGraph.unitaryCayley (TruncatedNat n)).neighborFinset 1 := by
    rw [SimpleGraph.mem_neighborFinset]
    exact (adj_iff hn1).mpr ⟨fun h ↦ by
      have hv := congrArg (fun x : TruncatedNat n ↦ (x.val : ℕ)) h
      simp [Nat.min_eq_left hn1] at hv, Or.inr (by simp [Nat.min_eq_left hn1])⟩
  have h12 : two ∈ (SimpleGraph.unitaryCayley (TruncatedNat n)).neighborFinset 1 := by
    rw [SimpleGraph.mem_neighborFinset]
    exact (adj_iff hn1).mpr ⟨fun h ↦ by
      have hv := congrArg (fun x : TruncatedNat n ↦ (x.val : ℕ)) h
      simp [two, Nat.min_eq_left hn1] at hv, Or.inl (by simp [two, Nat.min_eq_left hn1])⟩
  have h1_sub : ({0, two} : Finset (TruncatedNat n)) ⊆
      (SimpleGraph.unitaryCayley (TruncatedNat n)).neighborFinset 1 := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy2
    · exact h10
    · rcases Finset.mem_singleton.mp hy2 with rfl
      exact h12
  have h1_deg : 2 ≤ (SimpleGraph.unitaryCayley (TruncatedNat n)).degree 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard : ({0, two} : Finset (TruncatedNat n)).card = 2 := by
      rw [Finset.card_pair h0_ne_two]
    exact hcard ▸ Finset.card_le_card h1_sub
  have hd0 : (SimpleGraph.unitaryCayley (TruncatedNat n)).degree 0 = d := hreg.degree_eq 0
  have hd1 : (SimpleGraph.unitaryCayley (TruncatedNat n)).degree 1 = d := hreg.degree_eq 1
  omega

end TruncatedNat

/-- Boolean dual numbers $\mathbb{B}[x]/(x^2)$, modeled as the genuine polynomial quotient
`RingQuot (fun p q : Polynomial BoolSemifield ↦ p = Polynomial.X ^ 2 ∧ q = 0)`. -/
abbrev BoolDualNumbers : Type :=
  RingQuot (fun p q : Polynomial BoolSemifield ↦ p = Polynomial.X ^ 2 ∧ q = 0)

namespace BoolDualNumbers

/-- The nilpotent generator `x` in `BoolDualNumbers`. -/
noncomputable def x : BoolDualNumbers :=
  RingQuot.mkRingHom _ Polynomial.X

/-- Definitional expansion of `BoolDualNumbers.x`. -/
theorem x_def : x = RingQuot.mkRingHom
    (fun p q : Polynomial BoolSemifield ↦ p = Polynomial.X ^ 2 ∧ q = 0) Polynomial.X := rfl

/-- The defining relation `x ^ 2 = 0` in `BoolDualNumbers`. -/
@[simp]
theorem x_sq : x ^ 2 = 0 := by
  change (RingQuot.mkRingHom _ Polynomial.X) ^ 2 = 0
  rw [← map_pow, ← map_zero (RingQuot.mkRingHom _)]
  exact RingQuot.mkRingHom_rel ⟨rfl, rfl⟩

@[ext]
private structure DualPair : Type where
  const : BoolSemifield
  eps : BoolSemifield
  deriving DecidableEq

private instance : Zero DualPair := ⟨⟨0, 0⟩⟩
private instance : One DualPair := ⟨⟨1, 0⟩⟩
private instance : Add DualPair := ⟨fun p q ↦ ⟨p.const + q.const, p.eps + q.eps⟩⟩
private instance : Mul DualPair :=
  ⟨fun p q ↦ ⟨p.const * q.const, p.const * q.eps + p.eps * q.const⟩⟩

private lemma dual_zero_const : (0 : DualPair).const = 0 := rfl
private lemma dual_zero_eps : (0 : DualPair).eps = 0 := rfl
private lemma dual_one_const : (1 : DualPair).const = 1 := rfl
private lemma dual_one_eps : (1 : DualPair).eps = 0 := rfl
private lemma dual_add_const (a b : DualPair) : (a + b).const = a.const + b.const := rfl
private lemma dual_add_eps (a b : DualPair) : (a + b).eps = a.eps + b.eps := rfl
private lemma dual_mul_const (a b : DualPair) : (a * b).const = a.const * b.const := rfl
private lemma dual_mul_eps (a b : DualPair) :
    (a * b).eps = a.const * b.eps + a.eps * b.const := rfl

private instance : CommSemiring DualPair where
  add := (· + ·)
  add_assoc a b c := DualPair.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := 0
  zero_add a := DualPair.ext (zero_add _) (zero_add _)
  add_zero a := DualPair.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  add_comm a b := DualPair.ext (add_comm _ _) (add_comm _ _)
  mul := (· * ·)
  left_distrib a b c := DualPair.ext (left_distrib _ _ _)
    (by simp only [dual_mul_eps, dual_add_const, dual_add_eps]; ring)
  right_distrib a b c := DualPair.ext (right_distrib _ _ _)
    (by simp only [dual_mul_eps, dual_add_const, dual_add_eps]; ring)
  zero_mul a := DualPair.ext (zero_mul _)
    (by simp [dual_mul_eps, dual_zero_const, dual_zero_eps])
  mul_zero a := DualPair.ext (mul_zero _)
    (by simp [dual_mul_eps, dual_zero_const, dual_zero_eps])
  mul_assoc a b c := DualPair.ext (mul_assoc _ _ _)
    (by simp only [dual_mul_eps, dual_mul_const]; ring)
  one := 1
  one_mul a := DualPair.ext (one_mul _)
    (by simp [dual_mul_eps, dual_one_const, dual_one_eps])
  mul_one a := DualPair.ext (mul_one _)
    (by simp [dual_mul_eps, dual_one_const, dual_one_eps])
  npow := npowRec
  mul_comm a b := DualPair.ext (mul_comm _ _)
    (by simp only [dual_mul_eps]; rw [mul_comm a.const b.eps, mul_comm a.eps b.const, add_comm])

private noncomputable def toPairHom : BoolDualNumbers →+* DualPair :=
  RingQuot.lift ⟨Polynomial.eval₂RingHom
    { toFun := fun b ↦ ⟨b, 0⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun a b ↦ DualPair.ext rfl (by simp [dual_mul_eps]) }
    ⟨0, 1⟩, by
      intro p q ⟨hp, hq⟩
      subst hp; subst hq
      simp only [map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_zero]
      rw [pow_two]
      exact DualPair.ext (by simp [dual_mul_const, dual_zero_const])
        (by simp [dual_mul_eps, dual_zero_eps])⟩

private lemma toPairHom_C (a : BoolSemifield) :
    toPairHom (RingQuot.mkRingHom _ (Polynomial.C a)) = ⟨a, 0⟩ := by
  simp [toPairHom]

private lemma toPairHom_x : toPairHom x = ⟨0, 1⟩ := by
  simp [toPairHom, x]

private noncomputable def fromPair (p : DualPair) : BoolDualNumbers :=
  RingQuot.mkRingHom _ (Polynomial.C p.const) +
    RingQuot.mkRingHom _ (Polynomial.C p.eps) * x

private lemma toPairHom_fromPair (p : DualPair) : toPairHom (fromPair p) = p := by
  rw [fromPair, map_add, map_mul, toPairHom_C, toPairHom_C, toPairHom_x]
  exact DualPair.ext (by simp [dual_add_const, dual_mul_const])
    (by simp [dual_add_eps, dual_mul_eps])

private lemma fromPair_toPairHom (z : BoolDualNumbers) : fromPair (toPairHom z) = z := by
  rcases RingQuot.mkRingHom_surjective _ z with ⟨p, rfl⟩
  induction p using Polynomial.induction_on with
  | C a =>
    rw [toPairHom_C, fromPair]
    change RingQuot.mkRingHom _ (Polynomial.C a) + RingQuot.mkRingHom _ (Polynomial.C 0) * x = _
    rw [Polynomial.C_0, map_zero, zero_mul, add_zero]
  | add p q ihp ihq =>
    have hadd : fromPair (toPairHom (RingQuot.mkRingHom _ p) + toPairHom (RingQuot.mkRingHom _ q)) =
        fromPair (toPairHom (RingQuot.mkRingHom _ p)) +
          fromPair (toPairHom (RingQuot.mkRingHom _ q)) := by
      set u := toPairHom (RingQuot.mkRingHom _ p)
      set v := toPairHom (RingQuot.mkRingHom _ q)
      rw [fromPair, fromPair, fromPair]
      simp only [dual_add_const, dual_add_eps, map_add, add_mul]
      ac_rfl
    rw [map_add, map_add, hadd, ihp, ihq]
  | monomial n a _ =>
    rcases n with _ | n
    · have hpow0 : Polynomial.C a * Polynomial.X ^ (0 + 1) = Polynomial.C a * Polynomial.X := by
        simp
      rw [hpow0, map_mul, ← x_def, map_mul, toPairHom_C, toPairHom_x]
      have hprod : (⟨a, 0⟩ : DualPair) * ⟨0, 1⟩ = ⟨0, a⟩ :=
        DualPair.ext (by simp [dual_mul_const]) (by simp [dual_mul_eps])
      rw [hprod, fromPair]
      change RingQuot.mkRingHom _ (Polynomial.C 0) + RingQuot.mkRingHom _ (Polynomial.C a) * x = _
      rw [Polynomial.C_0, map_zero, zero_add]
    · have hzero : RingQuot.mkRingHom
          (fun p q : Polynomial BoolSemifield ↦ p = Polynomial.X ^ 2 ∧ q = 0)
          (Polynomial.C a * Polynomial.X ^ (n + 1 + 1)) = 0 := by
        have hp : (Polynomial.X : Polynomial BoolSemifield) ^ (n + 1 + 1) =
            Polynomial.X ^ 2 * Polynomial.X ^ n := by
          rw [← pow_add]; ring_nf
        rw [hp, map_mul, map_mul]
        have hx2 : RingQuot.mkRingHom
            (fun p q : Polynomial BoolSemifield ↦ p = Polynomial.X ^ 2 ∧ q = 0)
            (Polynomial.X ^ 2) = 0 := by
          rw [← map_zero (RingQuot.mkRingHom _)]
          exact RingQuot.mkRingHom_rel ⟨rfl, rfl⟩
        rw [hx2, zero_mul, mul_zero]
      rw [hzero, map_zero, fromPair, dual_zero_const, dual_zero_eps,
        Polynomial.C_0, map_zero, zero_mul, add_zero]

private lemma equivPair_spec_aux :
    ∃ e : BoolDualNumbers ≃ BoolSemifield × BoolSemifield,
      e 0 = (0, 0) ∧ e 1 = (1, 0) ∧ e x = (0, 1) ∧
        (∀ a b, e (a + b) = e a + e b) ∧
        (∀ a b, e (a * b) =
          ((e a).1 * (e b).1, (e a).1 * (e b).2 + (e a).2 * (e b).1)) := by
  refine ⟨{
    toFun := fun z ↦ ((toPairHom z).const, (toPairHom z).eps)
    invFun := fun p ↦ fromPair ⟨p.1, p.2⟩
    left_inv := fromPair_toPairHom
    right_inv := fun p ↦ by
      have h := toPairHom_fromPair ⟨p.1, p.2⟩
      exact Prod.ext (congrArg DualPair.const h) (congrArg DualPair.eps h) }, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dual_zero_const, dual_zero_eps]
  · simp [dual_one_const, dual_one_eps]
  · simp [toPairHom_x]
  · intro a b
    simp [map_add, dual_add_const, dual_add_eps]
  · intro a b
    simp [map_mul, dual_mul_const, dual_mul_eps]

/-- Canonical equivalence between `BoolDualNumbers` and `BoolSemifield × BoolSemifield` sending
`a + b * x` to `(a, b)`. -/
@[no_expose] noncomputable def equivPair : BoolDualNumbers ≃ BoolSemifield × BoolSemifield :=
  Classical.choose equivPair_spec_aux

/-- Specification of `BoolDualNumbers.equivPair` on `0`, `1`, `x`, addition, and
multiplication. -/
theorem equivPair_spec :
    equivPair 0 = (0, 0) ∧ equivPair 1 = (1, 0) ∧ equivPair x = (0, 1) ∧
      (∀ a b, equivPair (a + b) = equivPair a + equivPair b) ∧
      (∀ a b, equivPair (a * b) =
        ((equivPair a).1 * (equivPair b).1,
          (equivPair a).1 * (equivPair b).2 + (equivPair a).2 * (equivPair b).1)) :=
  Classical.choose_spec equivPair_spec_aux

@[simp]
theorem equivPair_zero : equivPair 0 = (0, 0) := equivPair_spec.1

@[simp]
theorem equivPair_one : equivPair 1 = (1, 0) := equivPair_spec.2.1

@[simp]
theorem equivPair_x : equivPair x = (0, 1) := equivPair_spec.2.2.1

@[simp]
theorem equivPair_add (a b : BoolDualNumbers) :
    equivPair (a + b) = equivPair a + equivPair b :=
  equivPair_spec.2.2.2.1 a b

@[simp]
theorem equivPair_mul (a b : BoolDualNumbers) :
    equivPair (a * b) =
      ((equivPair a).1 * (equivPair b).1,
        (equivPair a).1 * (equivPair b).2 + (equivPair a).2 * (equivPair b).1) :=
  equivPair_spec.2.2.2.2 a b

/-- `BoolDualNumbers` is finite (four elements). -/
theorem finite : Finite BoolDualNumbers :=
  Finite.of_equiv (BoolSemifield × BoolSemifield) equivPair.symm

/-- `BoolDualNumbers` is nontrivial (`1 ≠ 0`). -/
theorem nontrivial : Nontrivial BoolDualNumbers :=
  ⟨⟨1, 0, fun h ↦ by
    have hv := congrArg equivPair h
    simp only [equivPair_one, equivPair_zero, Prod.mk.injEq] at hv
    exact one_ne_zero hv.1⟩⟩

/-- The only unit in `BoolDualNumbers` is `1`. -/
@[simp]
theorem isUnit_iff_eq_one {u : BoolDualNumbers} : IsUnit u ↔ u = 1 := by
  constructor
  · rintro ⟨⟨a, b, hab, -⟩, rfl⟩
    have hprod := congrArg equivPair hab
    rw [equivPair_mul, equivPair_one] at hprod
    have hconst : (equivPair a).1 * (equivPair b).1 = 1 := congrArg Prod.fst hprod
    have heps : (equivPair a).1 * (equivPair b).2 +
        (equivPair a).2 * (equivPair b).1 = 0 := congrArg Prod.snd hprod
    have ha_c : (equivPair a).1 = 1 := by
      rcases BoolSemifield.eq_zero_or_eq_one (equivPair a).1 with h | h <;>
        rcases BoolSemifield.eq_zero_or_eq_one (equivPair b).1 with h' | h' <;>
        simp_all
    have hb_c : (equivPair b).1 = 1 := by
      rcases BoolSemifield.eq_zero_or_eq_one (equivPair b).1 with h | h <;>
        simp_all
    have ha_e : (equivPair a).2 = 0 := by
      rw [ha_c, hb_c, one_mul, mul_one, IsZeroSumFree.add_eq_zero_iff] at heps
      exact heps.2
    apply equivPair.injective
    rw [equivPair_one]
    exact Prod.ext ha_c ha_e
  · rintro rfl
    exact isUnit_one

/-- `1` and `BoolDualNumbers.x` are not reachable from each other in
`SimpleGraph.unitaryCayley BoolDualNumbers`. -/
theorem not_reachable_one_x :
    ¬ (SimpleGraph.unitaryCayley BoolDualNumbers).Reachable 1 x := by
  intro hr
  obtain ⟨L₁, L₂, hsum⟩ := hr.exists_units_list_sum_eq
  have hL_eps : ∀ L : List BoolDualNumbersˣ,
      (equivPair (L.map Units.val).sum).2 = 0 := by
    intro L
    induction L with
    | nil => simp
    | cons u L ih =>
      have hu : (u : BoolDualNumbers) = 1 := isUnit_iff_eq_one.mp u.isUnit
      simp only [List.map_cons, List.sum_cons, hu, equivPair_add, Prod.snd_add, equivPair_one,
        ih, add_zero]
  have heps := congrArg (fun z ↦ (equivPair z).2) hsum
  simp only [equivPair_add, Prod.snd_add, equivPair_one, equivPair_x,
    hL_eps L₁, hL_eps L₂, add_zero] at heps
  exact zero_ne_one heps

/-- The extended distance between `1` and `BoolDualNumbers.x` is `⊤`. -/
theorem edist_one_x :
    (SimpleGraph.unitaryCayley BoolDualNumbers).edist 1 x = ⊤ :=
  SimpleGraph.edist_eq_top_of_not_reachable not_reachable_one_x

/-- `SimpleGraph.unitaryCayley BoolDualNumbers` is disconnected. -/
theorem not_connected_unitaryCayley :
    ¬ (SimpleGraph.unitaryCayley BoolDualNumbers).Connected :=
  fun hc ↦ not_reachable_one_x (hc 1 x)

/-- `SimpleGraph.unitaryCayley BoolDualNumbers` has extended diameter `⊤`. -/
theorem ediam_unitaryCayley :
    (SimpleGraph.unitaryCayley BoolDualNumbers).ediam = ⊤ :=
  SimpleGraph.ediam_eq_top_of_not_connected not_connected_unitaryCayley

end BoolDualNumbers

end ExamplesOneToThree

/-! ### 3. Diameter Upper Bounds Over Semirings and Remark 3.5 (Theorem 3.4 & Remark 3.5) -/

section SemiringDiameter

private lemma nsmul_unit_eq_of_nsmul_one_eq {S : Type*} [Semiring S] {m n : ℕ}
    (heq : m • (1 : S) = n • (1 : S)) (u : S) : m • u = n • u := by
  calc
    m • u = (m • (1 : S)) * u := by rw [smul_mul_assoc, one_mul]
    _ = (n • (1 : S)) * u := by rw [heq]
    _ = n • u := by rw [smul_mul_assoc, one_mul]

private lemma exists_nat_le_pred_and_nsmul_eq {S : Type*} [Semiring S] {m n : ℕ}
    (hm : 0 < m) (hmn : m < n) (heq : m • (1 : S) = n • (1 : S)) (u : S) (c : ℕ) :
    ∃ c' : ℕ, c' ≤ n - 1 ∧ c' • u = c • u := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact ⟨0, Nat.zero_le _, rfl⟩
  · have hu : m • u = n • u := nsmul_unit_eq_of_nsmul_one_eq heq u
    have hstep : ∀ k : ℕ, (n + k) • u = (m + k) • u := fun k ↦ by
      rw [add_nsmul, add_nsmul, hu]
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      by_cases hle : c ≤ n - 1
      · exact ⟨c, hle, rfl⟩
      · have hcn : n ≤ c := by omega
        let d := c - (n - m)
        have hdpos : 0 < d := by omega
        have hdc : d < c := by omega
        obtain ⟨c', hc'le, hc'eq⟩ := ih d hdc hdpos
        refine ⟨c', hc'le, hc'eq.trans ?_⟩
        have hcd : c = n + (c - n) := by omega
        have hdm_eq : d = m + (c - n) := by omega
        rw [hdm_eq]
        conv_rhs => rw [hcd]
        rw [hstep (c - n)]

private lemma list_units_sum_eq_finset_sum_count {S : Type*} [Semiring S] [Fintype Sˣ]
    [DecidableEq Sˣ] (L : List Sˣ) :
    (L.map Units.val).sum = ∑ u : Sˣ, L.count u • (u : S) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : (a :: L).count a • (a : S) = (a : S) + L.count a • (a : S) := by
      rw [List.count_cons_self, succ_nsmul']
    have hrest :
        ∑ u ∈ Finset.univ.erase a, (a :: L).count u • (u : S) =
          ∑ u ∈ Finset.univ.erase a, L.count u • (u : S) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hua : u ≠ a := (Finset.mem_erase.mp hu).1
      simp [List.count_cons_of_ne hua.symm]
    calc
      (a : S) + (L.map Units.val).sum
        = (a : S) + ∑ u : Sˣ, L.count u • (u : S) := by rw [ih]
      _ = (a : S) + (L.count a • (a : S) +
            ∑ u ∈ Finset.univ.erase a, L.count u • (u : S)) := by
          rw [Finset.add_sum_erase Finset.univ (fun u : Sˣ ↦ L.count u • (u : S))
            (Finset.mem_univ a)]
      _ = ((a : S) + L.count a • (a : S)) +
            ∑ u ∈ Finset.univ.erase a, L.count u • (u : S) := (add_assoc _ _ _).symm
      _ = (a :: L).count a • (a : S) +
            ∑ u ∈ Finset.univ.erase a, (a :: L).count u • (u : S) := by rw [ha, hrest]
      _ = ∑ u : Sˣ, (a :: L).count u • (u : S) :=
          Finset.add_sum_erase Finset.univ (fun u : Sˣ ↦ (a :: L).count u • (u : S))
            (Finset.mem_univ a)

/-- Realize a multiplicity map `f : Sˣ → ℕ` on a `Finset Sˣ` as a list `L : List Sˣ` of length
`∑ u ∈ s, f u` whose unit-value sum equals `∑ u ∈ s, f u • (u : S)`. -/
lemma SimpleGraph.list_of_mult_spec {S : Type*} [Semiring S] (s : Finset Sˣ) (f : Sˣ → ℕ) :
    ∃ L : List Sˣ, L.length = ∑ u ∈ s, f u ∧
      (L.map Units.val).sum = ∑ u ∈ s, f u • (u : S) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert a s has ih =>
    obtain ⟨L₀, hlen₀, hsum₀⟩ := ih
    refine ⟨List.replicate (f a) a ++ L₀, ?_, ?_⟩
    · simp [List.length_append, List.length_replicate, Finset.sum_insert has, hlen₀]
    · simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
        Finset.sum_insert has, hsum₀]

private lemma exists_units_list_sum_eq_short {S : Type*} [Semiring S] [Fintype Sˣ]
    {m n : ℕ} (hm : 0 < m) (hmn : m < n) (heq : m • (1 : S) = n • (1 : S))
    (L : List Sˣ) :
    ∃ L' : List Sˣ, L'.length ≤ (n - 1) * Fintype.card Sˣ ∧
      (L'.map Units.val).sum = (L.map Units.val).sum := by
  classical
  let f : Sˣ → ℕ := fun u ↦ Classical.choose (exists_nat_le_pred_and_nsmul_eq hm hmn heq (u : S)
    (L.count u))
  have hf_le : ∀ u : Sˣ, f u ≤ n - 1 := fun u ↦
    (Classical.choose_spec (exists_nat_le_pred_and_nsmul_eq hm hmn heq (u : S) (L.count u))).1
  have hf_eq : ∀ u : Sˣ, f u • (u : S) = L.count u • (u : S) := fun u ↦
    (Classical.choose_spec (exists_nat_le_pred_and_nsmul_eq hm hmn heq (u : S) (L.count u))).2
  obtain ⟨L', hlen, hsum⟩ := SimpleGraph.list_of_mult_spec (Finset.univ : Finset Sˣ) f
  refine ⟨L', ?_, ?_⟩
  · rw [hlen]
    calc
      ∑ u : Sˣ, f u ≤ ∑ _u : Sˣ, (n - 1) := Finset.sum_le_sum fun u _ ↦ hf_le u
      _ = (n - 1) * Fintype.card Sˣ := by simp [mul_comm]
  · rw [hsum, list_units_sum_eq_finset_sum_count]
    exact Finset.sum_congr rfl fun u _ ↦ hf_eq u

/-- For any semiring `S` with connected unitary Cayley graph and positive integers `m < n`
satisfying `m • (1 : S) = n • 1`, the extended diameter of `unitaryCayley S` is at most
`2 * (n - 1) * ENat.card Sˣ`. -/
theorem SimpleGraph.ediam_unitaryCayley_le_of_nsmul_one_eq {S : Type*} [Semiring S]
    (hconn : (SimpleGraph.unitaryCayley S).Connected) {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (heq : m • (1 : S) = n • (1 : S)) :
    (SimpleGraph.unitaryCayley S).ediam ≤ (2 * (n - 1) : ℕ∞) * ENat.card Sˣ := by
  cases finite_or_infinite Sˣ with
  | inr hinf =>
    rw [ENat.card_eq_top_of_infinite]
    have hpos : (2 * (n - 1) : ℕ∞) ≠ 0 := by
      have : 0 < 2 * (n - 1) := by omega
      exact_mod_cast this.ne'
    rw [ENat.mul_top hpos]
    exact le_top
  | inl hfin =>
    have := Fintype.ofFinite Sˣ
    rw [ENat.card_eq_coe_fintype_card]
    refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
    obtain ⟨L₁, L₂, hsum⟩ := (hconn x y).exists_units_list_sum_eq
    obtain ⟨L₁', hlen₁, hsum₁⟩ := exists_units_list_sum_eq_short hm hmn heq L₁
    obtain ⟨L₂', hlen₂, hsum₂⟩ := exists_units_list_sum_eq_short hm hmn heq L₂
    have hsum' : x + (L₁'.map Units.val).sum = y + (L₂'.map Units.val).sum := by
      rw [hsum₁, hsum₂, hsum]
    calc
      (SimpleGraph.unitaryCayley S).edist x y
        ≤ (L₁'.length : ℕ∞) + L₂'.length :=
          SimpleGraph.edist_unitaryCayley_le_of_add_list_sum_eq hsum'
      _ ≤ ((n - 1) * Fintype.card Sˣ : ℕ) + ((n - 1) * Fintype.card Sˣ : ℕ) := by
          exact_mod_cast Nat.add_le_add hlen₁ hlen₂
      _ = (2 * (n - 1) : ℕ∞) * (Fintype.card Sˣ : ℕ∞) := by
          push_cast; ring

/-- Finite-unit `ℕ`-diameter corollary of `SimpleGraph.ediam_unitaryCayley_le_of_nsmul_one_eq`. -/
theorem SimpleGraph.diam_unitaryCayley_le_of_nsmul_one_eq {S : Type*} [Semiring S] [Fintype Sˣ]
    (hconn : (SimpleGraph.unitaryCayley S).Connected) {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (heq : m • (1 : S) = n • (1 : S)) :
    (SimpleGraph.unitaryCayley S).diam ≤ 2 * (n - 1) * Fintype.card Sˣ := by
  have hed := SimpleGraph.ediam_unitaryCayley_le_of_nsmul_one_eq hconn hm hmn heq
  rw [ENat.card_eq_coe_fintype_card] at hed
  have hcast :
      (SimpleGraph.unitaryCayley S).ediam ≤ ((2 * (n - 1) * Fintype.card Sˣ : ℕ) : ℕ∞) := by
    simpa [mul_assoc] using hed
  exact ENat.toNat_le_of_le_natCast hcast

/-- If `unitaryCayley S` is connected and the sum of any two units in `S` is again a unit, then
`(unitaryCayley S).ediam ≤ 2`. -/
theorem SimpleGraph.ediam_unitaryCayley_le_two_of_isUnit_add {S : Type*} [Semiring S]
    (hconn : (SimpleGraph.unitaryCayley S).Connected)
    (hadd : ∀ u v : S, IsUnit u → IsUnit v → IsUnit (u + v)) :
    (SimpleGraph.unitaryCayley S).ediam ≤ 2 := by
  have hlist : ∀ L : List Sˣ, (L.map Units.val).sum = 0 ∨ IsUnit (L.map Units.val).sum := by
    intro L
    induction L with
    | nil => exact Or.inl rfl
    | cons u L ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases ih with h0 | hu
      · rw [h0, add_zero]
        exact Or.inr u.isUnit
      · exact Or.inr (hadd _ _ u.isUnit hu)
  refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
  obtain ⟨L₁, L₂, hsum⟩ := (hconn x y).exists_units_list_sum_eq
  have hlen : ∀ L : List Sˣ, ∃ M : List Sˣ, M.length ≤ 1 ∧
      (M.map Units.val).sum = (L.map Units.val).sum := fun L ↦ by
    rcases hlist L with h0 | hu
    · exact ⟨[], by simp, h0.symm⟩
    · exact ⟨[hu.unit], by simp, by simp⟩
  obtain ⟨M₁, hm₁, hsum₁⟩ := hlen L₁
  obtain ⟨M₂, hm₂, hsum₂⟩ := hlen L₂
  have hsum' : x + (M₁.map Units.val).sum = y + (M₂.map Units.val).sum := by
    rw [hsum₁, hsum₂, hsum]
  calc
    (SimpleGraph.unitaryCayley S).edist x y
      ≤ (M₁.length : ℕ∞) + M₂.length := SimpleGraph.edist_unitaryCayley_le_of_add_list_sum_eq hsum'
    _ ≤ (1 : ℕ∞) + 1 := add_le_add (by exact_mod_cast hm₁) (by exact_mod_cast hm₂)
    _ = 2 := by norm_num

/-- `ℕ`-valued diameter corollary of `SimpleGraph.ediam_unitaryCayley_le_two_of_isUnit_add`. -/
theorem SimpleGraph.diam_unitaryCayley_le_two_of_isUnit_add {S : Type*} [Semiring S]
    (hconn : (SimpleGraph.unitaryCayley S).Connected)
    (hadd : ∀ u v : S, IsUnit u → IsUnit v → IsUnit (u + v)) :
    (SimpleGraph.unitaryCayley S).diam ≤ 2 :=
  ENat.toNat_le_of_le_natCast (SimpleGraph.ediam_unitaryCayley_le_two_of_isUnit_add hconn hadd)

/-- Counterexample to the unrepaired `m < n` claim of `x + γ = y + γ` over the field `ZMod 2`:
with `m = 1, n = 3`, `(unitaryCayley (ZMod 2)).Connected` and `(1 : ℕ) • 1 = (3 : ℕ) • 1` hold,
yet for `γ = ∑ u : (ZMod 2)ˣ, (3 - 1) • (u : ZMod 2)`, `0 + γ ≠ 1 + γ`. -/
theorem SimpleGraph.not_forall_add_gamma_eq_zmod_two :
    (SimpleGraph.unitaryCayley (ZMod 2)).Connected ∧
      (1 : ℕ) • (1 : ZMod 2) = (3 : ℕ) • (1 : ZMod 2) ∧
      let γ : ZMod 2 := ∑ u : (ZMod 2)ˣ, (3 - 1) • (u : ZMod 2)
      (0 : ZMod 2) + γ ≠ 1 + γ := by
  refine ⟨⟨fun x y ↦ ?_⟩, by decide, ?_⟩
  · have h01 : (SimpleGraph.unitaryCayley (ZMod 2)).Adj 0 1 :=
      SimpleGraph.unitaryCayley_adj.mpr ⟨by decide, 1, isUnit_one, Or.inl rfl⟩
    fin_cases x <;> fin_cases y
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl 1
  · dsimp only
    have hgamma : (∑ u : (ZMod 2)ˣ, (3 - 1) • (u : ZMod 2)) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      change 2 • (u : ZMod 2) = 0
      rw [nsmul_eq_mul]
      fin_cases u
      decide
    rw [hgamma, zero_add, add_zero]
    decide

/-- Counterexample to the unrepaired `m < n` claim of `x + γ = y + γ` over the finite commutative
entire antiring `AdjoinZero (ZMod 2)`: with `m = 1, n = 3`, `(unitaryCayley _).Connected` and
`(1 : ℕ) • 1 = (3 : ℕ) • 1` hold, yet for `γ = ∑ u, (3 - 1) • (u : AdjoinZero (ZMod 2))`,
`0 + γ ≠ 1 + γ`. -/
theorem SimpleGraph.not_forall_add_gamma_eq_adjoinZero_zmod_two :
    (SimpleGraph.unitaryCayley (AdjoinZero (ZMod 2))).Connected ∧
      (1 : ℕ) • (1 : AdjoinZero (ZMod 2)) = (3 : ℕ) • (1 : AdjoinZero (ZMod 2)) ∧
      let γ : AdjoinZero (ZMod 2) :=
        ∑ u : (AdjoinZero (ZMod 2))ˣ, (3 - 1) • (u : AdjoinZero (ZMod 2))
      (0 : AdjoinZero (ZMod 2)) + γ ≠ 1 + γ := by
  refine ⟨AdjoinZero.connected_unitaryCayley_zmod 2,
    AdjoinZero.one_nsmul_eq_add_nsmul_zmod 2, ?_⟩
  dsimp only
  have hsub : Subsingleton (AdjoinZero (ZMod 2))ˣ :=
    (AdjoinZero.unitsMulEquiv (ZMod 2)).symm.injective.subsingleton
  have hgamma :
      (∑ u : (AdjoinZero (ZMod 2))ˣ, (3 - 1) • (u : AdjoinZero (ZMod 2))) =
        AdjoinZero.of (0 : ZMod 2) := by
    rw [Finset.sum_eq_single (1 : (AdjoinZero (ZMod 2))ˣ)
      (fun u _ hne ↦ absurd (Subsingleton.elim u 1) hne) (by simp)]
    rw [Units.val_one]
    change (1 + 1) • (AdjoinZero.of (1 : ZMod 2)) = AdjoinZero.of 0
    rw [AdjoinZero.of_nsmul_succ]
    decide
  rw [hgamma, zero_add, ← AdjoinZero.of_one, AdjoinZero.of_add]
  exact fun h ↦ by
    have h01 := AdjoinZero.of_inj.mp h
    exact (by decide : (0 : ZMod 2) ≠ 1 + 0) h01

/-- Sharp repaired meeting-point property: when `(unitaryCayley S).Connected`, `Sˣ` is finite, and
`(n - 1) • (1 : S) = n • 1` for `2 ≤ n`, setting `γ := ∑ u : Sˣ, (n - 1) • (u : S)` gives
`x + γ = y + γ` with both `x` and `y` at extended distance at most `(n - 1) * Fintype.card Sˣ`
from this common point. -/
theorem SimpleGraph.edist_common_gamma_of_pred_nsmul_one_eq {S : Type*} [Semiring S] [Fintype Sˣ]
    (hconn : (SimpleGraph.unitaryCayley S).Connected) {n : ℕ} (hn : 2 ≤ n)
    (heq : (n - 1) • (1 : S) = n • (1 : S)) (x y : S) :
    let γ : S := ∑ u : Sˣ, (n - 1) • (u : S)
    x + γ = y + γ ∧
      (SimpleGraph.unitaryCayley S).edist x (x + γ) ≤ (n - 1) * Fintype.card Sˣ ∧
      (SimpleGraph.unitaryCayley S).edist y (y + γ) ≤ (n - 1) * Fintype.card Sˣ := by
  classical
  intro γ
  have habsorb : ∀ (u : Sˣ) (k : ℕ), k • (u : S) + (n - 1) • (u : S) = (n - 1) • (u : S) := by
    intro u k
    rw [← add_nsmul]
    have hstep : ∀ c : ℕ, (n - 1 + c) • (u : S) = (n - 1) • (u : S) := by
      intro c
      induction c with
      | zero => simp
      | succ c ih =>
        have h1 : n - 1 + (c + 1) = n + c := by omega
        rw [h1, add_nsmul, ← nsmul_unit_eq_of_nsmul_one_eq heq (u : S), ← add_nsmul, ih]
    rw [add_comm k (n - 1)]
    exact hstep k
  have hlist_absorb : ∀ L : List Sˣ, (L.map Units.val).sum + γ = γ := by
    intro L
    rw [list_units_sum_eq_finset_sum_count]
    dsimp only [γ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ habsorb u (L.count u)
  obtain ⟨L₁, L₂, hsum⟩ := (hconn x y).exists_units_list_sum_eq
  have hxy : x + γ = y + γ := by
    calc
      x + γ = x + ((L₁.map Units.val).sum + γ) := by rw [hlist_absorb L₁]
      _ = (x + (L₁.map Units.val).sum) + γ := (add_assoc _ _ _).symm
      _ = (y + (L₂.map Units.val).sum) + γ := by rw [hsum]
      _ = y + ((L₂.map Units.val).sum + γ) := add_assoc _ _ _
      _ = y + γ := by rw [hlist_absorb L₂]
  obtain ⟨Lγ, hlenγ, hsumγ⟩ :=
    SimpleGraph.list_of_mult_spec (Finset.univ : Finset Sˣ) (fun _ ↦ n - 1)
  have hγ_eq : (Lγ.map Units.val).sum = γ := hsumγ
  have hlen_eq : Lγ.length = (n - 1) * Fintype.card Sˣ := by
    rw [hlenγ]
    simp [mul_comm]
  have hdist : ∀ z : S,
      (SimpleGraph.unitaryCayley S).edist z (z + γ) ≤ (n - 1) * Fintype.card Sˣ := by
    intro z
    rw [← hγ_eq]
    calc
      (SimpleGraph.unitaryCayley S).edist z (z + (Lγ.map Units.val).sum)
        ≤ Lγ.length := SimpleGraph.edist_unitaryCayley_add_list_sum_le z Lγ
      _ = ((n - 1) * Fintype.card Sˣ : ℕ) := by rw [hlen_eq]
      _ = (n - 1 : ℕ∞) * Fintype.card Sˣ := by push_cast; rfl
  exact ⟨hxy, hdist x, hdist y⟩

end SemiringDiameter

end Papers.arxiv_2311_08018
