module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slava Naprienko, "Free fermionic Schur
   functions", arXiv:2301.12110, https://arxiv.org/abs/2301.12110, DOI:
   https://doi.org/10.1016/j.aim.2023.109413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12110.RibbonWeights
public import Papers.arxiv_2301_12110.SchurProperties
public import Papers.arxiv_2301_12110.LGV
public import Papers.arxiv_2301_12110.PartitionFunctions
public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
public import TauCeti.Combinatorics.Young.BoxShuffle

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Ring.Parity
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Determinant Identities for Free Fermionic Schur Functions (Jacobi–Trudi & Nägelsbach–Kostka)

This module formalizes Theorem 5.6(1)–(2) (Jacobi–Trudi and Nägelsbach–Kostka determinant
identities) of Slava Naprienko, *Free fermionic Schur functions* (`arXiv:2301.12110`, Section 5.1,
lines 1776–1813), together with the tight finite-grid representation `ffSchur_eq_finNormGrid_tight`
and the unitriangular $H$-matrix `hMat` used in `WeylBox.lean` for Theorem 5.6(3)–(4) (Giambelli
and Lascoux–Pragacz Ribbon) and Section 5.2 (Vandermonde, Weyl, and Box formulas).

## Main declarations

- `rowDiagram`, `colDiagram`: single-row $(k)$ and single-column $(1^k)$ Young diagrams.
- `ffSchur_eq_finNormGrid_tight`: tight finite-grid representation of `ffSchur` on `[-N+1, M]`.
- `colRatio`, `normFactor`, `normFFSchur`, `unitNormFFSchur`: column normalization ratios
  $c(q) = \prod_i (1 + b_q y_i)/(1 - b_q x_i)$, the $d$-normalized free fermionic Schur
  function $\widetilde{s}^{(d)}_{\lambda/\mu}$, and the unitriangular Macdonald 9th-variation
  normalization $s_{\lambda/\mu} / s_{\mu/\mu}$.
- `jacobi_trudi`, `jacobi_trudi_unitNorm`, `jacobi_trudi_straight`: Theorem 5.6(1)
  (Jacobi–Trudi formula), proved directly via `sv_lgv_top_bot_unnormalized` and
  `ffSchur_eq_finNormGrid`.
- `hMat`, `det_hMat`, `unitNormFFSchur_eq_det_hMat_submatrix`: lower-unitriangular matrix of
  shifted complete homogeneous free fermionic Schur functions.
- `nagelsbach_kostka_unitNorm`, `nagelsbach_kostka_straight`, `nagelsbach_kostka_norm`:
  Theorem 5.6(2) (Nägelsbach–Kostka / dual Jacobi–Trudi formula), proved via Jacobi's
  complementary-minor identity and `YoungDiagram.boxShufflePerm`.

## Formalization Notes

1. In lines 1778, 1805, and 1809, the paper writes the normalization factor as
   $\prod_{i=1}^n \prod_{j=1}^d \frac{1 - b_{-j+1} x_i}{1 + b_{-j+1} y_i}$, which is inverted;
   matching the LGV denominator $\prod (1 - b_k x_i)$ against the row-transfer denominator
   $\prod (1 + b_{-j+1} y_i)$ requires the reciprocal factor
   $\prod_{i=1}^n \prod_{j=1}^d \frac{1 + b_{-j+1} y_i}{1 - b_{-j+1} x_i}$ (`normFactor`).
2. In line 1790 (Theorem 5.6(2)), the single-column exponent has the typo
   $\lambda_i - \mu_j - i + j$ in place of $\lambda'_i - \mu'_j - i + j$. Furthermore, the
   unitriangular Macdonald 9th-variation normalization satisfying (9.6), (9.6'), (9.7), and (9.9)
   of Macdonald [Mac92] is `unitNormFFSchur` $= s_{\lambda/\mu} / s_{\mu/\mu}$ (which equals
   unnormalized $s_\lambda$ for straight shapes $\mu = \emptyset$), rather than the
   non-unitriangular LGV-normalized $\widetilde{s}^{(d)}_{\lambda/\mu}$ (whose diagonal entry is
   $c(s) \ne 1$). Both the exact `unitNormFFSchur` / straight-shape forms and the exact
   `normFFSchur` scaling relation are proved below.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2301_12110

/-! ### 1. Single-row and single-column Young diagrams -/

section Shapes

/-- Single-row Young diagram $(k)$ of length $k$. -/
def rowDiagram (k : ℕ) : YoungDiagram where
  cells := ({0} : Finset ℕ) ×ˢ Finset.range k
  isLowerSet := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ ⟨hr, hc⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hmem ⊢
    exact ⟨Nat.eq_zero_of_le_zero (hr.trans hmem.1.le), lt_of_le_of_lt hc hmem.2⟩

@[simp] theorem mem_rowDiagram {k r c : ℕ} : (r, c) ∈ rowDiagram k ↔ r = 0 ∧ c < k := by
  change (r, c) ∈ ({0} : Finset ℕ) ×ˢ Finset.range k ↔ _
  simp [eq_comm, and_comm]

@[simp] theorem rowDiagram_zero : rowDiagram 0 = ⊥ := by
  ext ⟨r, c⟩; simp

theorem rowLen_rowDiagram (k i : ℕ) : (rowDiagram k).rowLen i = if i = 0 then k else 0 := by
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_rowDiagram]
  split_ifs with h <;> simp [h]

theorem colLen_rowDiagram (k j : ℕ) : (rowDiagram k).colLen j = if j < k then 1 else 0 := by
  refine eq_of_forall_lt_iff fun r ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_rowDiagram]
  split_ifs with h <;> simp [h]

/-- Single-column Young diagram $(1^k)$ of height $k$. -/
def colDiagram (k : ℕ) : YoungDiagram := (rowDiagram k).transpose

@[simp] theorem mem_colDiagram {k r c : ℕ} : (r, c) ∈ colDiagram k ↔ r < k ∧ c = 0 := by
  simp [colDiagram, and_comm]

@[simp] theorem colDiagram_zero : colDiagram 0 = ⊥ := by
  ext ⟨r, c⟩; simp

theorem rowLen_colDiagram (k i : ℕ) : (colDiagram k).rowLen i = if i < k then 1 else 0 := by
  rw [colDiagram, YoungDiagram.rowLen_transpose, colLen_rowDiagram]

theorem colLen_colDiagram (k j : ℕ) : (colDiagram k).colLen j = if j = 0 then k else 0 := by
  rw [colDiagram, YoungDiagram.colLen_transpose, rowLen_rowDiagram]

end Shapes

/-! ### 2. Column peeling and tight finite-grid representation -/

section GridPeeling

variable {R : Type*} [CommRing R]

private theorem rowTransferOp_cons {m : ℕ}
    (wt : Fin (m + 1) → Bool → Bool → Bool → Bool → R) (l r : Bool) (v w : ColState (m + 1)) :
    rowTransferOp wt l r v w =
      ∑ mid : Bool,
        wt 0 l (v 0) (w 0) mid *
          rowTransferOp (fun k : Fin m ↦ wt k.succ) mid r (v ∘ Fin.succ) (w ∘ Fin.succ) := by
  have h := rowTransferOp_add (m₁ := 1) (m₂ := m)
    (fun k : Fin (1 + m) ↦ wt (finCongr (Nat.add_comm 1 m) k)) l r
    (fun k ↦ v (finCongr (Nat.add_comm 1 m) k)) (fun k ↦ w (finCongr (Nat.add_comm 1 m) k))
  have hlhs : rowTransferOp (fun k : Fin (1 + m) ↦ wt (finCongr (Nat.add_comm 1 m) k)) l r
      (fun k ↦ v (finCongr (Nat.add_comm 1 m) k)) (fun k ↦ w (finCongr (Nat.add_comm 1 m) k)) =
      rowTransferOp wt l r v w := by
    rw [rowTransferOp_apply, rowTransferOp_apply]
    let eH : {h : Fin (1 + m + 1) → Bool // h 0 = l ∧ h (Fin.last (1 + m)) = r} ≃
        {h : Fin (m + 1 + 1) → Bool // h 0 = l ∧ h (Fin.last (m + 1)) = r} :=
      { toFun := fun h ↦ ⟨fun i ↦ h.1 (finCongr (by omega) i),
          ⟨by simpa using h.2.1, by
            have hL : finCongr (by omega : m + 1 + 1 = 1 + m + 1) (Fin.last (m + 1)) =
                Fin.last (1 + m) := Fin.ext (by simp)
            dsimp only; rw [hL]; exact h.2.2⟩⟩
        invFun := fun h ↦ ⟨fun i ↦ h.1 (finCongr (by omega) i),
          ⟨by simpa using h.2.1, by
            have hL : finCongr (by omega : 1 + m + 1 = m + 1 + 1) (Fin.last (1 + m)) =
                Fin.last (m + 1) := Fin.ext (by simp)
            dsimp only; rw [hL]; exact h.2.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
        right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp) }
    refine Fintype.sum_equiv eH _ _ fun h ↦ Fintype.prod_equiv (finCongr (Nat.add_comm 1 m))
      _ _ fun k ↦ ?_
    have hc : finCongr (by omega : m + 1 + 1 = 1 + m + 1)
        (finCongr (Nat.add_comm 1 m) k).castSucc = k.castSucc := Fin.ext (by simp)
    have hs : finCongr (by omega : m + 1 + 1 = 1 + m + 1)
        (finCongr (Nat.add_comm 1 m) k).succ = k.succ := Fin.ext (by simp)
    simp only [eH, Equiv.coe_fn_mk, hc, hs]
  rw [← hlhs, h]
  refine Finset.sum_congr rfl fun mid _ ↦ ?_
  rw [rowTransferOp_one]
  have h0 : finCongr (Nat.add_comm 1 m) (Fin.castAdd m (0 : Fin 1)) = (0 : Fin (m + 1)) :=
    Fin.ext (by simp)
  have hS : ∀ k : Fin m, finCongr (Nat.add_comm 1 m) (Fin.natAdd 1 k) = k.succ := fun k ↦
    Fin.ext (by simp)
  simp only [h0, hS]; rfl

private theorem gridPartitionFn_left_false_eq_zero {n m : ℕ}
    (a b : Fin (m + 1) → R) (x y : Fin n → R) (rB : Fin n → Bool) (topB botB : ColState (m + 1))
    (htop : topB 0 = false) (hbot : botB 0 = true) :
    gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k) (b k))
      (fun _ ↦ false) rB topB botB = 0 := by
  induction n generalizing botB with
  | zero =>
    rw [gridPartitionFn_zero, ite_eq_right_iff]
    intro heq; rw [heq, hbot] at htop; exact Bool.noConfusion htop
  | succ n ih =>
    rw [gridPartitionFn_succ]
    refine Finset.sum_eq_zero fun mid _ ↦ ?_
    cases hmid : mid 0 with
    | true =>
      have h0 := ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) (rB ∘ Fin.castSucc) mid hmid
      change gridPartitionFn (fun i k ↦ vertexWeight ((x ∘ Fin.castSucc) i) ((y ∘ Fin.castSucc) i)
        (a k) (b k)) (fun _ ↦ false) (rB ∘ Fin.castSucc) topB mid * _ = 0
      rw [h0, zero_mul]
    | false =>
      have hrow : rowTransferOp (fun k ↦ vertexWeight (x (Fin.last n)) (y (Fin.last n)) (a k) (b k))
          false (rB (Fin.last n)) mid botB = 0 := by
        rw [rowTransferOp_cons]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [hmid, hbot, vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by cases c <;> decide), zero_mul]
      rw [hrow, mul_zero]

private theorem gridPartitionFn_peel_left_false {n m : ℕ}
    (a b : Fin (m + 1) → R) (x y : Fin n → R) (rB : Fin n → Bool) (topB botB : ColState (m + 1))
    (htop : topB 0 = false) (hbot : botB 0 = false) :
    gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k) (b k))
      (fun _ ↦ false) rB topB botB =
      (∏ i : Fin n, (1 - b 0 * x i)) *
        gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k.succ) (b k.succ))
          (fun _ ↦ false) rB (topB ∘ Fin.succ) (botB ∘ Fin.succ) := by
  induction n generalizing botB with
  | zero =>
    simp only [gridPartitionFn_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    refine ite_congr (propext ⟨fun h ↦ congrArg (· ∘ Fin.succ) h, fun h ↦ funext fun k ↦ ?_⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    refine Fin.cases ?_ (fun j ↦ congrFun h j) k
    rw [htop, hbot]
  | succ n ih =>
    rw [gridPartitionFn_succ, gridPartitionFn_succ, Fin.prod_univ_castSucc, Finset.mul_sum]
    let e : ColState (m + 1) ≃ Bool × ColState m :=
      ⟨fun u ↦ (u 0, u ∘ Fin.succ), fun p ↦ Fin.cons p.1 p.2,
        fun u ↦ funext (Fin.cases rfl fun _ ↦ rfl), fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)⟩
    rw [Fintype.sum_equiv e _ (fun p ↦
        gridPartitionFn (fun i k ↦ vertexWeight (x i.castSucc) (y i.castSucc) (a k) (b k))
          (fun _ ↦ false) (rB ∘ Fin.castSucc) topB (Fin.cons p.1 p.2) *
        rowTransferOp (fun k ↦ vertexWeight (x (Fin.last n)) (y (Fin.last n)) (a k) (b k))
          false (rB (Fin.last n)) (Fin.cons p.1 p.2) botB)
      (fun u ↦ by
        have hu : Fin.cons (e u).1 (e u).2 = u := e.left_inv u
        simp only [hu]; rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : ∀ u : ColState m,
        gridPartitionFn (fun i k ↦ vertexWeight (x i.castSucc) (y i.castSucc) (a k) (b k))
          (fun _ ↦ false) (rB ∘ Fin.castSucc) topB (Fin.cons true u) = 0 := fun u ↦
      gridPartitionFn_left_false_eq_zero a b (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
        (rB ∘ Fin.castSucc) topB (Fin.cons true u) htop rfl
    simp_rw [htrue, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hih := ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) (rB ∘ Fin.castSucc) (Fin.cons false u) rfl
    change gridPartitionFn (fun i k ↦ vertexWeight ((x ∘ Fin.castSucc) i) ((y ∘ Fin.castSucc) i)
        (a k) (b k)) (fun _ ↦ false) (rB ∘ Fin.castSucc) topB (Fin.cons false u) * _ = _
    rw [hih, rowTransferOp_cons, Fintype.sum_bool, Fin.cons_zero, hbot,
      vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide), zero_mul, zero_add,
      vertexWeight_ffff]
    simp only [Function.comp_apply, show (Fin.cons false u : ColState (m + 1)) ∘ Fin.succ = u by
      funext k; simp]
    change _ = _ * (gridPartitionFn (fun i k ↦ vertexWeight (x i.castSucc) (y i.castSucc)
      (a k.succ) (b k.succ)) (fun _ ↦ false) (rB ∘ Fin.castSucc) (topB ∘ Fin.succ) u * _)
    ring

private theorem gridPartitionFn_peel_left_true {n m : ℕ}
    (a b : Fin (m + 1) → R) (x y : Fin n → R) (rB : Fin n → Bool) (topB botB : ColState (m + 1))
    (htop : topB 0 = true) (hbot : botB 0 = true) :
    gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k) (b k))
      (fun _ ↦ false) rB topB botB =
      (∏ i : Fin n, (1 + b 0 * y i)) *
        gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k.succ) (b k.succ))
          (fun _ ↦ false) rB (topB ∘ Fin.succ) (botB ∘ Fin.succ) := by
  induction n generalizing botB with
  | zero =>
    simp only [gridPartitionFn_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    refine ite_congr (propext ⟨fun h ↦ congrArg (· ∘ Fin.succ) h, fun h ↦ funext fun k ↦ ?_⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    refine Fin.cases ?_ (fun j ↦ congrFun h j) k
    rw [htop, hbot]
  | succ n ih =>
    rw [gridPartitionFn_succ, gridPartitionFn_succ, Fin.prod_univ_castSucc, Finset.mul_sum]
    let e : ColState (m + 1) ≃ Bool × ColState m :=
      ⟨fun u ↦ (u 0, u ∘ Fin.succ), fun p ↦ Fin.cons p.1 p.2,
        fun u ↦ funext (Fin.cases rfl fun _ ↦ rfl), fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)⟩
    rw [Fintype.sum_equiv e _ (fun p ↦
        gridPartitionFn (fun i k ↦ vertexWeight (x i.castSucc) (y i.castSucc) (a k) (b k))
          (fun _ ↦ false) (rB ∘ Fin.castSucc) topB (Fin.cons p.1 p.2) *
        rowTransferOp (fun k ↦ vertexWeight (x (Fin.last n)) (y (Fin.last n)) (a k) (b k))
          false (rB (Fin.last n)) (Fin.cons p.1 p.2) botB)
      (fun u ↦ by
        have hu : Fin.cons (e u).1 (e u).2 = u := e.left_inv u
        simp only [hu]; rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : ∀ u : ColState m,
        rowTransferOp (fun k ↦ vertexWeight (x (Fin.last n)) (y (Fin.last n)) (a k) (b k))
          false (rB (Fin.last n)) (Fin.cons false u) botB = 0 := fun u ↦ by
      rw [rowTransferOp_cons]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [Fin.cons_zero, hbot, vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by cases c <;> decide),
        zero_mul]
    simp_rw [hfalse, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hih := ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) (rB ∘ Fin.castSucc) (Fin.cons true u) rfl
    change gridPartitionFn (fun i k ↦ vertexWeight ((x ∘ Fin.castSucc) i) ((y ∘ Fin.castSucc) i)
        (a k) (b k)) (fun _ ↦ false) (rB ∘ Fin.castSucc) topB (Fin.cons true u) * _ = _
    rw [hih, rowTransferOp_cons, Fintype.sum_bool, Fin.cons_zero, hbot,
      vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide), zero_mul, zero_add,
      vertexWeight_fttf]
    simp only [Function.comp_apply, show (Fin.cons true u : ColState (m + 1)) ∘ Fin.succ = u by
      funext k; simp]
    change _ = _ * (gridPartitionFn (fun i k ↦ vertexWeight (x i.castSucc) (y i.castSucc)
      (a k.succ) (b k.succ)) (fun _ ↦ false) (rB ∘ Fin.castSucc) (topB ∘ Fin.succ) u * _)
    ring

private theorem gridPartitionFn_peel_right_false {n m : ℕ}
    (a b : Fin (m + 1) → R) (x y : Fin n → R) (lB : Fin n → Bool) (topB botB : ColState (m + 1))
    (htop : topB (Fin.last m) = false) (hbot : botB (Fin.last m) = false) :
    gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k) (b k))
      lB (fun _ ↦ false) topB botB =
      (∏ i : Fin n, (1 - b (Fin.last m) * x i)) *
        gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k.castSucc) (b k.castSucc))
          lB (fun _ ↦ false) (topB ∘ Fin.castSucc) (botB ∘ Fin.castSucc) := by
  induction n generalizing botB with
  | zero =>
    simp only [gridPartitionFn_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    refine ite_congr (propext ⟨fun h ↦ congrArg (· ∘ Fin.castSucc) h, fun h ↦ funext fun k ↦ ?_⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    refine Fin.lastCases ?_ (fun j ↦ congrFun h j) k
    rw [htop, hbot]
  | succ n ih =>
    rw [gridPartitionFn_succ, gridPartitionFn_succ, Fin.prod_univ_castSucc, Finset.mul_sum]
    let e : ColState (m + 1) ≃ Bool × ColState m :=
      ⟨fun u ↦ (u (Fin.last m), u ∘ Fin.castSucc), fun p ↦ Fin.snoc p.2 p.1,
        fun u ↦ funext (Fin.lastCases (by simp) fun _ ↦ by simp),
        fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun _ ↦ by simp)⟩
    rw [Fintype.sum_equiv e _ (fun p ↦
        gridPartitionFn (fun i k ↦ vertexWeight (x i.castSucc) (y i.castSucc) (a k) (b k))
          (lB ∘ Fin.castSucc) (fun _ ↦ false) topB (Fin.snoc p.2 p.1) *
        rowTransferOp (fun k ↦ vertexWeight (x (Fin.last n)) (y (Fin.last n)) (a k) (b k))
          (lB (Fin.last n)) false (Fin.snoc p.2 p.1) botB)
      (fun u ↦ by
        have hu : Fin.snoc (e u).2 (e u).1 = u := e.left_inv u
        simp only [hu]; rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : ∀ u : ColState m,
        rowTransferOp (fun k ↦ vertexWeight (x (Fin.last n)) (y (Fin.last n)) (a k) (b k))
          (lB (Fin.last n)) false (Fin.snoc u true) botB = 0 := fun u ↦ by
      rw [rowTransferOp_succ]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [Fin.snoc_last, hbot, vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by cases c <;> decide),
        mul_zero]
    simp_rw [htrue, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hih := ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) (lB ∘ Fin.castSucc)
      (Fin.snoc u false) (by simp)
    change gridPartitionFn (fun i k ↦ vertexWeight ((x ∘ Fin.castSucc) i) ((y ∘ Fin.castSucc) i)
        (a k) (b k)) (lB ∘ Fin.castSucc) (fun _ ↦ false) topB (Fin.snoc u false) * _ = _
    rw [hih, rowTransferOp_succ, Fintype.sum_bool, Fin.snoc_last, hbot,
      vertexWeight_eq_zero_of_ne_sum _ _ _ _ (by decide), mul_zero, zero_add,
      vertexWeight_ffff]
    simp only [Function.comp_apply, show (Fin.snoc u false : ColState (m + 1)) ∘ Fin.castSucc = u by
      funext k; simp]
    change _ = _ * (gridPartitionFn (fun i k ↦ vertexWeight (x i.castSucc) (y i.castSucc)
      (a k.castSucc) (b k.castSucc)) (lB ∘ Fin.castSucc) (fun _ ↦ false)
      (topB ∘ Fin.castSucc) u * _)
    ring

private theorem gridPartitionFn_congr_cols {n m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (wt₁ : Fin n → Fin m₁ → Bool → Bool → Bool → Bool → R)
    (wt₂ : Fin n → Fin m₂ → Bool → Bool → Bool → Bool → R)
    (lB rB : Fin n → Bool) (top₁ bot₁ : ColState m₁) (top₂ bot₂ : ColState m₂)
    (hwt : ∀ i k, wt₁ i k = wt₂ i (finCongr hm k))
    (htop : ∀ k, top₁ k = top₂ (finCongr hm k))
    (hbot : ∀ k, bot₁ k = bot₂ (finCongr hm k)) :
    gridPartitionFn wt₁ lB rB top₁ bot₁ = gridPartitionFn wt₂ lB rB top₂ bot₂ := by
  subst hm
  have h1 : wt₁ = wt₂ := funext fun i ↦ funext fun k ↦ hwt i k
  have h2 : top₁ = top₂ := funext htop
  have h3 : bot₁ = bot₂ := funext hbot
  rw [h1, h2, h3]

end GridPeeling

/-! ### 3. Tight finite-grid representation, normalizations, and single-path evaluation -/

section TightGridAndNorm

variable {K : Type*} [Field K]

private theorem finNormGridA_succ_left (a b : ℤ → K) {n N M : ℕ} (x y : Fin n → K)
    {μ lam : YoungDiagram} (hN : max (μ.colLen 0) (lam.colLen 0) ≤ N)
    (hy : ∀ i : Fin n, 1 + b (-(N : ℤ)) * y i ≠ 0) :
    finNormGridA a b x y (N + 1) M μ lam = finNormGridA a b x y N M μ lam := by
  have htop0 : windowState (N + 1) M 0 μ 0 = true := by
    rw [windowState_eq_true_iff]
    exact mem_alphaSet_of_le (by simp; omega)
  have hbot0 : windowState (N + 1) M 0 lam 0 = true := by
    rw [windowState_eq_true_iff]
    exact mem_alphaSet_of_le (by simp; omega)
  rw [finNormGridA_def, finNormGridA_def]
  have hcol : gridPartitionFn
      (fun i k ↦ vertexWeight (x i) (y i) (windowSeq (N + 1) M a k) (windowSeq (N + 1) M b k))
      (fun _ ↦ false) (fun _ ↦ false) (windowState (N + 1) M 0 μ) (windowState (N + 1) M 0 lam) =
      gridPartitionFn
        (fun i (k : Fin ((N + M) + 1)) ↦ vertexWeight (x i) (y i)
          (windowSeq (N + 1) M a (finCongr (by omega) k))
          (windowSeq (N + 1) M b (finCongr (by omega) k)))
        (fun _ ↦ false) (fun _ ↦ false)
        (fun k ↦ windowState (N + 1) M 0 μ (finCongr (by omega) k))
        (fun k ↦ windowState (N + 1) M 0 lam (finCongr (by omega) k)) :=
    gridPartitionFn_congr_cols (by omega) _ _ _ _ _ _ _ _
      (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
  rw [hcol, gridPartitionFn_peel_left_true _ _ _ _ _ _ _ (by simpa using htop0)
    (by simpa using hbot0)]
  have hsub : gridPartitionFn
      (fun i (k : Fin (N + M)) ↦ vertexWeight (x i) (y i)
        (windowSeq (N + 1) M a (finCongr (by omega) k.succ))
        (windowSeq (N + 1) M b (finCongr (by omega) k.succ)))
      (fun _ ↦ false) (fun _ ↦ false)
      ((fun k ↦ windowState (N + 1) M 0 μ (finCongr (by omega) k)) ∘ Fin.succ)
      ((fun k ↦ windowState (N + 1) M 0 lam (finCongr (by omega) k)) ∘ Fin.succ) =
      gridPartitionFn
        (fun i k ↦ vertexWeight (x i) (y i) (windowSeq N M a k) (windowSeq N M b k))
        (fun _ ↦ false) (fun _ ↦ false) (windowState N M 0 μ) (windowState N M 0 lam) := by
    refine gridPartitionFn_congr_cols rfl _ _ _ _ _ _ _ _ ?_ ?_ ?_
    · intro i k
      simp only [finCongr_refl, Equiv.refl_apply, windowSeq_apply, finCongr_apply, Fin.val_cast,
        Fin.val_succ]
      congr 2 <;> (congr 1; omega)
    · intro k
      rw [Bool.eq_iff_iff]; dsimp only [Function.comp_apply]
      rw [finCongr_refl, Equiv.refl_apply, windowState_eq_true_iff, windowState_eq_true_iff]
      have hidx : ((finCongr (by omega : N + M + 1 = N + 1 + M) k.succ : ℕ) : ℤ) -
          ((N + 1 : ℕ) : ℤ) + 1 = (k : ℤ) - (N : ℤ) + 1 := by
        simp only [finCongr_apply, Fin.val_cast, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      rw [hidx]
    · intro k
      rw [Bool.eq_iff_iff]; dsimp only [Function.comp_apply]
      rw [finCongr_refl, Equiv.refl_apply, windowState_eq_true_iff, windowState_eq_true_iff]
      have hidx : ((finCongr (by omega : N + M + 1 = N + 1 + M) k.succ : ℕ) : ℤ) -
          ((N + 1 : ℕ) : ℤ) + 1 = (k : ℤ) - (N : ℤ) + 1 := by
        simp only [finCongr_apply, Fin.val_cast, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      rw [hidx]
  rw [hsub]
  have hfac : ∀ i : Fin n,
      1 + windowSeq (N + 1) M b (finCongr (by omega) (0 : Fin (N + M + 1))) * y i =
      1 + b (-(N : ℤ)) * y i := fun i ↦ by
    simp only [windowSeq_apply, finCongr_apply, Fin.val_cast, Fin.val_zero, Nat.cast_zero,
      zero_sub]; congr 3; omega
  have hden : (∏ i : Fin n,
      (dualShiftedPowNat (y i) (dualSeq b) (N + 1) * dualShiftedPowNat (x i) b M)) =
      (∏ i : Fin n, (1 + b (-(N : ℤ)) * y i)) *
        ∏ i : Fin n, (dualShiftedPowNat (y i) (dualSeq b) N * dualShiftedPowNat (x i) b M) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [dualShiftedPowNat_succ, dualSeq_apply, neg_mul, sub_neg_eq_add]
    have : -((N : ℤ) + 1) + 1 = -(N : ℤ) := by ring
    rw [this]; ring
  simp_rw [hfac]
  rw [hden, mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hy i)]

private theorem finNormGridA_succ_right (a b : ℤ → K) {n N M : ℕ} (x y : Fin n → K)
    {μ lam : YoungDiagram} (hM : max (μ.rowLen 0) (lam.rowLen 0) ≤ M)
    (hx : ∀ i : Fin n, 1 - b ((M : ℤ) + 1) * x i ≠ 0) :
    finNormGridA a b x y N (M + 1) μ lam = finNormGridA a b x y N M μ lam := by
  have htopL : windowState N (M + 1) 0 μ (Fin.last (N + M)) = false := by
    rw [windowState_eq_false_iff]
    exact notMem_alphaSet_of_gt (by simp; omega)
  have hbotL : windowState N (M + 1) 0 lam (Fin.last (N + M)) = false := by
    rw [windowState_eq_false_iff]
    exact notMem_alphaSet_of_gt (by simp; omega)
  rw [finNormGridA_def, finNormGridA_def]
  have hpeel := gridPartitionFn_peel_right_false (windowSeq N (M + 1) a) (windowSeq N (M + 1) b)
    x y (fun _ ↦ false) (windowState N (M + 1) 0 μ) (windowState N (M + 1) 0 lam) htopL hbotL
  erw [hpeel]
  have hsub : gridPartitionFn
      (fun i (k : Fin (N + M)) ↦ vertexWeight (x i) (y i)
        (windowSeq N (M + 1) a k.castSucc) (windowSeq N (M + 1) b k.castSucc))
      (fun _ ↦ false) (fun _ ↦ false)
      (windowState N (M + 1) 0 μ ∘ Fin.castSucc) (windowState N (M + 1) 0 lam ∘ Fin.castSucc) =
      gridPartitionFn
        (fun i k ↦ vertexWeight (x i) (y i) (windowSeq N M a k) (windowSeq N M b k))
        (fun _ ↦ false) (fun _ ↦ false) (windowState N M 0 μ) (windowState N M 0 lam) := by
    refine gridPartitionFn_congr_cols rfl _ _ _ _ _ _ _ _ ?_ ?_ ?_
    · intro i k; simp [windowSeq_apply]
    · intro k; rw [Bool.eq_iff_iff]; dsimp [Function.comp_apply]
      rw [windowState_eq_true_iff, windowState_eq_true_iff]; simp
    · intro k; rw [Bool.eq_iff_iff]; dsimp [Function.comp_apply]
      rw [windowState_eq_true_iff, windowState_eq_true_iff]; simp
  erw [hsub]
  have hfac : ∀ i : Fin n,
      1 - windowSeq N (M + 1) b (Fin.last (N + M)) * x i = 1 - b ((M : ℤ) + 1) * x i := fun i ↦ by
    simp only [windowSeq_apply, Fin.val_last, Nat.cast_add]; congr 3; ring
  have hden : (∏ i : Fin n,
      (dualShiftedPowNat (y i) (dualSeq b) N * dualShiftedPowNat (x i) b (M + 1))) =
      (∏ i : Fin n, (1 - b ((M : ℤ) + 1) * x i)) *
        ∏ i : Fin n, (dualShiftedPowNat (y i) (dualSeq b) N * dualShiftedPowNat (x i) b M) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [dualShiftedPowNat_succ]; ring
  rw [show (∏ i : Fin n, (1 - windowSeq N (M + 1) b (Fin.last (N.add M)) * x i)) =
      ∏ i : Fin n, (1 - b ((M : ℤ) + 1) * x i) from Finset.prod_congr rfl fun i _ ↦ hfac i]
  rw [hden, mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i)]

/-- **Tight finite-grid representation of `ffSchur`**: `ffSchur a b x y μ lam` equals
`finNormGridA a b x y N M μ lam` for any `N ≥ max (μ.colLen 0) (lam.colLen 0)` and
`M ≥ max (μ.rowLen 0) (lam.rowLen 0)`. -/
theorem ffSchur_eq_finNormGrid_tight (a b : ℤ → K) {n N M : ℕ} (x y : Fin n → K)
    {μ lam : YoungDiagram}
    (hN : max (μ.colLen 0) (lam.colLen 0) ≤ N) (hM : max (μ.rowLen 0) (lam.rowLen 0) ≤ M)
    (hy : ∀ (i : Fin n) (k : ℕ), k < max N (windowNegBound 0 μ lam) →
      1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (k : ℕ), k < max M (windowPosBound 0 μ lam) →
      1 - b ((k : ℤ) + 1) * x i ≠ 0) :
    ffSchur a b x y μ lam = finNormGridA a b x y N M μ lam := by
  set N₁ := max N (windowNegBound 0 μ lam)
  set M₁ := max M (windowPosBound 0 μ lam)
  have h1 := ffSchur_eq_finNormGrid a b x y (N := N₁) (M := M₁)
    (le_max_right _ _) (le_max_right _ _) hy hx
  have hleft : ∀ d : ℕ, N + d ≤ N₁ →
      finNormGridA a b x y (N + d) M₁ μ lam = finNormGridA a b x y N M₁ μ lam := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hle
      rw [← Nat.add_assoc, finNormGridA_succ_left a b x y (by omega)
        (fun i ↦ hy i (N + d) (by omega)), ih (by omega)]
  have hright : ∀ d : ℕ, M + d ≤ M₁ →
      finNormGridA a b x y N (M + d) μ lam = finNormGridA a b x y N M μ lam := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hle
      rw [← Nat.add_assoc, finNormGridA_succ_right a b x y (by omega)
        (fun i ↦ hx i (M + d) (by omega)), ih (by omega)]
  rw [h1, show N₁ = N + (N₁ - N) by omega, hleft (N₁ - N) (by omega),
    show M₁ = M + (M₁ - M) by omega, hright (M₁ - M) (by omega)]

/-- Column normalization ratio $c(q) = \prod_{i=1}^n \frac{1 + b_q y_i}{1 - b_q x_i}$. -/
def colRatio {n : ℕ} (b : ℤ → K) (x y : Fin n → K) (q : ℤ) : K :=
  ∏ i : Fin n, (1 + b q * y i) / (1 - b q * x i)

theorem colRatio_def {n : ℕ} (b : ℤ → K) (x y : Fin n → K) (q : ℤ) :
    colRatio b x y q = ∏ i : Fin n, (1 + b q * y i) / (1 - b q * x i) := by rfl

theorem colRatio_shiftSeq {n : ℕ} (b : ℤ → K) (x y : Fin n → K) (s q : ℤ) :
    colRatio (shiftSeq s b) x y q = colRatio b x y (q + s) := by
  simp only [colRatio_def, shiftSeq_apply]

theorem colRatio_ne_zero {n : ℕ} (b : ℤ → K) (x y : Fin n → K) (q : ℤ)
    (hy : ∀ i : Fin n, 1 + b q * y i ≠ 0) (hx : ∀ i : Fin n, 1 - b q * x i ≠ 0) :
    colRatio b x y q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (hy i) (hx i)

/-- The $d$-row LGV normalization factor
$\prod_{j=0}^{d-1} c(-j) = \prod_{i=1}^n \prod_{j=1}^d \frac{1 + b_{-j+1} y_i}{1 - b_{-j+1} x_i}$
(correcting the inverted fraction in lines 1778, 1805, 1809 of `ffschur.tex`). -/
def normFactor {n : ℕ} (b : ℤ → K) (x y : Fin n → K) (d : ℕ) : K :=
  ∏ j : Fin d, colRatio b x y (-(j : ℤ))

theorem normFactor_def {n : ℕ} (b : ℤ → K) (x y : Fin n → K) (d : ℕ) :
    normFactor b x y d = ∏ j : Fin d, colRatio b x y (-(j : ℤ)) := by rfl

theorem normFactor_eq_double_prod {n : ℕ} (b : ℤ → K) (x y : Fin n → K) (d : ℕ) :
    normFactor b x y d =
      ∏ i : Fin n, ∏ j : Fin d, (1 + b (-(j : ℤ)) * y i) / (1 - b (-(j : ℤ)) * x i) := by
  rw [normFactor_def, Finset.prod_comm]; rfl

@[simp] theorem normFactor_zero {n : ℕ} (b : ℤ → K) (x y : Fin n → K) :
    normFactor b x y 0 = 1 := by simp [normFactor]

@[simp] theorem normFactor_one {n : ℕ} (b : ℤ → K) (x y : Fin n → K) :
    normFactor b x y 1 = colRatio b x y 0 := by simp [normFactor]

theorem normFactor_ne_zero {n : ℕ} (b : ℤ → K) (x y : Fin n → K) (d : ℕ)
    (hy : ∀ (i : Fin n) (j : Fin d), 1 + b (-(j : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (j : Fin d), 1 - b (-(j : ℤ)) * x i ≠ 0) :
    normFactor b x y d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ colRatio_ne_zero b x y _ (fun i ↦ hy i j) (fun i ↦ hx i j)

/-- The $d$-row LGV-normalized free fermionic Schur function
$\widetilde{s}^{(d)}_{\lambda/\mu; a, b}(x/y) = \mathrm{normFactor}(b, x, y, d) \cdot
s_{\lambda/\mu; a, b}(x/y)$ (Section 5.1, eq. 1778, corrected ratio). -/
noncomputable def normFFSchur (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (d : ℕ)
    (μ lam : YoungDiagram) : K :=
  normFactor b x y d * ffSchur a b x y μ lam

theorem normFFSchur_def (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (d : ℕ) (μ lam : YoungDiagram) :
    normFFSchur a b x y d μ lam = normFactor b x y d * ffSchur a b x y μ lam := by rfl

/-- The unitriangular Macdonald 9th-variation free fermionic skew Schur function
$s_{\lambda/\mu; a, b}(x/y) / s_{\mu/\mu; a, b}(x/y)$, which agrees with unnormalized
$s_{\lambda; a, b}(x/y)$ on straight shapes $\mu = \emptyset$. -/
noncomputable def unitNormFFSchur (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (μ lam : YoungDiagram) : K :=
  ffSchur a b x y μ lam / ffSchur a b x y μ μ

theorem unitNormFFSchur_def (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (μ lam : YoungDiagram) :
    unitNormFFSchur a b x y μ lam = ffSchur a b x y μ lam / ffSchur a b x y μ μ := by rfl

/-- On straight shapes $\mu = \emptyset$, `unitNormFFSchur` equals unnormalized `ffSchur`. -/
theorem unitNormFFSchur_bot (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (lam : YoungDiagram)
    (hy : ∀ i : Fin n, 1 + b 0 * y i ≠ 0) (hx : ∀ i : Fin n, 1 - b 1 * x i ≠ 0) :
    unitNormFFSchur a b x y ⊥ lam = ffSchur a b x y ⊥ lam := by
  rw [unitNormFFSchur_def, ffSchur_bot_bot a b x y hy hx, div_one]

/-- Relation between `normFFSchur` and the LGV-normalized grid partition function on `[-d + 1, M]`.
-/
private theorem normFFSchur_eq_lgv_grid (a b : ℤ → K) {n d M : ℕ} (x y : Fin n → K)
    {μ lam : YoungDiagram}
    (hd : max (μ.colLen 0) (lam.colLen 0) ≤ d) (hM : max (μ.rowLen 0) (lam.rowLen 0) ≤ M)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    normFFSchur a b x y d μ lam =
      gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (windowSeq d M a k) (windowSeq d M b k))
        (fun _ ↦ false) (fun _ ↦ false) (windowState d M 0 μ) (windowState d M 0 lam) /
        (∏ i : Fin n, ∏ k : Fin (d + M), (1 - windowSeq d M b k * x i)) := by
  rw [normFFSchur_def, ffSchur_eq_finNormGrid_tight a b x y hd hM
      (fun i k _ ↦ hy i _) (fun i k _ ↦ hx i _),
    finNormGridA_def, normFactor_eq_double_prod]
  have hsplit : ∀ i : Fin n,
      (∏ k : Fin (d + M), (1 - windowSeq d M b k * x i)) =
        (∏ j : Fin d, (1 - b (-(j : ℤ)) * x i)) * dualShiftedPowNat (x i) b M := fun i ↦ by
    rw [Fin.prod_univ_add, dualShiftedPowNat_def, ← Fin.prod_univ_eq_prod_range]
    congr 1
    · refine Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_
      simp only [Fin.revPerm_apply, windowSeq_apply, Fin.val_castAdd, Fin.val_rev]
      congr 3; omega
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [windowSeq_apply, Fin.val_natAdd]; congr 3; omega
  have hdy : ∀ i : Fin n,
      dualShiftedPowNat (y i) (dualSeq b) d = ∏ j : Fin d, (1 + b (-(j : ℤ)) * y i) := fun i ↦ by
    rw [dualShiftedPowNat_dualSeq, ← Fin.prod_univ_eq_prod_range]
  simp_rw [hsplit, hdy, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have h1 : (∏ i : Fin n, ∏ j : Fin d, (1 + b (-(j : ℤ)) * y i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hy i _
  have h2 : (∏ i : Fin n, ∏ j : Fin d, (1 - b (-(j : ℤ)) * x i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx i _
  have h3 : (∏ i : Fin n, dualShiftedPowNat (x i) b M) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      rw [dualShiftedPowNat_def]
      exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hx i _
  field_simp

/-- Single-path LGV partition function evaluation: a single path from column `j₁` to column `j₂`
in `[-d + 1, M]` vanishes when `j₂ < j₁` and equals the shifted single-row `normFFSchur` when
`j₁ ≤ j₂`. -/
private theorem onePath_top_bot_eq_shifted_row (a b : ℤ → K) {n d M : ℕ} (x y : Fin n → K)
    (j₁ j₂ : Fin (d + M))
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (windowSeq d M a k) (windowSeq d M b k))
        (fun _ ↦ false) (fun _ ↦ false) (fun c ↦ decide (c = j₁)) (fun c ↦ decide (c = j₂)) /
        (∏ i : Fin n, ∏ k : Fin (d + M), (1 - windowSeq d M b k * x i)) =
      let s : ℤ := (j₁ : ℤ) - (d : ℤ) + 1
      let r : ℤ := (j₂ : ℤ) - (j₁ : ℤ)
      if 0 ≤ r then
        colRatio b x y s * ffSchur (shiftSeq s a) (shiftSeq s b) x y ⊥ (rowDiagram r.toNat)
      else 0 := by
  dsimp only
  have hpeelL : ∀ (m : ℕ) (a' b' : Fin m → K) (p q : Fin m),
      gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a' k) (b' k))
          (fun _ ↦ false) (fun _ ↦ false) (fun c ↦ decide (c = p)) (fun c ↦ decide (c = q)) =
        if hpq : p.1 ≤ q.1 then
          (∏ i : Fin n, ∏ k : Fin m with k.1 < p.1, (1 - b' k * x i)) *
            (∏ i : Fin n, ∏ k : Fin m with q.1 < k.1, (1 - b' k * x i)) *
            gridPartitionFn
              (fun i (k : Fin (1 + (q.1 - p.1))) ↦
                vertexWeight (x i) (y i) (a' ⟨p.1 + k.1, by omega⟩) (b' ⟨p.1 + k.1, by omega⟩))
              (fun _ ↦ false) (fun _ ↦ false)
              (fun k ↦ decide (k.1 = 0)) (fun k ↦ decide (k.1 = q.1 - p.1))
        else 0 := by
    intro m
    induction m with
    | zero => intro _ _ p; exact Fin.elim0 p
    | succ m ih =>
      intro a' b' p q
      rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p', rfl⟩
      · refine Fin.lastCases ?_ (fun q' ↦ ?_) q
        · simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte, Nat.not_lt_zero, Finset.filter_false,
            Finset.prod_empty, Finset.prod_const_one, one_mul, Fin.val_last,
            show ∀ k : Fin (m + 1), ¬ m < k.1 from fun k ↦ by omega, Nat.sub_zero]
          refine gridPartitionFn_congr_cols (R := K) (Nat.add_comm m 1) _ _ _ _ _ _ _ _ ?_ ?_ ?_
          · intro i k; congr 2 <;> (ext; simp)
          · intro k; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Fin.ext_iff, Fin.val_zero,
              finCongr_apply, Fin.val_cast]
          · intro k; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Fin.ext_iff, Fin.val_last,
              finCongr_apply, Fin.val_cast]
        · have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) q'.isLt
          let z0 : Fin m := ⟨0, hm0⟩
          rw [gridPartitionFn_peel_right_false _ _ _ _ _ _ _
              (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
          have hsub := ih (a' ∘ Fin.castSucc) (b' ∘ Fin.castSucc) z0 q'
          have hcomp1 : (fun c : Fin (m + 1) ↦ decide (c = 0)) ∘ Fin.castSucc =
              fun c : Fin m ↦ decide (c = z0) := by
            funext c; rw [Bool.eq_iff_iff]; simp only [Function.comp_apply, decide_eq_true_eq,
              Fin.ext_iff, Fin.val_castSucc, Fin.val_zero]; rfl
          have hcomp2 : (fun c : Fin (m + 1) ↦ decide (c = q'.castSucc)) ∘ Fin.castSucc =
              fun c : Fin m ↦ decide (c = q') := funext fun c ↦ by simp [Fin.ext_iff]
          rw [hcomp1, hcomp2] at *
          simp only [Function.comp_apply] at hsub
          rw [hsub]
          simp only [z0, Fin.val_zero, Nat.zero_le, ↓reduceDIte, Nat.not_lt_zero,
            Finset.filter_false, Finset.prod_empty, Finset.prod_const_one, one_mul,
            Fin.val_castSucc, Nat.sub_zero]
          have hgt : ∀ i : Fin n,
              (1 - b' (Fin.last m) * x i) *
                (∏ k : Fin m with q'.1 < k.1, (1 - b' k.castSucc * x i)) =
              ∏ k : Fin (m + 1) with q'.1 < k.1, (1 - b' k * x i) := fun i ↦ by
            rw [show (Finset.univ.filter fun k : Fin (m + 1) ↦ q'.1 < k.1) =
                insert (Fin.last m) ((Finset.univ.filter fun k : Fin m ↦ q'.1 < k.1).image
                  Fin.castSucc) by
                ext k; refine Fin.lastCases ?_ ?_ k
                · simp [q'.isLt]
                · intro r; simp [Fin.castSucc_ne_last],
              Finset.prod_insert (by simp [Fin.castSucc_ne_last]),
              Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective m h)]
          rw [← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ ↦ hgt i]
          rfl
      · rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨q', rfl⟩
        · rw [dite_eq_right (by simp)]
          exact gridPartitionFn_left_false_eq_zero a' b' x y (fun _ ↦ false) _ _
            (by simp [Fin.ext_iff]) (by simp)
        · rw [gridPartitionFn_peel_left_false _ _ _ _ _ _ _
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
          have hcomp1 : (fun c : Fin (m + 1) ↦ decide (c = p'.succ)) ∘ Fin.succ =
              fun c : Fin m ↦ decide (c = p') := funext fun c ↦ by simp [Fin.ext_iff]
          have hcomp2 : (fun c : Fin (m + 1) ↦ decide (c = q'.succ)) ∘ Fin.succ =
              fun c : Fin m ↦ decide (c = q') := funext fun c ↦ by simp [Fin.ext_iff]
          rw [hcomp1, hcomp2]
          have hsub := ih (a' ∘ Fin.succ) (b' ∘ Fin.succ) p' q'
          simp only [Function.comp_apply] at hsub
          rw [hsub]
          by_cases hpq : p'.1 ≤ q'.1
          · rw [dite_eq_left hpq, dite_eq_left (by simp; omega)]
            have hlt : ∀ i : Fin n,
                (1 - b' 0 * x i) * (∏ k : Fin m with k.1 < p'.1, (1 - b' k.succ * x i)) =
                ∏ k : Fin (m + 1) with k.1 < p'.succ.1, (1 - b' k * x i) := fun i ↦ by
              rw [show (Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 < p'.succ.1) =
                  insert 0 ((Finset.univ.filter fun k : Fin m ↦ k.1 < p'.1).image Fin.succ) by
                  ext k; refine Fin.cases ?_ ?_ k
                  · simp
                  · intro r; simp [Fin.succ_ne_zero],
                Finset.prod_insert (by simp [Fin.succ_ne_zero]),
                Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective m h)]
            have hgt : ∀ i : Fin n,
                (∏ k : Fin m with q'.1 < k.1, (1 - b' k.succ * x i)) =
                ∏ k : Fin (m + 1) with q'.succ.1 < k.1, (1 - b' k * x i) := fun i ↦ by
              rw [show (Finset.univ.filter fun k : Fin (m + 1) ↦ q'.succ.1 < k.1) =
                  (Finset.univ.filter fun k : Fin m ↦ q'.1 < k.1).image Fin.succ by
                  ext k; refine Fin.cases ?_ ?_ k
                  · simp
                  · intro r; simp,
                Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective m h)]
            rw [← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib]
            simp_rw [hlt, hgt]
            congr 1
            refine gridPartitionFn_congr_cols (by simp) _ _ _ _ _ _ _ _ ?_ ?_ ?_
            · intro i k; congr 2 <;> (ext; simp; omega)
            · intro k; simp
            · intro k; simp
          · rw [dite_eq_right hpq, dite_eq_right (by simp; omega), mul_zero]
  rw [hpeelL (d + M) (windowSeq d M a) (windowSeq d M b) j₁ j₂]
  by_cases hle : (0 : ℤ) ≤ (j₂ : ℤ) - (j₁ : ℤ)
  · have hpq : j₁.1 ≤ j₂.1 := by omega
    rw [dite_eq_left hpq, ite_eq_left hle]
    set s : ℤ := (j₁ : ℤ) - (d : ℤ) + 1 with hs_def
    set r : ℕ := ((j₂ : ℤ) - (j₁ : ℤ)).toNat
    have hr : r = j₂.1 - j₁.1 := by omega
    have hnorm := normFFSchur_eq_lgv_grid (shiftSeq s a) (shiftSeq s b) (d := 1) (M := r) x y
      (μ := ⊥) (lam := rowDiagram r)
      (by simp [colLen_rowDiagram]; split_ifs <;> omega)
      (by simp [rowLen_rowDiagram])
      (fun i q ↦ by rw [shiftSeq_apply]; exact hy i _)
      (fun i q ↦ by rw [shiftSeq_apply]; exact hx i _)
    rw [normFFSchur_def, normFactor_one, colRatio_shiftSeq, zero_add] at hnorm
    rw [hnorm]
    have hgrid_eq : gridPartitionFn
        (fun i (k : Fin (1 + (j₂.1 - j₁.1))) ↦
          vertexWeight (x i) (y i) (windowSeq d M a ⟨j₁.1 + k.1, by omega⟩)
            (windowSeq d M b ⟨j₁.1 + k.1, by omega⟩))
        (fun _ ↦ false) (fun _ ↦ false)
        (fun k ↦ decide (k.1 = 0)) (fun k ↦ decide (k.1 = j₂.1 - j₁.1)) =
        gridPartitionFn
          (fun i k ↦ vertexWeight (x i) (y i) (windowSeq 1 r (shiftSeq s a) k)
            (windowSeq 1 r (shiftSeq s b) k))
          (fun _ ↦ false) (fun _ ↦ false)
          (windowState 1 r 0 ⊥) (windowState 1 r 0 (rowDiagram r)) := by
      refine gridPartitionFn_congr_cols (by omega) _ _ _ _ _ _ _ _ ?_ ?_ ?_
      · intro i k
        simp only [windowSeq_apply, shiftSeq_apply, finCongr_apply, Fin.val_cast, Nat.cast_one,
          Nat.cast_add, hs_def]
        congr 2 <;> ring
      · intro k
        rw [Bool.eq_iff_iff, windowState_eq_true_iff, alphaSet_bot, Set.mem_ofPred_eq,
          decide_eq_true_eq]
        simp only [finCongr_apply, Fin.val_cast, Nat.cast_one]; omega
      · intro k
        rw [Bool.eq_iff_iff, windowState_eq_true_iff, mem_alphaSet_iff, decide_eq_true_eq]
        simp only [finCongr_apply, Fin.val_cast, Nat.cast_one, add_zero]
        constructor
        · intro hk; refine ⟨0, ?_⟩; simp [rowLen_rowDiagram, hk, hr]
        · rintro ⟨t, ht⟩
          rw [rowLen_rowDiagram] at ht
          split_ifs at ht with ht0
          · omega
          · omega
    rw [hgrid_eq]
    have hden_split : (∏ i : Fin n, ∏ k : Fin (d + M), (1 - windowSeq d M b k * x i)) =
        (∏ i : Fin n, ∏ k : Fin (d + M) with k.1 < j₁.1, (1 - windowSeq d M b k * x i)) *
        (∏ i : Fin n, ∏ k : Fin (d + M) with j₂.1 < k.1, (1 - windowSeq d M b k * x i)) *
        (∏ i : Fin n, ∏ k : Fin (1 + r), (1 - windowSeq 1 r (shiftSeq s b) k * x i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hmid : (∏ k : Fin (1 + r), (1 - windowSeq 1 r (shiftSeq s b) k * x i)) =
          ∏ k : Fin (d + M) with j₁.1 ≤ k.1 ∧ k.1 ≤ j₂.1, (1 - windowSeq d M b k * x i) := by
        refine Finset.prod_bij (fun k _ ↦ ⟨j₁.1 + k.1, by omega⟩)
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by simp at h; omega))
          (fun k hk ↦ by
            have hk' := (Finset.mem_filter.mp hk).2
            exact ⟨⟨k.1 - j₁.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun k _ ↦ by
            simp only [windowSeq_apply, shiftSeq_apply]
            congr 3; omega)
      rw [hmid, ← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega),
        ← Finset.prod_union (by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
          omega)]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    rw [hden_split]
    have hne1 : (∏ i : Fin n, ∏ k : Fin (d + M) with k.1 < j₁.1,
        (1 - windowSeq d M b k * x i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
        rw [windowSeq_apply]; exact hx i _
    have hne2 : (∏ i : Fin n, ∏ k : Fin (d + M) with j₂.1 < k.1,
        (1 - windowSeq d M b k * x i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
        rw [windowSeq_apply]; exact hx i _
    rw [mul_div_mul_left _ _ (mul_ne_zero hne1 hne2)]
  · rw [dite_eq_right (by omega), ite_eq_right hle, zero_div]

end TightGridAndNorm

/-! ### 4. Theorem 5.6(1): Jacobi–Trudi Formula -/

section JacobiTrudi

variable {K : Type*} [Field K]

/-- **Theorem 5.6(1) (Jacobi–Trudi formula, LGV-normalized form)** (Section 5.1, eq. 1786):
for any $d \ge \max(\ell(\mu), \ell(\lambda))$,
$$\widetilde{s}^{(d)}_{\lambda/\mu; a, b}(x/y) =
  \det\left(\tau^{\mu_j - j} \widetilde{s}^{(1)}_{(\lambda_i - \mu_j - i + j); a, b}(x/y)
  \right)_{0 \le i, j < d},$$
with entries vanishing when $\lambda_i - \mu_j - i + j < 0$. -/
theorem jacobi_trudi (a b : ℤ → K) {n d : ℕ} (x y : Fin n → K) (μ lam : YoungDiagram)
    (hd : max (μ.colLen 0) (lam.colLen 0) ≤ d)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    normFFSchur a b x y d μ lam =
      (Matrix.of fun i j : Fin d ↦
        let s : ℤ := (μ.rowLen j.1 : ℤ) - (j.1 : ℤ)
        let r : ℤ := (lam.rowLen i.1 : ℤ) - (μ.rowLen j.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
        if 0 ≤ r then
          normFFSchur (shiftSeq s a) (shiftSeq s b) x y 1 ⊥ (rowDiagram r.toNat)
        else 0).det := by
  set M := max (μ.rowLen 0) (lam.rowLen 0)
  rw [normFFSchur_eq_lgv_grid a b x y hd le_rfl hy hx]
  let topCols : Fin d → Fin (d + M) := fun k ↦
    ⟨μ.rowLen (d - 1 - k.1) + k.1, by
      have := μ.rowLen_anti 0 (d - 1 - k.1) (Nat.zero_le _); omega⟩
  let botCols : Fin d → Fin (d + M) := fun k ↦
    ⟨lam.rowLen (d - 1 - k.1) + k.1, by
      have := lam.rowLen_anti 0 (d - 1 - k.1) (Nat.zero_le _); omega⟩
  have hTop : StrictMono topCols := fun i j hij ↦ by
    have := μ.rowLen_anti (d - 1 - j.1) (d - 1 - i.1) (by omega)
    exact Fin.mk_lt_mk.mpr (by omega)
  have hBot : StrictMono botCols := fun i j hij ↦ by
    have := lam.rowLen_anti (d - 1 - j.1) (d - 1 - i.1) (by omega)
    exact Fin.mk_lt_mk.mpr (by omega)
  have hstate : ∀ (ν : YoungDiagram) (hνd : ν.colLen 0 ≤ d) (hνM : ν.rowLen 0 ≤ M)
      (cols : Fin d → Fin (d + M))
      (hcols : ∀ k : Fin d, (cols k : ℕ) = ν.rowLen (d - 1 - k.1) + k.1),
      windowState d M 0 ν = fun j ↦ decide (∃ k : Fin d, cols k = j) := by
    intro ν hνd hνM cols hcols
    funext j
    rw [Bool.eq_iff_iff, windowState_eq_true_iff, mem_alphaSet_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨r, hr⟩
      have hrd : r < d := by
        by_contra hge
        rw [ν.rowLen_eq_zero_of_colLen_le (by omega)] at hr
        omega
      refine ⟨⟨d - 1 - r, by omega⟩, Fin.ext ?_⟩
      rw [hcols]; dsimp only
      rw [show d - 1 - (d - 1 - r) = r by omega]; omega
    · rintro ⟨k, rfl⟩
      refine ⟨d - 1 - k.1, ?_⟩
      rw [hcols]; omega
  rw [hstate μ (le_of_max_le_left hd) (le_max_left _ _) topCols (fun _ ↦ rfl),
    hstate lam (le_of_max_le_right hd) (le_max_right _ _) botCols (fun _ ↦ rfl)]
  let w : Fin n → Fin (d + M) → VertexWeights K :=
    fun i k ↦ ffWeights (x i) (y i) (windowSeq d M a k) (windowSeq d M b k)
  have hlgv := sv_lgv_top_bot_unnormalized w
    (fun i k ↦ by simp only [w, ffWeights_a1, windowSeq_apply]; exact hx i _)
    (fun i k ↦ ffWeights_isFreeFermionic _ _ _ _) hTop hBot
  have heval_eq : (fun i k ↦ vertexWeight (x i) (y i) (windowSeq d M a k) (windowSeq d M b k)) =
      (fun i k ↦ (w i k).eval) := by
    funext i k l t bt r; rw [vertexWeight_def]
  have ha1_eq : (∏ i : Fin n, ∏ k : Fin (d + M), (1 - windowSeq d M b k * x i)) =
      ∏ i : Fin n, ∏ k : Fin (d + M), (w i k).a1 := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    simp [w, ffWeights_a1]
  rw [heval_eq, ha1_eq, hlgv]
  let A : Matrix (Fin d) (Fin d) K := Matrix.of fun i j : Fin d ↦
    let s : ℤ := (μ.rowLen j.1 : ℤ) - (j.1 : ℤ)
    let r : ℤ := (lam.rowLen i.1 : ℤ) - (μ.rowLen j.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
    if 0 ≤ r then normFFSchur (shiftSeq s a) (shiftSeq s b) x y 1 ⊥ (rowDiagram r.toNat) else 0
  change _ = A.det
  rw [← Matrix.det_transpose A, ← Matrix.det_submatrix_equiv_self Fin.revPerm A.transpose]
  congr 1; ext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Fin.revPerm_apply,
    Fin.val_rev, A, normFFSchur_def, normFactor_one, colRatio_shiftSeq, zero_add]
  have h1 := onePath_top_bot_eq_shifted_row a b x y (topCols i) (botCols j) hy hx
  dsimp only at h1
  rw [← heval_eq, ← ha1_eq, h1]
  have hs : ((topCols i : ℕ) : ℤ) - (d : ℤ) + 1 =
      (μ.rowLen (d - 1 - i.1) : ℤ) - ((d - 1 - i.1 : ℕ) : ℤ) := by
    simp only [topCols]; omega
  have hr : ((botCols j : ℕ) : ℤ) - ((topCols i : ℕ) : ℤ) =
      (lam.rowLen (d - 1 - j.1) : ℤ) - (μ.rowLen (d - 1 - i.1) : ℤ) -
        ((d - 1 - j.1 : ℕ) : ℤ) + ((d - 1 - i.1 : ℕ) : ℤ) := by
    simp only [topCols, botCols]; omega
  rw [hs, hr]
  simp only [Nat.sub_sub, Nat.add_comm 1]

/-- Diagonal evaluation of `ffSchur a b x y μ μ`:
$$s_{\mu/\mu; a, b}(x/y) = \frac{\prod_{j=0}^{d-1} c(\mu_j - j)}{\prod_{j=0}^{d-1} c(-j)}.$$ -/
theorem ffSchur_self_eq_prod_colRatio (a b : ℤ → K) {n d : ℕ} (x y : Fin n → K) (μ : YoungDiagram)
    (hd : μ.colLen 0 ≤ d)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    ffSchur a b x y μ μ =
      (∏ j : Fin d, colRatio b x y ((μ.rowLen j.1 : ℤ) - (j.1 : ℤ))) / normFactor b x y d := by
  have hjt := jacobi_trudi a b x y μ μ (by simpa using hd) hy hx
  rw [normFFSchur_def] at hjt
  let M : Matrix (Fin d) (Fin d) K := Matrix.of fun i j : Fin d ↦
    let s : ℤ := (μ.rowLen j.1 : ℤ) - (j.1 : ℤ)
    let r : ℤ := (μ.rowLen i.1 : ℤ) - (μ.rowLen j.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
    if 0 ≤ r then normFFSchur (shiftSeq s a) (shiftSeq s b) x y 1 ⊥ (rowDiagram r.toNat) else 0
  have htri : M.BlockTriangular id := by
    intro i j hij
    simp only [M, Matrix.of_apply]
    have hlt : (μ.rowLen i.1 : ℤ) - (μ.rowLen j.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ) < 0 := by
      have h1 : μ.rowLen i.1 ≤ μ.rowLen j.1 := μ.rowLen_anti j.1 i.1 (Fin.le_def.mp hij.le)
      have h2 : j.1 < i.1 := Fin.lt_def.mp hij
      omega
    exact ite_eq_right (not_le.mpr hlt)
  change _ = M.det at hjt
  rw [Matrix.det_of_isUpperTriangular htri] at hjt
  have hdiag : (∏ j : Fin d, M j j) =
      ∏ j : Fin d, colRatio b x y ((μ.rowLen j.1 : ℤ) - (j.1 : ℤ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [M, Matrix.of_apply]
    have hz : (μ.rowLen j.1 : ℤ) - (μ.rowLen j.1 : ℤ) - (j.1 : ℤ) + (j.1 : ℤ) = 0 := by ring
    rw [hz, ite_eq_left le_rfl, Int.toNat_zero, rowDiagram_zero, normFFSchur_def, normFactor_one,
      colRatio_shiftSeq, zero_add,
      ffSchur_bot_bot (shiftSeq _ a) (shiftSeq _ b) x y
        (fun i ↦ by rw [shiftSeq_apply]; exact hy i _)
        (fun i ↦ by rw [shiftSeq_apply]; exact hx i _),
      mul_one]
  rw [hdiag] at hjt
  rw [eq_div_iff (normFactor_ne_zero b x y d (fun i _ ↦ hy i _) (fun i _ ↦ hx i _)), mul_comm]
  exact hjt

theorem ffSchur_self_ne_zero (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (μ : YoungDiagram)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    ffSchur a b x y μ μ ≠ 0 := by
  rw [ffSchur_self_eq_prod_colRatio a b x y μ le_rfl hy hx]
  exact div_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      colRatio_ne_zero b x y _ (fun i ↦ hy i _) (fun i ↦ hx i _))
    (normFactor_ne_zero b x y _ (fun i _ ↦ hy i _) (fun i _ ↦ hx i _))

/-- **Theorem 5.6(1) (Jacobi–Trudi formula, unitriangular Macdonald 9th-variation form)**:
$$\frac{s_{\lambda/\mu; a, b}(x/y)}{s_{\mu/\mu; a, b}(x/y)} =
  \det\left(s_{(\lambda_i - \mu_j - i + j); \tau^{\mu_j - j} a, \tau^{\mu_j - j} b}(x/y)
  \right)_{0 \le i, j < d}.$$ -/
theorem jacobi_trudi_unitNorm (a b : ℤ → K) {n d : ℕ} (x y : Fin n → K) (μ lam : YoungDiagram)
    (hd : max (μ.colLen 0) (lam.colLen 0) ≤ d)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    unitNormFFSchur a b x y μ lam =
      (Matrix.of fun i j : Fin d ↦
        let s : ℤ := (μ.rowLen j.1 : ℤ) - (j.1 : ℤ)
        let r : ℤ := (lam.rowLen i.1 : ℤ) - (μ.rowLen j.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
        if 0 ≤ r then
          ffSchur (shiftSeq s a) (shiftSeq s b) x y ⊥ (rowDiagram r.toNat)
        else 0).det := by
  have hjt := jacobi_trudi a b x y μ lam hd hy hx
  have hself := ffSchur_self_eq_prod_colRatio a b x y μ (le_of_max_le_left hd) hy hx
  have hc_ne : (∏ j : Fin d, colRatio b x y ((μ.rowLen j.1 : ℤ) - (j.1 : ℤ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      colRatio_ne_zero b x y _ (fun i ↦ hy i _) (fun i ↦ hx i _)
  have hcol : (Matrix.of fun i j : Fin d ↦
      let s : ℤ := (μ.rowLen j.1 : ℤ) - (j.1 : ℤ)
      let r : ℤ := (lam.rowLen i.1 : ℤ) - (μ.rowLen j.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
      if 0 ≤ r then normFFSchur (shiftSeq s a) (shiftSeq s b) x y 1 ⊥ (rowDiagram r.toNat)
      else 0).det =
      (∏ j : Fin d, colRatio b x y ((μ.rowLen j.1 : ℤ) - (j.1 : ℤ))) *
      (Matrix.of fun i j : Fin d ↦
        let s : ℤ := (μ.rowLen j.1 : ℤ) - (j.1 : ℤ)
        let r : ℤ := (lam.rowLen i.1 : ℤ) - (μ.rowLen j.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
        if 0 ≤ r then ffSchur (shiftSeq s a) (shiftSeq s b) x y ⊥ (rowDiagram r.toNat)
        else 0).det := by
    rw [← Matrix.det_mul_row]
    congr 1; ext i j
    simp only [Matrix.of_apply, normFFSchur_def, normFactor_one, colRatio_shiftSeq, zero_add]
    split_ifs <;> ring
  rw [hcol, normFFSchur_def] at hjt
  rw [unitNormFFSchur_def, hself, div_div_eq_mul_div, mul_comm (ffSchur a b x y μ lam),
    hjt, mul_div_cancel_left₀ _ hc_ne]

/-- **Theorem 5.6(1) (Jacobi–Trudi formula for straight shapes $\mu = \emptyset$)**:
for straight shapes the normalization factors cancel completely, giving
$$s_{\lambda; a, b}(x/y) =
  \det\left(s_{(\lambda_i - i + j); \tau^{-j} a, \tau^{-j} b}(x/y)\right)_{0 \le i, j < d}.$$ -/
theorem jacobi_trudi_straight (a b : ℤ → K) {n d : ℕ} (x y : Fin n → K) (lam : YoungDiagram)
    (hd : lam.colLen 0 ≤ d)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    ffSchur a b x y ⊥ lam =
      (Matrix.of fun i j : Fin d ↦
        let r : ℤ := (lam.rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
        if 0 ≤ r then
          ffSchur (shiftSeq (-(j.1 : ℤ)) a) (shiftSeq (-(j.1 : ℤ)) b) x y ⊥ (rowDiagram r.toNat)
        else 0).det := by
  have h := jacobi_trudi_unitNorm a b x y ⊥ lam (by simpa using hd) hy hx
  rw [unitNormFFSchur_bot a b x y lam (fun i ↦ hy i 0) (fun i ↦ hx i 1)] at h
  simpa using h

end JacobiTrudi

/-! ### 5. Unitriangular $H$-matrix and Theorem 5.6(2): Nägelsbach–Kostka Formula -/

section NagelsbachKostka

variable {K : Type*} [Field K]

/-- The lower-unitriangular $(m + M) \times (m + M)$ matrix of shifted complete homogeneous
free fermionic Schur functions, indexed by $p, q \in \{0, \dots, m + M - 1\}$ corresponding to
lattice columns $-m + 1, \dots, M$. -/
noncomputable def hMat (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (m M : ℕ) :
    Matrix (Fin (m + M)) (Fin (m + M)) K :=
  Matrix.of fun p q ↦
    let s : ℤ := (q.1 : ℤ) - (m : ℤ) + 1
    if q.1 ≤ p.1 then ffSchur (shiftSeq s a) (shiftSeq s b) x y ⊥ (rowDiagram (p.1 - q.1))
    else 0

theorem hMat_eq_zero_of_lt (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (m M : ℕ)
    {p q : Fin (m + M)} (hpq : p.1 < q.1) : hMat a b x y m M p q = 0 := by
  simp only [hMat, Matrix.of_apply]; exact ite_eq_right (not_le.mpr hpq)

theorem hMat_diag (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (m M : ℕ)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) (p : Fin (m + M)) :
    hMat a b x y m M p p = 1 := by
  simp only [hMat, Matrix.of_apply, le_refl, ↓reduceIte, Nat.sub_self, rowDiagram_zero]
  exact ffSchur_bot_bot _ _ x y (fun i ↦ by rw [shiftSeq_apply]; exact hy i _)
    (fun i ↦ by rw [shiftSeq_apply]; exact hx i _)

theorem det_hMat (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (m M : ℕ)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    (hMat a b x y m M).det = 1 := by
  have htri : (hMat a b x y m M).transpose.BlockTriangular id :=
    fun i j hij ↦ hMat_eq_zero_of_lt a b x y m M hij
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
  simp [hMat_diag a b x y m M hy hx]

theorem unitNormFFSchur_eq_det_hMat_submatrix (a b : ℤ → K) {n m M : ℕ} (x y : Fin n → K)
    {μ lam : YoungDiagram} (hμm : μ.colLen 0 ≤ m) (hlam_m : lam.colLen 0 ≤ m)
    (hμM : μ.rowLen 0 ≤ M) (hlam_M : lam.rowLen 0 ≤ M)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    unitNormFFSchur a b x y μ lam =
      ((hMat a b x y m M).submatrix
        (lam.boxShufflePerm hlam_m hlam_M ∘ Fin.castAdd M)
        (μ.boxShufflePerm hμm hμM ∘ Fin.castAdd M)).det := by
  rw [jacobi_trudi_unitNorm a b x y μ lam (max_le hμm hlam_m) hy hx,
    ← Matrix.det_submatrix_equiv_self Fin.revPerm]
  congr 1; ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev, hMat,
    Function.comp_apply, YoungDiagram.boxShufflePerm_apply_val, YoungDiagram.boxShuffle_def,
    Fin.val_castAdd, i.isLt, j.isLt, ↓reduceIte]
  have hs : ((μ.rowLen (m - (j.1 + 1)) + j.1 : ℕ) : ℤ) - (m : ℤ) + 1 =
      (μ.rowLen (m - (j.1 + 1)) : ℤ) - ((m - (j.1 + 1) : ℕ) : ℤ) := by omega
  have hr : ((lam.rowLen (m - (i.1 + 1)) + i.1 : ℕ) : ℤ) -
      ((μ.rowLen (m - (j.1 + 1)) + j.1 : ℕ) : ℤ) =
      (lam.rowLen (m - (i.1 + 1)) : ℤ) - (μ.rowLen (m - (j.1 + 1)) : ℤ) -
        ((m - (i.1 + 1) : ℕ) : ℤ) + ((m - (j.1 + 1) : ℕ) : ℤ) := by omega
  rw [hs, ← hr]
  by_cases hle : μ.rowLen (m - (j.1 + 1)) + j.1 ≤ lam.rowLen (m - (i.1 + 1)) + i.1
  · rw [ite_eq_left (by omega), ite_eq_left hle]; congr 2; omega
  · rw [ite_eq_right (by omega), ite_eq_right hle]

private theorem inv_eq_zero_of_lt_of_lowerTriangular {N : ℕ} (A B : Matrix (Fin N) (Fin N) K)
    (hAB : A * B = 1) (hlo : ∀ i j : Fin N, i.1 < j.1 → A i j = 0) (hdiag : ∀ i : Fin N, A i i = 1)
    {i j : Fin N} (hij : i.1 < j.1) : B i j = 0 := by
  induction hi : i.1 using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    have h0 : (A * B) i j = 0 := by
      rw [hAB, Matrix.one_apply_ne (Fin.ne_of_lt (by omega : i < j))]
    rw [Matrix.mul_apply] at h0
    have hsum : ∑ t : Fin N, A i t * B t j = A i i * B i j := by
      refine Finset.sum_eq_single i (fun t _ hti ↦ ?_) (by simp)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hti) with hlt | hgt
      · rw [ih t.1 (by omega) (i := t) (by omega) rfl, mul_zero]
      · rw [hlo i t hgt, zero_mul]
    rw [hsum, hdiag i, one_mul] at h0; exact h0

private theorem card_colDiagram (r : ℕ) : (colDiagram r).card = r := by
  have heq : (colDiagram r).cells = (Finset.range r).image (fun i ↦ (i, 0)) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, mem_colDiagram, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    exact ⟨fun ⟨hi, hj⟩ ↦ ⟨i, hi, rfl, hj.symm⟩, fun ⟨_, hk, h1, h2⟩ ↦ ⟨h1 ▸ hk, h2.symm⟩⟩
  rw [YoungDiagram.card, heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_range]

private theorem sum_colLen_eq_card (μ : YoungDiagram) {M : ℕ} (hM : μ.rowLen 0 ≤ M) :
    ∑ j : Fin M, μ.colLen j.1 = μ.card := by
  have hpart : μ.cells = Finset.biUnion Finset.univ (fun j : Fin M ↦
      (Finset.range (μ.colLen j.1)).image (fun i ↦ (i, j.1))) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · intro h
      have hj : j < M := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp
        ((YoungDiagram.mem_cells _).mp h)) ((μ.rowLen_anti 0 i (Nat.zero_le _)).trans hM)
      exact ⟨⟨j, hj⟩, i, YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp h),
        rfl, rfl⟩
    · rintro ⟨_, _, hi', rfl, rfl⟩
      exact (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hi')
  rw [YoungDiagram.card, hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range]
  · intro j₁ _ j₂ _ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases Finset.mem_image.mp hc1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨_, _, h2⟩
    exact hne (Fin.ext (Prod.mk.inj h2).2.symm)

private theorem hMat_inv_apply (a b : ℤ → K) {n m M : ℕ} (x y : Fin n → K)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) (p q : Fin (m + M)) :
    (hMat a b x y m M)⁻¹ p q =
      if q.1 ≤ p.1 then
        (-1 : K) ^ (p.1 - q.1) *
          ffSchur (shiftSeq ((p.1 : ℤ) - (m : ℤ)) a) (shiftSeq ((p.1 : ℤ) - (m : ℤ)) b)
            x y ⊥ (colDiagram (p.1 - q.1))
      else 0 := by
  set H := hMat a b x y m M
  have hHdet : H.det = 1 := det_hMat a b x y m M hy hx
  have hHB : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H (by rw [hHdet]; exact isUnit_one)
  have hBlo : ∀ i j : Fin (m + M), i.1 < j.1 → H⁻¹ i j = 0 := fun i j hij ↦
    inv_eq_zero_of_lt_of_lowerTriangular H H⁻¹ hHB (fun _ _ ↦ hMat_eq_zero_of_lt a b x y m M)
      (hMat_diag a b x y m M hy hx) hij
  by_cases hqp : q.1 ≤ p.1
  · rw [ite_eq_left hqp]
    set r := p.1 - q.1
    set c : ℤ := (p.1 : ℤ) - (m : ℤ)
    let H' := hMat (shiftSeq c a) (shiftSeq c b) x y r 1
    let B' : Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
      Matrix.of fun u v ↦ H⁻¹ ⟨q.1 + u.1, by omega⟩ ⟨q.1 + v.1, by omega⟩
    have hH'eq : ∀ u v : Fin (r + 1),
        H' u v = H ⟨q.1 + u.1, by omega⟩ ⟨q.1 + v.1, by omega⟩ := fun u v ↦ by
      simp only [H', H, hMat, Matrix.of_apply, shiftSeq_shiftSeq]
      by_cases hvu : v.1 ≤ u.1
      · rw [ite_eq_left hvu, ite_eq_left (by omega)]
        have hs : (v.1 : ℤ) - (r : ℤ) + 1 + c = ((q.1 + v.1 : ℕ) : ℤ) - (m : ℤ) + 1 := by omega
        have hd : q.1 + u.1 - (q.1 + v.1) = u.1 - v.1 := by omega
        rw [hs, hd]
      · rw [ite_eq_right hvu, ite_eq_right (by omega)]
    have hH'B' : H' * B' = 1 := by
      ext u v
      rw [Matrix.mul_apply, Matrix.one_apply]
      let emb : Fin (r + 1) → Fin (m + M) := fun k ↦ ⟨q.1 + k.1, by omega⟩
      have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp [emb] at this; omega)
      have hsum : ∑ k : Fin (r + 1), H' u k * B' k v =
          ∑ t : Fin (m + M), H (emb u) t * H⁻¹ t (emb v) := by
        calc ∑ k : Fin (r + 1), H' u k * B' k v
            = ∑ k : Fin (r + 1), H (emb u) (emb k) * H⁻¹ (emb k) (emb v) :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hH'eq]; rfl
          _ = ∑ t ∈ Finset.univ.image emb, H (emb u) t * H⁻¹ t (emb v) :=
              (Finset.sum_image (f := fun t ↦ H (emb u) t * H⁻¹ t (emb v))
                fun _ _ _ _ h ↦ hemb_inj h).symm
          _ = ∑ t : Fin (m + M), H (emb u) t * H⁻¹ t (emb v) := by
              refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_
              have hnot : ¬ (q.1 ≤ t.1 ∧ t.1 ≤ p.1) := fun ⟨h1, h2⟩ ↦
                ht (Finset.mem_image.mpr ⟨⟨t.1 - q.1, by omega⟩, Finset.mem_univ _,
                  Fin.ext (by dsimp [emb]; omega)⟩)
              rcases lt_or_ge t.1 q.1 with hlt | hge
              · rw [hBlo t (emb v) (by dsimp [emb]; omega), mul_zero]
              · rw [show H (emb u) t = 0 from hMat_eq_zero_of_lt a b x y m M
                  (p := emb u) (q := t) (by dsimp [emb]; omega), zero_mul]
      rw [hsum, ← Matrix.mul_apply, hHB, Matrix.one_apply]
      simp [hemb_inj.eq_iff]
    have hy' : ∀ (i : Fin n) (q' : ℤ), 1 + shiftSeq c b q' * y i ≠ 0 :=
      fun i q' ↦ by rw [shiftSeq_apply]; exact hy i _
    have hx' : ∀ (i : Fin n) (q' : ℤ), 1 - shiftSeq c b q' * x i ≠ 0 :=
      fun i q' ↦ by rw [shiftSeq_apply]; exact hx i _
    let σ := (⊥ : YoungDiagram).boxShufflePerm (m := r) (n := 1) (by simp) (by simp)
    let τ := (colDiagram r).boxShufflePerm (m := r) (n := 1) (by simp [colLen_colDiagram])
      (by simp [rowLen_colDiagram]; split_ifs <;> omega)
    let e : Fin 1 ⊕ Fin r ≃ Fin (r + 1) := (Equiv.sumComm (Fin 1) (Fin r)).trans finSumFinEquiv
    have hcomp := Matrix.det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one
      H' B' hH'B' (det_hMat _ _ x y r 1 hy' hx') e σ τ
    have hlhs : (H'.submatrix (⇑τ ∘ ⇑e ∘ Sum.inr) (⇑σ ∘ ⇑e ∘ Sum.inr)).det =
        ffSchur (shiftSeq c a) (shiftSeq c b) x y ⊥ (colDiagram r) := by
      rw [← unitNormFFSchur_bot _ _ x y (colDiagram r) (fun i ↦ hy' i 0) (fun i ↦ hx' i 1),
        unitNormFFSchur_eq_det_hMat_submatrix _ _ x y (m := r) (M := 1)
          (by simp) (by simp [colLen_colDiagram]) (by simp)
          (by simp [rowLen_colDiagram]; split_ifs <;> omega) hy' hx']
      rfl
    have hσ0 : σ (e (Sum.inl 0)) = Fin.last r := Fin.ext (by
      simp [σ, e, YoungDiagram.boxShuffle_def])
    have hτ0 : τ (e (Sum.inl 0)) = 0 := Fin.ext (by
      simp [τ, e, YoungDiagram.boxShuffle_def, colLen_colDiagram])
    have hrhs : (B'.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det = H⁻¹ p q := by
      rw [Matrix.det_fin_one]
      simp only [Matrix.submatrix_apply, Function.comp_apply, hσ0, hτ0, B', Matrix.of_apply]
      have h1 : (⟨q.1 + (Fin.last r).1, by omega⟩ : Fin (m + M)) = p :=
        Fin.ext (by dsimp [r]; omega)
      have h2 : (⟨q.1 + (0 : Fin (r + 1)).1, by omega⟩ : Fin (m + M)) = q :=
        Fin.ext (by simp)
      rw [h1, h2]
    rw [hlhs, hrhs, YoungDiagram.sign_boxShufflePerm, YoungDiagram.sign_boxShufflePerm,
      card_colDiagram, show (⊥ : YoungDiagram).card = 0 from Finset.card_empty] at hcomp
    simp only [pow_zero, Units.val_one, Int.cast_one, one_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Int.cast_pow, Int.cast_neg] at hcomp
    rw [hcomp, ← mul_assoc, ← pow_add, show r + r = 2 * r by omega, pow_mul, neg_one_sq,
      one_pow, one_mul]
  · rw [ite_eq_right hqp]; exact hBlo p q (by omega)

/-- **Theorem 5.6(2) (Nägelsbach–Kostka / dual Jacobi–Trudi formula, unitriangular form)**
(Section 5.1, eq. 1790, correcting $\lambda_i - \mu_j \to \lambda'_i - \mu'_j$):
for any $M \ge \max(\lambda_0, \mu_0)$,
$$\frac{s_{\lambda/\mu; a, b}(x/y)}{s_{\mu/\mu; a, b}(x/y)} =
  \det\left(s_{(1^{\lambda'_i - \mu'_j - i + j}); \tau^{-\mu'_j + j} a,
    \tau^{-\mu'_j + j} b}(x/y)\right)_{0 \le i, j < M}.$$ -/
theorem nagelsbach_kostka_unitNorm (a b : ℤ → K) {n M : ℕ} (x y : Fin n → K)
    (μ lam : YoungDiagram) (hM : max (μ.rowLen 0) (lam.rowLen 0) ≤ M)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    unitNormFFSchur a b x y μ lam =
      (Matrix.of fun i j : Fin M ↦
        let u : ℤ := -(μ.colLen j.1 : ℤ) + (j.1 : ℤ)
        let r : ℤ := (lam.colLen i.1 : ℤ) - (μ.colLen j.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
        if 0 ≤ r then
          ffSchur (shiftSeq u a) (shiftSeq u b) x y ⊥ (colDiagram r.toNat)
        else 0).det := by
  set m := max (μ.colLen 0) (lam.colLen 0)
  have hμm : μ.colLen 0 ≤ m := le_max_left _ _
  have hlam_m : lam.colLen 0 ≤ m := le_max_right _ _
  have hμM : μ.rowLen 0 ≤ M := le_of_max_le_left hM
  have hlam_M : lam.rowLen 0 ≤ M := le_of_max_le_right hM
  set H := hMat a b x y m M
  have hHdet : H.det = 1 := det_hMat a b x y m M hy hx
  have hHB : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H (by rw [hHdet]; exact isUnit_one)
  let σ := μ.boxShufflePerm hμm hμM
  let τ := lam.boxShufflePerm hlam_m hlam_M
  let e : Fin M ⊕ Fin m ≃ Fin (m + M) := (Equiv.sumComm (Fin M) (Fin m)).trans finSumFinEquiv
  rw [unitNormFFSchur_eq_det_hMat_submatrix a b x y hμm hlam_m hμM hlam_M hy hx]
  have hcomp := Matrix.det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one
    H H⁻¹ hHB hHdet e σ τ
  change (H.submatrix (⇑τ ∘ ⇑e ∘ Sum.inr) (⇑σ ∘ ⇑e ∘ Sum.inr)).det = _
  rw [hcomp, ← Matrix.det_transpose]
  let A : Matrix (Fin M) (Fin M) K := Matrix.of fun i j : Fin M ↦
    let u : ℤ := -(μ.colLen j.1 : ℤ) + (j.1 : ℤ)
    let r : ℤ := (lam.colLen i.1 : ℤ) - (μ.colLen j.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
    if 0 ≤ r then ffSchur (shiftSeq u a) (shiftSeq u b) x y ⊥ (colDiagram r.toNat) else 0
  let rSign : Fin M → K := fun i ↦ (-1 : K) ^ (lam.colLen i.1 + i.1)
  let cSign : Fin M → K := fun j ↦ (-1 : K) ^ (μ.colLen j.1 + j.1)
  have hmat : (H⁻¹.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).transpose =
      Matrix.of fun i j : Fin M ↦ rSign i * (cSign j * A i j) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Function.comp_apply,
      Matrix.of_apply, A, rSign, cSign, H]
    rw [hMat_inv_apply a b x y hy hx]
    have hp : (σ (e (Sum.inl j)) : ℕ) = m + j.1 - μ.colLen j.1 := by
      simp [σ, e, YoungDiagram.boxShuffle_def]
    have hq : (τ (e (Sum.inl i)) : ℕ) = m + i.1 - lam.colLen i.1 := by
      simp [τ, e, YoungDiagram.boxShuffle_def]
    have hμle : μ.colLen j.1 ≤ m := (μ.colLen_anti 0 j.1 (Nat.zero_le _)).trans hμm
    have hlamle : lam.colLen i.1 ≤ m := (lam.colLen_anti 0 i.1 (Nat.zero_le _)).trans hlam_m
    rw [hp, hq]
    by_cases hle : m + i.1 - lam.colLen i.1 ≤ m + j.1 - μ.colLen j.1
    · rw [ite_eq_left hle, ite_eq_left (by omega)]
      have hu : ((m + j.1 - μ.colLen j.1 : ℕ) : ℤ) - (m : ℤ) =
          -(μ.colLen j.1 : ℤ) + (j.1 : ℤ) := by omega
      have hr : (m + j.1 - μ.colLen j.1) - (m + i.1 - lam.colLen i.1) =
          ((lam.colLen i.1 : ℤ) - (μ.colLen j.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)).toNat := by omega
      have hsign : (-1 : K) ^ ((m + j.1 - μ.colLen j.1) - (m + i.1 - lam.colLen i.1)) =
          (-1 : K) ^ (lam.colLen i.1 + i.1) * (-1 : K) ^ (μ.colLen j.1 + j.1) := by
        rw [← pow_add,
          show (lam.colLen i.1 + i.1) + (μ.colLen j.1 + j.1) =
            ((m + j.1 - μ.colLen j.1) - (m + i.1 - lam.colLen i.1)) +
              2 * (μ.colLen j.1 + i.1) by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      rw [hu, hsign, hr, mul_assoc]
    · rw [ite_eq_right hle, ite_eq_right (by omega), mul_zero, mul_zero]
  rw [hmat, show (Matrix.of fun i j : Fin M ↦ rSign i * (cSign j * A i j)) =
      Matrix.of fun i j ↦ rSign i * (Matrix.of fun i j ↦ cSign j * A i j) i j from rfl,
    Matrix.det_mul_column, Matrix.det_mul_row]
  have hprod : (∏ i : Fin M, rSign i) * (∏ j : Fin M, cSign j) =
      (-1 : K) ^ lam.card * (-1 : K) ^ μ.card := by
    simp only [rSign, cSign, Finset.prod_pow_eq_pow_sum, ← pow_add, Finset.sum_add_distrib,
      sum_colLen_eq_card lam hlam_M, sum_colLen_eq_card μ hμM]
    rw [show lam.card + ∑ i : Fin M, i.1 + (μ.card + ∑ j : Fin M, j.1) =
        (lam.card + μ.card) + 2 * ∑ i : Fin M, i.1 by ring,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_add]
  rw [YoungDiagram.sign_boxShufflePerm, YoungDiagram.sign_boxShufflePerm]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  calc (-1 : K) ^ μ.card * (-1 : K) ^ lam.card *
        ((∏ i : Fin M, rSign i) * ((∏ j : Fin M, cSign j) * A.det))
      = ((-1 : K) ^ μ.card * (-1 : K) ^ lam.card) *
          (((∏ i : Fin M, rSign i) * (∏ j : Fin M, cSign j)) * A.det) := by ring
    _ = ((-1 : K) ^ μ.card * (-1 : K) ^ μ.card) *
          (((-1 : K) ^ lam.card * (-1 : K) ^ lam.card) * A.det) := by rw [hprod]; ring
    _ = A.det := by
          rw [← pow_add, ← pow_add, show μ.card + μ.card = 2 * μ.card by omega,
            show lam.card + lam.card = 2 * lam.card by omega, pow_mul, pow_mul, neg_one_sq,
            one_pow, one_pow, one_mul, one_mul]

/-- **Theorem 5.6(2) (Nägelsbach–Kostka formula for straight shapes $\mu = \emptyset$)**:
$$s_{\lambda; a, b}(x/y) =
  \det\left(s_{(1^{\lambda'_i - i + j}); \tau^j a, \tau^j b}(x/y)\right)_{0 \le i, j < M}.$$ -/
theorem nagelsbach_kostka_straight (a b : ℤ → K) {n M : ℕ} (x y : Fin n → K) (lam : YoungDiagram)
    (hM : lam.rowLen 0 ≤ M)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    ffSchur a b x y ⊥ lam =
      (Matrix.of fun i j : Fin M ↦
        let r : ℤ := (lam.colLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
        if 0 ≤ r then
          ffSchur (shiftSeq (j.1 : ℤ) a) (shiftSeq (j.1 : ℤ) b) x y ⊥ (colDiagram r.toNat)
        else 0).det := by
  have h := nagelsbach_kostka_unitNorm a b x y ⊥ lam (by simpa using hM) hy hx
  rw [unitNormFFSchur_bot a b x y lam (fun i ↦ hy i 0) (fun i ↦ hx i 1)] at h
  simpa using h

/-- **Theorem 5.6(2) (Nägelsbach–Kostka formula in LGV-normalized form)**:
$$\widetilde{s}^{(d)}_{\lambda/\mu; a, b}(x/y) =
  \left(\prod_{k=0}^{d-1} c(\mu_k - k)\right) \cdot
  \det\left(s_{(1^{\lambda'_i - \mu'_j - i + j}); \tau^{-\mu'_j + j} a,
    \tau^{-\mu'_j + j} b}(x/y)\right)_{0 \le i, j < M}.$$ -/
theorem nagelsbach_kostka_norm (a b : ℤ → K) {n d M : ℕ} (x y : Fin n → K) (μ lam : YoungDiagram)
    (hd : μ.colLen 0 ≤ d) (hM : max (μ.rowLen 0) (lam.rowLen 0) ≤ M)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    normFFSchur a b x y d μ lam =
      (∏ k : Fin d, colRatio b x y ((μ.rowLen k.1 : ℤ) - (k.1 : ℤ))) *
        (Matrix.of fun i j : Fin M ↦
          let u : ℤ := -(μ.colLen j.1 : ℤ) + (j.1 : ℤ)
          let r : ℤ := (lam.colLen i.1 : ℤ) - (μ.colLen j.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
          if 0 ≤ r then
            ffSchur (shiftSeq u a) (shiftSeq u b) x y ⊥ (colDiagram r.toNat)
          else 0).det := by
  rw [← nagelsbach_kostka_unitNorm a b x y μ lam hM hy hx, unitNormFFSchur_def,
    ffSchur_self_eq_prod_colRatio a b x y μ hd hy hx, normFFSchur_def]
  have hnf : normFactor b x y d ≠ 0 :=
    normFactor_ne_zero b x y d (fun i _ ↦ hy i _) (fun i _ ↦ hx i _)
  have hc : (∏ k : Fin d, colRatio b x y ((μ.rowLen k.1 : ℤ) - (k.1 : ℤ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ colRatio_ne_zero b x y _ (fun i ↦ hy i _) (fun i ↦ hx i _)
  field_simp

end NagelsbachKostka

end Papers.arxiv_2301_12110
