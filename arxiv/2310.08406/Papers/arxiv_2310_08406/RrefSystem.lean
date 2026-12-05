module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.RowEchelon
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Linear System Equivalence and Left Multiplier Matrices for RREF

This module formalizes the free-parameter solution equivalence (`lemma:RREF-y`,
`lemma:RREF-y-delta`), the augmented matrix `augMatrix` and RREF target matrices (`rrefMatrix`,
`rrefCompatMatrix`), and the invertible left row-operation multiplier `rrefLeftMult` with inverse
`rrefLeftInv` for Proposition $P(N)$ of `arXiv:2310.08406v1`.

## Main declarations

- `IsRrefSolution`, `isRrefSolution_iff`, `marginal_system_iff_isRrefSolution`
- `augMatrix`, `rrefMatrix`, `rrefCompatMatrix`
- `rrefLeftMult`, `rrefLeftInv`, `rrefLeftMult_mul_inv`, `rrefLeftInv_mul_mult`

## Source correspondence

- `Appendix/appendix_main.tex`: Lemma `\label{lemma:RREF-y}` (L164--178), Lemma
  `\label{lemma:RREF-y-delta}` (L1452--1466), Proposition $P(N)$ and displays `\label{matrix:rref}`
  and `\label{matrix:rref-delta-x}` (L2287--2575, L2912--3042).

## Formalization Notes

None for this module; matrix row-equivalence and the inductive step $P(N - 1) \to P(N)$ are
proved in `RrefEquivalence.lean`.
-/

namespace Papers.arxiv_2310_08406

public section

section LinearSystemEquiv

/-- Free-parameter solution formulas (`lemma:RREF-y` when `qx = px`, `lemma:RREF-y-delta` in
general) for $z(b, y) = P(Z = 1 \mid X = b, Y = y)$ over $Y : \mathrm{Fin}(N + 1)$. -/
def IsRrefSolution (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ)
    (pT11 : ℝ) (pE : Fin (N + 1) → ℝ) (z : Bool → Fin (N + 1) → ℝ) : Prop :=
  z false 0 =
      (qx / (1 - qx)) * ∑ n : Fin N, (py n.succ / py 0) * z true n.succ +
        (pE 0 * py 0 - pT11 * qx) / ((1 - qx) * py 0) ∧
    z true 0 = pT11 / py 0 - ∑ n : Fin N, (py n.succ / py 0) * z true n.succ ∧
    ∀ n : Fin N, z false n.succ = pE n.succ / (1 - qx) - (qx / (1 - qx)) * z true n.succ

/-- Definitional characterization of `IsRrefSolution`. -/
lemma isRrefSolution_iff (N : ℕ) (qx : ℝ) (py : Fin (N + 1) → ℝ)
    (pT11 : ℝ) (pE : Fin (N + 1) → ℝ) (z : Bool → Fin (N + 1) → ℝ) :
    IsRrefSolution N qx py pT11 pE z ↔
      z false 0 =
          (qx / (1 - qx)) * ∑ n : Fin N, (py n.succ / py 0) * z true n.succ +
            (pE 0 * py 0 - pT11 * qx) / ((1 - qx) * py 0) ∧
        z true 0 = pT11 / py 0 - ∑ n : Fin N, (py n.succ / py 0) * z true n.succ ∧
        ∀ n : Fin N, z false n.succ = pE n.succ / (1 - qx) - (qx / (1 - qx)) * z true n.succ :=
  .rfl

/-- Equivalence between the marginalization system (`lemma:RREF-y` / `lemma:RREF-y-delta`) and
its RREF solution in terms of the free parameters $z(1, n)$ ($n \in \{1, \dots, N\}$). -/
theorem marginal_system_iff_isRrefSolution {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ}
    (hq1 : 1 - qx ≠ 0) (hpy0 : py 0 ≠ 0)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (N + 1), py i * pE i)
    (z : Bool → Fin (N + 1) → ℝ) :
    ((∑ i : Fin (N + 1), py i * z false i = pT10) ∧
      (∑ i : Fin (N + 1), py i * z true i = pT11) ∧
      (∀ i : Fin (N + 1), qx * z true i + (1 - qx) * z false i = pE i)) ↔
      IsRrefSolution N qx py pT11 pE z := by
  rw [isRrefSolution_iff]
  constructor
  · rintro ⟨_, hT1, hE⟩
    have hE0 := hE 0
    have hsum1 : py 0 * z true 0 + ∑ n : Fin N, py n.succ * z true n.succ = pT11 := by
      simpa [Fin.sum_univ_succ] using hT1
    have hz10 : z true 0 = pT11 / py 0 - ∑ n : Fin N, (py n.succ / py 0) * z true n.succ := by
      have hdiv : z true 0 + ∑ n : Fin N, (py n.succ / py 0) * z true n.succ = pT11 / py 0 := by
        have h' : (py 0 * z true 0 + ∑ n : Fin N, py n.succ * z true n.succ) / py 0 = pT11 / py 0 :=
          congrArg (· / py 0) hsum1
        rwa [add_div, mul_div_cancel_left₀ _ hpy0, Finset.sum_div,
          Finset.sum_congr rfl (fun n _ ↦ mul_div_right_comm _ _ _)] at h'
      linarith
    have hz00 : z false 0 =
        (qx / (1 - qx)) * ∑ n : Fin N, (py n.succ / py 0) * z true n.succ +
          (pE 0 * py 0 - pT11 * qx) / ((1 - qx) * py 0) := by
      have he0' : (1 - qx) * z false 0 = pE 0 - qx * z true 0 := by linarith
      rw [hz10] at he0'
      have hdiv := congrArg (· / (1 - qx)) he0'
      rw [mul_div_cancel_left₀ _ hq1] at hdiv
      rw [hdiv]
      field_simp [hq1, hpy0]
      ring
    have hz0n : ∀ n : Fin N,
        z false n.succ = pE n.succ / (1 - qx) - (qx / (1 - qx)) * z true n.succ := by
      intro n
      have hen := hE n.succ
      have he' : (1 - qx) * z false n.succ = pE n.succ - qx * z true n.succ := by linarith
      have hdiv := congrArg (· / (1 - qx)) he'
      rw [mul_div_cancel_left₀ _ hq1] at hdiv
      rw [hdiv]
      field_simp [hq1]
    exact ⟨hz00, hz10, hz0n⟩
  · rintro ⟨hz00, hz10, hz0n⟩
    have hE0 : qx * z true 0 + (1 - qx) * z false 0 = pE 0 := by
      rw [hz10, hz00]
      field_simp [hq1, hpy0]
      ring
    have hEn : ∀ n : Fin N, qx * z true n.succ + (1 - qx) * z false n.succ = pE n.succ := by
      intro n
      rw [hz0n n]
      field_simp [hq1]
      ring
    have hE : ∀ i : Fin (N + 1), qx * z true i + (1 - qx) * z false i = pE i :=
      Fin.cases hE0 hEn
    have hT1 : ∑ i : Fin (N + 1), py i * z true i = pT11 := by
      rw [Fin.sum_univ_succ, hz10, mul_sub, mul_div_cancel₀ _ hpy0, Finset.mul_sum]
      have hsimp : ∑ n : Fin N, py 0 * ((py n.succ / py 0) * z true n.succ) =
          ∑ n : Fin N, py n.succ * z true n.succ := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        field_simp [hpy0]
      rw [hsimp]
      ring
    have hT0 : ∑ i : Fin (N + 1), py i * z false i = pT10 := by
      have hweighted : qx * (∑ i : Fin (N + 1), py i * z true i) +
          (1 - qx) * (∑ i : Fin (N + 1), py i * z false i) =
          ∑ i : Fin (N + 1), py i * pE i := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := hE i
        calc qx * (py i * z true i) + (1 - qx) * (py i * z false i)
            = py i * (qx * z true i + (1 - qx) * z false i) := by ring
          _ = py i * pE i := by rw [hi]
      rw [hT1] at hweighted
      have hmul : (1 - qx) * (∑ i : Fin (N + 1), py i * z false i) = (1 - qx) * pT10 := by
        linarith
      exact mul_left_cancel₀ hq1 hmul
    exact ⟨hT0, hT1, hE⟩

end LinearSystemEquiv

section MatrixDefs

/-- Augmented matrix $A \mid b$ of size $(n + 4) \times (2n + 5)$ for $Y \in \{0, \dots, n + 1\}$
(so $N = n + 1 \ge 1$) in Proposition $P(N)$. -/
def augMatrix (n : ℕ) (qx : ℝ) (py : Fin (n + 2) → ℝ) (pT10 pT11 : ℝ)
    (pE : Fin (n + 2) → ℝ) : Matrix (Fin (n + 4)) (Fin (2 * n + 5)) ℝ :=
  Matrix.of fun r c ↦
    if r.val = 0 then
      if c.val = 2 * n + 4 then pT10
      else if c.val % 2 = 0 then
        if hidx : c.val / 2 < n + 2 then py ⟨c.val / 2, hidx⟩ else 0
      else 0
    else if r.val = 1 then
      if c.val = 2 * n + 4 then pT11
      else if c.val % 2 = 1 then
        if hidx : c.val / 2 < n + 2 then py ⟨c.val / 2, hidx⟩ else 0
      else 0
    else
      let k := r.val - 2
      if c.val = 2 * n + 4 then
        if hk : k < n + 2 then pE ⟨k, hk⟩ else 0
      else if c.val = 2 * k then 1 - qx
      else if c.val = 2 * k + 1 then qx
      else 0

/-- Intermediate RREF matrix before applying marginal compatibility to simplify row `n + 2` and
zero row `n + 3`. -/
noncomputable def rrefMatrix (n : ℕ) (qx : ℝ) (py : Fin (n + 2) → ℝ) (pT10 pT11 : ℝ)
    (pE : Fin (n + 2) → ℝ) : Matrix (Fin (n + 4)) (Fin (2 * n + 5)) ℝ :=
  Matrix.of fun r c ↦
    if r.val = 0 then
      if c.val = 0 then 1
      else if c.val = 2 * n + 4 then (pE 0 * py 0 - pT11 * qx) / ((1 - qx) * py 0)
      else if c.val % 2 = 1 then
        if hidx : c.val / 2 < n + 2 then
          if c.val / 2 = 0 then 0 else -((qx * py ⟨c.val / 2, hidx⟩) / ((1 - qx) * py 0))
        else 0
      else 0
    else if r.val = 1 then
      if c.val = 1 then 1
      else if c.val = 2 * n + 4 then pT11 / py 0
      else if c.val % 2 = 1 then
        if hidx : c.val / 2 < n + 2 then
          if c.val / 2 = 0 then 0 else py ⟨c.val / 2, hidx⟩ / py 0
        else 0
      else 0
    else if r.val < n + 2 then
      let k := r.val - 1
      if c.val = 2 * k then 1
      else if c.val = 2 * k + 1 then qx / (1 - qx)
      else if c.val = 2 * n + 4 then
        if hk : k < n + 2 then pE ⟨k, hk⟩ / (1 - qx) else 0
      else 0
    else if r.val = n + 2 then
      let k := n + 1
      if c.val = 2 * k then 1
      else if c.val = 2 * k + 1 then qx / (1 - qx)
      else if c.val = 2 * n + 4 then
        (pT10 * (1 - qx) + pT11 * qx -
          ∑ i : Fin (n + 1), pE i.castSucc * py i.castSucc) /
          (py ⟨n + 1, by omega⟩ * (1 - qx))
      else 0
    else
      if c.val = 2 * n + 4 then
        (∑ i : Fin (n + 2), pE i * py i - pT10 * (1 - qx) - pT11 * qx) /
          py ⟨n + 1, by omega⟩
      else 0

/-- Final reduced row echelon form `matrix:rref` (`matrix:rref-delta-x`) after substituting the
marginal compatibility identity $p^T_{11} q_x + p^T_{10}(1 - q_x) = \sum_i p_{y_i} p^E_{1i}$. -/
noncomputable def rrefCompatMatrix (n : ℕ) (qx : ℝ) (py : Fin (n + 2) → ℝ)
    (pT11 : ℝ) (pE : Fin (n + 2) → ℝ) : Matrix (Fin (n + 4)) (Fin (2 * n + 5)) ℝ :=
  Matrix.of fun r c ↦
    if r.val = 0 then
      if c.val = 0 then 1
      else if c.val = 2 * n + 4 then (pE 0 * py 0 - pT11 * qx) / ((1 - qx) * py 0)
      else if c.val % 2 = 1 then
        if hidx : c.val / 2 < n + 2 then
          if c.val / 2 = 0 then 0 else -((qx * py ⟨c.val / 2, hidx⟩) / ((1 - qx) * py 0))
        else 0
      else 0
    else if r.val = 1 then
      if c.val = 1 then 1
      else if c.val = 2 * n + 4 then pT11 / py 0
      else if c.val % 2 = 1 then
        if hidx : c.val / 2 < n + 2 then
          if c.val / 2 = 0 then 0 else py ⟨c.val / 2, hidx⟩ / py 0
        else 0
      else 0
    else if r.val < n + 3 then
      let k := r.val - 1
      if c.val = 2 * k then 1
      else if c.val = 2 * k + 1 then qx / (1 - qx)
      else if c.val = 2 * n + 4 then
        if hk : k < n + 2 then pE ⟨k, hk⟩ / (1 - qx) else 0
      else 0
    else 0

/-- Explicit left row-reduction multiplier `U` satisfying `U * augMatrix = rrefMatrix`. -/
noncomputable def rrefLeftMult (n : ℕ) (qx : ℝ) (py : Fin (n + 2) → ℝ) :
    Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ :=
  Matrix.of fun r s ↦
    if r.val = 0 then
      if s.val = 1 then -(qx / ((1 - qx) * py 0))
      else if s.val = 2 then 1 / (1 - qx)
      else 0
    else if r.val = 1 then
      if s.val = 1 then 1 / py 0 else 0
    else if r.val < n + 2 then
      if s.val = r.val + 1 then 1 / (1 - qx) else 0
    else if r.val = n + 2 then
      if s.val = 0 then 1 / py ⟨n + 1, by omega⟩
      else if s.val = 1 then qx / (py ⟨n + 1, by omega⟩ * (1 - qx))
      else if hs : 2 ≤ s.val ∧ s.val < n + 3 then
        -(py ⟨s.val - 2, by omega⟩ / (py ⟨n + 1, by omega⟩ * (1 - qx)))
      else 0
    else
      if s.val = 0 then -((1 - qx) / py ⟨n + 1, by omega⟩)
      else if s.val = 1 then -(qx / py ⟨n + 1, by omega⟩)
      else if hs : 2 ≤ s.val ∧ s.val < n + 4 then
        py ⟨s.val - 2, by omega⟩ / py ⟨n + 1, by omega⟩
      else 0

/-- Explicit right-inverse matrix `U⁻¹` to `rrefLeftMult`. -/
noncomputable def rrefLeftInv (n : ℕ) (qx : ℝ) (py : Fin (n + 2) → ℝ) :
    Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ :=
  Matrix.of fun r s ↦
    if r.val = 0 then
      if s.val = 0 then py 0
      else if hs : 2 ≤ s.val ∧ s.val < n + 3 then py ⟨s.val - 1, by omega⟩
      else 0
    else if r.val = 1 then
      if s.val = 1 then py 0 else 0
    else if r.val = 2 then
      if s.val = 0 then 1 - qx
      else if s.val = 1 then qx
      else 0
    else if r.val < n + 3 then
      if s.val = r.val - 1 then 1 - qx else 0
    else
      if s.val = n + 2 then 1 - qx
      else if s.val = n + 3 then 1
      else 0

/-- Entry formula for `rrefLeftMult` at row `0`. -/
lemma rrefLeftMult_r0 {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ}
    {r s : Fin (n + 4)} (hr : r.val = 0) :
    rrefLeftMult n qx py r s =
      if s.val = 1 then -(qx / ((1 - qx) * py 0))
      else if s.val = 2 then 1 / (1 - qx) else 0 := by
  dsimp [rrefLeftMult]; split_ifs <;> rfl

/-- Entry formula for `rrefLeftMult` at row `1`. -/
lemma rrefLeftMult_r1 {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ}
    {r s : Fin (n + 4)} (hr : r.val = 1) :
    rrefLeftMult n qx py r s = if s.val = 1 then 1 / py 0 else 0 := by
  dsimp [rrefLeftMult]; split_ifs <;> first | rfl | omega

/-- Entry formula for `rrefLeftMult` at middle rows `2 ≤ r < n + 2`. -/
lemma rrefLeftMult_rmid {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ}
    {r s : Fin (n + 4)} (hr2 : 2 ≤ r.val) (hrn : r.val < n + 2) :
    rrefLeftMult n qx py r s = if s.val = r.val + 1 then 1 / (1 - qx) else 0 := by
  dsimp [rrefLeftMult]; split_ifs <;> first | rfl | omega

/-- Entry formula for `rrefLeftMult` at row `n + 2`. -/
lemma rrefLeftMult_rn2 {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ}
    {r s : Fin (n + 4)} (hr : r.val = n + 2) :
    rrefLeftMult n qx py r s =
      if s.val = 0 then 1 / py ⟨n + 1, by omega⟩
      else if s.val = 1 then qx / (py ⟨n + 1, by omega⟩ * (1 - qx))
      else if hs : 2 ≤ s.val ∧ s.val < n + 3 then
        -(py ⟨s.val - 2, by omega⟩ / (py ⟨n + 1, by omega⟩ * (1 - qx)))
      else 0 := by
  dsimp [rrefLeftMult]; split_ifs <;> first | rfl | omega

/-- Entry formula for `rrefLeftMult` at row `n + 3`. -/
lemma rrefLeftMult_rn3 {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ}
    {r s : Fin (n + 4)} (hr : r.val = n + 3) :
    rrefLeftMult n qx py r s =
      if s.val = 0 then -((1 - qx) / py ⟨n + 1, by omega⟩)
      else if s.val = 1 then -(qx / py ⟨n + 1, by omega⟩)
      else if hs : 2 ≤ s.val ∧ s.val < n + 4 then
        py ⟨s.val - 2, by omega⟩ / py ⟨n + 1, by omega⟩
      else 0 := by
  dsimp [rrefLeftMult]; split_ifs <;> first | rfl | omega

/-- Row-wise entry formulas for `rrefLeftInv`. -/
lemma rrefLeftInv_apply {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ}
    (k s : Fin (n + 4)) :
    (k.val = 0 → rrefLeftInv n qx py k s =
      if s.val = 0 then py 0
      else if hs : 2 ≤ s.val ∧ s.val < n + 3 then py ⟨s.val - 1, by omega⟩ else 0) ∧
    (k.val = 1 → rrefLeftInv n qx py k s = if s.val = 1 then py 0 else 0) ∧
    (k.val = 2 → rrefLeftInv n qx py k s =
      if s.val = 0 then 1 - qx else if s.val = 1 then qx else 0) ∧
    (3 ≤ k.val → k.val < n + 3 → rrefLeftInv n qx py k s =
      if s.val = k.val - 1 then 1 - qx else 0) ∧
    (k.val = n + 3 → rrefLeftInv n qx py k s =
      if s.val = n + 2 then 1 - qx else if s.val = n + 3 then 1 else 0) := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun hk1 hk2 ↦ ?_, fun hk ↦ ?_⟩ <;>
    · dsimp [rrefLeftInv]; split_ifs <;> first | rfl | omega

/-- Entry formula for `augMatrix` at row `0`. -/
lemma augMatrix_r0 {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (n + 2) → ℝ} {r : Fin (n + 4)} (hr : r.val = 0)
    {c : Fin (2 * n + 5)} :
    augMatrix n qx py pT10 pT11 pE r c =
      if c.val = 2 * n + 4 then pT10
      else if c.val % 2 = 0 then
        if hidx : c.val / 2 < n + 2 then py ⟨c.val / 2, hidx⟩ else 0
      else 0 := by
  dsimp [augMatrix]; simp [hr]

/-- Entry formula for `augMatrix` at row `1`. -/
lemma augMatrix_r1 {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (n + 2) → ℝ} {r : Fin (n + 4)} (hr : r.val = 1)
    {c : Fin (2 * n + 5)} :
    augMatrix n qx py pT10 pT11 pE r c =
      if c.val = 2 * n + 4 then pT11
      else if c.val % 2 = 1 then
        if hidx : c.val / 2 < n + 2 then py ⟨c.val / 2, hidx⟩ else 0
      else 0 := by
  dsimp [augMatrix]; simp [hr]

/-- Entry formula for `augMatrix` at rows `k ≥ 2`. -/
lemma augMatrix_rge2 {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (n + 2) → ℝ} {k : Fin (n + 4)} (hk2 : 2 ≤ k.val)
    {c : Fin (2 * n + 5)} :
    augMatrix n qx py pT10 pT11 pE k c =
      if c.val = 2 * n + 4 then
        if hk : k.val - 2 < n + 2 then pE ⟨k.val - 2, hk⟩ else 0
      else if c.val = 2 * (k.val - 2) then 1 - qx
      else if c.val = 2 * (k.val - 2) + 1 then qx
      else 0 := by
  dsimp [augMatrix]; split_ifs <;> first | rfl | omega

/-- Full entry formula for `rrefLeftMult`. -/
lemma rrefLeftMult_apply {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ} (r s : Fin (n + 4)) :
    rrefLeftMult n qx py r s =
      if r.val = 0 then
        if s.val = 1 then -(qx / ((1 - qx) * py 0))
        else if s.val = 2 then 1 / (1 - qx)
        else 0
      else if r.val = 1 then
        if s.val = 1 then 1 / py 0 else 0
      else if r.val < n + 2 then
        if s.val = r.val + 1 then 1 / (1 - qx) else 0
      else if r.val = n + 2 then
        if s.val = 0 then 1 / py ⟨n + 1, by omega⟩
        else if s.val = 1 then qx / (py ⟨n + 1, by omega⟩ * (1 - qx))
        else if hs : 2 ≤ s.val ∧ s.val < n + 3 then
          -(py ⟨s.val - 2, by omega⟩ / (py ⟨n + 1, by omega⟩ * (1 - qx)))
        else 0
      else
        if s.val = 0 then -((1 - qx) / py ⟨n + 1, by omega⟩)
        else if s.val = 1 then -(qx / py ⟨n + 1, by omega⟩)
        else if hs : 2 ≤ s.val ∧ s.val < n + 4 then
          py ⟨s.val - 2, by omega⟩ / py ⟨n + 1, by omega⟩
        else 0 := by rfl

/-- Full entry formula for `rrefMatrix`. -/
lemma rrefMatrix_apply {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (n + 2) → ℝ} (r : Fin (n + 4)) (c : Fin (2 * n + 5)) :
    rrefMatrix n qx py pT10 pT11 pE r c =
      if r.val = 0 then
        if c.val = 0 then 1
        else if c.val = 2 * n + 4 then (pE 0 * py 0 - pT11 * qx) / ((1 - qx) * py 0)
        else if c.val % 2 = 1 then
          if hidx : c.val / 2 < n + 2 then
            if c.val / 2 = 0 then 0 else -((qx * py ⟨c.val / 2, hidx⟩) / ((1 - qx) * py 0))
          else 0
        else 0
      else if r.val = 1 then
        if c.val = 1 then 1
        else if c.val = 2 * n + 4 then pT11 / py 0
        else if c.val % 2 = 1 then
          if hidx : c.val / 2 < n + 2 then
            if c.val / 2 = 0 then 0 else py ⟨c.val / 2, hidx⟩ / py 0
          else 0
        else 0
      else if r.val < n + 2 then
        let k := r.val - 1
        if c.val = 2 * k then 1
        else if c.val = 2 * k + 1 then qx / (1 - qx)
        else if c.val = 2 * n + 4 then
          if hk : k < n + 2 then pE ⟨k, hk⟩ / (1 - qx) else 0
        else 0
      else if r.val = n + 2 then
        let k := n + 1
        if c.val = 2 * k then 1
        else if c.val = 2 * k + 1 then qx / (1 - qx)
        else if c.val = 2 * n + 4 then
          (pT10 * (1 - qx) + pT11 * qx -
            ∑ i : Fin (n + 1), pE i.castSucc * py i.castSucc) /
            (py ⟨n + 1, by omega⟩ * (1 - qx))
        else 0
      else
        if c.val = 2 * n + 4 then
          (∑ i : Fin (n + 2), pE i * py i - pT10 * (1 - qx) - pT11 * qx) /
            py ⟨n + 1, by omega⟩
        else 0 := by rfl

/-- Full entry formula for `rrefCompatMatrix`. -/
lemma rrefCompatMatrix_apply {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ}
    {pT11 : ℝ} {pE : Fin (n + 2) → ℝ} (r : Fin (n + 4)) (c : Fin (2 * n + 5)) :
    rrefCompatMatrix n qx py pT11 pE r c =
      if r.val = 0 then
        if c.val = 0 then 1
        else if c.val = 2 * n + 4 then (pE 0 * py 0 - pT11 * qx) / ((1 - qx) * py 0)
        else if c.val % 2 = 1 then
          if hidx : c.val / 2 < n + 2 then
            if c.val / 2 = 0 then 0 else -((qx * py ⟨c.val / 2, hidx⟩) / ((1 - qx) * py 0))
          else 0
        else 0
      else if r.val = 1 then
        if c.val = 1 then 1
        else if c.val = 2 * n + 4 then pT11 / py 0
        else if c.val % 2 = 1 then
          if hidx : c.val / 2 < n + 2 then
            if c.val / 2 = 0 then 0 else py ⟨c.val / 2, hidx⟩ / py 0
          else 0
        else 0
      else if r.val < n + 3 then
        let k := r.val - 1
        if c.val = 2 * k then 1
        else if c.val = 2 * k + 1 then qx / (1 - qx)
        else if c.val = 2 * n + 4 then
          if hk : k < n + 2 then pE ⟨k, hk⟩ / (1 - qx) else 0
        else 0
      else 0 := by rfl

end MatrixDefs

section MultiplierInverse

private lemma sum_fin_eq_of_support {M : ℕ} (f : Fin M → ℝ) (S : Finset (Fin M))
    (h0 : ∀ k, k ∉ S → f k = 0) : (∑ k : Fin M, f k) = ∑ k ∈ S, f k :=
  (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ h0 k hk).symm

private lemma fin_add_four_split_last (n : ℕ) (f : Fin (n + 4) → ℝ) :
    (∑ k : Fin (n + 4), f k) =
      f 0 + f 1 + (∑ j : Fin (n + 1), f ⟨j.val + 2, by omega⟩) +
        f ⟨n + 3, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : f (Fin.castSucc (0 : Fin (n + 3))) = f 0 := congrArg f (Fin.ext rfl)
  have h1 : f (Fin.castSucc (Fin.succ (0 : Fin (n + 2)))) = f 1 := congrArg f (Fin.ext rfl)
  have hlast : f (Fin.last (n + 3)) = f ⟨n + 3, by omega⟩ := congrArg f (Fin.ext rfl)
  have hsum : (∑ j : Fin (n + 1), f (Fin.castSucc (Fin.succ (Fin.succ j)))) =
      ∑ j : Fin (n + 1), f ⟨j.val + 2, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp))
  rw [h0, h1, hlast, hsum]
  ring

private lemma fin_add_four_split_all (n : ℕ) (f : Fin (n + 4) → ℝ) :
    (∑ k : Fin (n + 4), f k) =
      f 0 + f 1 + ∑ j : Fin (n + 2), f ⟨j.val + 2, by omega⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : f (Fin.succ (0 : Fin (n + 3))) = f 1 := congrArg f (Fin.ext rfl)
  have hsum : (∑ j : Fin (n + 2), f (Fin.succ (Fin.succ j))) =
      ∑ j : Fin (n + 2), f ⟨j.val + 2, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp))
  rw [h1, hsum]
  ring

private lemma rrefLeftInv_shift_eq {n : ℕ} {qx : ℝ} {py : Fin (n + 2) → ℝ}
    (j : Fin (n + 1)) (s : Fin (n + 4)) (hj0 : j.val ≠ 0) :
    rrefLeftInv n qx py ⟨j.val + 2, by omega⟩ s =
      if s.val = j.val + 1 then 1 - qx else 0 := by
  have h := (rrefLeftInv_apply (n := n) (qx := qx) (py := py) ⟨j.val + 2, by omega⟩ s).2.2.2.1
    (by dsimp; omega) (by dsimp; omega)
  simpa using h

private lemma sum_mul_rrefLeftInv_n1 {n : ℕ} (qx : ℝ) (py : Fin (n + 2) → ℝ)
    (w : Fin (n + 1) → ℝ) (s : Fin (n + 4)) :
    (∑ j : Fin (n + 1), w j * rrefLeftInv n qx py ⟨j.val + 2, by omega⟩ s) =
      if s.val = 0 then w 0 * (1 - qx)
      else if s.val = 1 then w 0 * qx
      else if hs : s.val < n + 2 then w ⟨s.val - 1, by omega⟩ * (1 - qx)
      else 0 := by
  have hzero_j : ∀ j : Fin (n + 1), j ≠ 0 → s.val ≠ j.val + 1 →
      w j * rrefLeftInv n qx py ⟨j.val + 2, by omega⟩ s = 0 := by
    intro j hj0 hne
    have hj' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    rw [rrefLeftInv_shift_eq j s hj', ite_eq_right hne, mul_zero]
  have h0_eq : (⟨(0 : Fin (n + 1)).val + 2, by omega⟩ : Fin (n + 4)) = 2 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < n + 4)])
  by_cases hs0 : s.val = 0
  · rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [h0_eq, (rrefLeftInv_apply (n := n) (qx := qx) (py := py) 2 s).2.2.1 rfl]
      simp [hs0]
    · exact fun j _ hj0 ↦ hzero_j j hj0 (by have : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h); omega)
    · simp
  · by_cases hs1 : s.val = 1
    · rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · rw [h0_eq, (rrefLeftInv_apply (n := n) (qx := qx) (py := py) 2 s).2.2.1 rfl]
        simp [hs1]
      · exact fun j _ hj0 ↦ hzero_j j hj0 (by have : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h); omega)
      · simp
    · by_cases hsn2 : s.val < n + 2
      · let js : Fin (n + 1) := ⟨s.val - 1, by omega⟩
        rw [Finset.sum_eq_single js]
        · have hjs0 : js.val ≠ 0 := by dsimp [js]; omega
          have hseq : s.val = js.val + 1 := by dsimp [js]; omega
          rw [rrefLeftInv_shift_eq js s hjs0, ite_eq_left hseq,
            ite_eq_right hs0, ite_eq_right hs1, dite_eq_left hsn2]
        · intro j _ hj
          have hj' : j.val ≠ s.val - 1 := fun h ↦ hj (Fin.ext h)
          by_cases hj0 : j.val = 0
          · have h2 : (⟨j.val + 2, by omega⟩ : Fin (n + 4)) = 2 :=
              Fin.ext (by simp [hj0, Nat.mod_eq_of_lt (by omega : 2 < n + 4)])
            rw [h2, (rrefLeftInv_apply (n := n) (qx := qx) (py := py) 2 s).2.2.1 rfl,
              ite_eq_right hs0, ite_eq_right hs1, mul_zero]
          · exact hzero_j j (fun h ↦ hj0 (congrArg Fin.val h)) (by omega)
        · simp
      · have hzero : (∑ j : Fin (n + 1),
            w j * rrefLeftInv n qx py ⟨j.val + 2, by omega⟩ s) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj0 : j.val = 0
          · have h2 : (⟨j.val + 2, by omega⟩ : Fin (n + 4)) = 2 :=
              Fin.ext (by simp [hj0, Nat.mod_eq_of_lt (by omega : 2 < n + 4)])
            rw [h2, (rrefLeftInv_apply (n := n) (qx := qx) (py := py) 2 s).2.2.1 rfl,
              ite_eq_right hs0, ite_eq_right hs1, mul_zero]
          · exact hzero_j j (fun h ↦ hj0 (congrArg Fin.val h)) (by omega)
        rw [hzero, ite_eq_right hs0, ite_eq_right hs1, dite_eq_right hsn2]

private lemma sum_mul_rrefLeftInv_n2 {n : ℕ} (qx : ℝ) (py : Fin (n + 2) → ℝ)
    (w : Fin (n + 2) → ℝ) (s : Fin (n + 4)) :
    (∑ j : Fin (n + 2), w j * rrefLeftInv n qx py ⟨j.val + 2, by omega⟩ s) =
      if s.val = 0 then w 0 * (1 - qx)
      else if s.val = 1 then w 0 * qx
      else if hs : s.val < n + 2 then w ⟨s.val - 1, by omega⟩ * (1 - qx)
      else if s.val = n + 2 then w ⟨n + 1, by omega⟩ * (1 - qx)
      else w ⟨n + 1, by omega⟩ := by
  rw [Fin.sum_univ_castSucc]
  have hinit : (∑ j : Fin (n + 1),
      w j.castSucc * rrefLeftInv n qx py ⟨j.castSucc.val + 2, by omega⟩ s) =
      ∑ j : Fin (n + 1), w j.castSucc * rrefLeftInv n qx py ⟨j.val + 2, by omega⟩ s := rfl
  rw [hinit, sum_mul_rrefLeftInv_n1 qx py (fun j ↦ w j.castSucc) s]
  have hlast_idx : (⟨(Fin.last (n + 1)).val + 2, by omega⟩ : Fin (n + 4)) = ⟨n + 3, by omega⟩ :=
    rfl
  have hlast_eq : w (Fin.last (n + 1)) = w ⟨n + 1, by omega⟩ := rfl
  rw [hlast_idx, hlast_eq,
    (rrefLeftInv_apply (n := n) (qx := qx) (py := py) ⟨n + 3, by omega⟩ s).2.2.2.2 rfl]
  split_ifs <;> try omega
  all_goals try simp only [Fin.castSucc_zero, Fin.castSucc_mk]
  all_goals ring

/-- Matrix product `rrefLeftMult * rrefLeftInv = 1` when `1 - qx ≠ 0` and all `py i ≠ 0`. -/
lemma rrefLeftMult_mul_inv (n : ℕ) {qx : ℝ} {py : Fin (n + 2) → ℝ}
    (hq1 : 1 - qx ≠ 0) (hpy : ∀ i, py i ≠ 0) :
    rrefLeftMult n qx py * rrefLeftInv n qx py = 1 := by
  have hpy0 : py 0 ≠ 0 := hpy 0
  have hpyN : py ⟨n + 1, by omega⟩ ≠ 0 := hpy _
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hr2 : r.val < 2
  · interval_cases hr : r.val
    · let k1 : Fin (n + 4) := ⟨1, by omega⟩
      let k2 : Fin (n + 4) := ⟨2, by omega⟩
      have h12 : k1 ≠ k2 := by simp [k1, k2, Fin.ext_iff]
      have hsup : ∀ k : Fin (n + 4), k ∉ ({k1, k2} : Finset (Fin (n + 4))) →
          rrefLeftMult n qx py r k * rrefLeftInv n qx py k s = 0 := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, k1, k2, Fin.ext_iff] at hk
        rw [rrefLeftMult_r0 hr]
        split_ifs <;> simp_all
      rw [sum_fin_eq_of_support _ {k1, k2} hsup, Finset.sum_pair h12,
        rrefLeftMult_r0 hr, rrefLeftMult_r0 hr, (rrefLeftInv_apply k1 s).2.1 rfl,
        (rrefLeftInv_apply k2 s).2.2.1 rfl]
      by_cases hs0 : s.val = 0
      · have hrs : r = s := Fin.ext (hr.trans hs0.symm)
        simp [k1, k2, hrs, hs0, hq1]
      · by_cases hs1 : s.val = 1
        · have hrs : r ≠ s := fun h ↦ by rw [h] at hr; omega
          simp [k1, k2, hrs, hs1]; field_simp [hq1, hpy0]; ring
        · have hrs : r ≠ s := fun h ↦ by rw [h] at hr; omega
          simp [k1, k2, hrs, hs0, hs1]
    · let k1 : Fin (n + 4) := ⟨1, by omega⟩
      have hsup : ∀ k : Fin (n + 4), k ≠ k1 →
          rrefLeftMult n qx py r k * rrefLeftInv n qx py k s = 0 := by
        intro k hk
        have hk' : k.val ≠ 1 := fun h ↦ hk (Fin.ext h)
        rw [rrefLeftMult_r1 hr]
        split_ifs <;> simp_all
      rw [Finset.sum_eq_single k1]
      · rw [rrefLeftMult_r1 hr, (rrefLeftInv_apply k1 s).2.1 rfl]
        by_cases hs1 : s.val = 1
        · have hrs : r = s := Fin.ext (hr.trans hs1.symm)
          simp [k1, hrs, hs1, hpy0]
        · have hrs : r ≠ s := fun h ↦ hs1 (by rw [← h, hr])
          simp [k1, hrs, hs1]
      · exact fun k _ hk ↦ hsup k hk
      · simp
  · by_cases hrn2 : r.val < n + 2
    · let kr : Fin (n + 4) := ⟨r.val + 1, by omega⟩
      have hsup : ∀ k : Fin (n + 4), k ≠ kr →
          rrefLeftMult n qx py r k * rrefLeftInv n qx py k s = 0 := by
        intro k hk
        have hk' : k.val ≠ r.val + 1 := fun h ↦ hk (Fin.ext h)
        rw [rrefLeftMult_rmid (by omega) hrn2]
        split_ifs <;> simp_all
      rw [Finset.sum_eq_single kr]
      · rw [rrefLeftMult_rmid (by omega) hrn2,
          (rrefLeftInv_apply kr s).2.2.2.1 (by simp [kr]; omega) (by simp [kr]; omega)]
        by_cases hsr : s.val = r.val
        · have hrs : r = s := Fin.ext hsr.symm
          simp [hrs, kr, hsr, hq1]
        · have hrs : r ≠ s := fun h ↦ hsr (by rw [← h])
          simp [hrs, kr, hsr]
      · exact fun k _ hk ↦ hsup k hk
      · simp
    · by_cases hrn3 : r.val = n + 2
      · rw [fin_add_four_split_last, rrefLeftMult_rn2 hrn3, rrefLeftMult_rn2 hrn3,
          rrefLeftMult_rn2 hrn3]
        simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
        have hjval : ∀ j : Fin (n + 1),
            rrefLeftMult n qx py r ⟨j.val + 2, by omega⟩ =
              -(py j.castSucc / (py ⟨n + 1, by omega⟩ * (1 - qx))) := by
          intro j
          rw [rrefLeftMult_rn2 hrn3, ite_eq_right (by dsimp; omega),
            ite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)]
          rfl
        simp_rw [hjval]
        rw [(rrefLeftInv_apply 0 s).1 rfl, (rrefLeftInv_apply 1 s).2.1 rfl,
          sum_mul_rrefLeftInv_n1 qx py]
        by_cases hs0 : s.val = 0
        · have hrs : r ≠ s := fun h ↦ by have := congrArg Fin.val h; omega
          rw [ite_eq_right hrs]
          simp [hs0]; field_simp [hq1, hpyN]; ring
        · by_cases hs1 : s.val = 1
          · have hrs : r ≠ s := fun h ↦ by have := congrArg Fin.val h; omega
            rw [ite_eq_right hrs]
            simp [hs1]; field_simp [hq1, hpyN]; ring
          · by_cases hsn2 : s.val < n + 2
            · have hrs : r ≠ s := fun h ↦ by have := congrArg Fin.val h; omega
              rw [ite_eq_right hrs]
              have hsrange : 2 ≤ s.val ∧ s.val < n + 3 := by omega
              simp [hs0, hs1, hsn2, hsrange]; field_simp [hq1, hpyN]; ring
            · by_cases hsn2eq : s.val = n + 2
              · have hrs : r = s := Fin.ext (hrn3.trans hsn2eq.symm)
                rw [ite_eq_left hrs]
                have hsrange : 2 ≤ s.val ∧ s.val < n + 3 := by omega
                have hsub : (⟨s.val - 1, by omega⟩ : Fin (n + 2)) =
                    ⟨n + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                simp [hs0, hs1, hsn2, hsrange, hsub, hpyN]
              · have hrs : r ≠ s := fun h ↦ by have := congrArg Fin.val h; omega
                have hnot : ¬ (2 ≤ s.val ∧ s.val < n + 3) := by omega
                rw [ite_eq_right hrs, ite_eq_right hs0, dite_eq_right hnot, ite_eq_right hs1,
                  ite_eq_right hs0, ite_eq_right hs1, dite_eq_right hsn2]
                simp
      · have hrn3' : r.val = n + 3 := by omega
        rw [fin_add_four_split_all, rrefLeftMult_rn3 hrn3', rrefLeftMult_rn3 hrn3']
        simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
        have hjval : ∀ j : Fin (n + 2),
            rrefLeftMult n qx py r ⟨j.val + 2, by omega⟩ =
              py j / py ⟨n + 1, by omega⟩ := by
          intro j
          rw [rrefLeftMult_rn3 hrn3', ite_eq_right (by dsimp; omega),
            ite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)]
          rfl
        simp_rw [hjval]
        rw [(rrefLeftInv_apply 0 s).1 rfl, (rrefLeftInv_apply 1 s).2.1 rfl,
          sum_mul_rrefLeftInv_n2 qx py]
        by_cases hs0 : s.val = 0
        · have hrs : r ≠ s := fun h ↦ by have := congrArg Fin.val h; omega
          rw [ite_eq_right hrs]
          simp [hs0]; field_simp [hpyN]; ring
        · by_cases hs1 : s.val = 1
          · have hrs : r ≠ s := fun h ↦ by have := congrArg Fin.val h; omega
            rw [ite_eq_right hrs]
            simp [hs1]; field_simp [hpyN]; ring
          · by_cases hsn2 : s.val < n + 2
            · have hrs : r ≠ s := fun h ↦ by have := congrArg Fin.val h; omega
              rw [ite_eq_right hrs]
              have hsrange : 2 ≤ s.val ∧ s.val < n + 3 := by omega
              simp [hs0, hs1, hsn2, hsrange]; field_simp [hpyN]; ring
            · by_cases hsn2eq : s.val = n + 2
              · have hrs : r ≠ s := fun h ↦ by have := congrArg Fin.val h; omega
                rw [ite_eq_right hrs]
                simp [hsn2eq]; field_simp [hpyN]; ring
              · have hsn3 : s.val = n + 3 := by omega
                have hrs : r = s := Fin.ext (hrn3'.trans hsn3.symm)
                rw [ite_eq_left hrs]
                have hnot : ¬ (2 ≤ s.val ∧ s.val < n + 3) := by omega
                rw [ite_eq_right hs0, dite_eq_right hnot, ite_eq_right hs1,
                  ite_eq_right hs0, ite_eq_right hs1, dite_eq_right hsn2,
                  ite_eq_right hsn2eq]
                simp [hpyN]

/-- Matrix product `rrefLeftInv * rrefLeftMult = 1` when `1 - qx ≠ 0` and all `py i ≠ 0`. -/
lemma rrefLeftInv_mul_mult (n : ℕ) {qx : ℝ} {py : Fin (n + 2) → ℝ}
    (hq1 : 1 - qx ≠ 0) (hpy : ∀ i, py i ≠ 0) :
    rrefLeftInv n qx py * rrefLeftMult n qx py = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin (n + 4)))).mp
    (rrefLeftMult_mul_inv n hq1 hpy)

end MultiplierInverse

end

end Papers.arxiv_2310_08406
