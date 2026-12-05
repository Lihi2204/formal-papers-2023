module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, "Scaling limit of the time
   averaged distribution for continuous time quantum walk and Szegedy's walk on the path",
   arXiv:2301.00283 (v1), https://arxiv.org/abs/2301.00283v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00283/README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Birth-and-Death Chain, CTQW, and Szegedy's Walk on the Path Graph

Definitions and structural properties for the three Markov/quantum walk models on the path graph
$P_{n+1}$ (`Fin (n + 1)`) from Section 2 of Yusuke Ide, `arXiv:2301.00283v1`.

## Main declarations

- `Papers.arxiv_2301_00283.CoinDir`: coin chirality (`L` or `R`) for the two-dimensional coin
  space $\mathbb{C}^2$.
- `Papers.arxiv_2301_00283.BirthDeathChain`: discrete-time random walk on $P_{n+1}$ (`1 ≤ n`)
  with reflecting walls `pR 0 = 1`, `pL (Fin.last n) = 1` and strictly positive interior transition
  probabilities.
- `Papers.arxiv_2301_00283.BirthDeathChain.pi`,
  `Papers.arxiv_2301_00283.BirthDeathChain.detailed_balance`: stationary distribution and
  detailed balance equation.
- `Papers.arxiv_2301_00283.BirthDeathChain.jacobiMatrix`,
  `Papers.arxiv_2301_00283.BirthDeathChain.normLaplacian`: symmetric Jacobi matrix $J$ and
  normalized Laplacian $\mathcal{L} = I_{n+1} - J$.
- `Papers.arxiv_2301_00283.BirthDeathChain.ctqwOp`,
  `Papers.arxiv_2301_00283.BirthDeathChain.ctqwProbAt`,
  `Papers.arxiv_2301_00283.BirthDeathChain.ctqwTimeAvg`: continuous-time quantum walk evolution
  $\exp(it\mathcal{L})$, transition probabilities from vertex `0`, and time-averaged limit.
- `Papers.arxiv_2301_00283.BirthDeathChain.coinOp`,
  `Papers.arxiv_2301_00283.BirthDeathChain.shiftOp`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwStep`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwProbAt`,
  `Papers.arxiv_2301_00283.BirthDeathChain.dtqwTimeAvg`: Szegedy's walk coin, flip-flop shift,
  one-step unitary `S * C`, transition probabilities from `|0⟩ ⊗ |R⟩`, and time-averaged limit.
- `Papers.arxiv_2301_00283.biasedChain`: concrete non-degenerate birth-and-death chain with
  constant interior right-transition probability `p ∈ (0, 1)`.

## Source correspondence

- `main.tex` (, lines 141–310).

## Formalization Notes

None for the Section 2 definitions. Note that for $n = 0$ the boundary equations $p^R_0 = 1$
and $p^L_0 = 1$ would contradict $p^L_0 + p^R_0 = 1$, so `1 ≤ n` is carried explicitly on
`BirthDeathChain`.
-/

public section

namespace Papers.arxiv_2301_00283

open Filter Matrix
open scoped Topology

/-- Chirality basis for the two-dimensional coin space $\mathbb{C}^2$ (`|L⟩` and `|R⟩`). -/
inductive CoinDir : Type
  | L : CoinDir
  | R : CoinDir
  deriving DecidableEq, Repr

instance instFintypeCoinDir : Fintype CoinDir where
  elems := {.L, .R}
  complete d := by cases d <;> simp

@[simp]
theorem fintype_card_coinDir : Fintype.card CoinDir = 2 := by
  decide

@[simp]
theorem sum_coinDir {M : Type*} [AddCommMonoid M] (f : CoinDir → M) :
    ∑ d : CoinDir, f d = f .L + f .R := by
  change Finset.sum {.L, .R} f = f .L + f .R
  rw [Finset.sum_pair (by decide)]

/-- Discrete-time birth-and-death chain on the path graph `SimpleGraph.pathGraph (n + 1)` with
reflecting walls at `0` and `n`. -/
@[ext]
structure BirthDeathChain (n : ℕ) : Type where
  /-- The path has at least one edge (`n ≥ 1`), so the endpoints `0` and `n` are distinct. -/
  one_le : 1 ≤ n
  /-- Left-transition probability `p^L_j` at each vertex `j ∈ {0, ..., n}`. -/
  pL : Fin (n + 1) → ℝ
  /-- Right-transition probability `p^R_j` at each vertex `j ∈ {0, ..., n}`. -/
  pR : Fin (n + 1) → ℝ
  /-- Transition probabilities at every vertex sum to `1`. -/
  add_eq_one : ∀ j : Fin (n + 1), pL j + pR j = 1
  /-- Reflecting boundary condition at vertex `0`: `p^R_0 = 1`. -/
  right_zero : pR 0 = 1
  /-- Reflecting boundary condition at vertex `n`: `p^L_n = 1`. -/
  left_last : pL (Fin.last n) = 1
  /-- Strictly positive left-transition probabilities at interior vertices. -/
  interior_left_pos : ∀ j : Fin (n + 1), 0 < (j : ℕ) → (j : ℕ) < n → 0 < pL j
  /-- Left-transition probabilities at interior vertices are strictly less than `1`. -/
  interior_left_lt_one : ∀ j : Fin (n + 1), 0 < (j : ℕ) → (j : ℕ) < n → pL j < 1

namespace BirthDeathChain

section Basic

/-- Strict positivity of `n`. -/
theorem pos_n {n : ℕ} (B : BirthDeathChain n) : 0 < n := B.one_le

/-- Nonzero witness for `n`. -/
theorem ne_zero_n {n : ℕ} (B : BirthDeathChain n) : n ≠ 0 := Nat.ne_of_gt B.pos_n

variable {n : ℕ} (B : BirthDeathChain n)

/-- Right-transition probability expressed as `1 - p^L_j`. -/
theorem right_eq_one_sub (j : Fin (n + 1)) : B.pR j = 1 - B.pL j :=
  eq_sub_of_add_eq' (B.add_eq_one j)

/-- Left-transition probability expressed as `1 - p^R_j`. -/
theorem left_eq_one_sub (j : Fin (n + 1)) : B.pL j = 1 - B.pR j :=
  eq_sub_of_add_eq (B.add_eq_one j)

/-- Left-transition probability at `0` vanishes (`p^L_0 = 0`). -/
@[simp]
theorem left_zero : B.pL 0 = 0 := by
  rw [B.left_eq_one_sub, B.right_zero, sub_self]

/-- Right-transition probability at `n` vanishes (`p^R_n = 0`). -/
@[simp]
theorem right_last : B.pR (Fin.last n) = 0 := by
  rw [B.right_eq_one_sub, B.left_last, sub_self]

/-- Strictly positive right-transition probability at interior vertices. -/
theorem interior_right_pos {j : Fin (n + 1)} (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n) :
    0 < B.pR j := by
  rw [B.right_eq_one_sub]
  exact sub_pos.mpr (B.interior_left_lt_one j hj0 hjn)

/-- Right-transition probability at interior vertices is strictly less than `1`. -/
theorem interior_right_lt_one {j : Fin (n + 1)} (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n) :
    B.pR j < 1 := by
  rw [B.right_eq_one_sub]
  exact sub_lt_self 1 (B.interior_left_pos j hj0 hjn)

/-- Nonnegativity of `p^L_j` at every vertex. -/
theorem left_nonneg (j : Fin (n + 1)) : 0 ≤ B.pL j := by
  by_cases h0 : (j : ℕ) = 0
  · have : j = 0 := Fin.ext h0
    simp [this]
  · by_cases hn : (j : ℕ) = n
    · have : j = Fin.last n := Fin.ext hn
      simp [this, B.left_last]
    · exact (B.interior_left_pos j (Nat.pos_of_ne_zero h0)
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hn)).le

/-- Upper bound `p^L_j ≤ 1` at every vertex. -/
theorem left_le_one (j : Fin (n + 1)) : B.pL j ≤ 1 := by
  by_cases h0 : (j : ℕ) = 0
  · have : j = 0 := Fin.ext h0
    simp [this]
  · by_cases hn : (j : ℕ) = n
    · have : j = Fin.last n := Fin.ext hn
      simp [this, B.left_last]
    · exact (B.interior_left_lt_one j (Nat.pos_of_ne_zero h0)
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hn)).le

/-- Nonnegativity of `p^R_j` at every vertex. -/
theorem right_nonneg (j : Fin (n + 1)) : 0 ≤ B.pR j := by
  rw [B.right_eq_one_sub]
  exact sub_nonneg.mpr (B.left_le_one j)

/-- Upper bound `p^R_j ≤ 1` at every vertex. -/
theorem right_le_one (j : Fin (n + 1)) : B.pR j ≤ 1 := by
  rw [B.right_eq_one_sub]
  exact sub_le_self 1 (B.left_nonneg j)

/-- Positivity of `p^R_j` whenever `j < n`. -/
theorem right_pos_of_lt {j : Fin (n + 1)} (hjn : (j : ℕ) < n) : 0 < B.pR j := by
  by_cases h0 : (j : ℕ) = 0
  · have : j = 0 := Fin.ext h0
    simp [this, B.right_zero]
  · exact B.interior_right_pos (Nat.pos_of_ne_zero h0) hjn

/-- Positivity of `p^L_j` whenever `0 < j`. -/
theorem left_pos_of_pos {j : Fin (n + 1)} (hj0 : 0 < (j : ℕ)) : 0 < B.pL j := by
  by_cases hn : (j : ℕ) = n
  · have : j = Fin.last n := Fin.ext hn
    simp [this, B.left_last]
  · exact B.interior_left_pos j hj0 (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hn)

end Basic

section Stationary

variable {n : ℕ} (B : BirthDeathChain n)

private noncomputable def piWeightAux (pL pR : Fin (n + 1) → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if hk : k + 1 ≤ n then
      piWeightAux pL pR k * pR ⟨k, by omega⟩ / pL ⟨k + 1, by omega⟩
    else 0

/-- Unnormalized detailed-balance weights `w(j) = ∏_{i<j} p^R_i / ∏_{1≤i≤j} p^L_i`. -/
noncomputable def piWeight (j : Fin (n + 1)) : ℝ :=
  piWeightAux B.pL B.pR j

/-- `piWeight` at vertex `0` equals `1`. -/
@[simp]
theorem piWeight_zero : B.piWeight 0 = 1 := by
  simp [piWeight, piWeightAux]

/-- Recursive step relation for `piWeight`. -/
theorem piWeight_succ (k : Fin n) :
    B.piWeight k.succ = B.piWeight k.castSucc * B.pR k.castSucc / B.pL k.succ := by
  have hk : (k : ℕ) + 1 ≤ n := k.isLt
  simp [piWeight, piWeightAux, hk]
  rfl

/-- Explicit product formula for `piWeight`. -/
theorem piWeight_eq_prod (j : Fin (n + 1)) :
    B.piWeight j =
      (∏ i : Fin j, B.pR ⟨i, by omega⟩) /
        (∏ i : Fin j, B.pL ⟨(i : ℕ) + 1, by omega⟩) := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero => simp [piWeight, piWeightAux]
  | succ k ih =>
    have hk : k < n := by omega
    have hstep := B.piWeight_succ ⟨k, hk⟩
    have ih' := ih (by omega)
    change B.piWeight ⟨k + 1, hm⟩ = _
    have hsucc : B.piWeight ⟨k + 1, hm⟩ =
        B.piWeight ⟨k, by omega⟩ * B.pR ⟨k, by omega⟩ / B.pL ⟨k + 1, hm⟩ := hstep
    rw [hsucc, ih']
    simp only [Fin.prod_univ_succAbove _ (Fin.last k), Fin.val_last, Fin.succAbove_last]
    have hprodR : (∏ i : Fin k, B.pR ⟨i.castSucc, by omega⟩) =
        ∏ i : Fin k, B.pR ⟨i, by omega⟩ := rfl
    have hprodL : (∏ i : Fin k, B.pL ⟨(i.castSucc : ℕ) + 1, by omega⟩) =
        ∏ i : Fin k, B.pL ⟨(i : ℕ) + 1, by omega⟩ := rfl
    rw [hprodR, hprodL]
    ring

/-- Positivity of every unnormalized weight `piWeight j`. -/
theorem piWeight_pos (j : Fin (n + 1)) : 0 < B.piWeight j := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : k < n := by omega
    have hstep := B.piWeight_succ ⟨k, hk⟩
    change B.piWeight ⟨k + 1, hm⟩ =
      B.piWeight ⟨k, by omega⟩ * B.pR ⟨k, by omega⟩ / B.pL ⟨k + 1, hm⟩ at hstep
    rw [hstep]
    exact div_pos (mul_pos (ih (by omega)) (B.right_pos_of_lt hk))
      (B.left_pos_of_pos (by simp))

/-- Normalization constant `C_π = 1 + ∑_{j=1}^n (∏ p^R) / (∏ p^L)`. -/
noncomputable def piConst : ℝ :=
  ∑ j : Fin (n + 1), B.piWeight j

/-- Definitional formula for `piConst`. -/
theorem piConst_def : B.piConst = ∑ j : Fin (n + 1), B.piWeight j := by
  rw [piConst]

/-- Explicit `1 + ∑_{j=1}^n` form of `piConst`. -/
theorem piConst_eq_one_add_sum :
    B.piConst = 1 + ∑ j : Fin n,
      (∏ i : Fin (j + 1), B.pR ⟨i, by omega⟩) /
        (∏ i : Fin (j + 1), B.pL ⟨(i : ℕ) + 1, by omega⟩) := by
  rw [piConst_def, Fin.sum_univ_succ, piWeight_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa using B.piWeight_eq_prod j.succ

/-- Positivity of the normalization constant `C_π`. -/
theorem piConst_pos : 0 < B.piConst := by
  rw [piConst_def]
  exact Finset.sum_pos (fun j _ ↦ B.piWeight_pos j) Finset.univ_nonempty

/-- One is strictly less than `C_π` since `n ≥ 1`. -/
theorem one_lt_piConst : 1 < B.piConst := by
  rw [piConst_def, Fin.sum_univ_succ, piWeight_zero]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, B.pos_n⟩, Finset.mem_univ _⟩
  have hpos : 0 < ∑ i : Fin n, B.piWeight i.succ :=
    Finset.sum_pos (fun j _ ↦ B.piWeight_pos j.succ) hne
  linarith

/-- Stationary distribution `π` of the birth-and-death chain on `Fin (n + 1)`. -/
noncomputable def pi (j : Fin (n + 1)) : ℝ :=
  B.piWeight j / B.piConst

/-- Definitional formula for `pi`. -/
theorem pi_def : B.pi = fun j ↦ B.piWeight j / B.piConst := by
  funext j
  rw [pi]

/-- Explicit evaluation of `pi` at `j`. -/
theorem pi_apply (j : Fin (n + 1)) : B.pi j = B.piWeight j / B.piConst := by
  rw [pi]

/-- Value of `π(0) = 1 / C_π`. -/
theorem pi_zero : B.pi 0 = B.piConst⁻¹ := by
  rw [pi_apply, piWeight_zero, one_div]

/-- Strict positivity `π(j) > 0` for all `j`. -/
theorem pi_pos (j : Fin (n + 1)) : 0 < B.pi j := by
  rw [pi_apply]
  exact div_pos (B.piWeight_pos j) B.piConst_pos

/-- Stationary probabilities sum to `1`. -/
@[simp]
theorem sum_pi_eq_one : ∑ j : Fin (n + 1), B.pi j = 1 := by
  simp_rw [pi_apply, ← Finset.sum_div, ← piConst_def]
  exact div_self B.piConst_pos.ne'

/-- Detailed balance condition `π(j) * p^R_j = p^L_{j+1} * π(j+1)` for `j : Fin n`. -/
theorem detailed_balance (j : Fin n) :
    B.pi j.castSucc * B.pR j.castSucc = B.pL j.succ * B.pi j.succ := by
  rw [pi_apply, pi_apply, B.piWeight_succ j]
  have hL : B.pL j.succ ≠ 0 := (B.left_pos_of_pos (by simp)).ne'
  have hC : B.piConst ≠ 0 := B.piConst_pos.ne'
  field_simp [hL, hC]

end Stationary

section Matrices

variable {n : ℕ} (B : BirthDeathChain n)

/-- Transition matrix `P` of the discrete-time birth-and-death chain (`P_{j,k}` is the
transition probability from `j` to `k`). -/
noncomputable def transitionMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun j k ↦
    if (j : ℕ) + 1 = (k : ℕ) then B.pR j
    else if (k : ℕ) + 1 = (j : ℕ) then B.pL j
    else 0

/-- Definitional entry formula for `transitionMatrix`. -/
theorem transitionMatrix_apply (j k : Fin (n + 1)) :
    B.transitionMatrix j k =
      if (j : ℕ) + 1 = (k : ℕ) then B.pR j
      else if (k : ℕ) + 1 = (j : ℕ) then B.pL j
      else 0 := by
  rw [transitionMatrix, Matrix.of_apply]

/-- Superdiagonal entry `P_{j, j+1} = p^R_j`. -/
@[simp]
theorem transitionMatrix_castSucc_succ (j : Fin n) :
    B.transitionMatrix j.castSucc j.succ = B.pR j.castSucc := by
  simp [transitionMatrix_apply]

/-- Subdiagonal entry `P_{j+1, j} = p^L_{j+1}`. -/
@[simp]
theorem transitionMatrix_succ_castSucc (j : Fin n) :
    B.transitionMatrix j.succ j.castSucc = B.pL j.succ := by
  rw [transitionMatrix_apply]
  split_ifs with h1 h2
  · exfalso; simp at h1; omega
  · rfl
  · exfalso; simp at h2

/-- Nonzero entries of `P` lie strictly along edges of `SimpleGraph.pathGraph (n + 1)`. -/
theorem pathGraph_adj_of_transitionMatrix_ne_zero {j k : Fin (n + 1)}
    (hjk : B.transitionMatrix j k ≠ 0) :
    (SimpleGraph.pathGraph (n + 1)).Adj j k := by
  rw [SimpleGraph.pathGraph_adj]
  rw [transitionMatrix_apply] at hjk
  split_ifs at hjk with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact False.elim (hjk rfl)

/-- Every entry of `P` is nonnegative. -/
theorem transitionMatrix_nonneg (j k : Fin (n + 1)) : 0 ≤ B.transitionMatrix j k := by
  rw [transitionMatrix_apply]
  split_ifs
  · exact B.right_nonneg j
  · exact B.left_nonneg j
  · exact le_rfl

/-- Row-stochasticity `P *ᵥ 1 = 1` of the transition matrix. -/
@[simp]
theorem transitionMatrix_mulVec_one : B.transitionMatrix *ᵥ 1 = 1 := by
  ext j
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
  have hsplit : ∀ k : Fin (n + 1), B.transitionMatrix j k =
      (if (j : ℕ) + 1 = (k : ℕ) then B.pR j else 0) +
        (if (k : ℕ) + 1 = (j : ℕ) then B.pL j else 0) := by
    intro k
    rw [transitionMatrix_apply]
    split_ifs with h1 h2 <;> simp_all ; omega
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsumR : (∑ k : Fin (n + 1), if (j : ℕ) + 1 = (k : ℕ) then B.pR j else 0) = B.pR j := by
    by_cases hj : (j : ℕ) < n
    · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, by omega⟩]
      · simp
      · intro k _ hk
        have hne : (j : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · have hjlast : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hjlast
      rw [B.right_last]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hklt := k.isLt
        have hne : n + 1 ≠ (k : ℕ) := by omega
        simp [hne]
  have hsumL : (∑ k : Fin (n + 1), if (k : ℕ) + 1 = (j : ℕ) then B.pL j else 0) = B.pL j := by
    by_cases hj : 0 < (j : ℕ)
    · rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, by omega⟩]
      · have heq : (j : ℕ) - 1 + 1 = (j : ℕ) := by omega
        simp [heq]
      · intro k _ hk
        have hne : (k : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hk (Fin.ext (by simp; omega))
        simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · have hj0 : (j : ℕ) = 0 := by omega
      have hj0' : j = 0 := Fin.ext hj0
      subst hj0'
      rw [B.left_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by simp
  rw [hsumR, hsumL, add_comm, B.add_eq_one j]

/-- Stationarity `Pᵀ *ᵥ π = π` of `B.pi`. -/
theorem transitionMatrix_transpose_mulVec_pi :
    B.transitionMatrixᵀ *ᵥ B.pi = B.pi := by
  ext k
  simp only [mulVec, dotProduct, transpose_apply]
  have hsplit : ∀ j : Fin (n + 1), B.transitionMatrix j k * B.pi j =
      (if (j : ℕ) + 1 = (k : ℕ) then B.pR j * B.pi j else 0) +
        (if (k : ℕ) + 1 = (j : ℕ) then B.pL j * B.pi j else 0) := by
    intro j
    rw [transitionMatrix_apply]
    split_ifs with h1 h2 <;> simp_all ; omega
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsum1 : (∑ j : Fin (n + 1), if (j : ℕ) + 1 = (k : ℕ) then B.pR j * B.pi j else 0) =
      B.pL k * B.pi k := by
    by_cases hk : 0 < (k : ℕ)
    · rw [Finset.sum_eq_single ⟨(k : ℕ) - 1, by omega⟩]
      · have heq : (k : ℕ) - 1 + 1 = (k : ℕ) := by omega
        simp only [heq, ↓reduceIte]
        have hdb := B.detailed_balance ⟨(k : ℕ) - 1, by omega⟩
        have hkm : (⟨(k : ℕ) - 1, by omega⟩ : Fin n).castSucc = ⟨(k : ℕ) - 1, by omega⟩ := rfl
        have hk1 : (⟨(k : ℕ) - 1, by omega⟩ : Fin n).succ = k := Fin.ext (by simp; omega)
        rw [hkm, hk1] at hdb
        linarith
      · intro j _ hj
        have hne : (j : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hj (Fin.ext (by simp; omega))
        simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · have hk0 : (k : ℕ) = 0 := by omega
      have hk0' : k = 0 := Fin.ext hk0
      subst hk0'
      rw [B.left_zero, zero_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
  have hsum2 : (∑ j : Fin (n + 1), if (k : ℕ) + 1 = (j : ℕ) then B.pL j * B.pi j else 0) =
      B.pR k * B.pi k := by
    by_cases hk : (k : ℕ) < n
    · rw [Finset.sum_eq_single ⟨(k : ℕ) + 1, by omega⟩]
      · simp only [↓reduceIte]
        have hdb := B.detailed_balance ⟨(k : ℕ), hk⟩
        have hkc : (⟨(k : ℕ), hk⟩ : Fin n).castSucc = k := Fin.ext rfl
        have hks : (⟨(k : ℕ), hk⟩ : Fin n).succ = ⟨(k : ℕ) + 1, by omega⟩ := rfl
        rw [hkc, hks] at hdb
        linarith
      · intro j _ hj
        have hne : (k : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · have hk_last : k = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hk_last
      rw [B.right_last, zero_mul]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hjlt := j.isLt
        have hne : n + 1 ≠ (j : ℕ) := by omega
        simp only [Fin.val_last, hne, ↓reduceIte]
  rw [hsum1, hsum2, ← add_mul, B.add_eq_one k, one_mul]

/-- Diagonal matrix `D_π^{1/2} = diag(√π(0), ..., √π(n))`. -/
noncomputable def sqrtPiDiag : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal fun j ↦ Real.sqrt (B.pi j)

/-- Diagonal matrix `D_π^{-1/2} = diag(1/√π(0), ..., 1/√π(n))`. -/
noncomputable def invSqrtPiDiag : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal fun j ↦ (Real.sqrt (B.pi j))⁻¹

/-- Definitional formula for `sqrtPiDiag`. -/
theorem sqrtPiDiag_def : B.sqrtPiDiag = Matrix.diagonal fun j ↦ Real.sqrt (B.pi j) := by
  rw [sqrtPiDiag]

/-- Definitional formula for `invSqrtPiDiag`. -/
theorem invSqrtPiDiag_def :
    B.invSqrtPiDiag = Matrix.diagonal fun j ↦ (Real.sqrt (B.pi j))⁻¹ := by
  rw [invSqrtPiDiag]

@[simp]
theorem sqrtPiDiag_mul_invSqrtPiDiag : B.sqrtPiDiag * B.invSqrtPiDiag = 1 := by
  rw [sqrtPiDiag_def, invSqrtPiDiag_def, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hs : Real.sqrt (B.pi i) ≠ 0 := (Real.sqrt_pos.mpr (B.pi_pos i)).ne'
    simp [mul_inv_cancel₀ hs]
  · simp [hij]

@[simp]
theorem invSqrtPiDiag_mul_sqrtPiDiag : B.invSqrtPiDiag * B.sqrtPiDiag = 1 := by
  rw [sqrtPiDiag_def, invSqrtPiDiag_def, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hs : Real.sqrt (B.pi i) ≠ 0 := (Real.sqrt_pos.mpr (B.pi_pos i)).ne'
    simp [inv_mul_cancel₀ hs]
  · simp [hij]

/-- Symmetric Jacobi matrix `J = D_π^{1/2} P D_π^{-1/2}`. -/
noncomputable def jacobiMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  B.sqrtPiDiag * B.transitionMatrix * B.invSqrtPiDiag

/-- Definitional formula for `jacobiMatrix`. -/
theorem jacobiMatrix_def :
    B.jacobiMatrix = B.sqrtPiDiag * B.transitionMatrix * B.invSqrtPiDiag := by
  rw [jacobiMatrix]

/-- Explicit formula `J_{j,k} = √(p^R_j p^L_k)` for `k = j + 1`, `√(p^R_k p^L_j)` for
`j = k + 1`, and `0` otherwise. -/
theorem jacobiMatrix_apply (j k : Fin (n + 1)) :
    B.jacobiMatrix j k =
      if (j : ℕ) + 1 = (k : ℕ) then Real.sqrt (B.pR j * B.pL k)
      else if (k : ℕ) + 1 = (j : ℕ) then Real.sqrt (B.pR k * B.pL j)
      else 0 := by
  rw [jacobiMatrix_def, sqrtPiDiag_def, invSqrtPiDiag_def, mul_diagonal, diagonal_mul,
    transitionMatrix_apply]
  split_ifs with h1 h2
  · have hj_lt : (j : ℕ) < n := by omega
    have hdb := B.detailed_balance ⟨j, hj_lt⟩
    have hjc : (⟨(j : ℕ), hj_lt⟩ : Fin n).castSucc = j := Fin.ext rfl
    have hjs : (⟨(j : ℕ), hj_lt⟩ : Fin n).succ = k := Fin.ext (by simp; omega)
    rw [hjc, hjs] at hdb
    have hpj : 0 < B.pi j := B.pi_pos j
    have hpk : 0 < B.pi k := B.pi_pos k
    have hLpos : 0 < B.pL k := B.left_pos_of_pos (by omega)
    have hpi_k : B.pi k = B.pi j * B.pR j / B.pL k := by
      field_simp [hLpos.ne']
      linarith
    have h_lhs_nn : 0 ≤ Real.sqrt (B.pi j) * B.pR j * (Real.sqrt (B.pi k))⁻¹ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (B.right_nonneg j))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [← Real.sqrt_sq h_lhs_nn]
    congr 1
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpj.le, Real.sq_sqrt hpk.le, hpi_k]
    field_simp [hpj.ne', hLpos.ne']
  · have hk_lt : (k : ℕ) < n := by omega
    have hdb := B.detailed_balance ⟨k, hk_lt⟩
    have hkc : (⟨(k : ℕ), hk_lt⟩ : Fin n).castSucc = k := Fin.ext rfl
    have hks : (⟨(k : ℕ), hk_lt⟩ : Fin n).succ = j := Fin.ext (by simp; omega)
    rw [hkc, hks] at hdb
    have hpj : 0 < B.pi j := B.pi_pos j
    have hpk : 0 < B.pi k := B.pi_pos k
    have hLpos : 0 < B.pL j := B.left_pos_of_pos (by omega)
    have hpi_j : B.pi j = B.pi k * B.pR k / B.pL j := by
      field_simp [hLpos.ne']
      linarith
    have h_lhs_nn : 0 ≤ Real.sqrt (B.pi j) * B.pL j * (Real.sqrt (B.pi k))⁻¹ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hLpos.le)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    rw [← Real.sqrt_sq h_lhs_nn]
    congr 1
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpj.le, Real.sq_sqrt hpk.le, hpi_j]
    field_simp [hpk.ne', hLpos.ne']
  · simp

/-- `B.jacobiMatrix` is symmetric (`Jᵀ = J`). -/
theorem jacobiMatrix_isSymm : B.jacobiMatrix.IsSymm := by
  ext j k
  simp only [transpose_apply, B.jacobiMatrix_apply]
  split_ifs <;> first | omega | rfl

/-- `B.jacobiMatrix` is Hermitian. -/
theorem jacobiMatrix_isHermitian : B.jacobiMatrix.IsHermitian :=
  B.jacobiMatrix_isSymm

/-- Normalized Laplacian matrix `L = I_{n+1} - J`. -/
noncomputable def normLaplacian : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  1 - B.jacobiMatrix

/-- Definitional expansion `L = 1 - J`. -/
theorem normLaplacian_def : B.normLaplacian = 1 - B.jacobiMatrix := by
  rw [normLaplacian]

/-- Similarity identity `L = D_π^{1/2} (I_{n+1} - P) D_π^{-1/2}`. -/
theorem normLaplacian_eq_conj :
    B.normLaplacian = B.sqrtPiDiag * (1 - B.transitionMatrix) * B.invSqrtPiDiag := by
  rw [normLaplacian_def, jacobiMatrix_def]
  simp only [mul_sub, sub_mul, mul_one, B.sqrtPiDiag_mul_invSqrtPiDiag]

/-- `B.normLaplacian` is Hermitian. -/
theorem normLaplacian_isHermitian : B.normLaplacian.IsHermitian := by
  rw [normLaplacian_def]
  exact isHermitian_one.sub B.jacobiMatrix_isHermitian

end Matrices

section CTQW

variable {n : ℕ} (B : BirthDeathChain n)

/-- Continuous-time quantum walk evolution operator `U_CTQW(t) = exp(i t L)`. -/
noncomputable def ctqwOp (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • B.normLaplacian.map Complex.ofRealHom)

/-- Definitional formula for `ctqwOp`. -/
theorem ctqwOp_def (t : ℝ) :
    B.ctqwOp t =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • B.normLaplacian.map Complex.ofRealHom) := by
  rw [ctqwOp]

/-- At `t = 0`, `U_CTQW(0) = 1`. -/
@[simp]
theorem ctqwOp_zero : B.ctqwOp 0 = 1 := by
  simp [ctqwOp_def]

/-- Time-evolution group property `U_CTQW(s + t) = U_CTQW(s) * U_CTQW(t)`. -/
theorem ctqwOp_add (s t : ℝ) : B.ctqwOp (s + t) = B.ctqwOp s * B.ctqwOp t := by
  simp only [ctqwOp_def]
  have hcomm : Commute ((Complex.I * (s : ℂ)) • B.normLaplacian.map Complex.ofRealHom)
      ((Complex.I * (t : ℂ)) • B.normLaplacian.map Complex.ofRealHom) :=
    Commute.smul_right (Commute.smul_left (Commute.refl _) _) _
  rw [Complex.ofReal_add, mul_add, add_smul, Matrix.exp_add_of_commute _ _ hcomm]

/-- Conjugate transpose `U_CTQW(t)ᴴ = U_CTQW(-t)`. -/
theorem ctqwOp_conjTranspose (t : ℝ) : (B.ctqwOp t)ᴴ = B.ctqwOp (-t) := by
  rw [ctqwOp_def, ctqwOp_def, ← Matrix.exp_conjTranspose]
  congr 1
  have hL : (B.normLaplacian.map Complex.ofRealHom).IsHermitian :=
    B.normLaplacian_isHermitian.map Complex.ofRealHom fun x ↦ by simp
  simp only [conjTranspose_smul, hL.eq, Complex.star_def, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg]
  ring_nf

/-- Unitarity `U_CTQW(t) * U_CTQW(t)ᴴ = 1`. -/
@[simp]
theorem ctqwOp_mul_conjTranspose (t : ℝ) : B.ctqwOp t * (B.ctqwOp t)ᴴ = 1 := by
  rw [ctqwOp_conjTranspose, ← ctqwOp_add, add_neg_cancel, ctqwOp_zero]

/-- Unitarity `U_CTQW(t)ᴴ * U_CTQW(t) = 1`. -/
@[simp]
theorem ctqwOp_conjTranspose_mul (t : ℝ) : (B.ctqwOp t)ᴴ * B.ctqwOp t = 1 := by
  rw [ctqwOp_conjTranspose, ← ctqwOp_add, neg_add_cancel, ctqwOp_zero]

/-- Probability `P(X^C_t = j | X^C_0 = 0) = |(U_CTQW(t))_{j,0}|^2`. -/
noncomputable def ctqwProbAt (t : ℝ) (j : Fin (n + 1)) : ℝ :=
  ‖B.ctqwOp t j 0‖ ^ 2

/-- Definitional formula for `ctqwProbAt`. -/
theorem ctqwProbAt_def (t : ℝ) (j : Fin (n + 1)) :
    B.ctqwProbAt t j = ‖B.ctqwOp t j 0‖ ^ 2 := by
  rw [ctqwProbAt]

/-- Nonnegativity of `ctqwProbAt`. -/
theorem ctqwProbAt_nonneg (t : ℝ) (j : Fin (n + 1)) : 0 ≤ B.ctqwProbAt t j := by
  rw [ctqwProbAt_def]
  exact sq_nonneg _

/-- Normalization `∑ j, P(X^C_t = j | X^C_0 = 0) = 1` at every time `t`. -/
@[simp]
theorem sum_ctqwProbAt_eq_one (t : ℝ) : ∑ j : Fin (n + 1), B.ctqwProbAt t j = 1 := by
  have hU := congr_fun (congr_fun (B.ctqwOp_conjTranspose_mul t) 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hU
  have hre := congrArg Complex.re hU
  simp only [conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
  calc ∑ j : Fin (n + 1), B.ctqwProbAt t j
      = ∑ j : Fin (n + 1), (star (B.ctqwOp t j 0) * B.ctqwOp t j 0).re := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ctqwProbAt_def, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            Complex.ofReal_re]
    _ = 1 := hre

/-- Time-averaged CTQW distribution
`p̄_C(j) = lim_{T → ∞} (1/T) ∫_0^T P(X^C_t = j | X^C_0 = 0) dt`. -/
noncomputable def ctqwTimeAvg (j : Fin (n + 1)) : ℝ :=
  Filter.limUnder Filter.atTop (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, B.ctqwProbAt t j)

/-- Definitional formula for `ctqwTimeAvg`. -/
theorem ctqwTimeAvg_def (j : Fin (n + 1)) :
    B.ctqwTimeAvg j =
      Filter.limUnder Filter.atTop (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, B.ctqwProbAt t j) := by
  rw [ctqwTimeAvg]

end CTQW

section Szegedy

variable {n : ℕ} (B : BirthDeathChain n)

/-- Local coin ket `|φ_j⟩ = √(p^L_j)|L⟩ + √(p^R_j)|R⟩`. -/
noncomputable def phiVec (j : Fin (n + 1)) : CoinDir → ℂ
  | .L => (Real.sqrt (B.pL j) : ℂ)
  | .R => (Real.sqrt (B.pR j) : ℂ)

@[simp]
theorem phiVec_left (j : Fin (n + 1)) : B.phiVec j .L = (Real.sqrt (B.pL j) : ℂ) := by
  rw [phiVec]

@[simp]
theorem phiVec_right (j : Fin (n + 1)) : B.phiVec j .R = (Real.sqrt (B.pR j) : ℂ) := by
  rw [phiVec]

/-- Unit-norm property `∑ d, |φ_j(d)|^2 = 1` of `phiVec`. -/
@[simp]
theorem dotProduct_star_phiVec (j : Fin (n + 1)) :
    star (B.phiVec j) ⬝ᵥ B.phiVec j = 1 := by
  simp only [dotProduct, sum_coinDir, Pi.star_apply, phiVec_left, phiVec_right,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (B.left_nonneg j), Real.mul_self_sqrt (B.right_nonneg j),
    ← Complex.ofReal_add, B.add_eq_one j, Complex.ofReal_one]

/-- Local coin operator at vertex `j`: `I_2` at `j = 0, n` and `2 |φ_j⟩⟨φ_j| - I_2`
for `1 ≤ j ≤ n - 1`. -/
noncomputable def localCoin (j : Fin (n + 1)) : Matrix CoinDir CoinDir ℂ :=
  if (j : ℕ) = 0 ∨ (j : ℕ) = n then 1
  else (2 : ℂ) • Matrix.vecMulVec (B.phiVec j) (star (B.phiVec j)) - 1

/-- Definitional formula for `localCoin`. -/
theorem localCoin_def (j : Fin (n + 1)) :
    B.localCoin j =
      if (j : ℕ) = 0 ∨ (j : ℕ) = n then 1
      else (2 : ℂ) • Matrix.vecMulVec (B.phiVec j) (star (B.phiVec j)) - 1 := by
  rw [localCoin]

/-- Definitional formula for `localCoin` at boundary vertex `0`. -/
@[simp]
theorem localCoin_zero : B.localCoin 0 = 1 := by
  simp [localCoin_def]

/-- Definitional formula for `localCoin` at `Fin.last n`. -/
@[simp]
theorem localCoin_last : B.localCoin (Fin.last n) = 1 := by
  simp [localCoin_def]

/-- Definitional formula for `localCoin` at interior vertices `1 ≤ j < n`. -/
theorem localCoin_interior {j : Fin (n + 1)} (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n) :
    B.localCoin j = (2 : ℂ) • Matrix.vecMulVec (B.phiVec j) (star (B.phiVec j)) - 1 := by
  have hnot : ¬ ((j : ℕ) = 0 ∨ (j : ℕ) = n) := by omega
  rw [localCoin_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Each `localCoin j` is Hermitian. -/
theorem localCoin_isHermitian (j : Fin (n + 1)) : (B.localCoin j).IsHermitian := by
  rw [localCoin_def]
  split_ifs
  · exact isHermitian_one
  · refine IsHermitian.sub ?_ isHermitian_one
    rw [IsHermitian, conjTranspose_smul, conjTranspose_vecMulVec, star_star]
    simp

/-- Each `localCoin j` squares to `1`. -/
@[simp]
theorem localCoin_mul_self (j : Fin (n + 1)) : B.localCoin j * B.localCoin j = 1 := by
  rw [localCoin_def]
  split_ifs
  · simp
  · set P : Matrix CoinDir CoinDir ℂ := Matrix.vecMulVec (B.phiVec j) (star (B.phiVec j))
    have hP2 : P * P = P := by
      ext a b
      simp only [P, vecMulVec_apply, Pi.star_apply, Matrix.mul_apply]
      calc ∑ x : CoinDir, B.phiVec j a * star (B.phiVec j x) *
            (B.phiVec j x * star (B.phiVec j b))
          = B.phiVec j a * (∑ x : CoinDir, star (B.phiVec j x) * B.phiVec j x) *
              star (B.phiVec j b) := by
              simp only [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = B.phiVec j a * star (B.phiVec j b) := by
              have hd := B.dotProduct_star_phiVec j
              simp only [dotProduct, Pi.star_apply] at hd
              rw [hd, mul_one]
    rw [sub_mul, mul_sub, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, hP2]
    norm_num
    module

/-- Global coin operator `C = |0⟩⟨0|⊗I_2 + ∑_{j=1}^{n-1} |j⟩⟨j|⊗C_j + |n⟩⟨n|⊗I_2`. -/
noncomputable def coinOp : Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then B.localCoin p.1 p.2 q.2 else 0

/-- Definitional entry formula for `coinOp`. -/
theorem coinOp_apply (j k : Fin (n + 1)) (d e : CoinDir) :
    B.coinOp (j, d) (k, e) = if j = k then B.localCoin j d e else 0 := by
  rw [coinOp, Matrix.of_apply]

/-- `coinOp` is Hermitian. -/
theorem coinOp_isHermitian : B.coinOp.IsHermitian := by
  ext ⟨j, d⟩ ⟨k, e⟩
  simp only [conjTranspose_apply, coinOp_apply]
  by_cases hjk : j = k
  · subst hjk
    have hL := congr_fun (congr_fun (B.localCoin_isHermitian j).eq d) e
    simpa [conjTranspose_apply] using hL
  · simp [hjk, Ne.symm hjk]

/-- `coinOp` squares to `1`. -/
@[simp]
theorem coinOp_mul_self : B.coinOp * B.coinOp = 1 := by
  ext ⟨j, d⟩ ⟨k, e⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [coinOp_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hjk : j = k
  · subst hjk
    rw [Finset.sum_eq_single j]
    · have hc := congr_fun (congr_fun (B.localCoin_mul_self j) d) e
      simpa [Matrix.mul_apply, Matrix.one_apply] using hc
    · intro x _ hx
      simp [Ne.symm hx]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [hjk]
    exact Finset.sum_eq_zero fun x _ ↦ by
      by_cases hjx : j = x
      · subst hjx; simp [hjk]
      · simp [hjx]

/-- `coinOp` is unitary (`C * Cᴴ = 1`). -/
@[simp]
theorem coinOp_mul_conjTranspose : B.coinOp * B.coinOpᴴ = 1 := by
  rw [B.coinOp_isHermitian.eq, B.coinOp_mul_self]

/-- Flip-flop shift permutation on `Fin (n + 1) × CoinDir`, mapping `(j, L) ↔ (j - 1, R)` on
interior arcs and fixing the unused boundary directions `(0, L)` and `(Fin.last n, R)`. -/
@[expose] def shiftPerm (n : ℕ) : Equiv.Perm (Fin (n + 1) × CoinDir) where
  toFun p :=
    match p with
    | (j, .L) => if h : 0 < (j : ℕ) then (⟨(j : ℕ) - 1, by omega⟩, .R) else (0, .L)
    | (j, .R) => if h : (j : ℕ) < n then (⟨(j : ℕ) + 1, by omega⟩, .L) else (Fin.last n, .R)
  invFun p :=
    match p with
    | (j, .L) => if h : 0 < (j : ℕ) then (⟨(j : ℕ) - 1, by omega⟩, .R) else (0, .L)
    | (j, .R) => if h : (j : ℕ) < n then (⟨(j : ℕ) + 1, by omega⟩, .L) else (Fin.last n, .R)
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, d⟩
    cases d <;> dsimp
    · by_cases h1 : 0 < j
      · have h2 : j - 1 < n := by omega
        simp only [h1, ↓reduceDIte, h2]
        exact Prod.ext (Fin.ext (by simp; omega)) rfl
      · have hj0 : j = 0 := by omega
        subst hj0
        simp
    · by_cases h1 : j < n
      · have h2 : 0 < j + 1 := by omega
        simp only [h1, ↓reduceDIte, h2]
        exact Prod.ext (Fin.ext (by simp)) rfl
      · have hjn : j = n := by omega
        subst hjn
        simp only [lt_self_iff_false, ↓reduceDIte, Fin.val_last]
        exact Prod.ext (Fin.ext (by simp)) rfl
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, d⟩
    cases d <;> dsimp
    · by_cases h1 : 0 < j
      · have h2 : j - 1 < n := by omega
        simp only [h1, ↓reduceDIte, h2]
        exact Prod.ext (Fin.ext (by simp; omega)) rfl
      · have hj0 : j = 0 := by omega
        subst hj0
        simp
    · by_cases h1 : j < n
      · have h2 : 0 < j + 1 := by omega
        simp only [h1, ↓reduceDIte, h2]
        exact Prod.ext (Fin.ext (by simp)) rfl
      · have hjn : j = n := by omega
        subst hjn
        simp only [lt_self_iff_false, ↓reduceDIte, Fin.val_last]
        exact Prod.ext (Fin.ext (by simp)) rfl

/-- Evaluation of `shiftPerm` on `(j, L)` with `0 < j`. -/
@[simp]
theorem shiftPerm_left_of_pos (n : ℕ) {j : Fin (n + 1)} (hj : 0 < (j : ℕ)) :
    shiftPerm n (j, .L) = (⟨(j : ℕ) - 1, by omega⟩, .R) := by
  have hj' : 0 < j := Fin.lt_def.mpr hj
  simp [shiftPerm, hj']

/-- Evaluation of `shiftPerm` on `(j, R)` with `j < n`. -/
@[simp]
theorem shiftPerm_right_of_lt (n : ℕ) {j : Fin (n + 1)} (hj : (j : ℕ) < n) :
    shiftPerm n (j, .R) = (⟨(j : ℕ) + 1, by omega⟩, .L) := by
  simp [shiftPerm, hj]

/-- `shiftPerm` is an involution. -/
@[simp]
theorem shiftPerm_involutive (n : ℕ) : Function.Involutive (shiftPerm n) :=
  (shiftPerm n).left_inv

/-- `shiftPerm` fixes `(0, L)`. -/
@[simp]
theorem shiftPerm_zero_left (n : ℕ) : shiftPerm n (0, .L) = (0, .L) := by
  simp [shiftPerm]

/-- `shiftPerm` fixes `(Fin.last n, R)`. -/
@[simp]
theorem shiftPerm_last_right (n : ℕ) : shiftPerm n (Fin.last n, .R) = (Fin.last n, .R) := by
  simp [shiftPerm]

/-- Flip-flop shift operator `S` on `Fin (n + 1) × CoinDir`. -/
noncomputable def shiftOp (n : ℕ) :
    Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℂ :=
  Matrix.of fun p q ↦ if p = shiftPerm n q then 1 else 0

/-- Definitional entry formula for `shiftOp`. -/
theorem shiftOp_apply (n : ℕ) (p q : Fin (n + 1) × CoinDir) :
    shiftOp n p q = if p = shiftPerm n q then 1 else 0 := by
  rw [shiftOp, Matrix.of_apply]

/-- `shiftOp` is Hermitian. -/
theorem shiftOp_isHermitian (n : ℕ) : (shiftOp n).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, shiftOp_apply]
  have hiff : p = shiftPerm n q ↔ q = shiftPerm n p :=
    ⟨fun h ↦ by subst h; exact (shiftPerm_involutive n q).symm,
     fun h ↦ by subst h; exact (shiftPerm_involutive n p).symm⟩
  by_cases h1 : q = shiftPerm n p
  · subst h1
    simp only [shiftPerm_involutive n p, ↓reduceIte, star_one]
  · have h2 : p ≠ shiftPerm n q := mt hiff.mp h1
    simp only [h1, ↓reduceIte, star_zero]
    simp only [h2, ↓reduceIte]

/-- `shiftOp` squares to `1`. -/
@[simp]
theorem shiftOp_mul_self (n : ℕ) : shiftOp n * shiftOp n = 1 := by
  ext p q
  simp only [Matrix.mul_apply, shiftOp_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (shiftPerm n p)]
  · simp only [shiftPerm_involutive n p, ↓reduceIte, one_mul]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : shiftPerm n p ≠ shiftPerm n q := fun h ↦ hpq ((shiftPerm n).injective h)
      simp [hne, hpq]
  · intro x _ hx
    have hne : p ≠ shiftPerm n x := by
      intro h
      apply hx
      simpa [h] using (shiftPerm_involutive n x).symm
    simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Action of `shiftOp` on basis vectors `Pi.single q 1`. -/
theorem shiftOp_mulVec_single (n : ℕ) (q : Fin (n + 1) × CoinDir) :
    shiftOp n *ᵥ Pi.single q 1 = Pi.single (shiftPerm n q) 1 := by
  ext p
  simp [shiftOp_apply, Pi.single_apply]

/-- Szegedy discrete-time quantum walk step operator `U = S C`. -/
noncomputable def dtqwStep : Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℂ :=
  shiftOp n * B.coinOp

/-- Definitional formula for `dtqwStep`. -/
theorem dtqwStep_def : B.dtqwStep = shiftOp n * B.coinOp := by
  rw [dtqwStep]

/-- Unitarity `U * Uᴴ = 1` of the Szegedy walk step operator `U = S C`. -/
@[simp]
theorem dtqwStep_mul_conjTranspose : B.dtqwStep * B.dtqwStepᴴ = 1 := by
  rw [dtqwStep_def, conjTranspose_mul, (shiftOp_isHermitian n).eq, B.coinOp_isHermitian.eq]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B.coinOp, B.coinOp_mul_self, one_mul,
    shiftOp_mul_self]

/-- Unitarity `Uᴴ * U = 1` of the Szegedy walk step operator `U = S C`. -/
@[simp]
theorem dtqwStep_conjTranspose_mul : B.dtqwStepᴴ * B.dtqwStep = 1 := by
  rw [dtqwStep_def, conjTranspose_mul, (shiftOp_isHermitian n).eq, B.coinOp_isHermitian.eq]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (shiftOp n), shiftOp_mul_self, one_mul,
    B.coinOp_mul_self]

/-- Discrete-time evolution operator `U_DTQW(t) = (S C)^t`. -/
noncomputable def dtqwOp (t : ℕ) : Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℂ :=
  B.dtqwStep ^ t

/-- Definitional formula for `dtqwOp`. -/
theorem dtqwOp_def (t : ℕ) : B.dtqwOp t = B.dtqwStep ^ t := by
  rw [dtqwOp]

/-- Unitarity `U_DTQW(t)ᴴ * U_DTQW(t) = 1`. -/
@[simp]
theorem dtqwOp_conjTranspose_mul (t : ℕ) : (B.dtqwOp t)ᴴ * B.dtqwOp t = 1 := by
  rw [dtqwOp_def]
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, conjTranspose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B.dtqwStep ^ k)ᴴ, ih, one_mul,
      B.dtqwStep_conjTranspose_mul]

/-- Probability `P(X^D_t = j | X^D_0 = 0) = |(U^t)_{(j,L),(0,R)}|^2 + |(U^t)_{(j,R),(0,R)}|^2`. -/
noncomputable def dtqwProbAt (t : ℕ) (j : Fin (n + 1)) : ℝ :=
  ‖B.dtqwOp t (j, .L) (0, .R)‖ ^ 2 + ‖B.dtqwOp t (j, .R) (0, .R)‖ ^ 2

/-- Definitional formula for `dtqwProbAt`. -/
theorem dtqwProbAt_def (t : ℕ) (j : Fin (n + 1)) :
    B.dtqwProbAt t j =
      ‖B.dtqwOp t (j, .L) (0, .R)‖ ^ 2 + ‖B.dtqwOp t (j, .R) (0, .R)‖ ^ 2 := by
  rw [dtqwProbAt]

/-- Nonnegativity of `dtqwProbAt`. -/
theorem dtqwProbAt_nonneg (t : ℕ) (j : Fin (n + 1)) : 0 ≤ B.dtqwProbAt t j := by
  rw [dtqwProbAt_def]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Normalization `∑ j, P(X^D_t = j | X^D_0 = 0) = 1` at every step `t : ℕ`. -/
@[simp]
theorem sum_dtqwProbAt_eq_one (t : ℕ) : ∑ j : Fin (n + 1), B.dtqwProbAt t j = 1 := by
  have hU := congr_fun (congr_fun (B.dtqwOp_conjTranspose_mul t) (0, .R)) (0, .R)
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hU
  have hre := congrArg Complex.re hU
  simp only [conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
  rw [Fintype.sum_prod_type] at hre
  calc ∑ j : Fin (n + 1), B.dtqwProbAt t j
      = ∑ j : Fin (n + 1), ∑ d : CoinDir,
          (star (B.dtqwOp t (j, d) (0, .R)) * B.dtqwOp t (j, d) (0, .R)).re := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [sum_coinDir, dtqwProbAt_def, Complex.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = 1 := hre

/-- Time-averaged DTQW distribution
`p̄_D(j) = lim_{T → ∞} (1/T) ∑_{t=0}^{T-1} P(X^D_t = j | X^D_0 = 0)`. -/
noncomputable def dtqwTimeAvg (j : Fin (n + 1)) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.dtqwProbAt t j)

/-- Definitional formula for `dtqwTimeAvg`. -/
theorem dtqwTimeAvg_def (j : Fin (n + 1)) :
    B.dtqwTimeAvg j =
      Filter.limUnder Filter.atTop
        (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, B.dtqwProbAt t j) := by
  rw [dtqwTimeAvg]

end Szegedy

end BirthDeathChain

/-- Concrete non-degenerate family of space-homogeneous birth-and-death chains with interior
right-transition probability `p ∈ (0, 1)` (left probability `1 - p`). -/
noncomputable def biasedChain (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    BirthDeathChain n where
  one_le := hn
  pL j := if (j : ℕ) = 0 then 0 else if (j : ℕ) = n then 1 else 1 - p
  pR j := if (j : ℕ) = 0 then 1 else if (j : ℕ) = n then 0 else p
  add_eq_one j := by
    have hne : n ≠ 0 := Nat.ne_of_gt hn
    by_cases h0 : (j : ℕ) = 0
    · simp [h0]
    · by_cases hn' : (j : ℕ) = n <;> simp [h0, hn', hne]
  right_zero := by simp
  left_last := by
    have hne : n ≠ 0 := Nat.ne_of_gt hn
    simp [hne]
  interior_left_pos j hj0 hjn := by
    have h0 : (j : ℕ) ≠ 0 := Nat.ne_of_gt hj0
    have hn' : (j : ℕ) ≠ n := Nat.ne_of_lt hjn
    simp [h0, hn', hp1]
  interior_left_lt_one j hj0 hjn := by
    have h0 : (j : ℕ) ≠ 0 := Nat.ne_of_gt hj0
    have hn' : (j : ℕ) ≠ n := Nat.ne_of_lt hjn
    simp [h0, hn', hp0]

@[simp]
theorem biasedChain_pR_interior (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {j : Fin (n + 1)} (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n) :
    (biasedChain n hn p hp0 hp1).pR j = p := by
  have h0 : j ≠ 0 := fun h ↦ by subst h; simp at hj0
  have hn' : (j : ℕ) ≠ n := Nat.ne_of_lt hjn
  simp [biasedChain, h0, hn']

@[simp]
theorem biasedChain_pL_interior (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {j : Fin (n + 1)} (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n) :
    (biasedChain n hn p hp0 hp1).pL j = 1 - p := by
  have h0 : j ≠ 0 := fun h ↦ by subst h; simp at hj0
  have hn' : (j : ℕ) ≠ n := Nat.ne_of_lt hjn
  simp [biasedChain, h0, hn']

end Papers.arxiv_2301_00283
