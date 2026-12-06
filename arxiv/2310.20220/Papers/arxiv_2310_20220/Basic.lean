module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, Akihiro Narimatsu, "A Spectral
   Analysis of The Correlated Random Walk", arXiv:2310.20220, https://arxiv.org/abs/2310.20220.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Correlated Random Walk on the Path: State Space, Operators, and Coin Eigenvectors

This module formalizes Section 2 and the local coin spectral decomposition
from the opening of Section 3 of Ide and Narimatsu (`arXiv:2310.20220v1`).

## Main declarations

- `Papers.arxiv_2310_20220.CoinDir`: Left (`L`) and right (`R`) chirality basis states.
- `Papers.arxiv_2310_20220.StateSpace`: The `2(n + 1)`-dimensional real state space
  `Fin (n + 1) × CoinDir → ℝ`, with position marginal probability `posProb` and probability
  distribution predicate `IsProbDist`.
- `Papers.arxiv_2310_20220.CRWPath`: Parameters `(pL, pR)` defining a correlated random walk on
  the path `P_{n+1}` (`1 ≤ n`) with `0 ≤ pL x < 1`, `0 < pR x ≤ 1`, and `0 < |pL x - pR x| < 1`.
- `Papers.arxiv_2310_20220.CRWPath.coinMat`, `CRWPath.coinOp`, `shiftOp`, `CRWPath.evolOp`:
  The local `2 × 2` coin matrices `C_x`, global coin operator `C`, reflecting shift operator `S`,
  and time evolution operator `U = S * C`.
- `Papers.arxiv_2310_20220.CRWPath.rightEig1`, `leftEig1`, `rightEig2`, `CRWPath.leftEig2`,
  `CRWPath.coinMat_eq_rankOne_add_one`: Right and left eigenvectors and rank-one decomposition of
  `C_x`.

## Source correspondence

Corresponds to `main.tex` (Section 2 and Section 3, `Eq. (1)`):
- Section 2 (lines 79–105): `CoinDir`, `StateSpace`, `CRWPath`, `coinOp`, `shiftOp`,
  `evolOp`, `posProb`, `IsProbDist`.
- `Eq. (1)` (lines 108–136): `CRWPath.nu2`, `rightEig1`, `leftEig1`, `rightEig2`,
  `CRWPath.leftEig2`, `CRWPath.qL`, `CRWPath.qR`, and `CRWPath.coinMat_eq_rankOne_add_one`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_20220

noncomputable section

/-! ### 1. Chirality States and State Space -/

/-- Left (`L`) and right (`R`) chirality states of the correlated random walk on the path. -/
inductive CoinDir : Type
  | L
  | R
  deriving DecidableEq, Repr

/-- Equivalence between `CoinDir` and `Fin 2` (`L ↦ 0`, `R ↦ 1`). -/
private def coinDirEquivFin2 : CoinDir ≃ Fin 2 where
  toFun
    | .L => 0
    | .R => 1
  invFun i := if i = 0 then .L else .R
  left_inv j := by cases j <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype CoinDir where
  elems := {.L, .R}
  complete j := by cases j <;> simp

@[simp]
theorem card_coinDir : Fintype.card CoinDir = 2 := by
  rw [Fintype.card_congr coinDirEquivFin2, Fintype.card_fin]

@[simp]
theorem sum_coinDir (f : CoinDir → ℝ) : ∑ j : CoinDir, f j = f .L + f .R := by
  rw [← Equiv.sum_comp coinDirEquivFin2.symm, Fin.sum_univ_two]
  rfl

/-- State space `𝒮_{n+1}` of the correlated random walk on `P_{n+1}`, spanned by `|x⟩ ⊗ |J⟩`
for `x ∈ {0, ..., n}` and `J ∈ {L, R}`. -/
abbrev StateSpace (n : ℕ) : Type := Fin (n + 1) × CoinDir → ℝ

/-- Standard basis state `|x, J⟩ = |x⟩ ⊗ |J⟩` in `StateSpace n`. -/
def basisState {n : ℕ} (x : Fin (n + 1)) (j : CoinDir) : StateSpace n :=
  Pi.single (x, j) 1

/-- Definitional expansion of `basisState`. -/
theorem basisState_def {n : ℕ} (x : Fin (n + 1)) (j : CoinDir) :
    basisState x j = Pi.single (x, j) 1 := by rfl

@[simp]
theorem basisState_apply_self {n : ℕ} (x : Fin (n + 1)) (j : CoinDir) :
    basisState x j (x, j) = 1 := by
  simp [basisState_def]

@[simp]
theorem basisState_apply_ne {n : ℕ} {x y : Fin (n + 1)} {j k : CoinDir}
    (h : (y, k) ≠ (x, j)) : basisState x j (y, k) = 0 := by
  simp [basisState_def, h]

/-- Marginal position probability `ℙ_{|ψ⟩}(X = x) = {⟨x| ⊗ (⟨L| + ⟨R|)} |ψ⟩` at vertex `x`. -/
def posProb {n : ℕ} (ψ : StateSpace n) (x : Fin (n + 1)) : ℝ :=
  ψ (x, .L) + ψ (x, .R)

/-- Definitional expansion of `posProb`. -/
theorem posProb_def {n : ℕ} (ψ : StateSpace n) (x : Fin (n + 1)) :
    posProb ψ x = ψ (x, .L) + ψ (x, .R) := by rfl

@[simp]
theorem posProb_add {n : ℕ} (ψ φ : StateSpace n) (x : Fin (n + 1)) :
    posProb (ψ + φ) x = posProb ψ x + posProb φ x := by
  simp only [posProb_def, Pi.add_apply]; ring

@[simp]
theorem posProb_smul {n : ℕ} (c : ℝ) (ψ : StateSpace n) (x : Fin (n + 1)) :
    posProb (c • ψ) x = c * posProb ψ x := by
  simp only [posProb_def, Pi.smul_apply, smul_eq_mul]; ring

theorem sum_posProb_eq_sum {n : ℕ} (ψ : StateSpace n) :
    ∑ x : Fin (n + 1), posProb ψ x = ∑ s : Fin (n + 1) × CoinDir, ψ s := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [posProb_def, sum_coinDir]

/-- Predicate asserting that `ψ : StateSpace n` is a probability distribution over
`V_{n+1} × {L, R}`. -/
def IsProbDist {n : ℕ} (ψ : StateSpace n) : Prop :=
  (∀ s, 0 ≤ ψ s) ∧ ∑ s, ψ s = 1

/-- Definitional expansion of `IsProbDist`. -/
theorem isProbDist_def {n : ℕ} (ψ : StateSpace n) :
    IsProbDist ψ ↔ (∀ s, 0 ≤ ψ s) ∧ ∑ s, ψ s = 1 := by rfl

theorem IsProbDist.sum_posProb_eq_one {n : ℕ} {ψ : StateSpace n} (hψ : IsProbDist ψ) :
    ∑ x : Fin (n + 1), posProb ψ x = 1 := by
  rw [sum_posProb_eq_sum, hψ.2]

/-! ### 2. CRW Path Parameters and Operators `C`, `S`, `U = S * C` -/

/-- Parameters defining a correlated random walk on the path `P_{n+1}` (`1 ≤ n`) with
non-degenerate, irreducible coin transition probabilities `pL x ∈ [0, 1)` and `pR x ∈ (0, 1]`. -/
structure CRWPath (n : ℕ) : Type where
  /-- The path `P_{n+1}` has at least one edge (`1 ≤ n`). -/
  hn : 1 ≤ n
  /-- Probability of moving left after arriving from the left at vertex `x`. -/
  pL : Fin (n + 1) → ℝ
  /-- Probability of moving left after arriving from the right at vertex `x`. -/
  pR : Fin (n + 1) → ℝ
  /-- Nonnegativity `0 ≤ p_{x,L}`. -/
  pL_nonneg : ∀ x, 0 ≤ pL x
  /-- Strict upper bound `p_{x,L} < 1` ensuring irreducibility of `U`. -/
  pL_lt_one : ∀ x, pL x < 1
  /-- Strict positivity `0 < p_{x,R}` ensuring irreducibility of `U`. -/
  pR_pos : ∀ x, 0 < pR x
  /-- Upper bound `p_{x,R} ≤ 1`. -/
  pR_le_one : ∀ x, pR x ≤ 1
  /-- Non-triviality `0 < |p_{x,L} - p_{x,R}|`. -/
  abs_diff_pos : ∀ x, 0 < |pL x - pR x|
  /-- Non-degeneracy `|p_{x,L} - p_{x,R}| < 1`. -/
  abs_diff_lt_one : ∀ x, |pL x - pR x| < 1

namespace CRWPath

variable {n : ℕ} (w : CRWPath n)

/-- Second eigenvalue `ν_{2,x} = p_{x,L} - p_{x,R}` of the coin matrix `C_x`. -/
def nu2 (x : Fin (n + 1)) : ℝ := w.pL x - w.pR x

/-- Definitional expansion of `CRWPath.nu2`. -/
theorem nu2_def (x : Fin (n + 1)) : w.nu2 x = w.pL x - w.pR x := by rfl

theorem nu2_ne_zero (x : Fin (n + 1)) : w.nu2 x ≠ 0 :=
  abs_pos.mp (w.abs_diff_pos x)

theorem abs_nu2_lt_one (x : Fin (n + 1)) : |w.nu2 x| < 1 :=
  w.abs_diff_lt_one x

theorem neg_one_lt_nu2 (x : Fin (n + 1)) : -1 < w.nu2 x :=
  (abs_lt.mp (w.abs_nu2_lt_one x)).1

theorem nu2_lt_one (x : Fin (n + 1)) : w.nu2 x < 1 :=
  (abs_lt.mp (w.abs_nu2_lt_one x)).2

theorem one_sub_nu2_pos (x : Fin (n + 1)) : 0 < 1 - w.nu2 x :=
  sub_pos.mpr (w.nu2_lt_one x)

theorem one_sub_nu2_ne_zero (x : Fin (n + 1)) : 1 - w.nu2 x ≠ 0 :=
  (w.one_sub_nu2_pos x).ne'

/-- Local `2 × 2` coin matrix `C_x` at vertex `x`: column `L` is `(p_{x,L}, 1 - p_{x,L})^T` and
column `R` is `(p_{x,R}, 1 - p_{x,R})^T`. -/
def coinMat (x : Fin (n + 1)) : Matrix CoinDir CoinDir ℝ :=
  Matrix.of fun j k ↦
    match j, k with
    | .L, .L => w.pL x
    | .L, .R => w.pR x
    | .R, .L => 1 - w.pL x
    | .R, .R => 1 - w.pR x

/-- Definitional expansion of `CRWPath.coinMat`. -/
theorem coinMat_def (x : Fin (n + 1)) :
    w.coinMat x = Matrix.of fun j k ↦
      match j, k with
      | .L, .L => w.pL x
      | .L, .R => w.pR x
      | .R, .L => 1 - w.pL x
      | .R, .R => 1 - w.pR x := by rfl

@[simp]
theorem coinMat_L_L (x : Fin (n + 1)) : w.coinMat x .L .L = w.pL x := by rfl

@[simp]
theorem coinMat_L_R (x : Fin (n + 1)) : w.coinMat x .L .R = w.pR x := by rfl

@[simp]
theorem coinMat_R_L (x : Fin (n + 1)) : w.coinMat x .R .L = 1 - w.pL x := by rfl

@[simp]
theorem coinMat_R_R (x : Fin (n + 1)) : w.coinMat x .R .R = 1 - w.pR x := by rfl

theorem coinMat_nonneg (x : Fin (n + 1)) (j k : CoinDir) : 0 ≤ w.coinMat x j k := by
  cases j <;> cases k
  · exact w.pL_nonneg x
  · exact (w.pR_pos x).le
  · simp only [coinMat_R_L]; linarith [w.pL_lt_one x]
  · simp only [coinMat_R_R]; linarith [w.pR_le_one x]

theorem sum_coinMat_col (x : Fin (n + 1)) (k : CoinDir) :
    ∑ j : CoinDir, w.coinMat x j k = 1 := by
  rw [sum_coinDir]
  cases k <;> simp

/-- Block-diagonal coin operator `C = ∑_{x=0}^n |x⟩⟨x| ⊗ C_x` on `StateSpace n`. -/
def coinOp : Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℝ :=
  Matrix.of fun s t ↦ if s.1 = t.1 then w.coinMat s.1 s.2 t.2 else 0

/-- Definitional expansion of `CRWPath.coinOp`. -/
theorem coinOp_def :
    w.coinOp = Matrix.of fun s t ↦ if s.1 = t.1 then w.coinMat s.1 s.2 t.2 else 0 := by rfl

@[simp]
theorem coinOp_apply_same (x : Fin (n + 1)) (j k : CoinDir) :
    w.coinOp (x, j) (x, k) = w.coinMat x j k := by
  simp [coinOp_def]

@[simp]
theorem coinOp_apply_ne {x y : Fin (n + 1)} (h : x ≠ y) (j k : CoinDir) :
    w.coinOp (x, j) (y, k) = 0 := by
  simp [coinOp_def, h]

theorem coinOp_mulVec (ψ : StateSpace n) (x : Fin (n + 1)) (j : CoinDir) :
    (w.coinOp *ᵥ ψ) (x, j) = ∑ k : CoinDir, w.coinMat x j k * ψ (x, k) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hyx.symm]
  · intro hx; exact absurd (Finset.mem_univ x) hx

end CRWPath

/-! ### 3. Reflecting Shift Operator `S` and Time Evolution `U = S * C` -/

/-- Underlying permutation `shiftStep n` of basis states `|x, J⟩` under the reflecting shift `S`:
- `(x, R) ↦ (x + 1, L)` if `x < n`, and `(n, R) ↦ (n, R)`;
- `(x, L) ↦ (x - 1, R)` if `0 < x`, and `(0, L) ↦ (0, L)`. -/
def shiftStep (n : ℕ) (s : Fin (n + 1) × CoinDir) : Fin (n + 1) × CoinDir :=
  match s with
  | (x, .R) => if h : x.1 < n then (⟨x.1 + 1, by omega⟩, .L) else (x, .R)
  | (x, .L) => if h : 0 < x.1 then (⟨x.1 - 1, by omega⟩, .R) else (x, .L)

/-- Definitional expansion of `shiftStep`. -/
theorem shiftStep_def (n : ℕ) (s : Fin (n + 1) × CoinDir) :
    shiftStep n s = match s with
      | (x, .R) => if h : x.1 < n then (⟨x.1 + 1, by omega⟩, .L) else (x, .R)
      | (x, .L) => if h : 0 < x.1 then (⟨x.1 - 1, by omega⟩, .R) else (x, .L) := by rfl

@[simp]
theorem shiftStep_R_of_lt {n : ℕ} (x : Fin (n + 1)) (h : x.1 < n) :
    shiftStep n (x, .R) = (⟨x.1 + 1, by omega⟩, .L) := by
  simp [shiftStep_def, h]

@[simp]
theorem shiftStep_R_of_not_lt {n : ℕ} (x : Fin (n + 1)) (h : ¬ x.1 < n) :
    shiftStep n (x, .R) = (x, .R) := by
  simp [shiftStep_def, h]

@[simp]
theorem shiftStep_L_of_pos {n : ℕ} (x : Fin (n + 1)) (h : 0 < x.1) :
    shiftStep n (x, .L) = (⟨x.1 - 1, by omega⟩, .R) := by
  simp [shiftStep_def, h]

@[simp]
theorem shiftStep_L_of_not_pos {n : ℕ} (x : Fin (n + 1)) (h : ¬ 0 < x.1) :
    shiftStep n (x, .L) = (x, .L) := by
  simp [shiftStep_def, h]

/-- `shiftStep n` is an involution (`S^2 = I`). -/
theorem shiftStep_involutive (n : ℕ) : Function.Involutive (shiftStep n) := by
  rintro ⟨x, j⟩
  cases j with
  | R =>
    by_cases h : x.1 < n
    · rw [shiftStep_R_of_lt x h, shiftStep_L_of_pos _ (by dsimp; omega)]
      simp only [Prod.mk.injEq, Fin.ext_iff, and_true]
      omega
    · rw [shiftStep_R_of_not_lt x h, shiftStep_R_of_not_lt x h]
  | L =>
    by_cases h : 0 < x.1
    · rw [shiftStep_L_of_pos x h, shiftStep_R_of_lt _ (by dsimp; omega)]
      simp only [Prod.mk.injEq, Fin.ext_iff, and_true]
      omega
    · rw [shiftStep_L_of_not_pos x h, shiftStep_L_of_not_pos x h]

/-- Reflecting shift operator `S` on `StateSpace n`. -/
def shiftOp (n : ℕ) : Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℝ :=
  Matrix.of fun s t ↦ if shiftStep n t = s then 1 else 0

/-- Definitional expansion of `shiftOp`. -/
theorem shiftOp_def (n : ℕ) :
    shiftOp n = Matrix.of fun s t ↦ if shiftStep n t = s then 1 else 0 := by rfl

@[simp]
theorem shiftOp_mulVec (n : ℕ) (ψ : StateSpace n) (s : Fin (n + 1) × CoinDir) :
    (shiftOp n *ᵥ ψ) s = ψ (shiftStep n s) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (shiftStep n s)]
  · simp [shiftOp_def, shiftStep_involutive n s]
  · intro t _ hts
    have hne : shiftStep n t ≠ s := fun h ↦ hts (by rw [← h, shiftStep_involutive n t])
    simp [shiftOp_def, hne]
  · intro hs; exact absurd (Finset.mem_univ _) hs

@[simp]
theorem shiftOp_mul_self (n : ℕ) : shiftOp n * shiftOp n = 1 := by
  ext s t
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (shiftStep n s)]
  · by_cases h : s = t
    · subst h; simp [shiftOp_def, shiftStep_involutive n s]
    · have hne : shiftStep n t ≠ shiftStep n s :=
        fun heq ↦ h ((shiftStep_involutive n).injective heq.symm)
      simp [shiftOp_def, h, hne]
  · intro u _ hus
    have hne : shiftStep n u ≠ s := fun heq ↦ hus (by rw [← heq, shiftStep_involutive n u])
    simp [shiftOp_def, hne]
  · intro hs; exact absurd (Finset.mem_univ _) hs

theorem shiftOp_isSymm (n : ℕ) : (shiftOp n).IsSymm := by
  ext s t
  rw [Matrix.transpose_apply, shiftOp_def]
  simp only [Matrix.of_apply]
  have hiff : shiftStep n s = t ↔ shiftStep n t = s :=
    ⟨fun h ↦ by rw [← h, shiftStep_involutive n s], fun h ↦ by rw [← h, shiftStep_involutive n t]⟩
  simp [hiff]

theorem sum_shiftOp_mulVec (n : ℕ) (ψ : StateSpace n) :
    ∑ s : Fin (n + 1) × CoinDir, (shiftOp n *ᵥ ψ) s = ∑ s : Fin (n + 1) × CoinDir, ψ s := by
  simp_rw [shiftOp_mulVec]
  exact Equiv.sum_comp (shiftStep_involutive n).toPerm ψ

theorem dotProduct_shiftOp_mulVec (n : ℕ) (ψ φ : StateSpace n) :
    (shiftOp n *ᵥ ψ) ⬝ᵥ (shiftOp n *ᵥ φ) = ψ ⬝ᵥ φ := by
  simp only [dotProduct, shiftOp_mulVec]
  exact Equiv.sum_comp (shiftStep_involutive n).toPerm (fun s ↦ ψ s * φ s)

namespace CRWPath

variable {n : ℕ} (w : CRWPath n)

/-- Time evolution operator `U = S * C` of the correlated random walk on `P_{n+1}`. -/
def evolOp : Matrix (Fin (n + 1) × CoinDir) (Fin (n + 1) × CoinDir) ℝ :=
  shiftOp n * w.coinOp

/-- Definitional expansion of `CRWPath.evolOp`. -/
theorem evolOp_def : w.evolOp = shiftOp n * w.coinOp := by rfl

theorem evolOp_mulVec (ψ : StateSpace n) :
    w.evolOp *ᵥ ψ = shiftOp n *ᵥ (w.coinOp *ᵥ ψ) := by
  rw [evolOp_def, Matrix.mulVec_mulVec]

theorem evolOp_apply (s t : Fin (n + 1) × CoinDir) :
    w.evolOp s t = w.coinOp (shiftStep n s) t := by
  rw [evolOp_def, Matrix.mul_apply, Finset.sum_eq_single (shiftStep n s)]
  · simp [shiftOp_def, shiftStep_involutive n s]
  · intro u _ hus
    have hne : shiftStep n u ≠ s := fun heq ↦ hus (by rw [← heq, shiftStep_involutive n u])
    simp [shiftOp_def, hne]
  · intro hs; exact absurd (Finset.mem_univ _) hs

theorem evolOp_nonneg (s t : Fin (n + 1) × CoinDir) : 0 ≤ w.evolOp s t := by
  rw [w.evolOp_apply, coinOp_def, Matrix.of_apply]
  split_ifs
  · exact w.coinMat_nonneg _ _ _
  · exact le_rfl

theorem sum_evolOp_col_eq_one (t : Fin (n + 1) × CoinDir) :
    ∑ s : Fin (n + 1) × CoinDir, w.evolOp s t = 1 := by
  simp_rw [w.evolOp_apply]
  have hperm := Equiv.sum_comp (shiftStep_involutive n).toPerm (fun u ↦ w.coinOp u t)
  dsimp at hperm
  rcases t with ⟨x₀, k₀⟩
  rw [hperm, Fintype.sum_prod_type, Finset.sum_eq_single x₀]
  · simp only [coinOp_apply_same, sum_coinMat_col]
  · intro x _ hxt
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact w.coinOp_apply_ne hxt j k₀
  · intro ht; exact absurd (Finset.mem_univ _) ht

/-- `U` preserves probability distributions on `V_{n+1} × {L, R}`. -/
theorem evolOp_preserves_isProbDist {ψ : StateSpace n} (hψ : IsProbDist ψ) :
    IsProbDist (w.evolOp *ᵥ ψ) := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (w.evolOp_nonneg s t) (hψ.1 t)
  · simp_rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    calc ∑ t, ∑ s, w.evolOp s t * ψ t
        = ∑ t, (∑ s, w.evolOp s t) * ψ t := by
          refine Finset.sum_congr rfl fun t _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ t, ψ t := by simp [w.sum_evolOp_col_eq_one]
      _ = 1 := hψ.2

/-- Every iterate `U^t` preserves probability distributions on `V_{n+1} × {L, R}`. -/
theorem evolOp_pow_preserves_isProbDist (t : ℕ) {ψ : StateSpace n} (hψ : IsProbDist ψ) :
    IsProbDist ((w.evolOp ^ t) *ᵥ ψ) := by
  induction t with
  | zero => simpa using hψ
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact w.evolOp_preserves_isProbDist ih

/-! ### 4. Local Coin Eigenvectors and Spectral Decomposition of `C_x` -/

end CRWPath

/-- Left eigenvector `⟨q_{1,x}| = [1, 1]` of `C_x` for eigenvalue `ν_{1,x} = 1`. -/
def leftEig1 : CoinDir → ℝ
  | .L => 1
  | .R => 1

/-- Definitional expansion of `leftEig1`. -/
theorem leftEig1_def : leftEig1 = fun (_ : CoinDir) ↦ (1 : ℝ) := by
  ext j; cases j <;> rfl

@[simp]
theorem leftEig1_apply (j : CoinDir) : leftEig1 j = 1 := by
  cases j <;> rfl

/-- Right eigenvector `|w_2⟩ = (1 / √2) [1, -1]^T` of `C_x` for eigenvalue `ν_{2,x}`. -/
def rightEig2 : CoinDir → ℝ
  | .L => 1 / Real.sqrt 2
  | .R => -1 / Real.sqrt 2

/-- Definitional expansion of `rightEig2`. -/
theorem rightEig2_def :
    rightEig2 =
      fun j : CoinDir ↦ match j with | .L => 1 / Real.sqrt 2 | .R => -1 / Real.sqrt 2 := by
  rfl

@[simp]
theorem rightEig2_L : rightEig2 .L = 1 / Real.sqrt 2 := by rfl

@[simp]
theorem rightEig2_R : rightEig2 .R = -1 / Real.sqrt 2 := by rfl

namespace CRWPath

variable {n : ℕ} (w : CRWPath n)

/-- Right eigenvector `|w_{1,x}⟩ = (1 - ν_{2,x})^{-1} [p_{x,R}, 1 - p_{x,L}]^T` of `C_x` for
eigenvalue `ν_{1,x} = 1`. -/
def rightEig1 (x : Fin (n + 1)) : CoinDir → ℝ
  | .L => w.pR x / (1 - w.nu2 x)
  | .R => (1 - w.pL x) / (1 - w.nu2 x)

/-- Definitional expansion of `CRWPath.rightEig1`. -/
theorem rightEig1_def (x : Fin (n + 1)) :
    w.rightEig1 x = fun j : CoinDir ↦
      match j with
      | .L => w.pR x / (1 - w.nu2 x)
      | .R => (1 - w.pL x) / (1 - w.nu2 x) := by rfl

@[simp]
theorem rightEig1_L (x : Fin (n + 1)) : w.rightEig1 x .L = w.pR x / (1 - w.nu2 x) := by rfl

@[simp]
theorem rightEig1_R (x : Fin (n + 1)) :
    w.rightEig1 x .R = (1 - w.pL x) / (1 - w.nu2 x) := by rfl

/-- Left eigenvector coordinate `q_x(L) = √2 (1 - p_{x,L}) / (1 - ν_{2,x})`. -/
def qL (x : Fin (n + 1)) : ℝ :=
  Real.sqrt 2 * (1 - w.pL x) / (1 - w.nu2 x)

/-- Definitional expansion of `CRWPath.qL`. -/
theorem qL_def (x : Fin (n + 1)) :
    w.qL x = Real.sqrt 2 * (1 - w.pL x) / (1 - w.nu2 x) := by rfl

/-- Left eigenvector coordinate `q_x(R) = -√2 p_{x,R} / (1 - ν_{2,x})`. -/
def qR (x : Fin (n + 1)) : ℝ :=
  -Real.sqrt 2 * w.pR x / (1 - w.nu2 x)

/-- Definitional expansion of `CRWPath.qR`. -/
theorem qR_def (x : Fin (n + 1)) :
    w.qR x = -Real.sqrt 2 * w.pR x / (1 - w.nu2 x) := by rfl

/-- Left eigenvector `⟨q_{2,x}| = [q_x(L), q_x(R)]` of `C_x` for eigenvalue `ν_{2,x}`. -/
def leftEig2 (x : Fin (n + 1)) : CoinDir → ℝ
  | .L => w.qL x
  | .R => w.qR x

/-- Definitional expansion of `CRWPath.leftEig2`. -/
theorem leftEig2_def (x : Fin (n + 1)) :
    w.leftEig2 x = fun j : CoinDir ↦ match j with | .L => w.qL x | .R => w.qR x := by rfl

@[simp]
theorem leftEig2_L (x : Fin (n + 1)) : w.leftEig2 x .L = w.qL x := by rfl

@[simp]
theorem leftEig2_R (x : Fin (n + 1)) : w.leftEig2 x .R = w.qR x := by rfl

theorem qL_pos (x : Fin (n + 1)) : 0 < w.qL x := by
  rw [qL_def]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (sub_pos.mpr (w.pL_lt_one x)))
    (w.one_sub_nu2_pos x)

theorem neg_qR_pos (x : Fin (n + 1)) : 0 < -w.qR x := by
  rw [qR_def]
  simp only [neg_div, neg_mul, neg_neg]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (w.pR_pos x)) (w.one_sub_nu2_pos x)

theorem qR_neg (x : Fin (n + 1)) : w.qR x < 0 :=
  neg_pos.mp (w.neg_qR_pos x)

/-- Fundamental identity `q_x(L) - q_x(R) = √2` (line 136 of `main.tex`). -/
theorem qL_sub_qR_eq_sqrt_two (x : Fin (n + 1)) : w.qL x - w.qR x = Real.sqrt 2 := by
  have h1 : 1 - w.nu2 x ≠ 0 := w.one_sub_nu2_ne_zero x
  rw [qL_def, qR_def]
  field_simp [h1]
  rw [nu2_def]
  ring

theorem coinMat_mulVec_rightEig1 (x : Fin (n + 1)) :
    w.coinMat x *ᵥ w.rightEig1 x = w.rightEig1 x := by
  have h1 : 1 - w.nu2 x ≠ 0 := w.one_sub_nu2_ne_zero x
  ext j
  rw [Matrix.mulVec, dotProduct, sum_coinDir]
  cases j <;> simp [nu2_def] <;> field_simp [h1] <;> ring

theorem coinMat_mulVec_rightEig2 (x : Fin (n + 1)) :
    w.coinMat x *ᵥ rightEig2 = w.nu2 x • rightEig2 := by
  ext j
  rw [Matrix.mulVec, dotProduct, sum_coinDir, Pi.smul_apply, smul_eq_mul]
  cases j <;> simp [nu2_def] <;> ring

theorem vecMul_leftEig1_coinMat (x : Fin (n + 1)) :
    leftEig1 ᵥ* w.coinMat x = leftEig1 := by
  ext k
  rw [Matrix.vecMul, dotProduct, sum_coinDir]
  cases k <;> simp

theorem vecMul_leftEig2_coinMat (x : Fin (n + 1)) :
    w.leftEig2 x ᵥ* w.coinMat x = w.nu2 x • w.leftEig2 x := by
  have h1 : 1 - w.nu2 x ≠ 0 := w.one_sub_nu2_ne_zero x
  ext k
  rw [Matrix.vecMul, dotProduct, sum_coinDir, Pi.smul_apply, smul_eq_mul]
  cases k <;> simp [qL_def, qR_def] <;> field_simp [h1] <;> rw [nu2_def] <;> ring

@[simp]
theorem leftEig2_dot_rightEig2 (x : Fin (n + 1)) :
    w.leftEig2 x ⬝ᵥ rightEig2 = 1 := by
  have h1 : 1 - w.nu2 x ≠ 0 := w.one_sub_nu2_ne_zero x
  rw [dotProduct, sum_coinDir]
  simp only [leftEig2_L, leftEig2_R, rightEig2_L, rightEig2_R, qL_def, qR_def]
  field_simp [h1]
  rw [nu2_def]
  ring

/-- Rank-one decomposition `C_x = (1 - ν_{2,x}) |w_2⟩⟨-q_{2,x}| + I_2` (line 121 of `main.tex`). -/
theorem coinMat_eq_rankOne_add_one (x : Fin (n + 1)) :
    w.coinMat x =
      (1 - w.nu2 x) • Matrix.vecMulVec rightEig2 (-w.leftEig2 x) + 1 := by
  have h1 : 1 - w.nu2 x ≠ 0 := w.one_sub_nu2_ne_zero x
  ext j k
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.neg_apply, Matrix.one_apply,
    smul_eq_mul]
  cases j <;> cases k <;>
    simp [qL_def, qR_def] <;> field_simp [h1] <;> ring

end CRWPath

end

end Papers.arxiv_2310_20220
