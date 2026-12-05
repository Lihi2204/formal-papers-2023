module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wu, Guangwu Xu, "Qin's Algorithm,
   Continued Fractions and 2-dimensional Lattices", arXiv:2310.09103,
   https://arxiv.org/abs/2310.09103v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Qin's Algorithm (DaYan Deriving One) and State Invariants

Formalization of Section 2.1 and Properties 1–4 of Section 2.2 of Han Wu and Guangwu Xu,
*Qin's Algorithm, Continued Fractions and 2-dimensional Lattices* (`arXiv:2310.09103v3`).

## Main declarations

- **Least positive residue division**: `leastPosQuot`, `leastPosRem`, `leastPosDiv_spec`,
  `existsUnique_leastPosRem`, `leastPosQuot_eq_div_of_not_dvd`, `leastPosRem_eq_mod_of_not_dvd`,
  `coprime_leastPosRem`.
- **State matrices and algorithm execution**: `mat2`, `qinInit`, `qinStep`, `stepQuot`, `qinState`,
  `qinStepsFrom`, `qinSteps`, `qinQuot`, `qinInverse`, `qinSState`, `qinSStateRow1`,
  `qinSStateRow2`, `stepMatrix`.
- **Termination and Properties 1–4**: `qinSteps_even`, `two_le_qinSteps`, `qinSteps_pos`,
  `qinState_final_x12`, `qinState_pos_entries`, `qinState_coprime`, `qinState_mod_row1`,
  `qinState_mod_row2`, `one_le_qinQuot`, `qinInverse_pos`, `one_lt_qinInverse`, `qinInverse_lt`,
  `qinInverse_mul_modEq`, `coprime_qinInverse`, `qinSState_step_eq`, `det_qinSState`,
  `qinInvariant`, `duality_mul_qinSState_final`.

## Source correspondence

From `QinAlgoirthmAndConsequences.tex` (`arXiv:2310.09103v3`),
Section 2:
- **Least positive residue division** (Section 2.1): `leastPosQuot`, `leastPosRem`,
  `leastPosDiv_spec`, `existsUnique_leastPosRem`.
- **Qin's Algorithm: DaYan Deriving One** (Section 2.1): `qinInit`, `qinStep`,
  `qinState`, `qinSteps`, `qinQuot`, `qinInverse`.
- **s-states and Properties 1–4**: `qinSState`,
  `qinSStateRow1`, `qinSStateRow2`, `qinSState_step_eq`, `det_qinSState`, `qinInvariant`,
  `duality_mul_qinSState_final`.

## Formalization notes

None for Section 2.1 and Properties 1–4.
-/

public section

namespace Papers.arxiv_2310_09103

/-! ### 1. Least positive residue division -/

/-- Least positive residue quotient $\lfloor (c - 1) / d \rfloor$ for positive integers `c, d`. -/
def leastPosQuot (c d : ℕ) : ℕ := (c - 1) / d

/-- Definitional unfolding of `leastPosQuot`. -/
theorem leastPosQuot_def (c d : ℕ) : leastPosQuot c d = (c - 1) / d := by rfl

/-- Least positive remainder $c - \lfloor (c - 1) / d \rfloor d \in \{1, \dots, d\}$. -/
def leastPosRem (c d : ℕ) : ℕ := c - leastPosQuot c d * d

/-- Definitional unfolding of `leastPosRem`. -/
theorem leastPosRem_def (c d : ℕ) : leastPosRem c d = c - leastPosQuot c d * d := by rfl

/-- Fundamental bounds and identity for least positive residue division: for `1 ≤ c` and `1 ≤ d`,
`1 ≤ r ≤ d` and `c = q * d + r`. -/
theorem leastPosDiv_spec {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) :
    1 ≤ leastPosRem c d ∧ leastPosRem c d ≤ d ∧
      c = leastPosQuot c d * d + leastPosRem c d := by
  have hdiv : (c - 1) / d * d + (c - 1) % d = c - 1 := Nat.div_add_mod' (c - 1) d
  have hq : leastPosQuot c d * d + (c - 1) % d = c - 1 := by
    rw [leastPosQuot_def]; exact hdiv
  have hmod : (c - 1) % d < d := Nat.mod_lt (c - 1) hd
  have hmul : leastPosQuot c d * d ≤ c - 1 := by omega
  have hrem : leastPosRem c d = (c - 1) % d + 1 := by
    rw [leastPosRem_def]; omega
  omega

/-- Uniqueness of the least positive remainder `1 ≤ r ≤ d` with `c = q * d + r`. -/
theorem existsUnique_leastPosRem {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ∃! r : ℕ, 1 ≤ r ∧ r ≤ d ∧ c = leastPosQuot c d * d + r := by
  refine ⟨leastPosRem c d, leastPosDiv_spec hc hd, fun r hr ↦ ?_⟩
  have h1 := (leastPosDiv_spec hc hd).2.2
  omega

/-- When `d` does not divide `c` (`1 ≤ d`), the least positive quotient agrees with `c / d`. -/
theorem leastPosQuot_eq_div_of_not_dvd {c d : ℕ} (hd : 1 ≤ d) (hnd : ¬ d ∣ c) :
    leastPosQuot c d = c / d := by
  rw [leastPosQuot_def]
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hcz : c = 0 := by omega
    exact hnd (hcz ▸ dvd_zero d)
  have hmod_ne : c % d ≠ 0 := fun h ↦ hnd (Nat.dvd_of_mod_eq_zero h)
  have h1 : c = c / d * d + c % d := (Nat.div_add_mod' c d).symm
  have h2 : c % d < d := Nat.mod_lt c hd
  have h3 : c - 1 = d * (c / d) + (c % d - 1) := by
    rw [mul_comm]; omega
  have h4 : c % d - 1 < d := by omega
  rw [h3, Nat.mul_add_div hd, Nat.div_eq_of_lt h4, add_zero]

/-- When `d` does not divide `c` (`1 ≤ d`), the least positive remainder agrees with `c % d`. -/
theorem leastPosRem_eq_mod_of_not_dvd {c d : ℕ} (hd : 1 ≤ d) (hnd : ¬ d ∣ c) :
    leastPosRem c d = c % d := by
  rw [leastPosRem_def, leastPosQuot_eq_div_of_not_dvd hd hnd]
  have h1 : c = c / d * d + c % d := (Nat.div_add_mod' c d).symm
  omega

/-- Coprimality is preserved by least positive residue reduction. -/
theorem coprime_leastPosRem {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (hcop : Nat.Coprime c d) :
    Nat.Coprime (leastPosRem c d) d := by
  obtain ⟨_, _, heq⟩ := leastPosDiv_spec hc hd
  have hcop' : Nat.Coprime (leastPosQuot c d * d + leastPosRem c d) d := heq ▸ hcop
  simpa [Nat.coprime_add_mul_left_left] using hcop'

/-! ### 2. `2 × 2` matrix constructor and Qin's algorithm state sequence -/

/-- Explicit `2 × 2` matrix constructor avoiding nested literal syntax. -/
def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

@[simp, grind =]
theorem mat2_00 {α : Type*} (a b c d : α) : mat2 a b c d 0 0 = a := by rfl

@[simp, grind =]
theorem mat2_01 {α : Type*} (a b c d : α) : mat2 a b c d 0 1 = b := by rfl

@[simp, grind =]
theorem mat2_10 {α : Type*} (a b c d : α) : mat2 a b c d 1 0 = c := by rfl

@[simp, grind =]
theorem mat2_11 {α : Type*} (a b c d : α) : mat2 a b c d 1 1 = d := by rfl

@[simp]
theorem det_mat2 {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

@[simp]
theorem transpose_mat2 {α : Type*} (a b c d : α) :
    (mat2 a b c d).transpose = mat2 a c b d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mat2_mul {R : Type*} [Semiring R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
           (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Initial state matrix $\mathcal{X}_0 = \begin{pmatrix} 1 & a \\ 0 & m \end{pmatrix}$. -/
def qinInit (a m : ℕ) : Matrix (Fin 2) (Fin 2) ℕ := mat2 1 a 0 m

/-- Definitional unfolding of `qinInit`. -/
theorem qinInit_def (a m : ℕ) : qinInit a m = mat2 1 a 0 m := by rfl

@[simp]
theorem qinInit_00 (a m : ℕ) : qinInit a m 0 0 = 1 := by rfl

@[simp]
theorem qinInit_01 (a m : ℕ) : qinInit a m 0 1 = a := by rfl

@[simp]
theorem qinInit_10 (a m : ℕ) : qinInit a m 1 0 = 0 := by rfl

@[simp]
theorem qinInit_11 (a m : ℕ) : qinInit a m 1 1 = m := by rfl

/-- One while-loop transition of Qin's algorithm. -/
def qinStep (X : Matrix (Fin 2) (Fin 2) ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  if X 1 1 > X 0 1 then
    let q := leastPosQuot (X 1 1) (X 0 1)
    mat2 (X 0 0) (X 0 1) (X 1 0 + q * X 0 0) (X 1 1 - q * X 0 1)
  else if X 0 1 > X 1 1 then
    let q := leastPosQuot (X 0 1) (X 1 1)
    mat2 (X 0 0 + q * X 1 0) (X 0 1 - q * X 1 1) (X 1 0) (X 1 1)
  else
    X

/-- Definitional unfolding of `qinStep`. -/
theorem qinStep_def (X : Matrix (Fin 2) (Fin 2) ℕ) :
    qinStep X =
      if X 1 1 > X 0 1 then
        let q := leastPosQuot (X 1 1) (X 0 1)
        mat2 (X 0 0) (X 0 1) (X 1 0 + q * X 0 0) (X 1 1 - q * X 0 1)
      else if X 0 1 > X 1 1 then
        let q := leastPosQuot (X 0 1) (X 1 1)
        mat2 (X 0 0 + q * X 1 0) (X 0 1 - q * X 1 1) (X 1 0) (X 1 1)
      else
        X := by rfl

/-- Evaluation of `qinStep` when `X 0 1 < X 1 1`. -/
theorem qinStep_of_gt {X : Matrix (Fin 2) (Fin 2) ℕ} (h : X 0 1 < X 1 1) :
    qinStep X =
      mat2 (X 0 0) (X 0 1)
        (X 1 0 + leastPosQuot (X 1 1) (X 0 1) * X 0 0)
        (leastPosRem (X 1 1) (X 0 1)) := by
  simp only [qinStep_def, gt_iff_lt, h, ↓reduceIte, leastPosRem_def]

/-- Evaluation of `qinStep` when `X 1 1 < X 0 1`. -/
theorem qinStep_of_lt {X : Matrix (Fin 2) (Fin 2) ℕ} (h : X 1 1 < X 0 1) :
    qinStep X =
      mat2 (X 0 0 + leastPosQuot (X 0 1) (X 1 1) * X 1 0)
        (leastPosRem (X 0 1) (X 1 1))
        (X 1 0) (X 1 1) := by
  have hnot : ¬ (X 1 1 > X 0 1) := by omega
  simp only [qinStep_def, hnot, gt_iff_lt, h, ↓reduceIte, leastPosRem_def]

/-- The quotient `q` used by `qinStep X`. -/
def stepQuot (X : Matrix (Fin 2) (Fin 2) ℕ) : ℕ :=
  if X 1 1 > X 0 1 then leastPosQuot (X 1 1) (X 0 1)
  else if X 0 1 > X 1 1 then leastPosQuot (X 0 1) (X 1 1)
  else 0

/-- Definitional unfolding of `stepQuot`. -/
theorem stepQuot_def (X : Matrix (Fin 2) (Fin 2) ℕ) :
    stepQuot X =
      if X 1 1 > X 0 1 then leastPosQuot (X 1 1) (X 0 1)
      else if X 0 1 > X 1 1 then leastPosQuot (X 0 1) (X 1 1)
      else 0 := by rfl

/-- Evaluation of `stepQuot` when `X 0 1 < X 1 1`. -/
theorem stepQuot_of_gt {X : Matrix (Fin 2) (Fin 2) ℕ} (h : X 0 1 < X 1 1) :
    stepQuot X = leastPosQuot (X 1 1) (X 0 1) := by
  simp only [stepQuot_def, gt_iff_lt, h, ↓reduceIte]

/-- Evaluation of `stepQuot` when `X 1 1 < X 0 1`. -/
theorem stepQuot_of_lt {X : Matrix (Fin 2) (Fin 2) ℕ} (h : X 1 1 < X 0 1) :
    stepQuot X = leastPosQuot (X 0 1) (X 1 1) := by
  have hnot : ¬ (X 1 1 > X 0 1) := by omega
  simp only [stepQuot_def, hnot, gt_iff_lt, h, ↓reduceIte]

/-- State $\mathcal{X}_k$ after `k` steps of Qin's algorithm, halting once $x_{12} = 1$. -/
def qinState (a m : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℕ
  | 0 => qinInit a m
  | k + 1 =>
    let prev := qinState a m k
    if prev 0 1 = 1 then prev else qinStep prev

@[simp]
theorem qinState_zero (a m : ℕ) : qinState a m 0 = qinInit a m := by rfl

/-- Recursive unfolding of `qinState` at `k + 1`. -/
theorem qinState_succ (a m k : ℕ) :
    qinState a m (k + 1) =
      if qinState a m k 0 1 = 1 then qinState a m k else qinStep (qinState a m k) := by rfl

/-- Quotient $q_k$ at step `k` (`1 ≤ k`), and `0` at `k = 0`. -/
def qinQuot (a m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => stepQuot (qinState a m k)

@[simp]
theorem qinQuot_zero (a m : ℕ) : qinQuot a m 0 = 0 := by rfl

/-- Evaluation of `qinQuot` at `k + 1`. -/
theorem qinQuot_succ (a m k : ℕ) : qinQuot a m (k + 1) = stepQuot (qinState a m k) := by rfl

/-- If `X 0 1` and `X 1 1` are positive coprime integers with `X 0 1 ≠ 1`, `qinStep` strictly
decreases `X 0 1 + X 1 1`. -/
theorem qinStep_sum_lt {X : Matrix (Fin 2) (Fin 2) ℕ}
    (h12 : 1 ≤ X 0 1) (h22 : 1 ≤ X 1 1) (hcop : Nat.Coprime (X 0 1) (X 1 1)) (h1 : X 0 1 ≠ 1) :
    qinStep X 0 1 + qinStep X 1 1 < X 0 1 + X 1 1 := by
  have hne : X 0 1 ≠ X 1 1 := fun heq ↦ by
    have hgcd : Nat.gcd (X 0 1) (X 1 1) = 1 := hcop
    rw [heq, Nat.gcd_self] at hgcd
    exact h1 (heq.trans hgcd)
  rcases lt_or_gt_of_ne hne with hgt | hgt
  · have hq1 : 1 ≤ leastPosQuot (X 1 1) (X 0 1) := by
      rw [leastPosQuot_def]; exact Nat.div_pos (by omega) h12
    have hspec := (leastPosDiv_spec h22 h12).2.2
    rw [qinStep_of_gt hgt, mat2_01, mat2_11]
    nlinarith
  · have hq1 : 1 ≤ leastPosQuot (X 0 1) (X 1 1) := by
      rw [leastPosQuot_def]; exact Nat.div_pos (by omega) h22
    have hspec := (leastPosDiv_spec h12 h22).2.2
    rw [qinStep_of_lt hgt, mat2_01, mat2_11]
    nlinarith

/-- Positivity and coprimality of the right-column entries are preserved by `qinStep`. -/
theorem qinStep_admissible {X : Matrix (Fin 2) (Fin 2) ℕ}
    (h12 : 1 ≤ X 0 1) (h22 : 1 ≤ X 1 1) (hcop : Nat.Coprime (X 0 1) (X 1 1)) (h1 : X 0 1 ≠ 1) :
    1 ≤ qinStep X 0 1 ∧ 1 ≤ qinStep X 1 1 ∧ Nat.Coprime (qinStep X 0 1) (qinStep X 1 1) := by
  have hne : X 0 1 ≠ X 1 1 := fun heq ↦ by
    have hgcd : Nat.gcd (X 0 1) (X 1 1) = 1 := hcop
    rw [heq, Nat.gcd_self] at hgcd
    exact h1 (heq.trans hgcd)
  rcases lt_or_gt_of_ne hne with hgt | hgt
  · rw [qinStep_of_gt hgt, mat2_01, mat2_11]
    exact ⟨h12, (leastPosDiv_spec h22 h12).1, (coprime_leastPosRem h22 h12 hcop.symm).symm⟩
  · rw [qinStep_of_lt hgt, mat2_01, mat2_11]
    exact ⟨(leastPosDiv_spec h12 h22).1, h22, coprime_leastPosRem h12 h22 hcop⟩

/-- Step counter from an admissible state `X` until `X 0 1 = 1`. -/
def qinStepsFrom (X : Matrix (Fin 2) (Fin 2) ℕ)
    (h12 : 1 ≤ X 0 1) (h22 : 1 ≤ X 1 1) (hcop : Nat.Coprime (X 0 1) (X 1 1)) : ℕ :=
  if h1 : X 0 1 = 1 then 0
  else
    have _hlt := qinStep_sum_lt h12 h22 hcop h1
    have hnext := qinStep_admissible h12 h22 hcop h1
    1 + qinStepsFrom (qinStep X) hnext.1 hnext.2.1 hnext.2.2
termination_by X 0 1 + X 1 1

/-- Total number of steps $N$ taken by Qin's algorithm on inputs `a, m` (`1 < a < m`,
`Nat.Coprime a m`). -/
def qinSteps (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) : ℕ :=
  qinStepsFrom (qinInit a m) (by rw [qinInit_01]; omega)
    (by rw [qinInit_11]; omega) (by simpa using hcop)

/-- Modular inverse $u = x_{11}^{(N)}$ returned by Qin's algorithm. -/
def qinInverse (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) : ℕ :=
  qinState a m (qinSteps a m ha hm hcop) 0 0

/-- Definitional unfolding of `qinInverse`. -/
theorem qinInverse_def (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinInverse a m ha hm hcop = qinState a m (qinSteps a m ha hm hcop) 0 0 := by rfl

/-- The signed state matrix (`s`-state) $\widehat{\mathcal{X}_k}$ with top row
$(x_{11}^{(k)}, -x_{12}^{(k)})$ and bottom row $(x_{21}^{(k)}, x_{22}^{(k)})$. -/
def qinSState (a m k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let X := qinState a m k
  mat2 (X 0 0 : ℤ) (-(X 0 1 : ℤ)) (X 1 0 : ℤ) (X 1 1 : ℤ)

/-- Definitional unfolding of `qinSState`. -/
theorem qinSState_def (a m k : ℕ) :
    qinSState a m k =
      mat2 (qinState a m k 0 0 : ℤ) (-(qinState a m k 0 1 : ℤ))
        (qinState a m k 1 0 : ℤ) (qinState a m k 1 1 : ℤ) := by rfl

@[simp]
theorem qinSState_00 (a m k : ℕ) : qinSState a m k 0 0 = (qinState a m k 0 0 : ℤ) := by rfl

@[simp]
theorem qinSState_01 (a m k : ℕ) : qinSState a m k 0 1 = -(qinState a m k 0 1 : ℤ) := by rfl

@[simp]
theorem qinSState_10 (a m k : ℕ) : qinSState a m k 1 0 = (qinState a m k 1 0 : ℤ) := by rfl

@[simp]
theorem qinSState_11 (a m k : ℕ) : qinSState a m k 1 1 = (qinState a m k 1 1 : ℤ) := by rfl

/-- Initial s-state $\widehat{\mathcal{X}_0} = \begin{pmatrix} 1 & -a \\ 0 & m \end{pmatrix}$. -/
theorem qinSState_zero (a m : ℕ) : qinSState a m 0 = mat2 1 (-(a : ℤ)) 0 (m : ℤ) := by
  simp [qinSState_def]

/-- First row vector $\widehat{v_1}^{(k)} = (x_{11}^{(k)}, -x_{12}^{(k)})$ of
$\widehat{\mathcal{X}_k}$. -/
def qinSStateRow1 (a m k : ℕ) : Fin 2 → ℤ := qinSState a m k 0

/-- Definitional unfolding of `qinSStateRow1`. -/
theorem qinSStateRow1_def (a m k : ℕ) : qinSStateRow1 a m k = qinSState a m k 0 := by rfl

@[simp, grind =]
theorem qinSStateRow1_zero (a m k : ℕ) : qinSStateRow1 a m k 0 = (qinState a m k 0 0 : ℤ) := by rfl

@[simp, grind =]
theorem qinSStateRow1_one (a m k : ℕ) : qinSStateRow1 a m k 1 = -(qinState a m k 0 1 : ℤ) := by rfl

/-- Second row vector $\widehat{v_2}^{(k)} = (x_{21}^{(k)}, x_{22}^{(k)})$ of
$\widehat{\mathcal{X}_k}$. -/
def qinSStateRow2 (a m k : ℕ) : Fin 2 → ℤ := qinSState a m k 1

/-- Definitional unfolding of `qinSStateRow2`. -/
theorem qinSStateRow2_def (a m k : ℕ) : qinSStateRow2 a m k = qinSState a m k 1 := by rfl

@[simp, grind =]
theorem qinSStateRow2_zero (a m k : ℕ) : qinSStateRow2 a m k 0 = (qinState a m k 1 0 : ℤ) := by rfl

@[simp, grind =]
theorem qinSStateRow2_one (a m k : ℕ) : qinSStateRow2 a m k 1 = (qinState a m k 1 1 : ℤ) := by rfl

/-- Elementary step transformation matrix: $\begin{pmatrix} 1 & 0 \\ q & 1 \end{pmatrix}$ when
`k` is odd, and its transpose $\begin{pmatrix} 1 & q \\ 0 & 1 \end{pmatrix}$ when `k` is even. -/
def stepMatrix (k q : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if k % 2 = 1 then mat2 1 0 (q : ℤ) 1 else mat2 1 (q : ℤ) 0 1

/-- Definitional unfolding of `stepMatrix`. -/
theorem stepMatrix_def (k q : ℕ) :
    stepMatrix k q = if k % 2 = 1 then mat2 1 0 (q : ℤ) 1 else mat2 1 (q : ℤ) 0 1 := by rfl

/-- Evaluation of `stepMatrix` at odd indices. -/
theorem stepMatrix_odd {k : ℕ} (hk : Odd k) (q : ℕ) :
    stepMatrix k q = mat2 1 0 (q : ℤ) 1 := by
  have hpar : k % 2 = 1 := Nat.odd_iff.mp hk
  simp [stepMatrix_def, hpar]

/-- Evaluation of `stepMatrix` at even indices. -/
theorem stepMatrix_even {k : ℕ} (hk : Even k) (q : ℕ) :
    stepMatrix k q = mat2 1 (q : ℤ) 0 1 := by
  have hpar : k % 2 ≠ 1 := by obtain ⟨t, rfl⟩ := hk; omega
  simp [stepMatrix_def, hpar]

@[simp]
theorem det_stepMatrix (k q : ℕ) : (stepMatrix k q).det = 1 := by
  by_cases hk : k % 2 = 1 <;> simp [stepMatrix_def, hk]

/-! ### 3. Loop invariants, termination, and Properties 1–4 -/

private theorem qinStepsFrom_spec (X : Matrix (Fin 2) (Fin 2) ℕ)
    (h12 : 1 ≤ X 0 1) (h22 : 1 ≤ X 1 1) (hcop : Nat.Coprime (X 0 1) (X 1 1)) :
    (qinStep^[qinStepsFrom X h12 h22 hcop] X) 0 1 = 1 ∧
      ∀ k < qinStepsFrom X h12 h22 hcop, (qinStep^[k] X) 0 1 ≠ 1 := by
  rw [qinStepsFrom]
  split_ifs with h1
  · exact ⟨h1, fun k hk ↦ by omega⟩
  · dsimp only
    have _hlt := qinStep_sum_lt h12 h22 hcop h1
    set hnext := qinStep_admissible h12 h22 hcop h1
    obtain ⟨hend, hprev⟩ := qinStepsFrom_spec (qinStep X) hnext.1 hnext.2.1 hnext.2.2
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]
      exact hend
    · rcases k with _ | k
      · simpa using h1
      · rw [Function.iterate_succ_apply]
        exact hprev k (by omega)
termination_by X 0 1 + X 1 1

private theorem qinState_eq_iterate (a m k : ℕ)
    (hprev : ∀ j < k, (qinStep^[j] (qinInit a m)) 0 1 ≠ 1) :
    qinState a m k = qinStep^[k] (qinInit a m) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : qinState a m k = qinStep^[k] (qinInit a m) :=
      ih fun j hj ↦ hprev j (Nat.lt_succ_of_lt hj)
    rw [qinState_succ, hk, ite_eq_right (hprev k (Nat.lt_succ_self k)),
      Function.iterate_succ_apply']

/-- The final state reaches `x₁₂ = 1`. -/
theorem qinState_final_x12 {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinState a m (qinSteps a m ha hm hcop) 0 1 = 1 := by
  have hsp : (qinStep^[qinSteps a m ha hm hcop] (qinInit a m)) 0 1 = 1 ∧
      ∀ k < qinSteps a m ha hm hcop, (qinStep^[k] (qinInit a m)) 0 1 ≠ 1 := by
    dsimp only [qinSteps]
    exact qinStepsFrom_spec _ _ _ _
  rw [qinState_eq_iterate a m _ hsp.2]
  exact hsp.1

/-- For every `k < qinSteps a m ha hm hcop`, `x₁₂⁽ᵏ⁾ ≠ 1` so the loop does not halt early. -/
theorem qinState_x12_ne_one_of_lt {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k < qinSteps a m ha hm hcop) :
    qinState a m k 0 1 ≠ 1 := by
  have hsp : (qinStep^[qinSteps a m ha hm hcop] (qinInit a m)) 0 1 = 1 ∧
      ∀ j < qinSteps a m ha hm hcop, (qinStep^[j] (qinInit a m)) 0 1 ≠ 1 := by
    dsimp only [qinSteps]
    exact qinStepsFrom_spec _ _ _ _
  rw [qinState_eq_iterate a m k fun j hj ↦ hsp.2 j (hj.trans hk)]
  exact hsp.2 k hk

/-- For every `k < qinSteps a m ha hm hcop`, `qinState a m (k + 1) = qinStep (qinState a m k)`. -/
theorem qinState_succ_of_lt {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k < qinSteps a m ha hm hcop) :
    qinState a m (k + 1) = qinStep (qinState a m k) := by
  rw [qinState_succ, ite_eq_right (qinState_x12_ne_one_of_lt ha hm hcop hk)]

/-- Once terminated at `N = qinSteps a m ha hm hcop`, `qinState` stabilizes. -/
theorem qinState_eq_final_of_le {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : qinSteps a m ha hm hcop ≤ k) :
    qinState a m k = qinState a m (qinSteps a m ha hm hcop) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, qinState_succ, ih (Nat.le_add_right _ _),
      ite_eq_left (qinState_final_x12 ha hm hcop)]

private structure LoopInv (a m k : ℕ) (X : Matrix (Fin 2) (Fin 2) ℕ) : Prop where
  x11_pos : 1 ≤ X 0 0
  x12_pos : 1 ≤ X 0 1
  x22_pos : 1 ≤ X 1 1
  x21_pos_of_pos : 1 ≤ k → 1 ≤ X 1 0
  coprime : Nat.Coprime (X 0 1) (X 1 1)
  invariant : X 0 0 * X 1 1 + X 0 1 * X 1 0 = m
  mod_row1 : (m : ℤ) ∣ (a : ℤ) * X 0 0 - X 0 1
  mod_row2 : (m : ℤ) ∣ (a : ℤ) * X 1 0 + X 1 1
  even_lt : Even k → X 0 1 < X 1 1 ∨ (X 0 1 = 1 ∧ 0 < k)
  odd_lt : Odd k → X 1 1 < X 0 1

private theorem loopInv_qinState {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    (k : ℕ) (hk : k ≤ qinSteps a m ha hm hcop) :
    LoopInv a m k (qinState a m k) := by
  induction k with
  | zero =>
    refine ⟨by simp, by rw [qinState_zero, qinInit_01]; omega,
      by rw [qinState_zero, qinInit_11]; omega,
      fun h ↦ by omega, by simpa using hcop, by simp,
      by simp, by simp,
      fun _ ↦ Or.inl (by simpa using hm), fun h ↦ by cases Nat.not_odd_zero h⟩
  | succ k ih =>
    have hlt : k < qinSteps a m ha hm hcop := hk
    have hinv := ih hlt.le
    have hne1 : qinState a m k 0 1 ≠ 1 := qinState_x12_ne_one_of_lt ha hm hcop hlt
    set X := qinState a m k
    rw [qinState_succ_of_lt ha hm hcop hlt]
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · have hlt22 : X 0 1 < X 1 1 := by
        rcases hinv.even_lt hk_even with h | ⟨h1, _⟩
        · exact h
        · exact absurd h1 hne1
      set q := leastPosQuot (X 1 1) (X 0 1)
      have hdiv := leastPosDiv_spec hinv.x22_pos hinv.x12_pos
      rw [qinStep_of_gt hlt22]
      have hqmul : q * X 0 1 ≤ X 1 1 := by nlinarith [hdiv.2.2]
      have hrem_eq : leastPosRem (X 1 1) (X 0 1) = X 1 1 - q * X 0 1 := rfl
      have hcop' : Nat.Coprime (X 0 1) (leastPosRem (X 1 1) (X 0 1)) :=
        (coprime_leastPosRem hinv.x22_pos hinv.x12_pos hinv.coprime.symm).symm
      have hinv' : X 0 0 * leastPosRem (X 1 1) (X 0 1) + X 0 1 * (X 1 0 + q * X 0 0) = m := by
        rw [hrem_eq]; zify [hqmul]
        have hz : (X 0 0 : ℤ) * X 1 1 + X 0 1 * X 1 0 = m := by exact_mod_cast hinv.invariant
        linarith
      have hmod2' : (m : ℤ) ∣ (a : ℤ) * ↑(X 1 0 + q * X 0 0) + ↑(leastPosRem (X 1 1) (X 0 1)) := by
        rw [hrem_eq]
        have h1 : (a : ℤ) * ↑(X 1 0 + q * X 0 0) + ↑(X 1 1 - q * X 0 1) =
            ((a : ℤ) * X 1 0 + X 1 1) + (q : ℤ) * ((a : ℤ) * X 0 0 - X 0 1) := by
          push_cast [hqmul]; ring
        rw [h1]
        exact dvd_add hinv.mod_row2 (dvd_mul_of_dvd_right hinv.mod_row1 _)
      have hodd' : leastPosRem (X 1 1) (X 0 1) < X 0 1 := by
        rcases eq_or_lt_of_le hdiv.2.1 with heq | hlt'
        · have hself : Nat.Coprime (X 0 1) (X 0 1) := by rwa [heq] at hcop'
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hself
          exact absurd hself hne1
        · exact hlt'
      exact ⟨by simpa using hinv.x11_pos, by simpa using hinv.x12_pos,
        by simpa using hdiv.1, fun _ ↦ by rw [mat2_10]; nlinarith [hinv.x11_pos],
        by simpa using hcop', by simpa using hinv', by simpa using hinv.mod_row1,
        by simpa using hmod2', fun hk1 ↦ absurd hk1 (Nat.not_even_iff_odd.mpr hk_even.add_one),
        fun _ ↦ by simpa using hodd'⟩
    · have hlt12 : X 1 1 < X 0 1 := hinv.odd_lt hk_odd
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact Nat.not_odd_zero hk_odd
      have hx21_pos : 1 ≤ X 1 0 := hinv.x21_pos_of_pos hk1
      set q := leastPosQuot (X 0 1) (X 1 1)
      have hdiv := leastPosDiv_spec hinv.x12_pos hinv.x22_pos
      rw [qinStep_of_lt hlt12]
      have hqmul : q * X 1 1 ≤ X 0 1 := by nlinarith [hdiv.2.2]
      have hrem_eq : leastPosRem (X 0 1) (X 1 1) = X 0 1 - q * X 1 1 := rfl
      have hcop' : Nat.Coprime (leastPosRem (X 0 1) (X 1 1)) (X 1 1) :=
        coprime_leastPosRem hinv.x12_pos hinv.x22_pos hinv.coprime
      have hinv' : (X 0 0 + q * X 1 0) * X 1 1 + leastPosRem (X 0 1) (X 1 1) * X 1 0 = m := by
        rw [hrem_eq]; zify [hqmul]
        have hz : (X 0 0 : ℤ) * X 1 1 + X 0 1 * X 1 0 = m := by exact_mod_cast hinv.invariant
        linarith
      have hmod1' : (m : ℤ) ∣ (a : ℤ) * ↑(X 0 0 + q * X 1 0) - ↑(leastPosRem (X 0 1) (X 1 1)) := by
        rw [hrem_eq]
        have h1 : (a : ℤ) * ↑(X 0 0 + q * X 1 0) - ↑(X 0 1 - q * X 1 1) =
            ((a : ℤ) * X 0 0 - X 0 1) + (q : ℤ) * ((a : ℤ) * X 1 0 + X 1 1) := by
          push_cast [hqmul]; ring
        rw [h1]
        exact dvd_add hinv.mod_row1 (dvd_mul_of_dvd_right hinv.mod_row2 _)
      have heven' : leastPosRem (X 0 1) (X 1 1) < X 1 1 ∨
          (leastPosRem (X 0 1) (X 1 1) = 1 ∧ 0 < k + 1) := by
        rcases eq_or_lt_of_le hdiv.2.1 with heq | hlt'
        · have hself : Nat.Coprime (X 1 1) (X 1 1) := by rwa [heq] at hcop'
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hself
          exact Or.inr ⟨heq.trans hself, Nat.succ_pos k⟩
        · exact Or.inl hlt'
      exact ⟨by rw [mat2_00]; nlinarith [hinv.x11_pos], by simpa using hdiv.1,
        by simpa using hinv.x22_pos, fun _ ↦ by simpa using hx21_pos,
        by simpa using hcop', by simpa using hinv', by simpa using hmod1',
        by simpa using hinv.mod_row2, fun _ ↦ by simpa using heven',
        fun hk1_odd ↦ absurd hk1_odd (Nat.not_odd_iff_even.mpr hk_odd.add_one)⟩

/-- Property 4: the total step count $N$ is even. -/
theorem qinSteps_even {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    Even (qinSteps a m ha hm hcop) := by
  by_contra hodd
  have hodd' := Nat.not_even_iff_odd.mp hodd
  have hinv := loopInv_qinState ha hm hcop (qinSteps a m ha hm hcop) le_rfl
  have hlt := hinv.odd_lt hodd'
  have h1 : qinState a m (qinSteps a m ha hm hcop) 0 1 = 1 := qinState_final_x12 ha hm hcop
  have h22 := hinv.x22_pos
  omega

/-- The total step count $N$ is at least `2`. -/
theorem two_le_qinSteps {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    2 ≤ qinSteps a m ha hm hcop := by
  have hne0 : qinSteps a m ha hm hcop ≠ 0 := fun h0 ↦ by
    have h1 := qinState_final_x12 ha hm hcop
    rw [h0, qinState_zero, qinInit_01] at h1
    omega
  obtain ⟨k, hk⟩ := qinSteps_even ha hm hcop
  omega

/-- The total step count $N$ is positive. -/
theorem qinSteps_pos {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    0 < qinSteps a m ha hm hcop :=
  lt_of_lt_of_le (by decide) (two_le_qinSteps ha hm hcop)

/-- Property 1: all entries of $\mathcal{X}_k$ are nonnegative (in `ℕ`), with
$x_{11}^{(k)}, x_{12}^{(k)}, x_{22}^{(k)} \ge 1$ for all $k \le N$, and $x_{21}^{(k)} \ge 1$ for
all $1 \le k \le N$. -/
theorem qinState_pos_entries {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    1 ≤ qinState a m k 0 0 ∧ 1 ≤ qinState a m k 0 1 ∧ 1 ≤ qinState a m k 1 1 ∧
      (1 ≤ k → 1 ≤ qinState a m k 1 0) := by
  have hinv := loopInv_qinState ha hm hcop k hk
  exact ⟨hinv.x11_pos, hinv.x12_pos, hinv.x22_pos, hinv.x21_pos_of_pos⟩

/-- The right-column entries $x_{12}^{(k)}$ and $x_{22}^{(k)}$ remain coprime for all `k ≤ N`. -/
theorem qinState_coprime {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    Nat.Coprime (qinState a m k 0 1) (qinState a m k 1 1) :=
  (loopInv_qinState ha hm hcop k hk).coprime

/-- Congruence invariant on row 1: $m \mid a x_{11}^{(k)} - x_{12}^{(k)}$ for all `k ≤ N`. -/
theorem qinState_mod_row1 {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    (m : ℤ) ∣ (a : ℤ) * qinState a m k 0 0 - qinState a m k 0 1 :=
  (loopInv_qinState ha hm hcop k hk).mod_row1

/-- Congruence invariant on row 2: $m \mid a x_{21}^{(k)} + x_{22}^{(k)}$ for all `k ≤ N`. -/
theorem qinState_mod_row2 {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    (m : ℤ) ∣ (a : ℤ) * qinState a m k 1 0 + qinState a m k 1 1 :=
  (loopInv_qinState ha hm hcop k hk).mod_row2

/-- At every even step `k < N`, $x_{12}^{(k)} < x_{22}^{(k)}$. -/
theorem qinState_x12_lt_x22_of_even_lt {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k < qinSteps a m ha hm hcop) (he : Even k) :
    qinState a m k 0 1 < qinState a m k 1 1 := by
  rcases (loopInv_qinState ha hm hcop k hk.le).even_lt he with h | ⟨h1, _⟩
  · exact h
  · exact absurd h1 (qinState_x12_ne_one_of_lt ha hm hcop hk)

/-- At every odd step `k ≤ N`, $x_{22}^{(k)} < x_{12}^{(k)}$. -/
theorem qinState_x22_lt_x12_of_odd {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) (ho : Odd k) :
    qinState a m k 1 1 < qinState a m k 0 1 :=
  (loopInv_qinState ha hm hcop k hk).odd_lt ho

/-- Explicit transition at an even step `k < N`: row 1 is fixed and row 2 is updated using
`q_{k+1} = leastPosQuot x₂₂ x₁₂`. -/
theorem qinState_step_even_eq {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k < qinSteps a m ha hm hcop) (he : Even k) :
    qinQuot a m (k + 1) = leastPosQuot (qinState a m k 1 1) (qinState a m k 0 1) ∧
      qinState a m (k + 1) =
        mat2 (qinState a m k 0 0) (qinState a m k 0 1)
          (qinState a m k 1 0 + qinQuot a m (k + 1) * qinState a m k 0 0)
          (leastPosRem (qinState a m k 1 1) (qinState a m k 0 1)) := by
  have hlt := qinState_x12_lt_x22_of_even_lt ha hm hcop hk he
  have hq : qinQuot a m (k + 1) = leastPosQuot (qinState a m k 1 1) (qinState a m k 0 1) := by
    rw [qinQuot_succ, stepQuot_of_gt hlt]
  refine ⟨hq, ?_⟩
  rw [qinState_succ_of_lt ha hm hcop hk, qinStep_of_gt hlt, hq]

/-- Explicit transition at an odd step `k < N`: row 2 is fixed and row 1 is updated using
`q_{k+1} = leastPosQuot x₁₂ x₂₂`. -/
theorem qinState_step_odd_eq {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k < qinSteps a m ha hm hcop) (ho : Odd k) :
    qinQuot a m (k + 1) = leastPosQuot (qinState a m k 0 1) (qinState a m k 1 1) ∧
      qinState a m (k + 1) =
        mat2 (qinState a m k 0 0 + qinQuot a m (k + 1) * qinState a m k 1 0)
          (leastPosRem (qinState a m k 0 1) (qinState a m k 1 1))
          (qinState a m k 1 0) (qinState a m k 1 1) := by
  have hlt := qinState_x22_lt_x12_of_odd ha hm hcop hk.le ho
  have hq : qinQuot a m (k + 1) = leastPosQuot (qinState a m k 0 1) (qinState a m k 1 1) := by
    rw [qinQuot_succ, stepQuot_of_lt hlt]
  refine ⟨hq, ?_⟩
  rw [qinState_succ_of_lt ha hm hcop hk, qinStep_of_lt hlt, hq]

/-- For every `1 ≤ k ≤ N`, the quotient `qinQuot a m k` is at least `1`. -/
theorem one_le_qinQuot {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    1 ≤ qinQuot a m k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  have hjN : j < qinSteps a m ha hm hcop := by omega
  have hpos := qinState_pos_entries ha hm hcop hjN.le
  rcases Nat.even_or_odd j with hj_e | hj_o
  · have hlt := qinState_x12_lt_x22_of_even_lt ha hm hcop hjN hj_e
    rw [(qinState_step_even_eq ha hm hcop hjN hj_e).1, leastPosQuot_def]
    exact Nat.div_pos (by omega) hpos.2.1
  · have hlt := qinState_x22_lt_x12_of_odd ha hm hcop hjN.le hj_o
    rw [(qinState_step_odd_eq ha hm hcop hjN hj_o).1, leastPosQuot_def]
    exact Nat.div_pos (by omega) hpos.2.2.1

/-- Property 1 & 4: the returned modular inverse satisfies `1 ≤ qinInverse a m`. -/
theorem qinInverse_pos {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    1 ≤ qinInverse a m ha hm hcop :=
  (loopInv_qinState ha hm hcop _ le_rfl).x11_pos

/-- Property 1 & 4: `qinInverse a m < m`. -/
theorem qinInverse_lt {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinInverse a m ha hm hcop < m := by
  have hinv := loopInv_qinState ha hm hcop _ le_rfl
  have hN := qinSteps_pos ha hm hcop
  have hx12 := qinState_final_x12 ha hm hcop
  have hx21 := hinv.x21_pos_of_pos hN
  have hx22 := hinv.x22_pos
  have heq := hinv.invariant
  rw [hx12, one_mul] at heq
  rw [qinInverse_def]
  nlinarith

/-- Property 4: `qinInverse a m * a ≡ 1 [MOD m]`. -/
theorem qinInverse_mul_modEq {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinInverse a m ha hm hcop * a ≡ 1 [MOD m] := by
  have hinv := loopInv_qinState ha hm hcop _ le_rfl
  have hx12 := qinState_final_x12 ha hm hcop
  have hdvd : (m : ℤ) ∣ (a : ℤ) * qinInverse a m ha hm hcop - 1 := by
    simpa [qinInverse_def, hx12] using hinv.mod_row1
  have hmod : ((a * qinInverse a m ha hm hcop : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨t, ht⟩ := hdvd
    exact ⟨-t, by push_cast; linarith⟩
  rw [mul_comm]
  exact Int.natCast_modEq_iff.mp hmod

/-- Since `1 < a < m`, the modular inverse satisfies `1 < qinInverse a m`. -/
theorem one_lt_qinInverse {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    1 < qinInverse a m ha hm hcop := by
  have hpos := qinInverse_pos ha hm hcop
  by_contra hle
  have heq1 : qinInverse a m ha hm hcop = 1 := by omega
  have hmod := qinInverse_mul_modEq ha hm hcop
  rw [heq1, one_mul, Nat.ModEq, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : 1 < m)] at hmod
  omega

/-- The modular inverse `qinInverse a m` is coprime to `m`. -/
theorem coprime_qinInverse {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    Nat.Coprime (qinInverse a m ha hm hcop) m := by
  have hmod := qinInverse_mul_modEq ha hm hcop
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (qinInverse a m ha hm hcop) m
  have hd1 : d ∣ qinInverse a m ha hm hcop := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ m := Nat.gcd_dvd_right _ _
  have hmod_d : qinInverse a m ha hm hcop * a ≡ 1 [MOD d] := hmod.of_dvd hd2
  have h0 : qinInverse a m ha hm hcop * a ≡ 0 [MOD d] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd1 a)
  have h10 : 1 ≡ 0 [MOD d] := hmod_d.symm.trans h0
  exact Nat.eq_one_of_dvd_one (Nat.modEq_zero_iff_dvd.mp h10)

/-- Property 2: recursive matrix relation for the s-states. -/
theorem qinSState_step_eq {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    qinSState a m k = stepMatrix k (qinQuot a m k) * qinSState a m (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.add_sub_cancel]
  have hjN : j < qinSteps a m ha hm hcop := by omega
  have hpos := qinState_pos_entries ha hm hcop hjN.le
  rcases Nat.even_or_odd j with hj_e | hj_o
  · obtain ⟨hq, hst⟩ := qinState_step_even_eq ha hm hcop hjN hj_e
    have hdiv := (leastPosDiv_spec hpos.2.2.1 hpos.2.1).2.2
    have hqmul : qinQuot a m (j + 1) * qinState a m j 0 1 ≤ qinState a m j 1 1 := by
      rw [hq]; nlinarith
    have hrem : leastPosRem (qinState a m j 1 1) (qinState a m j 0 1) =
        qinState a m j 1 1 - qinQuot a m (j + 1) * qinState a m j 0 1 := by
      rw [leastPosRem_def, hq]
    rw [qinSState_def, hst, hrem, stepMatrix_odd hj_e.add_one, qinSState_def, mat2_mul]
    ext r c
    fin_cases r <;> fin_cases c
    · simp only [Fin.zero_eta, mat2_00]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, mat2_01]; ring
    · simp only [Fin.mk_one, Fin.zero_eta, mat2_10]; push_cast; ring
    · simp only [Fin.mk_one, mat2_11]; push_cast [hqmul]; ring
  · obtain ⟨hq, hst⟩ := qinState_step_odd_eq ha hm hcop hjN hj_o
    have hdiv := (leastPosDiv_spec hpos.2.1 hpos.2.2.1).2.2
    have hqmul : qinQuot a m (j + 1) * qinState a m j 1 1 ≤ qinState a m j 0 1 := by
      rw [hq]; nlinarith
    have hrem : leastPosRem (qinState a m j 0 1) (qinState a m j 1 1) =
        qinState a m j 0 1 - qinQuot a m (j + 1) * qinState a m j 1 1 := by
      rw [leastPosRem_def, hq]
    rw [qinSState_def, hst, hrem, stepMatrix_even hj_o.add_one, qinSState_def, mat2_mul]
    ext r c
    fin_cases r <;> fin_cases c
    · simp only [Fin.zero_eta, mat2_00]; push_cast; ring
    · simp only [Fin.zero_eta, Fin.mk_one, mat2_01]; push_cast [hqmul]; ring
    · simp only [Fin.mk_one, Fin.zero_eta, mat2_10]; ring
    · simp only [Fin.mk_one, mat2_11]; ring

/-- Property 3 (`\label{eq:2.2}`, determinant form): $\det(\widehat{\mathcal{X}_k}) = m$ for all
`k ≤ N`. -/
theorem det_qinSState {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    (qinSState a m k).det = m := by
  have hinv := (loopInv_qinState ha hm hcop k hk).invariant
  rw [qinSState_def, det_mat2]
  have hz : (qinState a m k 0 0 : ℤ) * qinState a m k 1 1 +
      qinState a m k 0 1 * qinState a m k 1 0 = m := by exact_mod_cast hinv
  linarith

/-- Property 3 (`\label{eq:2.2}`, Qin's invariant):
$x_{11}^{(k)} x_{22}^{(k)} + x_{12}^{(k)} x_{21}^{(k)} = m$ for all `k ≤ N`. -/
theorem qinInvariant {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    qinState a m k 0 0 * qinState a m k 1 1 +
      qinState a m k 0 1 * qinState a m k 1 0 = m :=
  (loopInv_qinState ha hm hcop k hk).invariant

/-- Property 4 (Duality transform of the final s-state):
$\begin{pmatrix} 1 & 0 \\ x_{22}^{(N)} & 1 \end{pmatrix} \widehat{\mathcal{X}_N} =
\begin{pmatrix} a^{-1} \bmod m & -1 \\ m & 0 \end{pmatrix}$. -/
theorem duality_mul_qinSState_final {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    let N := qinSteps a m ha hm hcop
    mat2 1 0 (qinState a m N 1 1 : ℤ) 1 * qinSState a m N =
      mat2 (qinInverse a m ha hm hcop : ℤ) (-1) (m : ℤ) 0 := by
  dsimp only
  set N := qinSteps a m ha hm hcop
  have hinv : (qinState a m N 0 0 : ℤ) * qinState a m N 1 1 +
      qinState a m N 0 1 * qinState a m N 1 0 = m := by
    exact_mod_cast qinInvariant ha hm hcop le_rfl
  have hx12 : qinState a m N 0 1 = 1 := qinState_final_x12 ha hm hcop
  rw [hx12, Nat.cast_one, one_mul] at hinv
  rw [qinSState_def, mat2_mul, hx12]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [qinInverse_def, N]
  linarith

end Papers.arxiv_2310_09103
