module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Razumov, "On Poincar\'e-Birkhoff-Witt
   basis of quantum general linear superalgebra", arXiv:2301.08574 (v1),
   https://arxiv.org/abs/2301.08574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08574.SerreRelations

import Mathlib.Tactic

/-!
# Cartan–Weyl Root Vectors, Homogeneity, and Proposition 4.1

This module formalizes the recursive definition `(\ref{41a})`–`(\ref{41b})` of the Cartan–Weyl
root vectors `E_{ij}` and `F_{ij}` in `U_q(gl_{M|N})`, their `Q`-grades and `ZMod 2`-parities,
and Proposition 4.1 (`(\ref{e41a})` with its exponent repair).

## Main declarations

- `rootE`, `rootF`, `rootE_succ`, `rootE_step`, `rootF_succ`, `rootF_step`, `fin_pair_right_rec`:
  Cartan–Weyl root vectors `E_{ij}` and `F_{ij}` (`(\ref{41a})`–`(\ref{41b})`).
- `rootE_mem_qGrade`, `rootF_mem_qGrade`, `rootE_mem_superGrade`, `rootF_mem_superGrade`,
  `rootParity_latticePosRoot_eq_zero_iff`, `rootParity_latticePosRoot_eq_one_iff`:
  homogeneity and repaired parity characterization (`j.val < M ∨ M ≤ i.val` in 0-based indexing).
- `rootE_step_explicit`, `rootF_step_explicit`: explicit `q`-commutator formulas
  (`arXiv.tex` line 241).
- `kGen_mul_rootE`, `rootE_mul_kGen`, `kGen_mul_rootF`, `rootF_mul_kGen`, `prop4_1_e`, `prop4_1_f`:
  Cartan conjugation and repaired Proposition 4.1 (`(\ref{e41a})`).

## Source correspondence

- `arXiv.tex`, Section 4 (lines 234–291).

## Formalization Notes

- In `arXiv.tex` line 255 (`arXiv:2301.08574v1`), `[E_{ij}] = 0` is stated iff `j < M` or `i > M`
  (missing `j = M`); the true characterization is `rootParity_latticePosRoot_eq_zero_iff`
  (`j.val < M ∨ M ≤ i.val` in 0-based indexing, i.e., `j ≤ M` or `i > M` in 1-based).
- In `arXiv.tex` line 272 (`\ref{e41a}`, Proposition 4.1), the right-hand sides print
  `(q^\nu \delta_{ij} + q^{-\nu} \delta_{in}) E_{jn}` and
  `(q^{-\nu} \delta_{ij} + q^\nu \delta_{ik}) E_{jn}` instead of `q^{\nu(\delta_{ij}-\delta_{in})}
  E_{jn}` and `q^{-\nu(\delta_{ij}-\delta_{in})} F_{jn}`; repaired in `prop4_1_e` and `prop4_1_f`.
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

/-! ### Cartan–Weyl root vectors `E_{ij}` and `F_{ij}` `(\ref{41a})`–`(\ref{41b})` -/

/-- Auxiliary recursion for `rootE` indexed by distance `d = j - i - 1`. -/
noncomputable def rootEAux (ħ : ℂ) (M N : ℕ) (i : ℕ) : ℕ → UqGlMN ħ M N
  | 0 => if h : i < M + N - 1 then eGen ħ ⟨i, h⟩ else 0
  | d + 1 =>
    if h : i + d + 1 < M + N - 1 then
      qSupercommAt ħ M N
        (latticePosRoot (⟨i, by omega⟩ : Fin (M + N)) ⟨i + d + 1, by omega⟩)
        (simpleLatticeRoot ⟨i + d + 1, h⟩)
        (rootEAux ħ M N i d)
        (eGen ħ ⟨i + d + 1, h⟩)
    else 0

/-- Auxiliary recursion for `rootF` indexed by distance `d = j - i - 1`. -/
noncomputable def rootFAux (ħ : ℂ) (M N : ℕ) (i : ℕ) : ℕ → UqGlMN ħ M N
  | 0 => if h : i < M + N - 1 then fGen ħ ⟨i, h⟩ else 0
  | d + 1 =>
    if h : i + d + 1 < M + N - 1 then
      qSupercommAt ħ M N
        (-simpleLatticeRoot ⟨i + d + 1, h⟩)
        (-latticePosRoot (⟨i, by omega⟩ : Fin (M + N)) ⟨i + d + 1, by omega⟩)
        (fGen ħ ⟨i + d + 1, h⟩)
        (rootFAux ħ M N i d)
    else 0

/-- Raising Cartan–Weyl root vector `E_{ij}` for `i < j` (`0` when `¬ i < j`). -/
noncomputable def rootE (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N)) : UqGlMN ħ M N :=
  if i < j then rootEAux ħ M N i.val (j.val - i.val - 1) else 0

/-- Lowering Cartan–Weyl root vector `F_{ij}` for `i < j` (`0` when `¬ i < j`). -/
noncomputable def rootF (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N)) : UqGlMN ħ M N :=
  if i < j then rootFAux ħ M N i.val (j.val - i.val - 1) else 0

theorem rootE_def (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N)) :
    rootE ħ i j = if i < j then rootEAux ħ M N i.val (j.val - i.val - 1) else 0 := rfl

theorem rootF_def (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N)) :
    rootF ħ i j = if i < j then rootFAux ħ M N i.val (j.val - i.val - 1) else 0 := rfl

/-- Base case `(\ref{41a})`: `E_{i, i+1} = E_i`. -/
@[simp] theorem rootE_succ (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    rootE ħ (⟨i.val, by omega⟩ : Fin (M + N)) ⟨i.val + 1, by omega⟩ = eGen ħ i := by
  have hlt : (⟨i.val, by omega⟩ : Fin (M + N)) < ⟨i.val + 1, by omega⟩ := by
    simp [Fin.lt_def]
  rw [rootE_def]
  simp only [hlt, ↓reduceIte]
  have hzero : (i.val + 1) - i.val - 1 = 0 := by omega
  rw [hzero, rootEAux]
  simp [i.isLt]

/-- Base case `(\ref{41a})`: `F_{i, i+1} = F_i`. -/
@[simp] theorem rootF_succ (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    rootF ħ (⟨i.val, by omega⟩ : Fin (M + N)) ⟨i.val + 1, by omega⟩ = fGen ħ i := by
  have hlt : (⟨i.val, by omega⟩ : Fin (M + N)) < ⟨i.val + 1, by omega⟩ := by
    simp [Fin.lt_def]
  rw [rootF_def]
  simp only [hlt, ↓reduceIte]
  have hzero : (i.val + 1) - i.val - 1 = 0 := by omega
  rw [hzero, rootFAux]
  simp [i.isLt]

/-- Recursive step `(\ref{41b})`: `E_{i, j+1} = ⟦E_{ij}, E_j⟧`. -/
theorem rootE_step (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (hj : j.val + 1 < M + N) :
    rootE ħ i ⟨j.val + 1, hj⟩ =
      qSupercommAt ħ M N (latticePosRoot i j) (simpleLatticeRoot ⟨j.val, by omega⟩)
        (rootE ħ i j) (eGen ħ ⟨j.val, by omega⟩) := by
  have hij' : i.val < j.val := hij
  have hlt1 : i < (⟨j.val + 1, hj⟩ : Fin (M + N)) := by
    simp only [Fin.lt_def]; exact Nat.lt_succ_of_lt hij'
  rw [rootE_def, rootE_def]
  simp only [hlt1, hij, ↓reduceIte]
  have hd : (j.val + 1) - i.val - 1 = (j.val - i.val - 1) + 1 := by omega
  have hid : i.val + (j.val - i.val - 1) + 1 = j.val := by omega
  have hj1 : j.val < M + N - 1 := by omega
  rw [hd, rootEAux]
  simp only [hid, hj1, ↓reduceDIte]

/-- Recursive step `(\ref{41b})`: `F_{i, j+1} = ⟦F_j, F_{ij}⟧`. -/
theorem rootF_step (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (hj : j.val + 1 < M + N) :
    rootF ħ i ⟨j.val + 1, hj⟩ =
      qSupercommAt ħ M N (-simpleLatticeRoot ⟨j.val, by omega⟩) (-latticePosRoot i j)
        (fGen ħ ⟨j.val, by omega⟩) (rootF ħ i j) := by
  have hij' : i.val < j.val := hij
  have hlt1 : i < (⟨j.val + 1, hj⟩ : Fin (M + N)) := by
    simp only [Fin.lt_def]; exact Nat.lt_succ_of_lt hij'
  rw [rootF_def, rootF_def]
  simp only [hlt1, hij, ↓reduceIte]
  have hd : (j.val + 1) - i.val - 1 = (j.val - i.val - 1) + 1 := by omega
  have hid : i.val + (j.val - i.val - 1) + 1 = j.val := by omega
  have hj1 : j.val < M + N - 1 := by omega
  rw [hd, rootFAux]
  simp only [hid, hj1, ↓reduceDIte]

/-- Right-endpoint induction on ordered pairs `i < j` in `Fin (M + N)`. -/
theorem fin_pair_right_rec {M N : ℕ} {motive : Fin (M + N) → Fin (M + N) → Prop}
    (hbase : ∀ k : Fin (M + N - 1), motive ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩)
    (hstep : ∀ i j : Fin (M + N), i < j → ∀ hj : j.val + 1 < M + N,
      motive i j → motive i ⟨j.val + 1, hj⟩)
    {i j : Fin (M + N)} (hij : i < j) : motive i j := by
  have hmain : ∀ d : ℕ, ∀ j : Fin (M + N), i < j → j.val - i.val - 1 = d → motive i j := by
    intro d
    induction d with
    | zero =>
      intro j hij hd
      have hlt : i.val < j.val := hij
      have hik : i.val < M + N - 1 := by omega
      have hk1 : (⟨i.val, hik⟩ : Fin (M + N - 1)).val = i.val := rfl
      have h1 : (⟨i.val, by omega⟩ : Fin (M + N)) = i := Fin.eta i _
      have h2 : (⟨i.val + 1, by omega⟩ : Fin (M + N)) = j := Fin.ext (by dsimp; omega)
      simpa only [hk1, h1, h2] using hbase ⟨i.val, hik⟩
    | succ d ih =>
      intro j hij hd
      have hlt : i.val < j.val := hij
      let j0 : Fin (M + N) := ⟨j.val - 1, by omega⟩
      have hij0 : i < j0 := by simp [Fin.lt_def, j0]; omega
      have hj01 : j0.val + 1 < M + N := by dsimp [j0]; omega
      have hjEq : (⟨j0.val + 1, hj01⟩ : Fin (M + N)) = j := Fin.ext (by dsimp [j0]; omega)
      rw [← hjEq]
      exact hstep i j0 hij0 hj01 (ih j0 hij0 (by dsimp [j0]; omega))
  exact hmain (j.val - i.val - 1) j hij rfl

/-! ### Root-lattice grades, parities, and explicit step formulas -/

theorem rootParity_latticePosRoot_all (M N : ℕ) {i j : Fin (M + N)} (hij : i < j) :
    rootParity M N (latticePosRoot i j) = parityIdx M i + parityIdx M j := by
  by_cases hM : 1 ≤ M
  · by_cases hN : 1 ≤ N
    · exact rootParity_latticePosRoot hM hN hij
    · have hiM : i.val < M := by have := i.isLt; omega
      have hjM : j.val < M := by have := j.isLt; omega
      rw [parityIdx_of_lt hiM, parityIdx_of_lt hjM, add_zero, rootParity_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk : k.val + 1 ≠ M := by have := k.isLt; omega
      simp [hk]
  · have hiM : M ≤ i.val := by omega
    have hjM : M ≤ j.val := by omega
    rw [parityIdx_of_le hiM, parityIdx_of_le hjM, rootParity_apply]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : k.val + 1 ≠ M := by omega
    simp [hk]

/-- Repaired parity characterization (`arXiv.tex` line 255):
`[α_{ij}] = 0` iff `j.val < M ∨ M ≤ i.val` (`j ≤ M` or `i > M` in 1-based indexing). -/
theorem rootParity_latticePosRoot_eq_zero_iff (M N : ℕ) {i j : Fin (M + N)} (hij : i < j) :
    rootParity M N (latticePosRoot i j) = 0 ↔ j.val < M ∨ M ≤ i.val := by
  rw [rootParity_latticePosRoot_all M N hij]
  have hij' : i.val < j.val := hij
  by_cases hi : i.val < M <;> by_cases hj : j.val < M
  · rw [parityIdx_of_lt hi, parityIdx_of_lt hj]; simp [hj]
  · rw [parityIdx_of_lt hi, parityIdx_of_le (Nat.not_lt.mp hj)]
    constructor <;> intro h
    · exfalso; revert h; decide
    · omega
  · exfalso; omega
  · rw [parityIdx_of_le (Nat.not_lt.mp hi), parityIdx_of_le (Nat.not_lt.mp hj)]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11, Nat.not_lt.mp hi]

/-- Odd parity characterization (`arXiv.tex` line 259):
`[α_{ij}] = 1` iff `i.val < M ∧ M ≤ j.val` (`i ≤ M < j` in 1-based indexing). -/
theorem rootParity_latticePosRoot_eq_one_iff (M N : ℕ) {i j : Fin (M + N)} (hij : i < j) :
    rootParity M N (latticePosRoot i j) = 1 ↔ i.val < M ∧ M ≤ j.val := by
  rw [rootParity_latticePosRoot_all M N hij]
  have hij' : i.val < j.val := hij
  by_cases hi : i.val < M <;> by_cases hj : j.val < M
  · rw [parityIdx_of_lt hi, parityIdx_of_lt hj]; simp [hj]
  · rw [parityIdx_of_lt hi, parityIdx_of_le (Nat.not_lt.mp hj)]
    simp [hi, Nat.not_lt.mp hj]
  · exfalso; omega
  · rw [parityIdx_of_le (Nat.not_lt.mp hi), parityIdx_of_le (Nat.not_lt.mp hj)]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [h11]
    constructor <;> intro h
    · exfalso; revert h; decide
    · omega

private lemma qSupercommAt_mem_uqQGrade {ħ : ℂ} {M N : ℕ} {α β : RootLattice M N}
    {x y : UqGlMN ħ M N} (hx : x ∈ uqQGrade ħ M N α) (hy : y ∈ uqQGrade ħ M N β) :
    qSupercommAt ħ M N α β x y ∈ uqQGrade ħ M N (α + β) := by
  rw [qSupercommAt_def]
  have h1 : x * y ∈ uqQGrade ħ M N (α + β) := SetLike.mul_mem_graded hx hy
  have h2 : y * x ∈ uqQGrade ħ M N (α + β) := by
    rw [add_comm]
    exact SetLike.mul_mem_graded hy hx
  exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)

theorem rootE_mem_qGrade (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    rootE ħ i j ∈ uqQGrade ħ M N (latticePosRoot i j) := by
  refine fin_pair_right_rec (motive := fun a b ↦ rootE ħ a b ∈ uqQGrade ħ M N (latticePosRoot a b))
    (fun k ↦ ?_) (fun a b hab hb ih ↦ ?_) hij
  · rw [rootE_succ ħ k, latticePosRoot_succ]
    exact eGen_mem_qGrade ħ k
  · rw [rootE_step ħ hab hb, ← latticePosRoot_add_succ hab hb]
    exact qSupercommAt_mem_uqQGrade ih (eGen_mem_qGrade ħ ⟨b.val, by omega⟩)

theorem rootF_mem_qGrade (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    rootF ħ i j ∈ uqQGrade ħ M N (-latticePosRoot i j) := by
  refine fin_pair_right_rec
    (motive := fun a b ↦ rootF ħ a b ∈ uqQGrade ħ M N (-latticePosRoot a b))
    (fun k ↦ ?_) (fun a b hab hb ih ↦ ?_) hij
  · rw [rootF_succ ħ k, latticePosRoot_succ]
    exact fGen_mem_qGrade ħ k
  · rw [rootF_step ħ hab hb, ← latticePosRoot_add_succ hab hb, neg_add,
      add_comm (-latticePosRoot a b) (-simpleLatticeRoot ⟨b.val, by omega⟩)]
    exact qSupercommAt_mem_uqQGrade (fGen_mem_qGrade ħ ⟨b.val, by omega⟩) ih

theorem rootE_mem_superGrade (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    rootE ħ i j ∈ uqSuperGrade ħ M N (parityIdx M i + parityIdx M j) := by
  rw [uqSuperGrade_def, ← rootParity_latticePosRoot_all M N hij]
  exact TauCeti.mem_coarsenGrading_of_mem (rootParity M N) (rootE_mem_qGrade ħ hij)

theorem rootF_mem_superGrade (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j) :
    rootF ħ i j ∈ uqSuperGrade ħ M N (parityIdx M i + parityIdx M j) := by
  rw [uqSuperGrade_def, ← rootParity_latticePosRoot_all M N hij,
    ← rootParity_neg M N (latticePosRoot i j)]
  exact TauCeti.mem_coarsenGrading_of_mem (rootParity M N) (rootF_mem_qGrade ħ hij)

private lemma koszulSign_posRoot_simple_succ {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (hj : j.val + 1 < M + N) :
    Superalgebra.koszulSign (rootParity M N (latticePosRoot i j))
      (rootParity M N (simpleLatticeRoot ⟨j.val, by omega⟩)) = 1 := by
  let j1 : Fin (M + N) := ⟨j.val + 1, hj⟩
  have hp1 : rootParity M N (latticePosRoot i j) = parityIdx M i + parityIdx M j :=
    rootParity_latticePosRoot_all M N hij
  have hp2 : rootParity M N (simpleLatticeRoot ⟨j.val, by omega⟩) =
      parityIdx M j + parityIdx M j1 := by
    rw [← latticePosRoot_succ ⟨j.val, by omega⟩]
    exact rootParity_latticePosRoot_all M N (by simp [Fin.lt_def])
  rw [hp1, hp2, Superalgebra.koszulSign_eq_ite]
  have hij' : i.val < j.val := hij
  by_cases hi : i.val < M
  · by_cases hjM : j.val < M
    · by_cases hj1 : j1.val < M
      · simp [parityIdx_of_lt hi, parityIdx_of_lt hjM, parityIdx_of_lt hj1]
      · simp [parityIdx_of_lt hi, parityIdx_of_lt hjM, parityIdx_of_le (Nat.not_lt.mp hj1)]
    · have hj1 : M ≤ j1.val := by dsimp [j1]; omega
      have h0 : parityIdx M i = 0 := parityIdx_of_lt hi
      have h1 : parityIdx M j = 1 := parityIdx_of_le (Nat.not_lt.mp hjM)
      have h2 : parityIdx M j1 = 1 := parityIdx_of_le hj1
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h0, h1, h2, h11]
  · have hjM : M ≤ j.val := by omega
    have hj1 : M ≤ j1.val := by dsimp [j1]; omega
    have h0 : parityIdx M i = 1 := parityIdx_of_le (Nat.not_lt.mp hi)
    have h1 : parityIdx M j = 1 := parityIdx_of_le hjM
    have h2 : parityIdx M j1 = 1 := parityIdx_of_le hj1
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h0, h1, h2, h11]

/-- Explicit recursion `(\ref{41b})`: `E_{i, j+1} = E_{ij} E_j - q_j E_j E_{ij}`. -/
theorem rootE_step_explicit (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (hj : j.val + 1 < M + N) :
    rootE ħ i ⟨j.val + 1, hj⟩ =
      rootE ħ i j * eGen ħ ⟨j.val, by omega⟩ -
        qParam ħ M j • (eGen ħ ⟨j.val, by omega⟩ * rootE ħ i j) := by
  rw [rootE_step ħ hij hj, qSupercommAt_def,
    qSupercommCoeff_pos_pos ħ (zero_rootLt_latticePosRoot hij)
      (zero_rootLt_simple ⟨j.val, by omega⟩),
    koszulSign_posRoot_simple_succ hij hj]
  have hbil : rootBilin M N (latticePosRoot i j) (simpleLatticeRoot ⟨j.val, by omega⟩) =
      -dIdx M j := by
    refine (Int.cast_inj (α := ℂ)).mp ?_
    rw [← bilinForm_rootToWeight, rootToWeight_latticePosRoot M N hij, rootToWeight_simple,
      simpleRoot_def]
    simpa [Int.cast_neg] using
      bilin_bfa_left M N hij (by simp [Fin.lt_def] : j < ⟨j.val + 1, hj⟩)
  rw [hbil, Int.cast_neg, neg_neg, Units.val_one, Int.cast_one, one_mul, qParam_def]

/-- Explicit recursion `(\ref{41b})`: `F_{i, j+1} = F_j F_{ij} - q_j⁻¹ F_{ij} F_j`. -/
theorem rootF_step_explicit (ħ : ℂ) {M N : ℕ} {i j : Fin (M + N)} (hij : i < j)
    (hj : j.val + 1 < M + N) :
    rootF ħ i ⟨j.val + 1, hj⟩ =
      fGen ħ ⟨j.val, by omega⟩ * rootF ħ i j -
        (qParam ħ M j)⁻¹ • (rootF ħ i j * fGen ħ ⟨j.val, by omega⟩) := by
  rw [rootF_step ħ hij hj, qSupercommAt_def,
    qSupercommCoeff_neg_neg ħ (neg_simple_rootLt_zero ⟨j.val, by omega⟩)
      (neg_latticePosRoot_rootLt_zero hij),
    rootBilin_neg_neg, rootParity_neg, rootParity_neg, Superalgebra.koszulSign_comm,
    koszulSign_posRoot_simple_succ hij hj]
  have hbil : rootBilin M N (simpleLatticeRoot ⟨j.val, by omega⟩) (latticePosRoot i j) =
      -dIdx M j := by
    rw [rootBilin_comm]
    refine (Int.cast_inj (α := ℂ)).mp ?_
    rw [← bilinForm_rootToWeight, rootToWeight_latticePosRoot M N hij, rootToWeight_simple,
      simpleRoot_def]
    simpa [Int.cast_neg] using
      bilin_bfa_left M N hij (by simp [Fin.lt_def] : j < ⟨j.val + 1, hj⟩)
  rw [hbil, Int.cast_neg, Units.val_one, Int.cast_one, one_mul, qParam_inv]

/-! ### Cartan conjugation and Proposition 4.1 (`(\ref{e41a})` repaired) -/

private lemma kGen_conj_mul {ħ : ℂ} {M N : ℕ} (X : Cartan M N) {a b : UqGlMN ħ M N} {μ ν : ℂ}
    (ha : kGen ħ X * a * kGen ħ (-X) = qPow ħ μ • a)
    (hb : kGen ħ X * b * kGen ħ (-X) = qPow ħ ν • b) :
    kGen ħ X * (a * b) * kGen ħ (-X) = qPow ħ (μ + ν) • (a * b) := by
  calc kGen ħ X * (a * b) * kGen ħ (-X)
      = (kGen ħ X * a * kGen ħ (-X)) * (kGen ħ X * b * kGen ħ (-X)) := by
        simp only [mul_assoc]
        rw [← mul_assoc (kGen ħ (-X)) (kGen ħ X), kGen_neg_mul_kGen, one_mul]
    _ = (qPow ħ μ • a) * (qPow ħ ν • b) := by rw [ha, hb]
    _ = qPow ħ (μ + ν) • (a * b) := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← qPow_add]

theorem kGen_mul_rootE_kGen_neg (ħ : ℂ) {M N : ℕ} (X : Cartan M N)
    {j n : Fin (M + N)} (hjn : j < n) :
    kGen ħ X * rootE ħ j n * kGen ħ (-X) = qPow ħ (rootVec M N j n X) • rootE ħ j n := by
  refine fin_pair_right_rec (motive := fun a b ↦
    kGen ħ X * rootE ħ a b * kGen ħ (-X) = qPow ħ (rootVec M N a b X) • rootE ħ a b)
    (fun k ↦ ?_) (fun a b hab hb ih ↦ ?_) hjn
  · rw [rootE_succ ħ k, kGen_eGen_kGen_neg, ← simpleRoot_def]
  · let k : Fin (M + N - 1) := ⟨b.val, by omega⟩
    rw [rootE_step_explicit ħ hab hb, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    have h1 := kGen_conj_mul X ih (kGen_eGen_kGen_neg ħ X k)
    have h2 := kGen_conj_mul X (kGen_eGen_kGen_neg ħ X k) ih
    have hroot : rootVec M N a b X + simpleRoot M N k X =
        rootVec M N a ⟨b.val + 1, hb⟩ X := by
      simp only [rootVec_apply, simpleRoot_apply, k]
      ring
    rw [add_comm (simpleRoot M N k X)] at h2
    rw [h1, h2, hroot, smul_comm (qParam ħ M b), ← smul_sub]

theorem kGen_mul_rootF_kGen_neg (ħ : ℂ) {M N : ℕ} (X : Cartan M N)
    {j n : Fin (M + N)} (hjn : j < n) :
    kGen ħ X * rootF ħ j n * kGen ħ (-X) = qPow ħ (-rootVec M N j n X) • rootF ħ j n := by
  refine fin_pair_right_rec (motive := fun a b ↦
    kGen ħ X * rootF ħ a b * kGen ħ (-X) = qPow ħ (-rootVec M N a b X) • rootF ħ a b)
    (fun k ↦ ?_) (fun a b hab hb ih ↦ ?_) hjn
  · rw [rootF_succ ħ k, kGen_fGen_kGen_neg, ← simpleRoot_def]
  · let k : Fin (M + N - 1) := ⟨b.val, by omega⟩
    rw [rootF_step_explicit ħ hab hb, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    have h1 := kGen_conj_mul X (kGen_fGen_kGen_neg ħ X k) ih
    have h2 := kGen_conj_mul X ih (kGen_fGen_kGen_neg ħ X k)
    have hroot : -simpleRoot M N k X + -rootVec M N a b X =
        -rootVec M N a ⟨b.val + 1, hb⟩ X := by
      simp only [rootVec_apply, simpleRoot_apply, k]
      ring
    rw [add_comm (-rootVec M N a b X)] at h2
    rw [h1, h2, hroot, smul_comm (qParam ħ M b)⁻¹, ← smul_sub]

theorem kGen_mul_rootE (ħ : ℂ) {M N : ℕ} (X : Cartan M N) {j n : Fin (M + N)} (hjn : j < n) :
    kGen ħ X * rootE ħ j n = qPow ħ (rootVec M N j n X) • (rootE ħ j n * kGen ħ X) := by
  calc kGen ħ X * rootE ħ j n = (kGen ħ X * rootE ħ j n * kGen ħ (-X)) * kGen ħ X := by
        rw [mul_assoc, mul_assoc, kGen_neg_mul_kGen, mul_one]
    _ = qPow ħ (rootVec M N j n X) • (rootE ħ j n * kGen ħ X) := by
        rw [kGen_mul_rootE_kGen_neg ħ X hjn, smul_mul_assoc]

theorem rootE_mul_kGen (ħ : ℂ) {M N : ℕ} {j n : Fin (M + N)} (hjn : j < n) (X : Cartan M N) :
    rootE ħ j n * kGen ħ X = qPow ħ (-rootVec M N j n X) • (kGen ħ X * rootE ħ j n) := by
  calc rootE ħ j n * kGen ħ X
      = (qPow ħ (-rootVec M N j n X) * qPow ħ (rootVec M N j n X)) •
          (rootE ħ j n * kGen ħ X) := by
        rw [← qPow_add, neg_add_cancel, qPow_zero, one_smul]
    _ = qPow ħ (-rootVec M N j n X) • (kGen ħ X * rootE ħ j n) := by
        rw [mul_smul, kGen_mul_rootE ħ X hjn]

theorem kGen_mul_rootF (ħ : ℂ) {M N : ℕ} (X : Cartan M N) {j n : Fin (M + N)} (hjn : j < n) :
    kGen ħ X * rootF ħ j n = qPow ħ (-rootVec M N j n X) • (rootF ħ j n * kGen ħ X) := by
  calc kGen ħ X * rootF ħ j n = (kGen ħ X * rootF ħ j n * kGen ħ (-X)) * kGen ħ X := by
        rw [mul_assoc, mul_assoc, kGen_neg_mul_kGen, mul_one]
    _ = qPow ħ (-rootVec M N j n X) • (rootF ħ j n * kGen ħ X) := by
        rw [kGen_mul_rootF_kGen_neg ħ X hjn, smul_mul_assoc]

theorem rootF_mul_kGen (ħ : ℂ) {M N : ℕ} {j n : Fin (M + N)} (hjn : j < n) (X : Cartan M N) :
    rootF ħ j n * kGen ħ X = qPow ħ (rootVec M N j n X) • (kGen ħ X * rootF ħ j n) := by
  calc rootF ħ j n * kGen ħ X
      = (qPow ħ (rootVec M N j n X) * qPow ħ (-rootVec M N j n X)) •
          (rootF ħ j n * kGen ħ X) := by
        rw [← qPow_add, add_neg_cancel, qPow_zero, one_smul]
    _ = qPow ħ (rootVec M N j n X) • (kGen ħ X * rootF ħ j n) := by
        rw [mul_smul, kGen_mul_rootF ħ X hjn]

/-- Proposition 4.1 (`(\ref{e41a})` repaired), raising part:
`q^{ν K_i} E_{jn} q^{-ν K_i} = q^{ν (δ_{ij} - δ_{in})} E_{jn}`. -/
theorem prop4_1_e (ħ ν : ℂ) {M N : ℕ} (i : Fin (M + N)) {j n : Fin (M + N)} (hjn : j < n) :
    kGen ħ (ν • cartanUnit M N i) * rootE ħ j n * kGen ħ (-(ν • cartanUnit M N i)) =
      qPow ħ (ν * ((if i = j then (1 : ℂ) else 0) - (if i = n then 1 else 0))) •
        rootE ħ j n := by
  rw [kGen_mul_rootE_kGen_neg ħ _ hjn, rootVec_apply]
  congr 2
  simp only [SetLike.val_smul, Matrix.smul_apply, coe_cartanUnit, matUnit_apply, smul_eq_mul,
    and_self, mul_ite, mul_one, mul_zero]
  split_ifs <;> ring

/-- Proposition 4.1 (`(\ref{e41a})` repaired), lowering part:
`q^{ν K_i} F_{jn} q^{-ν K_i} = q^{-ν (δ_{ij} - δ_{in})} F_{jn}`. -/
theorem prop4_1_f (ħ ν : ℂ) {M N : ℕ} (i : Fin (M + N)) {j n : Fin (M + N)} (hjn : j < n) :
    kGen ħ (ν • cartanUnit M N i) * rootF ħ j n * kGen ħ (-(ν • cartanUnit M N i)) =
      qPow ħ (-ν * ((if i = j then (1 : ℂ) else 0) - (if i = n then 1 else 0))) •
        rootF ħ j n := by
  rw [kGen_mul_rootF_kGen_neg ħ _ hjn, rootVec_apply]
  congr 2
  simp only [SetLike.val_smul, Matrix.smul_apply, coe_cartanUnit, matUnit_apply, smul_eq_mul,
    and_self, mul_ite, mul_one, mul_zero]
  split_ifs <;> ring

end Papers.arxiv_2301_08574
