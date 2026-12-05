module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabia Hameed, Sidra Nosheen, "Relationship
   between the 2n-points binary and (3n-1)-points quaternary approximating subdivision schemes",
   arXiv:2305.07115 (v1), https://arxiv.org/abs/2305.07115. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07115.ApplicationsEven
public import Papers.arxiv_2305_07115.HolderTools

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Hölder Regularity Analysis for the Even-`n` Subdivision Pairs

This module proves exact formulas, tight certified numerical bounds, binary–quaternary regularity
invariance, and disproofs of the claimed numerical Hölder regularities for all three even-`n`
(`n = 2m`, `m = 1, 2, 3`) pairs of dual approximating subdivision schemes:

- **4-point binary / 5-point relaxed quaternary** (`p = 5`, `t = 2`, residual vector `e4`):
  exact transition matrices `E_0, E_1, E_2`, exact `L^∞` norms `‖E_q‖ = 11 / 6`, exact Perron root
  `ρ(E_0) = 11 / 6`, exact joint spectral radius `11 / 6` for both `dynLevinFamily` and
  `paperTransitionFamily`, exact common Hölder regularity `5 - log₂(11 / 6) ∈ (4.1255, 4.1256)`
  for both binary and quaternary schemes under both families, and strict disproof of the claimed
  values `4.124809715` and `4.12397897`.
- **8-point binary / 11-point relaxed quaternary** (`p = 9`, `t = 6`, residual vector `e8`):
  uniform `L^∞` norm bound `‖E_q‖ ≤ 12749 / 10000`, Collatz–Wielandt lower bound
  `12586 / 10000 ≤ ρ(E_0)`, exact binary–quaternary invariance, certified interval `(8.649, 8.67)`
  for both `holderRegularity` and `paperHolderRegularity` (binary and quaternary), and strict
  disproof of the claimed values `8.575077912` and `8.561638397`.
- **12-point binary / 17-point relaxed quaternary** (`p = 13`, `t = 10`, residual vector `e12`):
  uniform `L^∞` norm bound `‖E_q‖ ≤ 10678 / 10000`, Collatz–Wielandt lower bound
  `10422 / 10000 ≤ ρ(E_0)`, exact binary–quaternary invariance, certified interval
  `(12.905, 12.941)` for both `holderRegularity` and `paperHolderRegularity` (binary and
  quaternary), and strict disproof of the claimed values `12.72368201` and `12.69332847`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- 4-point / 5-point: `transitionMatrix_e4_zero`, `transitionMatrix_e4_one`,
  `transitionMatrix_e4_two`, `norm_transitionMatrix_e4_le`, `norm_transitionMatrix_e4_eq`,
  `perronRoot_transitionMatrix_e4_zero`, `jointSpectralRadius_dynLevin_e4`,
  `jointSpectralRadius_paperTransition_e4`, `holderRegularity_binary4_eq`,
  `paperHolderRegularity_binary4_eq`, `holderRegularity_quaternary5_eq`,
  `paperHolderRegularity_quaternary5_eq`, `holderRegularity_binary4_bounds`,
  `thm4_1_paper_claims_disproved`.
- 8-point / 11-point: `norm_transitionMatrix_e8_le`, `perronRoot_transitionMatrix_e8_zero_ge`,
  `jointSpectralRadius_dynLevin_e8_bounds`, `holderRegularity_quaternary11_eq_binary8`,
  `holderRegularity_binary8_bounds`, `paperHolderRegularity_binary8_bounds`,
  `holderRegularity_quaternary11_bounds`, `paperHolderRegularity_quaternary11_bounds`,
  `thm4_3_paper_claims_disproved`.
- 12-point / 17-point: `norm_transitionMatrix_e12_le`, `perronRoot_transitionMatrix_e12_zero_ge`,
  `jointSpectralRadius_dynLevin_e12_bounds`, `holderRegularity_quaternary17_eq_binary12`,
  `holderRegularity_binary12_bounds`, `paperHolderRegularity_binary12_bounds`,
  `holderRegularity_quaternary17_bounds`, `paperHolderRegularity_quaternary17_bounds`,
  `thm4_6_paper_claims_disproved`.

## Source correspondence

Formalizes Section 4, Theorems 4.1, 4.3, and 4.6 of Rabia Hameed and
Sidra Nosheen, *Relationship Between the $2n$-points Binary and $(3n-1)$-points Quaternary
Approximating Subdivision Schemes*, `arXiv:2305.07115` (v1).

## Formalization Notes

All six numerical Hölder regularities asserted in Theorems 4.1, 4.3, and 4.6 of
`arXiv:2305.07115` (v1) are strictly smaller than the true regularities under both the standard
Dyn–Levin family (`holderRegularity`) and the paper's extended family (`paperHolderRegularity`),
as proved by `thm4_1_paper_claims_disproved`, `thm4_3_paper_claims_disproved`, and
`thm4_6_paper_claims_disproved`. Furthermore, the binary and quaternary schemes share the exact
same Dyn–Levin Hölder regularity in all three cases (and the exact same extended-family Hölder
regularity `5 - log₂(11 / 6)` in the 4-point/5-point case).
-/

public section

namespace Papers.arxiv_2305_07115

open scoped Matrix NNReal Matrix.Norms.Operator

/-! ### Private Reusable Helpers -/

section PrivateHelpers

/-- Uniform `L^∞` operator-norm bound for binary transition matrices `transitionMatrix 2 e q` from
the even-index and odd-index sums of a nonnegative residual vector `e`. -/
private lemma norm_transitionMatrix_two_le_of_parity_sums {t : ℕ} {e : Fin (t + 1) → ℝ}
    (he : ∀ k, 0 ≤ e k) {M : ℝ} (hM : 0 ≤ M)
    (heven : ∑ k : Fin (t + 1), (if k.1 % 2 = 0 then e k else 0) ≤ M)
    (hodd : ∑ k : Fin (t + 1), (if k.1 % 2 = 1 then e k else 0) ≤ M) (q : ℕ) :
    ‖transitionMatrix 2 e q‖ ≤ M := by
  refine linfty_opNorm_le_of_rowSum_le hM fun i ↦ ?_
  let idx (j : Fin t) : ℤ :=
    (t : ℤ) + (i.1 + 1 : ℤ) - ((2 : ℕ) : ℤ) * (j.1 + 1 : ℤ) + (q : ℤ)
  let pJ (j : Fin t) : Prop := 0 ≤ idx j ∧ idx j ≤ (t : ℤ)
  let par : ℕ := (t + i.1 + 1 + q) % 2
  let φ : Fin t → Fin (t + 1) := fun j ↦
    if h : pJ j then ⟨(idx j).toNat, by omega⟩ else 0
  have hφ_val (j : Fin t) (hj : pJ j) : (φ j).1 = (idx j).toNat := by
    dsimp only [φ]; split_ifs; rfl
  have hfilt :
      (∑ j : Fin t, |transitionMatrix 2 e q i j|) =
      ∑ j ∈ Finset.univ.filter pJ, e (φ j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : pJ j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      simp only [transitionMatrix_apply]
      split_ifs with h1
      · rw [abs_of_nonneg (he _)]
        congr 1; ext; exact (hφ_val j hj).symm
      · exfalso; exact h1 hj
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      simp only [transitionMatrix_apply]
      split_ifs with h1
      · exfalso; exact hj h1
      · exact abs_zero
  have hinj : Set.InjOn φ (Finset.univ.filter pJ) := by
    intro j₁ hj₁ j₂ hj₂ hEq
    have h1 : pJ j₁ := (Finset.mem_filter.mp hj₁).2
    have h2 : pJ j₂ := (Finset.mem_filter.mp hj₂).2
    have hv := congrArg Fin.val hEq
    rw [hφ_val j₁ h1, hφ_val j₂ h2] at hv
    have hnat1 : ((idx j₁).toNat : ℤ) = idx j₁ := Int.toNat_of_nonneg h1.1
    have hnat2 : ((idx j₂).toNat : ℤ) = idx j₂ := Int.toNat_of_nonneg h2.1
    have hidx_eq : idx j₁ = idx j₂ := by omega
    dsimp only [idx] at hidx_eq
    exact Fin.ext (by omega)
  have hsub : (Finset.univ.filter pJ).image φ ⊆
      Finset.univ.filter (fun k : Fin (t + 1) ↦ k.1 % 2 = par) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hj' : pJ j := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hφ_val j hj']
    set m : ℕ := (idx j).toNat
    have hnat : (m : ℤ) = idx j := Int.toNat_of_nonneg hj'.1
    dsimp only [idx] at hnat
    dsimp only [par]
    omega
  have hpar_sum :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (t + 1) ↦ k.1 % 2 = par), e k ≤ M := by
    rw [Finset.sum_filter]
    rcases Nat.mod_two_eq_zero_or_one (t + i.1 + 1 + q) with h0 | h1
    · simpa [par, h0] using heven
    · simpa [par, h1] using hodd
  calc ∑ j : Fin t, |transitionMatrix 2 e q i j|
      = ∑ j ∈ Finset.univ.filter pJ, e (φ j) := hfilt
    _ = ∑ k ∈ (Finset.univ.filter pJ).image φ, e k :=
        (Finset.sum_image fun j₁ hj₁ j₂ hj₂ hEq ↦ hinj hj₁ hj₂ hEq).symm
    _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (t + 1) ↦ k.1 % 2 = par), e k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ he k
    _ ≤ M := hpar_sum

private lemma perronRoot_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Matrix.perronRoot A ≤ ‖A‖ := by
  rw [← Matrix.jointSpectralRadius_singleton]
  exact Matrix.jointSpectralRadius_le_of_norm_le (norm_nonneg A) (by rintro _ rfl; exact le_rfl)

private lemma logb_four_sq (x : ℝ) : Real.logb (4 : ℝ) (x ^ 2) = Real.logb (2 : ℝ) x := by
  rw [Real.logb, Real.logb]
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow, Real.log_pow]
  push_cast
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog2]

private lemma jointSpectralRadius_paperTransition_four_le_sq_of_binary_norm_le
    {t : ℕ} (ht : 0 < t) {e : Fin (t + 1) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ q : Fin 2, ‖transitionMatrix 2 e q.1‖ ≤ M) :
    Matrix.jointSpectralRadius (paperTransitionFamily 4 (polyMulSq e)) ≤ M ^ 2 := by
  refine (jointSpectralRadius_paperTransition_four_le_max_prod2 ht e).trans ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
  calc ‖transitionMatrix 2 e p.1.1 * transitionMatrix 2 e p.2.1‖
      ≤ ‖transitionMatrix 2 e p.1.1‖ * ‖transitionMatrix 2 e p.2.1‖ := norm_mul_le _ _
    _ ≤ M * M := mul_le_mul (hnorm p.1) (hnorm p.2) (norm_nonneg _) hM
    _ = M ^ 2 := (sq M).symm

private lemma jointSpectralRadius_paperTransition_four_pos {t : ℕ} (ht : 0 < t)
    {e : Fin (t + 1) → ℝ}
    (hpos : 0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e)) :
    0 < Matrix.jointSpectralRadius (paperTransitionFamily 4 (polyMulSq e)) := by
  have h4pos : 0 < Matrix.jointSpectralRadius (dynLevinFamily 4 (polyMulSq e)) := by
    rw [jointSpectralRadius_dynLevin_quaternary_eq ht e]
    exact lt_of_lt_of_le (sq_pos_of_pos hpos) (le_max_left _ _)
  exact lt_of_lt_of_le h4pos
    (jointSpectralRadius_dynLevin_le_paperTransition (by omega) (polyMulSq e))

private lemma paperHolderRegularity_four_gt_of_binary_opNorm_le
    {p t a b : ℕ} (ht : 0 < t) {e : Fin (t + 1) → ℝ} {r₀ M : ℝ}
    (hb : 0 < b) (hM : 0 < M)
    (hnorm : ∀ q : Fin 2, ‖transitionMatrix 2 e q.1‖ ≤ M)
    (hpow : M ^ b < (2 : ℝ) ^ a) (hgap : (a : ℝ) / (b : ℝ) ≤ (p : ℝ) - r₀)
    (hpos : 0 < Matrix.jointSpectralRadius (paperTransitionFamily 4 (polyMulSq e))) :
    r₀ < paperHolderRegularity 4 p (polyMulSq e) := by
  rw [paperHolderRegularity_def]
  have hle : Matrix.jointSpectralRadius (paperTransitionFamily 4 (polyMulSq e)) ≤ M ^ 2 :=
    jointSpectralRadius_paperTransition_four_le_sq_of_binary_norm_le ht hM.le hnorm
  have h4gt1 : (1 : ℝ) < ((4 : ℕ) : ℝ) := by norm_num
  have hlog_le := Real.logb_le_logb_of_le h4gt1 hpos hle
  rw [Real.logb_pow] at hlog_le
  have hpow4 : (M ^ 2) ^ b < ((4 : ℕ) : ℝ) ^ a := by
    calc (M ^ 2) ^ b = (M ^ b) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < ((2 : ℝ) ^ a) ^ 2 :=
          pow_lt_pow_left₀ hpow (pow_nonneg hM.le b) (by norm_num)
      _ = ((4 : ℕ) : ℝ) ^ a := by rw [← pow_mul, mul_comm a 2, pow_mul]; norm_num
  have hlog_lt := Real.logb_lt_logb h4gt1 (pow_pos (sq_pos_of_pos hM) b) hpow4
  rw [Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h4gt1, mul_one] at hlog_lt
  push_cast at hlog_le hlog_lt
  have hM_lt : (2 : ℝ) * Real.logb (4 : ℝ) M < (a : ℝ) / (b : ℝ) :=
    (lt_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by linarith)
  have hlt : Real.logb (4 : ℝ)
      (Matrix.jointSpectralRadius (paperTransitionFamily 4 (polyMulSq e))) < (a : ℝ) / (b : ℝ) :=
    lt_of_le_of_lt hlog_le hM_lt
  push_cast
  linarith

private lemma div_pow_lt_two_pow_of_nat {p q a b : ℕ} (hq : 0 < q)
    (h : p ^ b < 2 ^ a * q ^ b) : ((p : ℝ) / (q : ℝ)) ^ b < (2 : ℝ) ^ a := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [div_pow, div_lt_iff₀ (pow_pos hqR b)]
  exact_mod_cast h

private lemma two_pow_lt_div_pow_of_nat {p q a b : ℕ} (hq : 0 < q)
    (h : 2 ^ a * q ^ b < p ^ b) : (2 : ℝ) ^ a < ((p : ℝ) / (q : ℝ)) ^ b := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [div_pow, lt_div_iff₀ (pow_pos hqR b)]
  exact_mod_cast h

private lemma sum_fin6 (f : Fin 6 → ℝ) :
    ∑ j : Fin 6, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]; ring

private lemma sum_fin7 (f : Fin 7 → ℝ) :
    ∑ j : Fin 7, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ]; ring

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    ∑ j : Fin 10, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ]; ring

private lemma sum_fin11 (f : Fin 11 → ℝ) :
    ∑ j : Fin 11, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp [Fin.sum_univ_succ]; ring

end PrivateHelpers

/-! ### 1. 4-Point Binary and 5-Point Relaxed Quaternary Scheme (`p = 5`, `t = 2`) -/

section HolderScheme4

/-- Explicit `2 × 2` transition matrix `E_0` of the 4-point binary subdivision scheme. -/
theorem transitionMatrix_e4_zero :
    transitionMatrix 2 e4 0 = !![11 / 6, 0; 1 / 12, 1 / 12] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transitionMatrix_apply, e4_apply]

/-- Explicit `2 × 2` transition matrix `E_1` of the 4-point binary subdivision scheme. -/
theorem transitionMatrix_e4_one :
    transitionMatrix 2 e4 1 = !![1 / 12, 1 / 12; 0, 11 / 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transitionMatrix_apply, e4_apply]

/-- Explicit `2 × 2` transition matrix `E_2` of the 4-point binary subdivision scheme. -/
theorem transitionMatrix_e4_two :
    transitionMatrix 2 e4 2 = !![0, 11 / 6; 0, 1 / 12] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transitionMatrix_apply, e4_apply]

/-- Uniform `L^∞` operator-norm upper bound `‖E_q‖ ≤ 11 / 6` for `q ∈ Fin 3`. -/
theorem norm_transitionMatrix_e4_le (q : Fin 3) :
    ‖transitionMatrix 2 e4 q.1‖ ≤ 11 / 6 := by
  refine norm_transitionMatrix_two_le_of_parity_sums e4_nonneg (by norm_num) ?_ ?_ q.1
  · simp [Fin.sum_univ_three, e4_apply]; norm_num
  · simp [Fin.sum_univ_three, e4_apply]

/-- Exact `L^∞` operator norm `‖E_q‖ = 11 / 6` for every transition matrix `E_q` (`q ∈ Fin 3`)
of the 4-point binary subdivision scheme. -/
theorem norm_transitionMatrix_e4_eq (q : Fin 3) :
    ‖transitionMatrix 2 e4 q.1‖ = 11 / 6 := by
  refine le_antisymm (norm_transitionMatrix_e4_le q) ?_
  fin_cases q
  · have h := rowSum_le_linfty_opNorm (transitionMatrix 2 e4 0) 0
    dsimp only [Fin.isValue, Fin.val_zero]
    rw [transitionMatrix_e4_zero] at h ⊢
    rw [Fin.sum_univ_two] at h; norm_num at h; exact h
  · have h := rowSum_le_linfty_opNorm (transitionMatrix 2 e4 1) 1
    dsimp only [Fin.isValue, Fin.val_one]
    rw [transitionMatrix_e4_one] at h ⊢
    rw [Fin.sum_univ_two] at h; norm_num at h; exact h
  · have h := rowSum_le_linfty_opNorm (transitionMatrix 2 e4 2) 0
    dsimp only [Fin.isValue, Fin.val_two]
    rw [transitionMatrix_e4_two] at h ⊢
    rw [Fin.sum_univ_two] at h; norm_num at h; exact h

/-- Exact Perron root `ρ(E_0) = 11 / 6` of the 4-point binary transition matrix `E_0`. -/
theorem perronRoot_transitionMatrix_e4_zero :
    Matrix.perronRoot (transitionMatrix 2 e4 0) = 11 / 6 := by
  refine le_antisymm ((perronRoot_le_opNorm _).trans (norm_transitionMatrix_e4_le 0)) ?_
  refine collatz_wielandt_le_perronRoot (transitionMatrix_nonneg 2 e4_nonneg 0)
    (u := ![21, 1]) (fun i ↦ by fin_cases i <;> norm_num) (by norm_num) fun i ↦ ?_
  rw [transitionMatrix_e4_zero, Fin.sum_univ_two]
  fin_cases i <;> norm_num

/-- Exact joint spectral radius of the standard Dyn–Levin binary family for the 4-point scheme. -/
theorem jointSpectralRadius_dynLevin_e4 :
    Matrix.jointSpectralRadius (dynLevinFamily 2 e4) = 11 / 6 := by
  refine jointSpectralRadius_eq_of_perronRoot_eq_norm_bound
    (dynLevinFamily_isBounded 2 e4)
    ((mem_dynLevinFamily_iff 2 e4 _).mpr ⟨0, rfl⟩)
    perronRoot_transitionMatrix_e4_zero.ge fun B hB ↦ ?_
  obtain ⟨q, rfl⟩ := (mem_dynLevinFamily_iff 2 e4 B).mp hB
  exact norm_transitionMatrix_e4_le ⟨q.1, by omega⟩

/-- Exact joint spectral radius of the extended transition family for the 4-point scheme. -/
theorem jointSpectralRadius_paperTransition_e4 :
    Matrix.jointSpectralRadius (paperTransitionFamily 2 e4) = 11 / 6 := by
  refine jointSpectralRadius_eq_of_perronRoot_eq_norm_bound
    (paperTransitionFamily_isBounded 2 e4)
    ((mem_paperTransitionFamily_iff 2 e4 _).mpr ⟨0, rfl⟩)
    perronRoot_transitionMatrix_e4_zero.ge fun B hB ↦ ?_
  obtain ⟨q, rfl⟩ := (mem_paperTransitionFamily_iff 2 e4 B).mp hB
  exact norm_transitionMatrix_e4_le q

/-- Exact Dyn–Levin Hölder regularity of the 4-point binary subdivision scheme. -/
theorem holderRegularity_binary4_eq :
    holderRegularity 2 5 e4 = 5 - Real.logb 2 (11 / 6) := by
  rw [holderRegularity_def, jointSpectralRadius_dynLevin_e4]; norm_num

/-- Exact extended-family Hölder regularity of the 4-point binary subdivision scheme. -/
theorem paperHolderRegularity_binary4_eq :
    paperHolderRegularity 2 5 e4 = 5 - Real.logb 2 (11 / 6) := by
  rw [paperHolderRegularity_def, jointSpectralRadius_paperTransition_e4]; norm_num

/-- Exact Dyn–Levin Hölder regularity of the 5-point relaxed quaternary subdivision scheme. -/
theorem holderRegularity_quaternary5_eq :
    holderRegularity 4 5 (polyMulSq e4) = 5 - Real.logb 2 (11 / 6) := by
  rw [holderRegularity_quaternary_eq_binary (by omega)
    (by rw [jointSpectralRadius_dynLevin_e4]; norm_num)
    (by rw [jointSpectralRadius_dynLevin_e4, e4_apply]; norm_num),
    holderRegularity_binary4_eq]

/-- Exact extended-family Hölder regularity of the 5-point relaxed quaternary scheme. -/
theorem paperHolderRegularity_quaternary5_eq :
    paperHolderRegularity 4 5 (polyMulSq e4) = 5 - Real.logb 2 (11 / 6) := by
  have hjsr : Matrix.jointSpectralRadius (paperTransitionFamily 4 (polyMulSq e4)) =
      (11 / 6 : ℝ) ^ 2 := by
    refine le_antisymm ?_ ?_
    · exact jointSpectralRadius_paperTransition_four_le_sq_of_binary_norm_le (by omega)
        (by norm_num) fun q ↦ norm_transitionMatrix_e4_le ⟨q.1, by omega⟩
    · have hdyn : Matrix.jointSpectralRadius (dynLevinFamily 4 (polyMulSq e4)) =
          (11 / 6 : ℝ) ^ 2 := by
        rw [jointSpectralRadius_dynLevin_quaternary_eq (by omega) e4,
          jointSpectralRadius_dynLevin_e4, e4_apply]
        norm_num
      exact hdyn ▸ jointSpectralRadius_dynLevin_le_paperTransition (by omega) (polyMulSq e4)
  rw [paperHolderRegularity_def, hjsr]
  push_cast
  rw [logb_four_sq]

/-- Certified numerical interval `(4.1255, 4.1256)` for the exact Hölder regularity of the
4-point binary and 5-point relaxed quaternary schemes. -/
theorem holderRegularity_binary4_bounds :
    (41255 / 10000 : ℝ) < holderRegularity 2 5 e4 ∧
    holderRegularity 2 5 e4 < 41256 / 10000 := by
  have hpos : 0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e4) := by
    rw [jointSpectralRadius_dynLevin_e4]; norm_num
  have hpow_lo : (11 / 6 : ℝ) ^ 239 < ((2 : ℕ) : ℝ) ^ 209 := by
    simpa using div_pow_lt_two_pow_of_nat (p := 11) (q := 6) (a := 209) (b := 239)
      (by omega) (by norm_num)
  have hpow_hi : ((2 : ℕ) : ℝ) ^ 188 < (11 / 6 : ℝ) ^ 215 := by
    simpa using two_pow_lt_div_pow_of_nat (p := 11) (q := 6) (a := 188) (b := 215)
      (by omega) (by norm_num)
  constructor
  · exact holderRegularity_gt_of_opNorm_pow_lt (a := 209) (b := 239) (M := 11 / 6)
      (by omega) (by omega) (by norm_num)
      (fun q ↦ norm_transitionMatrix_e4_le ⟨q.1, by omega⟩) hpow_lo (by norm_num) hpos
  · exact holderRegularity_lt_of_perronRoot_pow_gt (a := 188) (b := 215) (L := 11 / 6)
      (by omega) (by omega) (by norm_num) 0
      perronRoot_transitionMatrix_e4_zero.ge hpow_hi (by norm_num)

/-- Both numerical Hölder regularities asserted for the 4-point binary and 5-point relaxed
quaternary schemes (`4.124809715` and `4.12397897`) are strictly smaller than the true regularities
under both `holderRegularity` and `paperHolderRegularity`. -/
theorem thm4_1_paper_claims_disproved :
    (4124809715 / 1000000000 : ℝ) < holderRegularity 2 5 e4 ∧
    (4124809715 / 1000000000 : ℝ) < paperHolderRegularity 2 5 e4 ∧
    (412397897 / 100000000 : ℝ) < holderRegularity 4 5 (polyMulSq e4) ∧
    (412397897 / 100000000 : ℝ) < paperHolderRegularity 4 5 (polyMulSq e4) ∧
    holderRegularity 2 5 e4 ≠ 4124809715 / 1000000000 ∧
    paperHolderRegularity 2 5 e4 ≠ 4124809715 / 1000000000 ∧
    holderRegularity 4 5 (polyMulSq e4) ≠ 412397897 / 100000000 ∧
    paperHolderRegularity 4 5 (polyMulSq e4) ≠ 412397897 / 100000000 := by
  have hlo : (41255 / 10000 : ℝ) < 5 - Real.logb 2 (11 / 6) :=
    holderRegularity_binary4_eq ▸ holderRegularity_binary4_bounds.1
  rw [holderRegularity_binary4_eq, paperHolderRegularity_binary4_eq,
    holderRegularity_quaternary5_eq, paperHolderRegularity_quaternary5_eq]
  have h1 : (4124809715 / 1000000000 : ℝ) < 5 - Real.logb 2 (11 / 6) := by linarith
  have h2 : (412397897 / 100000000 : ℝ) < 5 - Real.logb 2 (11 / 6) := by linarith
  exact ⟨h1, h1, h2, h2, h1.ne', h1.ne', h2.ne', h2.ne'⟩

end HolderScheme4

/-! ### 2. 8-Point Binary and 11-Point Relaxed Quaternary Scheme (`p = 9`, `t = 6`) -/

section HolderScheme8

/-- Uniform `L^∞` operator-norm upper bound `‖E_q‖ ≤ 12749 / 10000` for every transition matrix
`E_q` (`q ∈ Fin 7`) of the 8-point binary subdivision scheme. -/
theorem norm_transitionMatrix_e8_le (q : Fin 7) :
    ‖transitionMatrix 2 e8 q.1‖ ≤ 12749 / 10000 := by
  refine norm_transitionMatrix_two_le_of_parity_sums e8_nonneg (by norm_num) ?_ ?_ q.1
  · rw [sum_fin7]; norm_num [e8_apply]
  · rw [sum_fin7]; norm_num [e8_apply]

/-- Collatz–Wielandt lower bound `12586 / 10000 ≤ ρ(E_0)` for the 8-point binary transition
matrix `E_0`. -/
theorem perronRoot_transitionMatrix_e8_zero_ge :
    (12586 / 10000 : ℝ) ≤ Matrix.perronRoot (transitionMatrix 2 e8 0) := by
  refine collatz_wielandt_le_perronRoot (transitionMatrix_nonneg 2 e8_nonneg 0)
    (u := ![4163, 4046, 10000, 4046, 4163, 2365])
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num) fun i ↦ ?_
  rw [sum_fin6]
  fin_cases i <;> norm_num [transitionMatrix_apply, e8_apply]

/-- Certified two-sided bounds on the Dyn–Levin joint spectral radius of the 8-point binary
subdivision scheme. -/
theorem jointSpectralRadius_dynLevin_e8_bounds :
    (12586 / 10000 : ℝ) ≤ Matrix.jointSpectralRadius (dynLevinFamily 2 e8) ∧
    Matrix.jointSpectralRadius (dynLevinFamily 2 e8) ≤ 12749 / 10000 :=
  ⟨perronRoot_transitionMatrix_e8_zero_ge.trans
      (perronRoot_le_jointSpectralRadius_dynLevin 2 e8 0),
    jointSpectralRadius_dynLevin_le_of_norm_le (by norm_num)
      fun q ↦ norm_transitionMatrix_e8_le ⟨q.1, by omega⟩⟩

/-- Exact equality of the Dyn–Levin Hölder regularities of the 11-point relaxed quaternary scheme
and the 8-point binary scheme. -/
theorem holderRegularity_quaternary11_eq_binary8 :
    holderRegularity 4 9 (polyMulSq e8) = holderRegularity 2 9 e8 := by
  have hlo := jointSpectralRadius_dynLevin_e8_bounds.1
  refine holderRegularity_quaternary_eq_binary (by omega) (by linarith) ?_
  rw [e8_apply]; norm_num; linarith

private lemma pow_e8_lo : (12749 / 10000 : ℝ) ^ 57 < ((2 : ℕ) : ℝ) ^ 20 := by
  simpa using div_pow_lt_two_pow_of_nat (p := 12749) (q := 10000) (a := 20) (b := 57)
    (by omega) (by norm_num)

/-- Certified numerical interval `(8.649, 8.67)` for the Dyn–Levin Hölder regularity of the
8-point binary subdivision scheme. -/
theorem holderRegularity_binary8_bounds :
    (8649 / 1000 : ℝ) < holderRegularity 2 9 e8 ∧
    holderRegularity 2 9 e8 < 867 / 100 := by
  have hpos : 0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e8) := by
    linarith [jointSpectralRadius_dynLevin_e8_bounds.1]
  have hpow_hi : ((2 : ℕ) : ℝ) ^ 33 < (12586 / 10000 : ℝ) ^ 100 := by
    simpa using two_pow_lt_div_pow_of_nat (p := 12586) (q := 10000) (a := 33) (b := 100)
      (by omega) (by norm_num)
  constructor
  · exact holderRegularity_gt_of_opNorm_pow_lt (a := 20) (b := 57) (M := 12749 / 10000)
      (by omega) (by omega) (by norm_num)
      (fun q ↦ norm_transitionMatrix_e8_le ⟨q.1, by omega⟩) pow_e8_lo (by norm_num) hpos
  · exact holderRegularity_lt_of_perronRoot_pow_gt (a := 33) (b := 100) (L := 12586 / 10000)
      (by omega) (by omega) (by norm_num) 0
      perronRoot_transitionMatrix_e8_zero_ge hpow_hi (by norm_num)

/-- Certified numerical interval `(8.649, 8.67)` for the extended-family Hölder regularity of
the 8-point binary subdivision scheme. -/
theorem paperHolderRegularity_binary8_bounds :
    (8649 / 1000 : ℝ) < paperHolderRegularity 2 9 e8 ∧
    paperHolderRegularity 2 9 e8 < 867 / 100 := by
  have hpos_dyn : 0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e8) := by
    linarith [jointSpectralRadius_dynLevin_e8_bounds.1]
  have hpos_pap : 0 < Matrix.jointSpectralRadius (paperTransitionFamily 2 e8) :=
    lt_of_lt_of_le hpos_dyn (jointSpectralRadius_dynLevin_le_paperTransition (by omega) e8)
  constructor
  · exact paperHolderRegularity_gt_of_opNorm_pow_lt (a := 20) (b := 57) (M := 12749 / 10000)
      (by omega) (by omega) (by norm_num) norm_transitionMatrix_e8_le pow_e8_lo
      (by norm_num) hpos_pap
  · exact lt_of_le_of_lt
      (paperHolderRegularity_le_holderRegularity (by omega) (by omega) hpos_dyn)
      holderRegularity_binary8_bounds.2

/-- Certified numerical interval `(8.649, 8.67)` for the Dyn–Levin Hölder regularity of the
11-point relaxed quaternary subdivision scheme. -/
theorem holderRegularity_quaternary11_bounds :
    (8649 / 1000 : ℝ) < holderRegularity 4 9 (polyMulSq e8) ∧
    holderRegularity 4 9 (polyMulSq e8) < 867 / 100 := by
  rw [holderRegularity_quaternary11_eq_binary8]
  exact holderRegularity_binary8_bounds

/-- Certified numerical interval `(8.649, 8.67)` for the extended-family Hölder regularity of
the 11-point relaxed quaternary subdivision scheme. -/
theorem paperHolderRegularity_quaternary11_bounds :
    (8649 / 1000 : ℝ) < paperHolderRegularity 4 9 (polyMulSq e8) ∧
    paperHolderRegularity 4 9 (polyMulSq e8) < 867 / 100 := by
  have hpos2 : 0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e8) := by
    linarith [jointSpectralRadius_dynLevin_e8_bounds.1]
  have hpos4_dyn : 0 < Matrix.jointSpectralRadius (dynLevinFamily 4 (polyMulSq e8)) := by
    rw [jointSpectralRadius_dynLevin_quaternary_eq (by omega) e8]
    exact lt_of_lt_of_le (sq_pos_of_pos hpos2) (le_max_left _ _)
  constructor
  · exact paperHolderRegularity_four_gt_of_binary_opNorm_le (a := 20) (b := 57)
      (M := 12749 / 10000) (by omega) (by omega) (by norm_num)
      (fun q ↦ norm_transitionMatrix_e8_le ⟨q.1, by omega⟩) (by simpa using pow_e8_lo)
      (by norm_num) (jointSpectralRadius_paperTransition_four_pos (by omega) hpos2)
  · exact lt_of_le_of_lt
      (paperHolderRegularity_le_holderRegularity (by omega) (by omega) hpos4_dyn)
      holderRegularity_quaternary11_bounds.2

/-- Both numerical Hölder regularities asserted for the 8-point binary and 11-point relaxed
quaternary schemes (`8.575077912` and `8.561638397`) are strictly smaller than the true
regularities under both `holderRegularity` and `paperHolderRegularity`. -/
theorem thm4_3_paper_claims_disproved :
    (8575077912 / 1000000000 : ℝ) < holderRegularity 2 9 e8 ∧
    (8575077912 / 1000000000 : ℝ) < paperHolderRegularity 2 9 e8 ∧
    (8561638397 / 1000000000 : ℝ) < holderRegularity 4 9 (polyMulSq e8) ∧
    (8561638397 / 1000000000 : ℝ) < paperHolderRegularity 4 9 (polyMulSq e8) ∧
    holderRegularity 2 9 e8 ≠ 8575077912 / 1000000000 ∧
    paperHolderRegularity 2 9 e8 ≠ 8575077912 / 1000000000 ∧
    holderRegularity 4 9 (polyMulSq e8) ≠ 8561638397 / 1000000000 ∧
    paperHolderRegularity 4 9 (polyMulSq e8) ≠ 8561638397 / 1000000000 := by
  have h1 : (8575077912 / 1000000000 : ℝ) < holderRegularity 2 9 e8 := by
    linarith [holderRegularity_binary8_bounds.1]
  have h2 : (8575077912 / 1000000000 : ℝ) < paperHolderRegularity 2 9 e8 := by
    linarith [paperHolderRegularity_binary8_bounds.1]
  have h3 : (8561638397 / 1000000000 : ℝ) < holderRegularity 4 9 (polyMulSq e8) := by
    linarith [holderRegularity_quaternary11_bounds.1]
  have h4 : (8561638397 / 1000000000 : ℝ) < paperHolderRegularity 4 9 (polyMulSq e8) := by
    linarith [paperHolderRegularity_quaternary11_bounds.1]
  exact ⟨h1, h2, h3, h4, h1.ne', h2.ne', h3.ne', h4.ne'⟩

end HolderScheme8

/-! ### 3. 12-Point Binary and 17-Point Relaxed Quaternary Scheme (`p = 13`, `t = 10`) -/

section HolderScheme12

/-- Uniform `L^∞` operator-norm upper bound `‖E_q‖ ≤ 10678 / 10000` for every transition matrix
`E_q` (`q ∈ Fin 11`) of the 12-point binary subdivision scheme. -/
theorem norm_transitionMatrix_e12_le (q : Fin 11) :
    ‖transitionMatrix 2 e12 q.1‖ ≤ 10678 / 10000 := by
  refine norm_transitionMatrix_two_le_of_parity_sums e12_nonneg (by norm_num) ?_ ?_ q.1
  · rw [sum_fin11]; norm_num [e12_apply]
  · rw [sum_fin11]; norm_num [e12_apply]

/-- Collatz–Wielandt lower bound `10422 / 10000 ≤ ρ(E_0)` for the 12-point binary transition
matrix `E_0`. -/
theorem perronRoot_transitionMatrix_e12_zero_ge :
    (10422 / 10000 : ℝ) ≤ Matrix.perronRoot (transitionMatrix 2 e12 0) := by
  refine collatz_wielandt_le_perronRoot (transitionMatrix_nonneg 2 e12_nonneg 0)
    (u := ![8543, 7386, 8426, 8085, 10000, 8085, 8426, 7386, 8543, 7073])
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num) fun i ↦ ?_
  rw [sum_fin10]
  fin_cases i <;> norm_num [transitionMatrix_apply, e12_apply]

/-- Certified two-sided bounds on the Dyn–Levin joint spectral radius of the 12-point binary
subdivision scheme. -/
theorem jointSpectralRadius_dynLevin_e12_bounds :
    (10422 / 10000 : ℝ) ≤ Matrix.jointSpectralRadius (dynLevinFamily 2 e12) ∧
    Matrix.jointSpectralRadius (dynLevinFamily 2 e12) ≤ 10678 / 10000 :=
  ⟨perronRoot_transitionMatrix_e12_zero_ge.trans
      (perronRoot_le_jointSpectralRadius_dynLevin 2 e12 0),
    jointSpectralRadius_dynLevin_le_of_norm_le (by norm_num)
      fun q ↦ norm_transitionMatrix_e12_le ⟨q.1, by omega⟩⟩

/-- Exact equality of the Dyn–Levin Hölder regularities of the 17-point relaxed quaternary scheme
and the 12-point binary scheme. -/
theorem holderRegularity_quaternary17_eq_binary12 :
    holderRegularity 4 13 (polyMulSq e12) = holderRegularity 2 13 e12 := by
  have hlo := jointSpectralRadius_dynLevin_e12_bounds.1
  refine holderRegularity_quaternary_eq_binary (by omega) (by linarith) ?_
  rw [e12_apply]; norm_num; linarith

private lemma pow_e12_lo : (10678 / 10000 : ℝ) ^ 95 < ((2 : ℕ) : ℝ) ^ 9 := by
  simpa using div_pow_lt_two_pow_of_nat (p := 10678) (q := 10000) (a := 9) (b := 95)
    (by omega) (by norm_num)

/-- Certified numerical interval `(12.905, 12.941)` for the Dyn–Levin Hölder regularity of the
12-point binary subdivision scheme. -/
theorem holderRegularity_binary12_bounds :
    (12905 / 1000 : ℝ) < holderRegularity 2 13 e12 ∧
    holderRegularity 2 13 e12 < 12941 / 1000 := by
  have hpos : 0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e12) := by
    linarith [jointSpectralRadius_dynLevin_e12_bounds.1]
  have hpow_hi : ((2 : ℕ) : ℝ) ^ 5 < (10422 / 10000 : ℝ) ^ 84 := by
    simpa using two_pow_lt_div_pow_of_nat (p := 10422) (q := 10000) (a := 5) (b := 84)
      (by omega) (by norm_num)
  constructor
  · exact holderRegularity_gt_of_opNorm_pow_lt (a := 9) (b := 95) (M := 10678 / 10000)
      (by omega) (by omega) (by norm_num)
      (fun q ↦ norm_transitionMatrix_e12_le ⟨q.1, by omega⟩) pow_e12_lo (by norm_num) hpos
  · exact holderRegularity_lt_of_perronRoot_pow_gt (a := 5) (b := 84) (L := 10422 / 10000)
      (by omega) (by omega) (by norm_num) 0
      perronRoot_transitionMatrix_e12_zero_ge hpow_hi (by norm_num)

/-- Certified numerical interval `(12.905, 12.941)` for the extended-family Hölder regularity of
the 12-point binary subdivision scheme. -/
theorem paperHolderRegularity_binary12_bounds :
    (12905 / 1000 : ℝ) < paperHolderRegularity 2 13 e12 ∧
    paperHolderRegularity 2 13 e12 < 12941 / 1000 := by
  have hpos_dyn : 0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e12) := by
    linarith [jointSpectralRadius_dynLevin_e12_bounds.1]
  have hpos_pap : 0 < Matrix.jointSpectralRadius (paperTransitionFamily 2 e12) :=
    lt_of_lt_of_le hpos_dyn (jointSpectralRadius_dynLevin_le_paperTransition (by omega) e12)
  constructor
  · exact paperHolderRegularity_gt_of_opNorm_pow_lt (a := 9) (b := 95) (M := 10678 / 10000)
      (by omega) (by omega) (by norm_num) norm_transitionMatrix_e12_le pow_e12_lo
      (by norm_num) hpos_pap
  · exact lt_of_le_of_lt
      (paperHolderRegularity_le_holderRegularity (by omega) (by omega) hpos_dyn)
      holderRegularity_binary12_bounds.2

/-- Certified numerical interval `(12.905, 12.941)` for the Dyn–Levin Hölder regularity of the
17-point relaxed quaternary subdivision scheme. -/
theorem holderRegularity_quaternary17_bounds :
    (12905 / 1000 : ℝ) < holderRegularity 4 13 (polyMulSq e12) ∧
    holderRegularity 4 13 (polyMulSq e12) < 12941 / 1000 := by
  rw [holderRegularity_quaternary17_eq_binary12]
  exact holderRegularity_binary12_bounds

/-- Certified numerical interval `(12.905, 12.941)` for the extended-family Hölder regularity of
the 17-point relaxed quaternary subdivision scheme. -/
theorem paperHolderRegularity_quaternary17_bounds :
    (12905 / 1000 : ℝ) < paperHolderRegularity 4 13 (polyMulSq e12) ∧
    paperHolderRegularity 4 13 (polyMulSq e12) < 12941 / 1000 := by
  have hpos2 : 0 < Matrix.jointSpectralRadius (dynLevinFamily 2 e12) := by
    linarith [jointSpectralRadius_dynLevin_e12_bounds.1]
  have hpos4_dyn : 0 < Matrix.jointSpectralRadius (dynLevinFamily 4 (polyMulSq e12)) := by
    rw [jointSpectralRadius_dynLevin_quaternary_eq (by omega) e12]
    exact lt_of_lt_of_le (sq_pos_of_pos hpos2) (le_max_left _ _)
  constructor
  · exact paperHolderRegularity_four_gt_of_binary_opNorm_le (a := 9) (b := 95)
      (M := 10678 / 10000) (by omega) (by omega) (by norm_num)
      (fun q ↦ norm_transitionMatrix_e12_le ⟨q.1, by omega⟩) (by simpa using pow_e12_lo)
      (by norm_num) (jointSpectralRadius_paperTransition_four_pos (by omega) hpos2)
  · exact lt_of_le_of_lt
      (paperHolderRegularity_le_holderRegularity (by omega) (by omega) hpos4_dyn)
      holderRegularity_quaternary17_bounds.2

/-- Both numerical Hölder regularities asserted for the 12-point binary and 17-point relaxed
quaternary schemes (`12.72368201` and `12.69332847`) are strictly smaller than the true
regularities under both `holderRegularity` and `paperHolderRegularity`. -/
theorem thm4_6_paper_claims_disproved :
    (1272368201 / 100000000 : ℝ) < holderRegularity 2 13 e12 ∧
    (1272368201 / 100000000 : ℝ) < paperHolderRegularity 2 13 e12 ∧
    (1269332847 / 100000000 : ℝ) < holderRegularity 4 13 (polyMulSq e12) ∧
    (1269332847 / 100000000 : ℝ) < paperHolderRegularity 4 13 (polyMulSq e12) ∧
    holderRegularity 2 13 e12 ≠ 1272368201 / 100000000 ∧
    paperHolderRegularity 2 13 e12 ≠ 1272368201 / 100000000 ∧
    holderRegularity 4 13 (polyMulSq e12) ≠ 1269332847 / 100000000 ∧
    paperHolderRegularity 4 13 (polyMulSq e12) ≠ 1269332847 / 100000000 := by
  have h1 : (1272368201 / 100000000 : ℝ) < holderRegularity 2 13 e12 := by
    linarith [holderRegularity_binary12_bounds.1]
  have h2 : (1272368201 / 100000000 : ℝ) < paperHolderRegularity 2 13 e12 := by
    linarith [paperHolderRegularity_binary12_bounds.1]
  have h3 : (1269332847 / 100000000 : ℝ) < holderRegularity 4 13 (polyMulSq e12) := by
    linarith [holderRegularity_quaternary17_bounds.1]
  have h4 : (1269332847 / 100000000 : ℝ) < paperHolderRegularity 4 13 (polyMulSq e12) := by
    linarith [paperHolderRegularity_quaternary17_bounds.1]
  exact ⟨h1, h2, h3, h4, h1.ne', h2.ne', h3.ne', h4.ne'⟩

end HolderScheme12

end Papers.arxiv_2305_07115
