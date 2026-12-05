module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.RelativeMinimax
public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.WeightedAlternation
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2307_15600.Pseudolog

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relative-Error Weight, Signed Monic Polynomials, and Horner Evaluation

Formalizes the weighted minimax target `invRootMap` and relative-error weight `posRootWeight`,
together with signed monic refinement polynomials, Horner evaluation, and reduction of degree-$n$
signed monic minimax approximation to a unique degree-$(n - 1)$ weighted minimax problem from
Section 6 of Mike Day, *Generalising the Fast Reciprocal Square Root Algorithm*
(`arXiv:2307.15600v1`).

## Main declarations

- `Papers.arxiv_2307_15600.invRootMap`, `Papers.arxiv_2307_15600.posRootWeight`,
  `Papers.arxiv_2307_15600.posRootWeight_mul_sub_apply`,
  `Papers.arxiv_2307_15600.relError_eq_posRootWeight_mul_sub`,
  `Papers.arxiv_2307_15600.abs_relError_le_norm_posRootWeight`: continuous target map
  $z \mapsto z^{-1/b}$ and positive relative-error weight $z \mapsto z^{1/b}$ on $[z_1, z_2]$.
- `Papers.arxiv_2307_15600.IsSignedMonic`,
  `Papers.arxiv_2307_15600.isSignedMonic_zero_iff`,
  `Papers.arxiv_2307_15600.isSignedMonic_neg_X_pow`,
  `Papers.arxiv_2307_15600.isSignedMonic_iff_exists_sub`: signed monic polynomials of degree $n$
  with leading coefficient $(-1)^n$.
- `Papers.arxiv_2307_15600.hornerAcc`, `Papers.arxiv_2307_15600.eval_eq_hornerAcc`,
  `Papers.arxiv_2307_15600.eval_eq_hornerAcc_of_isSignedMonic`,
  `Papers.arxiv_2307_15600.horner_cubic`, `Papers.arxiv_2307_15600.horner_monic_cubic`,
  `Papers.arxiv_2307_15600.horner_neg_monic_cubic`: Horner evaluation recurrence and cubic
  specializations.
- `Papers.arxiv_2307_15600.signedMonicTarget`,
  `Papers.arxiv_2307_15600.signedMonic_weighted_residual_eq`,
  `Papers.arxiv_2307_15600.existsUnique_signedMonic_minimax`,
  `Papers.arxiv_2307_15600.signedMonic_minimax_norm_eq`: reduction of signed monic minimax to
  a unique degree-$(n - 1)$ weighted minimax approximant.

## Source correspondence

- Section 6 (`use_of_monics.tex`): `IsSignedMonic`,
  `isSignedMonic_zero_iff`, `refinedApprox_one`, `isSignedMonic_iff_exists_sub`, `hornerAcc`,
  `eval_eq_hornerAcc_of_isSignedMonic`, `horner_cubic`, `horner_monic_cubic`,
  `horner_neg_monic_cubic`, `horner_neg_monic_cubic_unexponentiated_ne`, `signedMonicTarget`,
  `signedMonic_weighted_residual_eq`, `existsUnique_signedMonic_minimax`,
  `signedMonic_minimax_norm_eq`.

## Formalization Notes

In `use_of_monics.tex` (line 10), the illustrative negative-monic cubic Horner identity is written
$-z^3 + c_2 z + c_1 z + c_0 = ((c_2 - z)z + c_1)z + c_0$, omitting the exponent $2$ on $c_2 z^2$
on the left-hand side (`Papers.arxiv_2307_15600.horner_neg_monic_cubic_unexponentiated_ne`). The
repaired identity $-z^3 + c_2 z^2 + c_1 z + c_0 = ((c_2 - z)z + c_1)z + c_0$ is proved in
`Papers.arxiv_2307_15600.horner_neg_monic_cubic` as a special case of
`Papers.arxiv_2307_15600.eval_eq_hornerAcc_of_isSignedMonic`.
-/

open scoped Polynomial

namespace Papers.arxiv_2307_15600

@[expose] public section

/-! ### Target Function and Relative-Error Weight on $[z_1, z_2]$ -/

/-- The continuous reciprocal $b$-th root map $z \mapsto z^{-1/b}$ on $[z_1, z_2]$ for $z_1 > 0$. -/
noncomputable def invRootMap (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) : C(Set.Icc z₁ z₂, ℝ) :=
  ⟨fun z ↦ z.1 ^ (-(1 / (b : ℝ))),
    continuous_subtype_val.rpow_const fun z ↦ Or.inl (lt_of_lt_of_le hz₁ z.2.1).ne'⟩

/-- Definitional unfolding of `invRootMap`. -/
theorem invRootMap_def (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) :
    invRootMap b (z₂ := z₂) hz₁ =
      ⟨fun z ↦ z.1 ^ (-(1 / (b : ℝ))),
        continuous_subtype_val.rpow_const fun z ↦ Or.inl (lt_of_lt_of_le hz₁ z.2.1).ne'⟩ :=
  rfl

@[simp, grind =]
theorem invRootMap_apply (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (z : Set.Icc z₁ z₂) :
    invRootMap b hz₁ z = z.1 ^ (-(1 / (b : ℝ))) :=
  rfl

/-- `invRootMap b hz₁` is strictly positive at every point of $[z_1, z_2]$. -/
theorem invRootMap_pos (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (z : Set.Icc z₁ z₂) :
    0 < invRootMap b hz₁ z :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le hz₁ z.2.1) _

/-- The positive root weight $z \mapsto z^{1/b}$ on $[z_1, z_2]$ associated with relative-error
approximation of $z^{-1/b}$, defined via `Polynomial.invWeight`. -/
noncomputable def posRootWeight (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) : C(Set.Icc z₁ z₂, ℝ) :=
  Polynomial.invWeight (invRootMap b hz₁) (invRootMap_pos b hz₁)

/-- Definitional unfolding of `posRootWeight`. -/
theorem posRootWeight_def (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) :
    posRootWeight b (z₂ := z₂) hz₁ =
      Polynomial.invWeight (invRootMap b hz₁) (invRootMap_pos b hz₁) :=
  rfl

@[simp, grind =]
theorem posRootWeight_apply (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (z : Set.Icc z₁ z₂) :
    posRootWeight b hz₁ z = z.1 ^ (1 / (b : ℝ)) := by
  rw [posRootWeight_def, Polynomial.invWeight_apply, invRootMap_apply,
    ← Real.rpow_neg (lt_of_lt_of_le hz₁ z.2.1).le, neg_neg]

/-- `posRootWeight b hz₁` is strictly positive at every point of $[z_1, z_2]$. -/
theorem posRootWeight_pos (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (z : Set.Icc z₁ z₂) :
    0 < posRootWeight b hz₁ z := by
  rw [posRootWeight_def]
  exact Polynomial.invWeight_pos (invRootMap b hz₁) (invRootMap_pos b hz₁) z

/-- Pointwise evaluation of the weighted residual `posRootWeight * (invRootMap - p|_{[z₁, z₂]})`
as the relative error $1 - z^{1/b} p(z)$. -/
@[grind =]
theorem posRootWeight_mul_sub_apply (b : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (p : ℝ[X])
    (z : Set.Icc z₁ z₂) :
    ((posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂)) :
        C(Set.Icc z₁ z₂, ℝ)) z) =
      1 - z.1 ^ (1 / (b : ℝ)) * p.eval z.1 := by
  have hz_pos : 0 < z.1 := lt_of_lt_of_le hz₁ z.2.1
  rw [posRootWeight_def, Polynomial.invWeight_mul_sub_eq_one_sub_div, invRootMap_apply,
    Real.rpow_neg hz_pos.le, div_inv_eq_mul, mul_comm]

/-- Whenever $x > 0$ has auxiliary value $z(x) \in [z_1, z_2]$ and $b > 0$, the FRGR relative error
`relError a b c p x` coincides with the weighted residual of $p$ at $z(x)$. -/
theorem relError_eq_posRootWeight_mul_sub {a b : ℕ} (hb : 0 < b) (c : ℝ) (p : ℝ[X])
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) {x : ℝ} (hx : 0 < x)
    (hz : auxZ a b c x ∈ Set.Icc z₁ z₂) :
    relError a b c p x =
      ((posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂)) :
          C(Set.Icc z₁ z₂, ℝ)) ⟨auxZ a b c x, hz⟩) := by
  rw [relError_eq_one_sub hb c p hx, posRootWeight_mul_sub_apply]

/-- Whenever $x > 0$ has auxiliary value $z(x) \in [z_1, z_2]$ and $b > 0$, `|relError a b c p x|`
is bounded above by the uniform norm of the weighted residual on $[z_1, z_2]$. -/
theorem abs_relError_le_norm_posRootWeight {a b : ℕ} (hb : 0 < b) (c : ℝ) (p : ℝ[X])
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) {x : ℝ} (hx : 0 < x)
    (hz : auxZ a b c x ∈ Set.Icc z₁ z₂) :
    |relError a b c p x| ≤
      ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂))‖ := by
  rw [relError_eq_posRootWeight_mul_sub hb c p hz₁ hx hz, ← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm
    (posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂)))
    ⟨auxZ a b c x, hz⟩

/-! ### Signed Monic Polynomials and Weighted Minimax Reduction -/

/-- A real polynomial $p$ is a signed monic polynomial of degree $n$ if $\deg p = n$ and the
leading coefficient of $p$ is $(-1)^n$. -/
def IsSignedMonic (n : ℕ) (p : ℝ[X]) : Prop :=
  p.degree = (n : WithBot ℕ) ∧ p.leadingCoeff = (-1 : ℝ) ^ n

/-- Definitional unfolding of `IsSignedMonic`. -/
theorem isSignedMonic_def (n : ℕ) (p : ℝ[X]) :
    IsSignedMonic n p ↔ p.degree = (n : WithBot ℕ) ∧ p.leadingCoeff = (-1 : ℝ) ^ n :=
  Iff.rfl

@[simp, grind =]
theorem isSignedMonic_iff {n : ℕ} {p : ℝ[X]} :
    IsSignedMonic n p ↔ p.degree = (n : WithBot ℕ) ∧ p.leadingCoeff = (-1 : ℝ) ^ n :=
  Iff.rfl

/-- A signed monic polynomial of degree $0$ is identically the constant polynomial $1$. -/
theorem isSignedMonic_zero_iff {p : ℝ[X]} : IsSignedMonic 0 p ↔ p = 1 := by
  rw [isSignedMonic_iff, Nat.cast_zero, pow_zero]
  constructor
  · rintro ⟨hdeg, hlead⟩
    have hC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hdeg
    have hnat : p.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
    rw [Polynomial.leadingCoeff, hnat] at hlead
    rw [hC, hlead, map_one]
  · rintro rfl
    exact ⟨Polynomial.degree_one, Polynomial.leadingCoeff_one⟩

/-- Evaluating the refined FRGR approximation at the constant polynomial $p = 1$ returns the coarse
approximation $y(x)$. -/
@[simp, grind =]
theorem refinedApprox_one (a b : ℕ) (c x : ℝ) :
    refinedApprox a b c 1 x = coarseApprox a b c x := by
  rw [refinedApprox_def, Polynomial.eval_one, mul_one]

/-- Any degree-$0$ signed monic polynomial yields the coarse approximation in `refinedApprox`. -/
theorem refinedApprox_eq_coarseApprox_of_isSignedMonic_zero {p : ℝ[X]} (hp : IsSignedMonic 0 p)
    (a b : ℕ) (c x : ℝ) :
    refinedApprox a b c p x = coarseApprox a b c x := by
  rw [isSignedMonic_zero_iff.mp hp, refinedApprox_one]

private lemma neg_X_pow_eq_C_mul_X_pow (n : ℕ) :
    (-Polynomial.X : ℝ[X]) ^ n = Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.X ^ n := by
  have hneg : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
  rw [hneg, mul_pow, ← map_pow]

/-- The pure signed power $(-X)^n$ is a signed monic polynomial of degree $n$. -/
theorem isSignedMonic_neg_X_pow (n : ℕ) : IsSignedMonic n ((-Polynomial.X : ℝ[X]) ^ n) := by
  have hne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [isSignedMonic_iff, neg_X_pow_eq_C_mul_X_pow]
  exact ⟨Polynomial.degree_C_mul_X_pow n hne, Polynomial.leadingCoeff_C_mul_X_pow ((-1 : ℝ) ^ n) n⟩

/-- For $n \ge 1$, a polynomial $p$ is a signed monic polynomial of degree $n$ if and only if
$p = (-X)^n + q$ for some polynomial $q$ of degree at most $n - 1$. -/
theorem isSignedMonic_iff_exists_sub {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} :
    IsSignedMonic n p ↔
      ∃ q ∈ Polynomial.degreeLE ℝ (n - 1 : ℕ), p = (-Polynomial.X) ^ n + q := by
  obtain ⟨hdeg_base, hlead_base⟩ := isSignedMonic_iff.mp (isSignedMonic_neg_X_pow n)
  constructor
  · rintro ⟨hdeg, hlead⟩
    refine ⟨p - (-Polynomial.X) ^ n, Polynomial.mem_degreeLE.mpr ?_, (add_sub_cancel _ _).symm⟩
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    have hmn : n ≤ m := by
      have hm' : n - 1 < m := WithBot.coe_lt_coe.mp hm
      omega
    rw [Polynomial.coeff_sub, neg_X_pow_eq_C_mul_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hmn with rfl | hgt
    · have hnat : p.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hdeg
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      have hp_lead : p.coeff p.natDegree = (-1 : ℝ) ^ p.natDegree := by
        rw [← Polynomial.leadingCoeff, hlead, hnat]
      rw [← hnat]
      rw [hp_lead, sub_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne', mul_zero,
        Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_lt (WithBot.coe_lt_coe.mpr hgt)),
        sub_zero]
  · rintro ⟨q, hq, rfl⟩
    have hq_lt : q.degree < ((-Polynomial.X : ℝ[X]) ^ n).degree := by
      rw [hdeg_base]
      have hq_le : q.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := Polynomial.mem_degreeLE.mp hq
      have hlt_bot : ((n - 1 : ℕ) : WithBot ℕ) < (n : WithBot ℕ) :=
        WithBot.coe_lt_coe.mpr (Nat.sub_lt hn zero_lt_one)
      exact hq_le.trans_lt hlt_bot
    rw [isSignedMonic_iff, Polynomial.degree_add_eq_left_of_degree_lt hq_lt,
      Polynomial.leadingCoeff_add_of_degree_lt' hq_lt]
    exact ⟨hdeg_base, hlead_base⟩

/-- Top-down Horner accumulator starting from initial value `cLead` with coefficient sequence `c`
over `k` multiply-add steps at argument `z`. -/
def hornerAcc (cLead : ℝ) (c : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => cLead
  | k + 1, z => hornerAcc cLead c k z * z + c k

/-- Base step of `hornerAcc`. -/
@[simp, grind =]
theorem hornerAcc_zero (cLead : ℝ) (c : ℕ → ℝ) (z : ℝ) :
    hornerAcc cLead c 0 z = cLead :=
  rfl

/-- Recursive step of `hornerAcc`. -/
@[simp, grind =]
theorem hornerAcc_succ (cLead : ℝ) (c : ℕ → ℝ) (k : ℕ) (z : ℝ) :
    hornerAcc cLead c (k + 1) z = hornerAcc cLead c k z * z + c k :=
  rfl

private lemma hornerAcc_eq_sum {n : ℕ} (p : ℝ[X]) (z : ℝ) :
    ∀ k ≤ n, hornerAcc (p.coeff n) (fun j ↦ p.coeff (n - 1 - j)) k z =
      ∑ j ∈ Finset.range (k + 1), p.coeff (n - k + j) * z ^ j := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    rw [hornerAcc_succ, ih hk']
    have hidx0 : n - 1 - k = n - (k + 1) + 0 := by omega
    have hmul : (∑ j ∈ Finset.range (k + 1), p.coeff (n - k + j) * z ^ j) * z =
        ∑ j ∈ Finset.range (k + 1), p.coeff (n - (k + 1) + (j + 1)) * z ^ (j + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : n - k + j = n - (k + 1) + (j + 1) := by omega
      rw [hidx, pow_succ]
      ring
    rw [hmul, hidx0]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [pow_zero, mul_one]

/-- **Horner's rule for polynomials of degree at most $n$**: evaluating $p \in P_n$ at $z$ equals
`n` nested multiply-add steps starting from `p.coeff n`. -/
theorem eval_eq_hornerAcc {n : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n) (z : ℝ) :
    p.eval z = hornerAcc (p.coeff n) (fun j ↦ p.coeff (n - 1 - j)) n z := by
  rw [hornerAcc_eq_sum p z n le_rfl, Nat.sub_self]
  simp_rw [zero_add]
  exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le
    (Polynomial.mem_degreeLE.mp hp))) z

/-- **Horner's rule for signed monic polynomials**: if `IsSignedMonic n p`, then `p.eval z` is
computed by `hornerAcc` starting from `(-1) ^ n`, replacing the innermost leading-coefficient
multiplication with a unit-sign addition or subtraction. -/
theorem eval_eq_hornerAcc_of_isSignedMonic {n : ℕ} {p : ℝ[X]} (hp : IsSignedMonic n p) (z : ℝ) :
    p.eval z = hornerAcc ((-1 : ℝ) ^ n) (fun j ↦ p.coeff (n - 1 - j)) n z := by
  obtain ⟨hdeg, hlead⟩ := isSignedMonic_iff.mp hp
  have hp_le : p ∈ Polynomial.degreeLE ℝ n := Polynomial.mem_degreeLE.mpr hdeg.le
  have hnat : p.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hcoeff : p.coeff n = (-1 : ℝ) ^ n := by
    have hl : p.coeff p.natDegree = (-1 : ℝ) ^ n := hlead
    rwa [hnat] at hl
  rw [eval_eq_hornerAcc hp_le z, hcoeff]

/-- Cubic Horner evaluation identity $c_3 z^3 + c_2 z^2 + c_1 z + c_0 = ((c_3 z + c_2) z + c_1) z
+ c_0$. -/
theorem horner_cubic (c₃ c₂ c₁ c₀ z : ℝ) :
    c₃ * z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀ = ((c₃ * z + c₂) * z + c₁) * z + c₀ := by
  ring

/-- Monic cubic Horner identity $z^3 + c_2 z^2 + c_1 z + c_0 = ((z + c_2) z + c_1) z + c_0$,
eliminating one multiplication. -/
theorem horner_monic_cubic (c₂ c₁ c₀ z : ℝ) :
    z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀ = ((z + c₂) * z + c₁) * z + c₀ := by
  ring

/-- Negative-monic cubic Horner identity $-z^3 + c_2 z^2 + c_1 z + c_0 = ((c_2 - z) z + c_1) z +
c_0$, replacing one multiplication and addition with a subtraction. -/
theorem horner_neg_monic_cubic (c₂ c₁ c₀ z : ℝ) :
    -z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀ = ((c₂ - z) * z + c₁) * z + c₀ := by
  ring

/-- Counterexample showing that the unexponentiated linear term $c_2 z$ in place of $c_2 z^2$ does
not equal $((c_2 - z) z + c_1) z + c_0$ at $c_2 = 1, c_1 = 0, c_0 = 0, z = 2$. -/
theorem horner_neg_monic_cubic_unexponentiated_ne :
    -(2 : ℝ) ^ 3 + 1 * 2 + 0 * 2 + 0 ≠ ((1 - (2 : ℝ)) * 2 + 0) * 2 + 0 := by
  norm_num

/-- Shifted target function $z \mapsto z^{-1/b} - (-z)^n$ on $[z_1, z_2]$ for the degree-$(n-1)$
weighted minimax formulation of signed monic polynomials. -/
noncomputable def signedMonicTarget (b n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) :
    C(Set.Icc z₁ z₂, ℝ) :=
  invRootMap b hz₁ - ((-Polynomial.X : ℝ[X]) ^ n).toContinuousMapOn (Set.Icc z₁ z₂)

/-- Definitional unfolding of `signedMonicTarget`. -/
theorem signedMonicTarget_def (b n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) :
    signedMonicTarget b n (z₂ := z₂) hz₁ =
      invRootMap b hz₁ - ((-Polynomial.X : ℝ[X]) ^ n).toContinuousMapOn (Set.Icc z₁ z₂) :=
  rfl

@[simp, grind =]
theorem signedMonicTarget_apply (b n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (z : Set.Icc z₁ z₂) :
    signedMonicTarget b n hz₁ z = z.1 ^ (-(1 / (b : ℝ))) - (-z.1) ^ n := by
  simp [signedMonicTarget_def]

/-- Pointwise relative-error identity for a signed monic decomposition $p(z) = (-z)^n + q(z)$:
$\widetilde{e}(z) = (z^{-1/b} - (-z)^n - q(z)) / z^{-1/b} = z^{1/b} ((z^{-1/b} - (-z)^n) - q(z))$.
-/
theorem signedMonic_weighted_residual_eq (b n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (q : ℝ[X]) :
    posRootWeight b hz₁ *
        (invRootMap b hz₁ - (((-Polynomial.X) ^ n + q : ℝ[X]).toContinuousMapOn (Set.Icc z₁ z₂))) =
      posRootWeight b hz₁ *
        (signedMonicTarget b n hz₁ - q.toContinuousMapOn (Set.Icc z₁ z₂)) := by
  have hmap : (((-Polynomial.X) ^ n + q : ℝ[X]).toContinuousMapOn (Set.Icc z₁ z₂)) =
      ((-Polynomial.X : ℝ[X]) ^ n).toContinuousMapOn (Set.Icc z₁ z₂) +
        q.toContinuousMapOn (Set.Icc z₁ z₂) :=
    (Polynomial.toContinuousMapOnAlgHom (Set.Icc z₁ z₂)).map_add _ _
  rw [hmap, signedMonicTarget_def, sub_add_eq_sub_sub]

/-- Pointwise relative-error quotient formula for $p(z) = (-z)^n + q(z)$ at $z \in [z_1, z_2]$. -/
theorem signedMonic_relResidual_apply (b n : ℕ) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (q : ℝ[X])
    (z : Set.Icc z₁ z₂) :
    ((posRootWeight b hz₁ *
        (invRootMap b hz₁ -
          (((-Polynomial.X) ^ n + q : ℝ[X]).toContinuousMapOn (Set.Icc z₁ z₂))) :
        C(Set.Icc z₁ z₂, ℝ)) z) =
      (z.1 ^ (-(1 / (b : ℝ))) - (-z.1) ^ n - q.eval z.1) / z.1 ^ (-(1 / (b : ℝ))) := by
  rw [posRootWeight_def, Polynomial.invWeight_mul_sub_apply, invRootMap_apply,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X,
    sub_add_eq_sub_sub]

/-- **Existence and uniqueness of the optimal signed monic minimax polynomial**: for $n \ge 1$ on
a nondegenerate positive interval $[z_1, z_2]$ ($0 < z_1 < z_2$), there exists a unique degree-$n$
signed monic polynomial minimizing the uniform relative error of approximating $z^{-1/b}$. -/
theorem existsUnique_signedMonic_minimax (b : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂) :
    ∃! p : ℝ[X], IsSignedMonic n p ∧
      ∀ p' : ℝ[X], IsSignedMonic n p' →
        ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂))‖ ≤
          ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p'.toContinuousMapOn (Set.Icc z₁ z₂))‖ := by
  set w := posRootWeight b (z₂ := z₂) hz₁
  set f := signedMonicTarget b n (z₂ := z₂) hz₁
  set q₀ := Polynomial.weightedBestUniformApproximant z₁ z₂ (n - 1) w f
  have hq₀_mem : q₀ ∈ Polynomial.degreeLE ℝ (n - 1 : ℕ) :=
    Polynomial.weightedBestUniformApproximant_mem_degreeLE z₁ z₂ (n - 1) w f
  have hq₀_norm : ‖w * (f - q₀.toContinuousMapOn (Set.Icc z₁ z₂))‖ =
      Polynomial.weightedBestUniformError z₁ z₂ (n - 1) w f :=
    Polynomial.weightedBestUniformApproximant_norm_eq z₁ z₂ (n - 1) w f
  set p₀ : ℝ[X] := (-Polynomial.X) ^ n + q₀
  have hp₀_monic : IsSignedMonic n p₀ :=
    (isSignedMonic_iff_exists_sub hn).mpr ⟨q₀, hq₀_mem, rfl⟩
  have hp₀_min : ∀ p' : ℝ[X], IsSignedMonic n p' →
      ‖w * (invRootMap b hz₁ - p₀.toContinuousMapOn (Set.Icc z₁ z₂))‖ ≤
        ‖w * (invRootMap b hz₁ - p'.toContinuousMapOn (Set.Icc z₁ z₂))‖ := by
    intro p' hp'
    obtain ⟨q', hq', rfl⟩ := (isSignedMonic_iff_exists_sub hn).mp hp'
    rw [signedMonic_weighted_residual_eq b n hz₁ q₀, signedMonic_weighted_residual_eq b n hz₁ q',
      hq₀_norm]
    exact Polynomial.weightedBestUniformError_le_of_mem_degreeLE w f hq'
  refine ⟨p₀, ⟨hp₀_monic, hp₀_min⟩, ?_⟩
  rintro p₁ ⟨hp₁_monic, hp₁_min⟩
  obtain ⟨q₁, hq₁_mem, rfl⟩ := (isSignedMonic_iff_exists_sub hn).mp hp₁_monic
  have hle₁ : ‖w * (f - q₁.toContinuousMapOn (Set.Icc z₁ z₂))‖ ≤
      Polynomial.weightedBestUniformError z₁ z₂ (n - 1) w f := by
    have h := hp₁_min p₀ hp₀_monic
    rwa [signedMonic_weighted_residual_eq b n hz₁ q₁, signedMonic_weighted_residual_eq b n hz₁ q₀,
      hq₀_norm] at h
  have hq₁_norm : ‖w * (f - q₁.toContinuousMapOn (Set.Icc z₁ z₂))‖ =
      Polynomial.weightedBestUniformError z₁ z₂ (n - 1) w f :=
    le_antisymm hle₁ (Polynomial.weightedBestUniformError_le_of_mem_degreeLE w f hq₁_mem)
  have hq_eq : q₁ = q₀ :=
    (Polynomial.weightedBestUniformApproximant_eq_of_norm_eq hz₁₂ (posRootWeight_pos b hz₁)
      hq₁_mem hq₁_norm).symm
  rw [hq_eq]

/-- For $n \ge 1$ and $0 < z_1 < z_2$, the minimum relative uniform error over degree-$n$ signed
monic polynomials equals the degree-$(n-1)$ weighted best uniform error of `signedMonicTarget`
with weight `posRootWeight`. -/
theorem signedMonic_minimax_norm_eq (b : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) {p : ℝ[X]} (hp : IsSignedMonic n p)
    (hmin : ∀ p' : ℝ[X], IsSignedMonic n p' →
      ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂))‖ ≤
        ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p'.toContinuousMapOn (Set.Icc z₁ z₂))‖) :
    ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂))‖ =
      Polynomial.weightedBestUniformError z₁ z₂ (n - 1) (posRootWeight b hz₁)
        (signedMonicTarget b n hz₁) := by
  obtain ⟨q, hq_mem, rfl⟩ := (isSignedMonic_iff_exists_sub hn).mp hp
  rw [signedMonic_weighted_residual_eq b n hz₁ q]
  refine le_antisymm ?_
    (Polynomial.weightedBestUniformError_le_of_mem_degreeLE _ _ hq_mem)
  set q₀ := Polynomial.weightedBestUniformApproximant z₁ z₂ (n - 1) (posRootWeight b hz₁)
    (signedMonicTarget b n hz₁)
  have hp₀ : IsSignedMonic n ((-Polynomial.X) ^ n + q₀) :=
    (isSignedMonic_iff_exists_sub hn).mpr
      ⟨q₀, Polynomial.weightedBestUniformApproximant_mem_degreeLE _ _ _ _ _, rfl⟩
  have hle := hmin ((-Polynomial.X) ^ n + q₀) hp₀
  rwa [signedMonic_weighted_residual_eq b n hz₁ q, signedMonic_weighted_residual_eq b n hz₁ q₀,
    Polynomial.weightedBestUniformApproximant_norm_eq] at hle

end

end Papers.arxiv_2307_15600
