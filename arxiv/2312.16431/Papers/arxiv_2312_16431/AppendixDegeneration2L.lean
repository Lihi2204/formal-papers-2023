module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "A higher-order
   generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
   $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry",
   arXiv:2312.16431 (v3), https://arxiv.org/abs/2312.16431. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.NhdsWithin
public import Papers.arxiv_2312_16431.AppendixDegenerations
public import Papers.arxiv_2312_16431.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix B.4.2: Limit Degeneration of the $(2, L)$-Pair to the $(1, L+1)$-Pair

Formalization of Appendix B.4.2 (`\eqref{eqns:ABS_U_2L}`–`\eqref{eqn:red_2L_cond}`) of
Nobutaka Nakazono, *"A higher-order generalization of an $A_4^{(1)}$-surface type
$q$-Painlev\'e equation with $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$
symmetry"*, `arXiv:2312.16431v3`.

## Main declarations

- `Lambda2`, `degen2LA1`, `degen2LAlpha`, `degen2LOmega`, `degen2LU`: rescaled $(2, L)$-pair
  ansatz and parameters.
- `degen2LRes01`, `degen2LRes02`, `degen2LRes12`: scaled lattice equation residuals for the
  $(2, L) \to (1, L+1)$ limit.
- `degen2L_periodic`, `degen2L_param_relations`, `degen2L_tendsto_limits`, `degen2L_to_1L1`,
  `degen2L_to_1L1_nonvacuous`: periodicity, quasi-periodicity, limit behavior as $\xi \to 0^+$,
  reduction to `OneLPairCond (L + 1)`, and concrete $\mathbb{C}$-inhabitation witness.

## Source correspondence

- Appendix B.4.2 (`\eqref{eqns:ABS_U_2L}`–`\eqref{eqn:red_2L_cond}`): `Lambda2`, `degen2LA1`,
  `degen2LAlpha`, `degen2LOmega`, `degen2LU`, `degen2LRes01`, `degen2LRes02`, `degen2LRes12`,
  `degen2L_periodic`, `degen2L_param_relations`, `degen2L_tendsto_limits`, `degen2L_to_1L1`,
  `degen2L_to_1L1_nonvacuous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

noncomputable section

section Helpers2L

private lemma tendsto_complex_pow_zero {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun ξ : ℝ ↦ (ξ : ℂ) ^ m) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  have h0 : ((0 : ℝ) : ℂ) ^ m = 0 := by simp [zero_pow (by omega : m ≠ 0)]
  rw [← h0]; exact (Complex.continuous_ofReal.pow m).continuousWithinAt

private lemma tendsto_const_add_mul_pow {m : ℕ} (hm : 1 ≤ m) (c d : ℂ) :
    Filter.Tendsto (fun ξ : ℝ ↦ c + d * (ξ : ℂ) ^ m) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds c) := by
  simpa using Filter.Tendsto.add tendsto_const_nhds ((tendsto_complex_pow_zero hm).const_mul d)

private lemma tendsto_div_const_sub_mul_pow {m : ℕ} (hm : 1 ≤ m) (num den c : ℂ) (hden : den ≠ 0) :
    Filter.Tendsto (fun ξ : ℝ ↦ num / (den - c * (ξ : ℂ) ^ m))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (num / den)) := by
  refine Filter.Tendsto.div tendsto_const_nhds ?_ hden
  simpa using Filter.Tendsto.sub tendsto_const_nhds ((tendsto_complex_pow_zero hm).const_mul c)

private lemma tendsto_congr_pos {f g : ℝ → ℂ} {c : ℂ} (h : ∀ ξ : ℝ, 0 < ξ → f ξ = g ξ)
    (hg : Filter.Tendsto g (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds c)) :
    Filter.Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds c) :=
  hg.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ξ hξ ↦ (h ξ hξ).symm)

private lemma zpow_eight_L (τ : ℂ) (L : ℕ) : τ ^ (8 * (L : ℤ)) = (τ ^ L) ^ 8 := by
  rw [show (8 * (L : ℤ)) = ((8 * L : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, Nat.mul_comm, pow_mul]

private lemma zpow_six_L (τ : ℂ) (L : ℕ) : τ ^ (6 * (L : ℤ)) = (τ ^ L) ^ 6 := by
  rw [show (6 * (L : ℤ)) = ((6 * L : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, Nat.mul_comm, pow_mul]

private lemma zpow_two_L (τ : ℂ) (L : ℕ) : τ ^ (2 * (L : ℤ)) = (τ ^ L) ^ 2 := by
  rw [show (2 * (L : ℤ)) = ((2 * L : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, Nat.mul_comm, pow_mul]

private lemma pow_two_L (τ : ℂ) (L : ℕ) : τ ^ (2 * L) = (τ ^ L) ^ 2 := by rw [Nat.mul_comm, pow_mul]

private lemma altLambda_zpow_base (ρ : ℂ) (m l : ℤ) : altLambda (ρ ^ m) l = altLambda ρ l ^ m := by
  by_cases hl : Even l <;> simp [altLambda_def, hl]

private lemma altLambda_pow_nat_base (ρ : ℂ) (m : ℕ) (l : ℤ) :
    altLambda (ρ ^ m) l = altLambda ρ l ^ m := by
  by_cases hl : Even l <;> simp [altLambda_def, hl, inv_pow]

private lemma altLambda_add_two_mul (ρ : ℂ) (l : ℤ) (n : ℕ) :
    altLambda ρ (l + 2 * (n : ℤ)) = altLambda ρ l := by
  have h : Even (l + 2 * (n : ℤ)) ↔ Even l := by simp [Int.even_add]
  simp [altLambda_def, h]

private lemma altLambda_sub_two_mul (ρ : ℂ) (l : ℤ) (n : ℕ) :
    altLambda ρ (l - 2 * (n : ℤ)) = altLambda ρ l := by
  have h : Even (l - 2 * (n : ℤ)) ↔ Even l := by simp [Int.even_sub]
  simp [altLambda_def, h]

private lemma altLambda_2L_shift (lamRoot : ℂ) (L : ℕ) (hodd : ¬ Even L → lamRoot = 1) (s : ℤ) :
    altLambda lamRoot (s + L) = altLambda lamRoot s := by
  by_cases hL : Even L
  · obtain ⟨k, rfl⟩ := hL
    rw [show s + ((k + k : ℕ) : ℤ) = s + 2 * (k : ℤ) by push_cast; ring]
    exact altLambda_add_two_mul lamRoot s k
  · simp [hodd hL, altLambda_def]

private lemma altLambda_2L_sub_shift (lamRoot : ℂ) (L : ℕ) (hodd : ¬ Even L → lamRoot = 1)
    (s : ℤ) : altLambda lamRoot (s - L) = altLambda lamRoot s := by
  have h := altLambda_2L_shift lamRoot L hodd (s - L); rw [sub_add_cancel] at h; exact h.symm

private lemma quasi_periodic_zpow_C {q : ℂ} {K : ℤ → ℂ} {L : ℤ}
    (hq : q ≠ 0) (hK : ∀ m, K (m + L) = q * K m) (l n : ℤ) : K (l + L * n) = q ^ n * K l := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show l + L * ((i : ℤ) + 1) = (l + L * (i : ℤ)) + L from by ring, hK, ih,
      zpow_add_one₀ hq]; ring
  | pred i ih =>
    have hstep := hK (l + L * (-(i : ℤ) - 1))
    rw [show (l + L * (-(i : ℤ) - 1)) + L = l + L * (-(i : ℤ)) from by ring, ih] at hstep
    calc K (l + L * (-(i : ℤ) - 1)) = q⁻¹ * (q * K (l + L * (-(i : ℤ) - 1))) := by field_simp
      _ = q ^ (-(i : ℤ) - 1) * K l := by rw [← hstep, zpow_sub_one₀ hq]; ring

private lemma oneLPairCond_iff_C (L : ℕ) (U : ℤ → ℤ → ℂ) (α₁ κ : ℤ → ℂ) (lam₀ : ℂ) :
    OneLPairCond L U α₁ κ lam₀ ↔
      (∀ l₁ l₀ : ℤ, U (l₁ + 1) (l₀ + 1) / U l₁ l₀ +
        altLambda lam₀ (l₀ + l₁) ^ 4 * (U l₁ (l₀ + 1) / U (l₁ + 1) l₀) +
        α₁ l₁ * κ l₀ * altLambda lam₀ (l₀ + l₁) = 0) ∧
      (∀ l₁ l₀ : ℤ, U (l₁ + 1) (l₀ + L) = U l₁ l₀) := Iff.rfl

private lemma degen_k_step {q α₀ : ℂ} {A K : ℤ → ℂ} {L : ℕ}
    (hq : q ≠ 0) (hα₀ : α₀ ≠ 0) (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0)
    (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (l₀ : ℤ) :
    degen3LK A K (l₀ + (L : ℤ) + 1) / degen3LK A K l₀ = q := by
  simp only [degen3LK_apply]
  have h2 : A (l₀ + (L : ℤ) + 1 + 1) = -q * K (l₀ + 1) * α₀ * A (l₀ + 1) := by
    convert hA_step (l₀ + 1) using 2; ring
  have hK1 : K (l₀ + (L : ℤ) + 1) = q * K (l₀ + 1) := by convert hK_step (l₀ + 1) using 2; ring
  rw [hA_step l₀, h2, hK1]; field_simp [hA l₀, hA (l₀ + 1), hK l₀, hK (l₀ + 1)]

private lemma degen_A_sub_L {q α₀ : ℂ} {A K : ℤ → ℂ} {L : ℕ}
    (hq : q ≠ 0) (hα₀ : α₀ ≠ 0) (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0)
    (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (m₀ : ℤ) :
    A (m₀ - L) = -(1 / (α₀ * degen3LK A K m₀)) * A m₀ := by
  have h1 := hA_step (m₀ - L); rw [show m₀ - (L : ℤ) + (L : ℤ) + 1 = m₀ + 1 by ring] at h1
  have hK_rel : K (m₀ - L) = q⁻¹ * K m₀ := by
    have hk1 := hK_step (m₀ - L); rw [sub_add_cancel] at hk1; rw [hk1]; field_simp
  simp only [degen3LK_apply]; rw [h1, hK_rel]; field_simp [hA m₀, hK m₀]

end Helpers2L

section Degeneration2LTo1L1

/-- Rescaled alternating parameter $\Lambda(l) = \lambda(l)^{2(L - 1)/(2L + 1)}$ in the
$(2, L) \to (1, L+1)$ degeneration, expressed via a $(2L + 1)$-th root `lamRoot` of $\lambda_0$. -/
def Lambda2 (lamRoot : ℂ) (L : ℕ) (l : ℤ) : ℂ := altLambda (lamRoot ^ (2 * ((L : ℤ) - 1))) l

/-- Rescaled coefficient $a^{(1)}(l_1) = q^{-l_1} a_{10}$ in the $(2, L) \to (1, L+1)$
degeneration. -/
def degen2LA1 (q a₁₀ : ℂ) (l₁ : ℤ) : ℂ := q ^ (-l₁) * a₁₀

/-- $\xi$-dependent spatial parameters $\alpha^{(1)}(l_1) = q^{-l_1} \xi^L a_{10}$ and
$\alpha^{(2)}(l_2) = q^{-l_2} \alpha_{20}$ in the $(2, L) \to (1, L+1)$ degeneration. -/
def degen2LAlpha (q a₁₀ α₂₀ : ℂ) (L : ℕ) (ξ : ℝ) : Fin 2 → ℤ → ℂ :=
  ![fun l₁ ↦ q ^ (-l₁) * (ξ : ℂ) ^ L * a₁₀, fun l₂ ↦ q ^ (-l₂) * α₂₀]

/-- Reduced-variable ansatz
$\omega(l_1, l_0) = \xi^{-l_0} A(l_0) \lambda(l_0 + l_1)^{3(2l_0 - l_1)/(2L + 1)} u(l_1, l_0)$
for the $(2, L) \to (1, L+1)$ degeneration. -/
def degen2LOmega (lamRoot : ℂ) (A : ℤ → ℂ) (u : ℤ → ℤ → ℂ) (ξ : ℝ) (l₁ l₀ : ℤ) : ℂ :=
  (ξ : ℂ) ^ (-l₀) * A l₀ * altLambda lamRoot (l₀ + l₁) ^ (3 * (2 * l₀ - l₁)) * u l₁ l₀

/-- Two-variable $(2, L)$-pair ansatz $U(l_1, l_2, l_0) = \omega(l_1 - l_2, l_0 - L l_2)$. -/
def degen2LU (lamRoot : ℂ) (A : ℤ → ℂ) (u : ℤ → ℤ → ℂ) (L : ℕ) (ξ : ℝ)
    (l : Fin 2 → ℤ) (l₀ : ℤ) : ℂ :=
  degen2LOmega lamRoot A u ξ (l 0 - l 1) (l₀ - (L : ℤ) * l 1)

/-- Scaled residual of the $(0, 1)$ Boll $D_4$ equation for the $(2, L) \to (1, L+1)$ ansatz. -/
def degen2LRes01 (q a₁₀ α₂₀ lamRoot : ℂ) (A K : ℤ → ℂ) (u : ℤ → ℤ → ℂ)
    (L : ℕ) (l : Fin 2 → ℤ) (l₀ : ℤ) (ξ : ℝ) : ℂ :=
  let m₁ := l 0 - l 1; let m₀ := l₀ - (L : ℤ) * l 1
  let U := degen2LU lamRoot A u L ξ; let α := degen2LAlpha q a₁₀ α₂₀ L ξ
  let κ := degen3LKappa K L ξ; let lam₀ := lamRoot ^ (2 * L + 1)
  (ξ : ℂ) * (A m₀ / A (m₀ + 1)) * altLambda lamRoot (m₀ + m₁) ^ (-3 : ℤ) *
    (U (Function.update l 0 (l 0 + 1)) (l₀ + 1) / U l l₀ +
      altLambda lam₀ (l₀ + ∑ m, l m) ^ 4 * (U l (l₀ + 1) / U (Function.update l 0 (l 0 + 1)) l₀) +
      α 0 (l 0) * κ l₀ * altLambda lam₀ (l₀ + ∑ m, l m))

/-- Scaled residual of the $(0, 2)$ Boll $D_4$ equation for the $(2, L) \to (1, L+1)$ ansatz. -/
def degen2LRes02 (q a₁₀ α₂₀ lamRoot : ℂ) (A K : ℤ → ℂ) (u : ℤ → ℤ → ℂ)
    (L : ℕ) (l : Fin 2 → ℤ) (l₀ : ℤ) (ξ : ℝ) : ℂ :=
  let n₁ := l 0 - l 1 - 1; let n₀ := l₀ - (L : ℤ) * l 1 - L
  let U := degen2LU lamRoot A u L ξ; let α := degen2LAlpha q a₁₀ α₂₀ L ξ
  let κ := degen3LKappa K L ξ; let lam₀ := lamRoot ^ (2 * L + 1);
  -((ξ : ℂ) ^ (L + 1) / (q * K n₀ * α₂₀ * altLambda lamRoot (n₀ + n₁) ^ (-(2 * (L : ℤ) + 1)))) *
    (U (Function.update l 1 (l 1 + 1)) (l₀ + 1) / U l l₀ +
      altLambda lam₀ (l₀ + ∑ m, l m) ^ 4 * (U l (l₀ + 1) / U (Function.update l 1 (l 1 + 1)) l₀) +
      α 1 (l 1) * κ l₀ * altLambda lam₀ (l₀ + ∑ m, l m))

/-- Scaled residual of the $(1, 2)$ lattice mKdV equation for the $(2, L) \to (1, L+1)$ ansatz. -/
def degen2LRes12 (q a₁₀ α₂₀ lamRoot : ℂ) (A : ℤ → ℂ) (u : ℤ → ℤ → ℂ)
    (L : ℕ) (l : Fin 2 → ℤ) (l₀ : ℤ) (ξ : ℝ) : ℂ :=
  let U := degen2LU lamRoot A u L ξ; let α := degen2LAlpha q a₁₀ α₂₀ L ξ
  (ξ : ℂ) ^ (-(L : ℤ)) * (altLambda (lamRoot ^ (2 * L + 1)) (l₀ + ∑ m, l m) ^ 2 *
      (U (Function.update (Function.update l 0 (l 0 + 1)) 1 (l 1 + 1)) l₀ / U l l₀) -
    (α 0 (l 0) * U (Function.update l 0 (l 0 + 1)) l₀ -
      α 1 (l 1) * U (Function.update l 1 (l 1 + 1)) l₀) /
    (α 1 (l 1) * U (Function.update l 0 (l 0 + 1)) l₀ -
      α 0 (l 0) * U (Function.update l 1 (l 1 + 1)) l₀))

/-- The ansatz `degen2LU` satisfies the $(2, L)$-periodicity condition
$U(l_1 + 1, l_2 + 1, l_0 + L) = U(l_1, l_2, l_0)$ identically. -/
theorem degen2L_periodic (lamRoot : ℂ) (A : ℤ → ℂ) (u : ℤ → ℤ → ℂ) (L : ℕ) (ξ : ℝ)
    (l : Fin 2 → ℤ) (l₀ : ℤ) :
    degen2LU lamRoot A u L ξ (fun i ↦ l i + 1) (l₀ + L) = degen2LU lamRoot A u L ξ l l₀ := by
  simp only [degen2LU]; congr 1 <;> ring

/-- Quasi-periodicity relations $a^{(1)}(l_1)/a^{(1)}(l_1+1) = k(l_0 + L + 1)/k(l_0) = q$ and
$\Lambda(l + 1) = \Lambda(l)^{-1}$ for the $(1, L+1)$-pair. -/
theorem degen2L_param_relations {q a₁₀ α₂₀ lamRoot : ℂ} {A K : ℤ → ℂ} {L : ℕ}
    (hq : q ≠ 0) (ha₁₀ : a₁₀ ≠ 0) (hα₂₀ : α₂₀ ≠ 0) (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0)
    (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₂₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (l₁ l₀ l : ℤ) :
    degen2LA1 q a₁₀ l₁ / degen2LA1 q a₁₀ (l₁ + 1) = q ∧
    degen3LK A K (l₀ + (L : ℤ) + 1) / degen3LK A K l₀ = q ∧
    Lambda2 lamRoot L (l + 1) = (Lambda2 lamRoot L l)⁻¹ := by
  refine ⟨?_, degen_k_step hq hα₂₀ hA hK hA_step hK_step l₀, altLambda_add_one _ l⟩
  simp only [degen2LA1, zpow_add₀ hq, zpow_neg, zpow_one]; field_simp

private lemma degen2L_sum_shift (lamRoot : ℂ) (L : ℕ) (hodd : ¬ Even L → lamRoot = 1)
    (l : Fin 2 → ℤ) (l₀ : ℤ) : altLambda lamRoot (l₀ + ∑ m : Fin 2, l m) =
      altLambda lamRoot ((l₀ - (L : ℤ) * l 1) + (l 0 - l 1)) := by
  rw [show l₀ + ∑ m : Fin 2, l m = ((l₀ - (L : ℤ) * l 1) + (l 0 - l 1)) + ((L : ℤ) + 2) * l 1 by
    simp only [Fin.sum_univ_two]; ring]
  set s := (l₀ - (L : ℤ) * l 1) + (l 0 - l 1)
  induction l 1 using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show s + ((L : ℤ) + 2) * ((i : ℤ) + 1) =
      ((s + ((L : ℤ) + 2) * (i : ℤ)) + L) + 2 * (1 : ℕ) by ring,
      altLambda_add_two_mul, altLambda_2L_shift lamRoot L hodd, ih]
  | pred i ih =>
    rw [show s + ((L : ℤ) + 2) * (-(i : ℤ) - 1) =
        ((s + ((L : ℤ) + 2) * (-(i : ℤ))) - L) - 2 * (1 : ℕ) by ring,
      altLambda_sub_two_mul, altLambda_2L_sub_shift lamRoot L hodd, ih]

private lemma degen2LOmega_even (lamRoot : ℂ) (A : ℤ → ℂ) (u : ℤ → ℤ → ℂ)
    (ξ : ℝ) (l₁ l₀ : ℤ) (τ : ℂ) (hτ : altLambda lamRoot (l₀ + l₁) = τ) :
    degen2LOmega lamRoot A u ξ l₁ l₀ =
      (ξ : ℂ) ^ (-l₀) * A l₀ * τ ^ (3 * (2 * l₀ - l₁)) * u l₁ l₀ := by
  simp only [degen2LOmega, hτ]

private lemma degen2LOmega_odd (lamRoot : ℂ) (A : ℤ → ℂ) (u : ℤ → ℤ → ℂ)
    (ξ : ℝ) (l₁ l₀ : ℤ) (τ : ℂ) (hτ : altLambda lamRoot (l₀ + l₁) = τ⁻¹) :
    degen2LOmega lamRoot A u ξ l₁ l₀ =
      (ξ : ℂ) ^ (-l₀) * A l₀ * τ ^ (-(3 * (2 * l₀ - l₁))) * u l₁ l₀ := by
  simp only [degen2LOmega, hτ, inv_zpow, zpow_neg]

private lemma degen2LU_upd (lamRoot : ℂ) (A : ℤ → ℂ) (u : ℤ → ℤ → ℂ) (L : ℕ)
    (ξ : ℝ) (l : Fin 2 → ℤ) (l₀ : ℤ) :
    (degen2LU lamRoot A u L ξ (Function.update l 0 (l 0 + 1)) l₀ =
      degen2LOmega lamRoot A u ξ ((l 0 - l 1) + 1) (l₀ - (L : ℤ) * l 1)) ∧
    (degen2LU lamRoot A u L ξ (Function.update l 1 (l 1 + 1)) l₀ =
      degen2LOmega lamRoot A u ξ ((l 0 - l 1) - 1) ((l₀ - (L : ℤ) * l 1) - L)) ∧
    (degen2LU lamRoot A u L ξ (Function.update (Function.update l 0 (l 0 + 1)) 1 (l 1 + 1)) l₀ =
      degen2LOmega lamRoot A u ξ (l 0 - l 1) ((l₀ - (L : ℤ) * l 1) - L)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [degen2LU, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; congr 1 <;> ring)

private lemma degen2L_tendsto_01 {q a₁₀ α₂₀ lamRoot : ℂ} {A K : ℤ → ℂ}
    {u : ℤ → ℤ → ℂ} {L : ℕ} (hq : q ≠ 0) (hA : ∀ m, A m ≠ 0) (hlam : lamRoot ≠ 0)
    (hodd : ¬ Even L → lamRoot = 1) (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l)
    (hu : ∀ m₁ m₀, u m₁ m₀ ≠ 0) (l : Fin 2 → ℤ) (l₀ : ℤ) :
    let m₁ := l 0 - l 1; let m₀ := l₀ - (L : ℤ) * l 1
    Filter.Tendsto (degen2LRes01 q a₁₀ α₂₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (u (m₁ + 1) (m₀ + 1) / u m₁ m₀ +
        Lambda2 lamRoot L (m₀ + m₁) ^ 4 * (u m₁ (m₀ + 1) / u (m₁ + 1) m₀) +
        degen2LA1 q a₁₀ m₁ * degen3LK A K m₀ * Lambda2 lamRoot L (m₀ + m₁))) := by
  intro m₁ m₀; apply tendsto_congr_pos (g := fun _ ↦ _) _ tendsto_const_nhds
  intro ξ hξ; dsimp only [degen2LRes01]
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hξ)
  set τ := altLambda lamRoot (m₀ + m₁); have hτ : τ ≠ 0 := altLambda_ne_zero hlam _
  have hlam_s : altLambda (lamRoot ^ (2 * L + 1)) (l₀ + ∑ m, l m) = τ ^ (2 * L + 1) := by
    simp only [altLambda_pow_nat_base, degen2L_sum_shift lamRoot L hodd l l₀, τ, m₀, m₁]
  have hLambda : Lambda2 lamRoot L (m₀ + m₁) = τ ^ (2 * (L : ℤ) - 2) := by
    simp only [Lambda2, altLambda_zpow_base, τ]; congr 1; ring
  obtain ⟨u0, _, _⟩ := degen2LU_upd lamRoot A u L ξ l l₀
  obtain ⟨u0', _, _⟩ := degen2LU_upd lamRoot A u L ξ l (l₀ + 1)
  have hU0 : degen2LU lamRoot A u L ξ l l₀ =
      (ξ : ℂ) ^ (-m₀) * A m₀ * τ ^ (3 * (2 * m₀ - m₁)) * u m₁ m₀ :=
    degen2LOmega_even lamRoot A u ξ m₁ m₀ τ rfl
  have hU_0 : degen2LU lamRoot A u L ξ l (l₀ + 1) = (ξ : ℂ) ^ (-(m₀ + 1)) * A (m₀ + 1) *
      τ ^ (-(3 * (2 * (m₀ + 1) - m₁))) * u m₁ (m₀ + 1) := by
    rw [degen2LU, show l₀ + 1 - (L : ℤ) * l 1 = m₀ + 1 by simp only [m₀]; ring]
    exact degen2LOmega_odd lamRoot A u ξ m₁ (m₀ + 1) τ
      (by rw [show (m₀ + 1) + m₁ = (m₀ + m₁) + 1 by ring, altLambda_add_one])
  have hU_1 : degen2LU lamRoot A u L ξ (Function.update l 0 (l 0 + 1)) l₀ =
      (ξ : ℂ) ^ (-m₀) * A m₀ * τ ^ (-(3 * (2 * m₀ - (m₁ + 1)))) * u (m₁ + 1) m₀ :=
    u0.trans (degen2LOmega_odd lamRoot A u ξ (m₁ + 1) m₀ τ
      (by rw [show m₀ + (m₁ + 1) = (m₀ + m₁) + 1 by ring, altLambda_add_one]))
  have hU_01 : degen2LU lamRoot A u L ξ (Function.update l 0 (l 0 + 1)) (l₀ + 1) =
      (ξ : ℂ) ^ (-(m₀ + 1)) * A (m₀ + 1) * τ ^ (3 * (2 * (m₀ + 1) - (m₁ + 1))) *
        u (m₁ + 1) (m₀ + 1) := by
    refine u0'.trans ?_; rw [show l₀ + 1 - (L : ℤ) * l 1 = m₀ + 1 by simp only [m₀]; ring]
    exact degen2LOmega_even lamRoot A u ξ (m₁ + 1) (m₀ + 1) τ
      (by rw [show (m₀ + 1) + (m₁ + 1) = (m₀ + m₁) + 2 by ring, altLambda_add_two])
  have hακ : degen2LAlpha q a₁₀ α₂₀ L ξ 0 (l 0) * degen3LKappa K L ξ l₀ =
      (ξ : ℂ)⁻¹ * degen2LA1 q a₁₀ m₁ * K m₀ := by
    simp only [degen2LAlpha, degen3LKappa_apply, degen2LA1, Matrix.cons_val_zero]
    rw [show l₀ = m₀ + (L : ℤ) * l 1 by simp only [m₀]; ring,
      quasi_periodic_zpow_C hq hK_step m₀ (l 1),
      show -l 0 = -l 1 + -m₁ by simp only [m₁]; ring, zpow_add₀ hq,
      show -(L : ℤ) - 1 = -1 + -(L : ℤ) by ring, zpow_add₀ hξc]
    simp only [zpow_neg, zpow_one, zpow_natCast]; field_simp [zpow_ne_zero (l 1) hq]
  rw [show l₀ - (L : ℤ) * l 1 = m₀ from rfl, hlam_s, hLambda, hU0, hU_0, hU_1, hU_01, hακ]
  simp only [degen3LK_apply]; set E := 3 * (2 * m₀ - m₁)
  rw [show -(3 * (2 * (m₀ + 1) - m₁)) = -E - 6 by simp only [E]; ring,
    show -(3 * (2 * m₀ - (m₁ + 1))) = -E + 3 by simp only [E]; ring,
    show 3 * (2 * (m₀ + 1) - (m₁ + 1)) = E + 3 by simp only [E]; ring,
    show 2 * (L : ℤ) - 2 = (2 * L : ℕ) - 2 by push_cast; ring,
    show -(m₀ + 1) = -m₀ + -1 by ring]
  simp only [zpow_add₀ hξc, zpow_sub₀ hτ, zpow_add₀ hτ, zpow_neg, zpow_natCast, pow_succ]
  field_simp [hA (m₀ + 1), hA m₀, hξc, hτ, hu _ _]

private lemma degen2L_tendsto_02 {q a₁₀ α₂₀ lamRoot : ℂ} {A K : ℤ → ℂ}
    {u : ℤ → ℤ → ℂ} {L : ℕ} (hL : 1 ≤ L) (hq : q ≠ 0) (hα₂₀ : α₂₀ ≠ 0)
    (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0) (hlam : lamRoot ≠ 0)
    (hodd : ¬ Even L → lamRoot = 1) (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₂₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (hu : ∀ m₁ m₀, u m₁ m₀ ≠ 0)
    (l : Fin 2 → ℤ) (l₀ : ℤ) :
    let n₁ := l 0 - l 1 - 1; let n₀ := l₀ - (L : ℤ) * l 1 - L
    Filter.Tendsto (degen2LRes02 q a₁₀ α₂₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (u (n₁ + 1) (n₀ + (L : ℤ) + 1) / u n₁ n₀ - 1)) := by
  intro n₁ n₀; have hL_pos : 1 ≤ 2 * L := by omega
  set τ := altLambda lamRoot (n₀ + n₁)
  let c₀ : ℂ :=
    -(A (n₀ + 1) / (q * K n₀ * α₂₀ * A (n₀ + L)) * τ ^ (8 * (L : ℤ) - 8) *
      (u n₁ (n₀ + 1) / u (n₁ + 1) (n₀ + L)))
  apply tendsto_congr_pos
    (g := fun ξ : ℝ ↦
      (u (n₁ + 1) (n₀ + (L : ℤ) + 1) / u n₁ n₀ - 1) + c₀ * (ξ : ℂ) ^ (2 * L))
    _ (tendsto_const_add_mul_pow hL_pos _ c₀)
  intro ξ hξ; dsimp only [degen2LRes02]
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hξ)
  have hτ : τ ≠ 0 := altLambda_ne_zero hlam _
  have hlam_s : altLambda (lamRoot ^ (2 * L + 1)) (l₀ + ∑ m, l m) = τ ^ (-(2 * (L : ℤ) + 1)) := by
    rw [altLambda_pow_nat_base, degen2L_sum_shift lamRoot L hodd l l₀,
      show (l₀ - (L : ℤ) * l 1) + (l 0 - l 1) = ((n₀ + n₁) + L) + 1 by simp only [n₀, n₁]; ring,
      altLambda_add_one, altLambda_2L_shift lamRoot L hodd,
      inv_pow, ← zpow_natCast, ← zpow_neg]
    rfl
  obtain ⟨_, u1, _⟩ := degen2LU_upd lamRoot A u L ξ l l₀
  obtain ⟨_, u1', _⟩ := degen2LU_upd lamRoot A u L ξ l (l₀ + 1)
  have hU0 : degen2LU lamRoot A u L ξ l l₀ = (ξ : ℂ) ^ (-(n₀ + L)) * A (n₀ + L) *
      τ ^ (-(3 * (2 * (n₀ + L) - (n₁ + 1)))) * u (n₁ + 1) (n₀ + L) := by
    rw [degen2LU, show l 0 - l 1 = n₁ + 1 by simp only [n₁]; ring,
      show l₀ - (L : ℤ) * l 1 = n₀ + L by simp only [n₀]; ring]
    exact degen2LOmega_odd lamRoot A u ξ (n₁ + 1) (n₀ + L) τ
      (by rw [show (n₀ + (L : ℤ)) + (n₁ + 1) = ((n₀ + n₁) + L) + 1 by ring,
          altLambda_add_one, altLambda_2L_shift lamRoot L hodd])
  have hU_0 : degen2LU lamRoot A u L ξ l (l₀ + 1) =
      (ξ : ℂ) ^ (-(n₀ + (L : ℤ) + 1)) * A (n₀ + (L : ℤ) + 1) *
        τ ^ (3 * (2 * (n₀ + (L : ℤ) + 1) - (n₁ + 1))) * u (n₁ + 1) (n₀ + (L : ℤ) + 1) := by
    rw [degen2LU, show l 0 - l 1 = n₁ + 1 by simp only [n₁]; ring,
      show l₀ + 1 - (L : ℤ) * l 1 = n₀ + (L : ℤ) + 1 by simp only [n₀]; ring]
    exact degen2LOmega_even lamRoot A u ξ (n₁ + 1) (n₀ + (L : ℤ) + 1) τ
      (by rw [show (n₀ + (L : ℤ) + 1) + (n₁ + 1) = ((n₀ + n₁) + L) + 2 * (1 : ℕ) by ring,
          altLambda_add_two_mul, altLambda_2L_shift lamRoot L hodd])
  have hU_2 := u1.trans (degen2LOmega_even lamRoot A u ξ n₁ n₀ τ rfl)
  have hU_02 : degen2LU lamRoot A u L ξ (Function.update l 1 (l 1 + 1)) (l₀ + 1) =
      (ξ : ℂ) ^ (-(n₀ + 1)) * A (n₀ + 1) * τ ^ (-(3 * (2 * (n₀ + 1) - n₁))) * u n₁ (n₀ + 1) := by
    refine u1'.trans ?_; rw [show l₀ + 1 - (L : ℤ) * l 1 - L = n₀ + 1 by simp only [n₀]; ring]
    exact degen2LOmega_odd lamRoot A u ξ n₁ (n₀ + 1) τ
      (by rw [show n₀ + 1 + n₁ = (n₀ + n₁) + 1 by ring, altLambda_add_one])
  have hακ : degen2LAlpha q a₁₀ α₂₀ L ξ 1 (l 1) * degen3LKappa K L ξ l₀ =
      (ξ : ℂ) ^ (-(L : ℤ) - 1) * q * K n₀ * α₂₀ := by
    simp only [degen2LAlpha, degen3LKappa_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show l₀ = n₀ + (L : ℤ) * (l 1 + 1) by simp only [n₀]; ring,
      quasi_periodic_zpow_C hq hK_step n₀ (l 1 + 1),
      show l 1 + 1 = 1 + l 1 by ring, zpow_add₀ hq, zpow_one, zpow_neg]; field_simp
  have hn₀_eq : l₀ - (L : ℤ) * l 1 - L = n₀ := rfl
  have hτ_eq : altLambda lamRoot (n₀ + (l 0 - l 1 - 1)) = τ := rfl
  rw [hn₀_eq, hτ_eq, hlam_s, hU0, hU_0, hU_2, hU_02, hακ, hA_step n₀]
  set E := 3 * (2 * n₀ - n₁); simp only [c₀]
  rw [show -(3 * (2 * (n₀ + (L : ℤ)) - (n₁ + 1))) = -E + -(6 * (L : ℤ)) + 3 by simp only [E]; ring,
    show 3 * (2 * (n₀ + (L : ℤ) + 1) - (n₁ + 1)) = E + 6 * (L : ℤ) + 3 by simp only [E]; ring,
    show -(3 * (2 * (n₀ + 1) - n₁)) = -E + -6 by simp only [E]; ring,
    show -(n₀ + (L : ℤ)) = -n₀ + -(L : ℤ) by ring,
    show -(n₀ + (L : ℤ) + 1) = -n₀ + -(L : ℤ) + -1 by ring,
    show -(n₀ + 1) = -n₀ + -1 by ring, show -(L : ℤ) - 1 = -(L : ℤ) + -1 by ring,
    show -(2 * (L : ℤ) + 1) = -(2 * (L : ℤ)) + -1 by ring,
    show 8 * (L : ℤ) - 8 = 8 * (L : ℤ) + -8 by ring]
  simp only [zpow_add₀ hξc, zpow_add₀ hτ, zpow_neg, zpow_one,
    zpow_natCast, zpow_eight_L, zpow_six_L, zpow_two_L, pow_two_L]
  field_simp [hA n₀, hA (n₀ + L), hK n₀, hu _ _]; ring

private lemma degen2L_tendsto_12 {q a₁₀ α₂₀ lamRoot : ℂ} {A K : ℤ → ℂ}
    {u : ℤ → ℤ → ℂ} {L : ℕ} (hL : 1 ≤ L) (hq : q ≠ 0) (hα₂₀ : α₂₀ ≠ 0)
    (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0) (hlam : lamRoot ≠ 0)
    (hodd : ¬ Even L → lamRoot = 1) (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₂₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (hu : ∀ m₁ m₀, u m₁ m₀ ≠ 0)
    (l : Fin 2 → ℤ) (l₀ : ℤ) :
    let m₁ := l 0 - l 1; let m₀ := l₀ - (L : ℤ) * l 1
    let τ := altLambda lamRoot (m₀ + m₁)
    Filter.Tendsto (degen2LRes12 q a₁₀ α₂₀ lamRoot A u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (-(τ ^ (-(2 * ((L : ℤ) - 1))) / (α₂₀ * degen3LK A K m₀)) * (u m₁ (m₀ - L) / u m₁ m₀) -
        (degen2LA1 q a₁₀ m₁ * u (m₁ + 1) m₀ -
          (-1 / degen3LK A K m₀) * τ ^ (6 * (L : ℤ) - 6) * u (m₁ - 1) (m₀ - L)) /
          (α₂₀ * u (m₁ + 1) m₀))) := by
  intro m₁ m₀ τ; have hL_pos : 1 ≤ 2 * L := by omega
  have hτ : τ ≠ 0 := altLambda_ne_zero hlam _
  let num₁₂ : ℂ := degen2LA1 q a₁₀ m₁ * u (m₁ + 1) m₀ -
    (-1 / degen3LK A K m₀) * τ ^ (6 * (L : ℤ) - 6) * u (m₁ - 1) (m₀ - L)
  let den₁₂ : ℂ := α₂₀ * u (m₁ + 1) m₀
  let c₁₂ : ℂ := degen2LA1 q a₁₀ m₁ * (-1 / (α₂₀ * degen3LK A K m₀)) * τ ^ (6 * (L : ℤ) - 6) *
    u (m₁ - 1) (m₀ - L)
  let c₁ : ℂ := (τ ^ L) ^ 6 * (degen3LK A K m₀)⁻¹ * degen2LA1 q a₁₀ m₁ * u (m₁ - 1) (m₀ - L)
  have hden₁₂ : den₁₂ ≠ 0 := mul_ne_zero hα₂₀ (hu _ _)
  have hden_ev1 : ∀ᶠ ξ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      τ ^ 6 * α₂₀ ^ 2 * u (m₁ + 1) m₀ + c₁ * (ξ : ℂ) ^ (2 * L) ≠ 0 := by
    have ht : Filter.Tendsto (fun ξ : ℝ ↦ τ ^ 6 * α₂₀ ^ 2 * u (m₁ + 1) m₀ + c₁ * (ξ : ℂ) ^ (2 * L))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (τ ^ 6 * α₂₀ ^ 2 * u (m₁ + 1) m₀)) := by
      simpa using Filter.Tendsto.add tendsto_const_nhds
        ((tendsto_complex_pow_zero hL_pos).const_mul c₁)
    exact ht.eventually_ne
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hτ) (pow_ne_zero 2 hα₂₀)) (hu _ _))
  refine (Filter.Tendsto.sub tendsto_const_nhds
    (tendsto_div_const_sub_mul_pow hL_pos num₁₂ den₁₂ c₁₂ hden₁₂)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hden_ev1] with ξ (hξ : 0 < ξ) hden_ne1
  simp only [degen2LRes12]; have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hξ)
  have hlam_s : altLambda (lamRoot ^ (2 * L + 1)) (l₀ + ∑ m, l m) = τ ^ (2 * L + 1) := by
    simp only [altLambda_pow_nat_base, degen2L_sum_shift lamRoot L hodd l l₀, τ, m₀, m₁]
  obtain ⟨u0, u1, u01⟩ := degen2LU_upd lamRoot A u L ξ l l₀
  have hU0 : degen2LU lamRoot A u L ξ l l₀ =
      (ξ : ℂ) ^ (-m₀) * A m₀ * τ ^ (3 * (2 * m₀ - m₁)) * u m₁ m₀ :=
    degen2LOmega_even lamRoot A u ξ m₁ m₀ τ rfl
  have hU1 := u0.trans (degen2LOmega_odd lamRoot A u ξ (m₁ + 1) m₀ τ
    (by rw [show m₀ + (m₁ + 1) = (m₀ + m₁) + 1 by ring, altLambda_add_one]))
  have hU2 := u1.trans (degen2LOmega_odd lamRoot A u ξ (m₁ - 1) (m₀ - L) τ
    (by rw [show (m₀ - (L : ℤ)) + (m₁ - 1) = ((m₀ + m₁) - L) - 1 by ring,
        altLambda_sub_one, altLambda_2L_sub_shift lamRoot L hodd]))
  have hU12 := u01.trans (degen2LOmega_even lamRoot A u ξ m₁ (m₀ - L) τ
    (by rw [show (m₀ - (L : ℤ)) + m₁ = (m₀ + m₁) - L by ring,
        altLambda_2L_sub_shift lamRoot L hodd]))
  have hα0 : degen2LAlpha q a₁₀ α₂₀ L ξ 0 (l 0) =
      q ^ (-l 1) * (ξ : ℂ) ^ L * degen2LA1 q a₁₀ m₁ := by
    simp only [degen2LAlpha, degen2LA1, Matrix.cons_val_zero]
    rw [show -l 0 = -l 1 + -m₁ by simp only [m₁]; ring, zpow_add₀ hq]; ring
  have hα1 : degen2LAlpha q a₁₀ α₂₀ L ξ 1 (l 1) = q ^ (-l 1) * α₂₀ := by
    simp only [degen2LAlpha, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hlam_s, hU0, hU1, hU2, hU12, hα0, hα1, degen_A_sub_L hq hα₂₀ hA hK hA_step hK_step m₀]
  set E := 3 * (2 * m₀ - m₁); simp only [num₁₂, den₁₂, c₁₂]
  rw [show -(3 * (2 * m₀ - (m₁ + 1))) = -E + 3 by simp only [E]; ring,
    show -(3 * (2 * (m₀ - L) - (m₁ - 1))) = -E + 6 * (L : ℤ) + -3 by simp only [E]; ring,
    show 3 * (2 * (m₀ - L) - m₁) = E + -(6 * (L : ℤ)) by simp only [E]; ring,
    show -(m₀ - (L : ℤ)) = -m₀ + (L : ℤ) by ring,
    show -(2 * ((L : ℤ) - 1)) = -(2 * (L : ℤ)) + 2 by ring,
    show 6 * (L : ℤ) - 6 = 6 * (L : ℤ) + -6 by ring]
  simp only [zpow_add₀ hξc, zpow_add₀ hτ, zpow_six_L, zpow_two_L, zpow_neg, zpow_natCast]
  change _ - _ / _ = _
  have hden_ne1' : τ ^ 6 * α₂₀ ^ 2 * u (m₁ + 1) m₀ +
      τ ^ (L * 6) * (degen3LK A K m₀)⁻¹ * degen2LA1 q a₁₀ m₁ *
        u (m₁ - 1) (m₀ - ↑L) * ↑ξ ^ (L * 2) ≠ 0 := by
    convert hden_ne1 using 1; dsimp only [c₁]; ring
  field_simp [hA m₀, hden_ne1']; ring

/-- Limit behavior as $\xi \to 0^+$ of all three scaled $(2, L)$-pair residuals ($L \ge 1$). -/
theorem degen2L_tendsto_limits {q a₁₀ α₂₀ lamRoot : ℂ} {A K : ℤ → ℂ}
    {u : ℤ → ℤ → ℂ} {L : ℕ} (hL : 1 ≤ L)
    (hq : q ≠ 0) (hα₂₀ : α₂₀ ≠ 0) (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0)
    (hlam : lamRoot ≠ 0) (hodd : ¬ Even L → lamRoot = 1)
    (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₂₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (hu : ∀ m₁ m₀, u m₁ m₀ ≠ 0) :
    let a₁ := degen2LA1 q a₁₀; let k := degen3LK A K
    (∀ (l : Fin 2 → ℤ) (l₀ : ℤ),
      let m₁ := l 0 - l 1; let m₀ := l₀ - (L : ℤ) * l 1
      Filter.Tendsto (degen2LRes01 q a₁₀ α₂₀ lamRoot A K u L l l₀)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (u (m₁ + 1) (m₀ + 1) / u m₁ m₀ +
          Lambda2 lamRoot L (m₀ + m₁) ^ 4 * (u m₁ (m₀ + 1) / u (m₁ + 1) m₀) +
          a₁ m₁ * k m₀ * Lambda2 lamRoot L (m₀ + m₁)))) ∧
    (∀ (l : Fin 2 → ℤ) (l₀ : ℤ),
      let n₁ := l 0 - l 1 - 1; let n₀ := l₀ - (L : ℤ) * l 1 - L
      Filter.Tendsto (degen2LRes02 q a₁₀ α₂₀ lamRoot A K u L l l₀)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (u (n₁ + 1) (n₀ + (L : ℤ) + 1) / u n₁ n₀ - 1))) ∧
    (∀ (l : Fin 2 → ℤ) (l₀ : ℤ),
      let m₁ := l 0 - l 1; let m₀ := l₀ - (L : ℤ) * l 1
      let τ := altLambda lamRoot (m₀ + m₁)
      Filter.Tendsto (degen2LRes12 q a₁₀ α₂₀ lamRoot A u L l l₀)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (-(τ ^ (-(2 * ((L : ℤ) - 1))) / (α₂₀ * k m₀)) * (u m₁ (m₀ - L) / u m₁ m₀) -
          (a₁ m₁ * u (m₁ + 1) m₀ -
            (-1 / k m₀) * τ ^ (6 * (L : ℤ) - 6) * u (m₁ - 1) (m₀ - L)) /
            (α₂₀ * u (m₁ + 1) m₀)))) :=
  ⟨degen2L_tendsto_01 hq hA hlam hodd hK_step hu,
   degen2L_tendsto_02 hL hq hα₂₀ hA hK hlam hodd hA_step hK_step hu,
   degen2L_tendsto_12 hL hq hα₂₀ hA hK hlam hodd hA_step hK_step hu⟩

/-- If the scaled $(2, L)$-pair residuals for $(0, 1)$ and $(0, 2)$ vanish in the limit
$\xi \to 0^+$, then the limiting field $u$ satisfies `OneLPairCond (L + 1)` with parameters
`degen2LA1`, `degen3LK`, and `lamRoot ^ (2 * (L - 1))` (matching `Lambda2`), and the scaled
$(1, 2)$ residual automatically vanishes in the limit $\xi \to 0^+$. -/
theorem degen2L_to_1L1 {q a₁₀ α₂₀ lamRoot : ℂ} {A K : ℤ → ℂ}
    {u : ℤ → ℤ → ℂ} {L : ℕ} (hL : 1 ≤ L)
    (hq : q ≠ 0) (hα₂₀ : α₂₀ ≠ 0) (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0)
    (hlam : lamRoot ≠ 0) (hodd : ¬ Even L → lamRoot = 1)
    (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₂₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (hu : ∀ m₁ m₀, u m₁ m₀ ≠ 0)
    (hlim01 : ∀ l l₀, Filter.Tendsto (degen2LRes01 q a₁₀ α₂₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hlim02 : ∀ l l₀, Filter.Tendsto (degen2LRes02 q a₁₀ α₂₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) :
    OneLPairCond (L + 1) u (degen2LA1 q a₁₀) (degen3LK A K)
        (lamRoot ^ (2 * ((L : ℤ) - 1))) ∧
      (∀ l l₀, Filter.Tendsto (degen2LRes12 q a₁₀ α₂₀ lamRoot A u L l l₀)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) := by
  obtain ⟨hl01, hl02, hl12⟩ := degen2L_tendsto_limits hL hq hα₂₀ hA hK hlam hodd hA_step hK_step hu
  have hper : ∀ l₁ l₀ : ℤ, u (l₁ + 1) (l₀ + (L + 1 : ℕ)) = u l₁ l₀ := by
    intro l₁ l₀
    have h0 := tendsto_nhds_unique (hl02 ![l₁ + 1, 0] (l₀ + L)) (hlim02 ![l₁ + 1, 0] (l₀ + L))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, mul_zero,
      add_sub_cancel_right, sub_eq_zero] at h0
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]; exact (div_eq_one_iff_eq (hu _ _)).mp h0
  have hPair : OneLPairCond (L + 1) u (degen2LA1 q a₁₀) (degen3LK A K)
      (lamRoot ^ (2 * ((L : ℤ) - 1))) := by
    rw [oneLPairCond_iff_C]; refine ⟨fun l₁ l₀ ↦ ?_, hper⟩
    have h0 := tendsto_nhds_unique (hl01 ![l₁, 0] l₀) (hlim01 ![l₁, 0] l₀)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, mul_zero, Lambda2] at h0 ⊢
    exact h0
  refine ⟨hPair, fun l l₀ ↦ ?_⟩
  set m₁ := l 0 - l 1; set m₀ := l₀ - (L : ℤ) * l 1
  set τ := altLambda lamRoot (m₀ + m₁); set Λ := Lambda2 lamRoot L (m₀ + m₁)
  have hτ : τ ≠ 0 := altLambda_ne_zero hlam _
  have hΛ_eq : Λ = τ ^ (2 * ((L : ℤ) - 1)) := by simp only [Λ, Lambda2, altLambda_zpow_base, τ]
  have hΛ : Λ ≠ 0 := hΛ_eq ▸ zpow_ne_zero _ hτ
  have hk0 : degen3LK A K m₀ ≠ 0 := by
    rw [degen3LK_apply]; exact div_ne_zero (mul_ne_zero (hA _) (hK _)) (hA _)
  have hp0 : u (m₁ - 1) (m₀ - L) = u m₁ (m₀ + 1) := by
    have hp := hper (m₁ - 1) (m₀ - L)
    rw [sub_add_cancel, show (m₀ - (L : ℤ)) + ((L + 1 : ℕ) : ℤ) = m₀ + 1 by push_cast; ring] at hp
    exact hp.symm
  have hp1 : u m₁ (m₀ - L) = u (m₁ + 1) (m₀ + 1) := by
    have hp := hper m₁ (m₀ - L)
    rw [show (m₀ - (L : ℤ)) + ((L + 1 : ℕ) : ℤ) = m₀ + 1 by push_cast; ring] at hp
    exact hp.symm
  have heq01 : u (m₁ + 1) (m₀ + 1) / u m₁ m₀ + Λ ^ 4 * (u m₁ (m₀ + 1) / u (m₁ + 1) m₀) +
      degen2LA1 q a₁₀ m₁ * degen3LK A K m₀ * Λ = 0 :=
    tendsto_nhds_unique (hl01 l l₀) (hlim01 l l₀)
  have hlim_val := hl12 l l₀; dsimp only at hlim_val
  suffices hzero : -(τ ^ (-(2 * ((L : ℤ) - 1))) / (α₂₀ * degen3LK A K m₀)) *
        (u m₁ (m₀ - L) / u m₁ m₀) -
      (degen2LA1 q a₁₀ m₁ * u (m₁ + 1) m₀ -
        (-1 / degen3LK A K m₀) * τ ^ (6 * (L : ℤ) - 6) * u (m₁ - 1) (m₀ - L)) /
        (α₂₀ * u (m₁ + 1) m₀) = 0 by
    simpa only [m₁, m₀, τ, hzero] using hlim_val
  rw [hp0, hp1, show τ ^ (-(2 * ((L : ℤ) - 1))) = Λ⁻¹ by rw [hΛ_eq, zpow_neg],
    show τ ^ (6 * (L : ℤ) - 6) = Λ ^ 3 by
      rw [hΛ_eq, show 6 * (L : ℤ) - 6 = (2 * ((L : ℤ) - 1)) * (3 : ℕ) by push_cast; ring,
        zpow_mul, zpow_natCast]]
  field_simp [hΛ, hk0, hα₂₀, hu _ _] at heq01 ⊢
  linear_combination -heq01

/-- Concrete non-vacuity witness over $\mathbb{C}$ ($L = 1$, $q = 1$, $\lambda_0 = 1$,
$A \equiv 1$, $K \equiv -1$, $a_{10} = 2$, $\alpha_{20} = 1$, $u \equiv 1$) satisfying all
hypotheses of `degen2L_tendsto_limits` and `degen2L_to_1L1`, with vanishing residual limits and
nonvanishing $(1, 2)$ mKdV denominator for all $\xi \in (0, 1/2)$. -/
theorem degen2L_to_1L1_nonvacuous :
    let L : ℕ := 1; let q : ℂ := 1; let a₁₀ : ℂ := 2; let α₂₀ : ℂ := 1; let lamRoot : ℂ := 1
    let A : ℤ → ℂ := fun _ ↦ 1; let K : ℤ → ℂ := fun _ ↦ -1; let u : ℤ → ℤ → ℂ := fun _ _ ↦ 1
    (∀ l l₀, Filter.Tendsto (degen2LRes01 q a₁₀ α₂₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) ∧
    (∀ l l₀, Filter.Tendsto (degen2LRes02 q a₁₀ α₂₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) ∧
    OneLPairCond 2 u (degen2LA1 q a₁₀) (degen3LK A K) (lamRoot ^ (2 * ((L : ℤ) - 1))) ∧
    (∀ l l₀, Filter.Tendsto (degen2LRes12 q a₁₀ α₂₀ lamRoot A u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) ∧
    (∀ (ξ : ℝ), 0 < ξ → ξ < 1 / 2 → ∀ (l : Fin 2 → ℤ) (l₀ : ℤ),
      degen2LAlpha q a₁₀ α₂₀ L ξ 1 (l 1) *
          degen2LU lamRoot A u L ξ (Function.update l 0 (l 0 + 1)) l₀ -
        degen2LAlpha q a₁₀ α₂₀ L ξ 0 (l 0) *
          degen2LU lamRoot A u L ξ (Function.update l 1 (l 1 + 1)) l₀ ≠ 0) := by
  intro L q a₁₀ α₂₀ lamRoot A K u
  obtain ⟨hl01, hl02, _⟩ := degen2L_tendsto_limits (q := q) (a₁₀ := a₁₀) (α₂₀ := α₂₀)
    (lamRoot := lamRoot) (A := A) (K := K) (u := u) (L := L) le_rfl one_ne_zero one_ne_zero
    (fun _ ↦ one_ne_zero) (fun _ ↦ by norm_num) one_ne_zero (fun _ ↦ rfl)
    (fun _ ↦ by dsimp [A, K, q, α₂₀]; norm_num) (fun _ ↦ by dsimp [K, q]; norm_num)
    (fun _ _ ↦ one_ne_zero)
  have hlim01 : ∀ l l₀, Filter.Tendsto (degen2LRes01 q a₁₀ α₂₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := fun l l₀ ↦ by
    have h := hl01 l l₀; dsimp only [u, degen2LA1, A, K, a₁₀, q, lamRoot, Lambda2] at h
    rw [degen3LK_apply] at h
    convert h using 2; simp only [one_zpow, altLambda_one]; norm_num
  have hlim02 : ∀ l l₀, Filter.Tendsto (degen2LRes02 q a₁₀ α₂₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := fun l l₀ ↦ by
    have h := hl02 l l₀; dsimp only [u] at h; convert h using 2; norm_num
  obtain ⟨hPair, hlim12⟩ := degen2L_to_1L1 le_rfl one_ne_zero one_ne_zero
    (fun _ ↦ one_ne_zero) (fun _ ↦ by norm_num) one_ne_zero (fun _ ↦ rfl)
    (fun _ ↦ by dsimp [A, K, q, α₂₀]; norm_num) (fun _ ↦ by dsimp [K, q]; norm_num)
    (fun _ _ ↦ one_ne_zero) hlim01 hlim02
  refine ⟨hlim01, hlim02, hPair, hlim12, fun ξ hξ0 hξ1 l l₀ ↦ ?_⟩
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hξ0)
  have h12 : (1 : ℂ) - 2 * (ξ : ℂ) ^ 2 ≠ 0 := by
    intro h; have hre := congr_arg Complex.re h; simp [sq] at hre; nlinarith
  simp only [degen2LAlpha, degen2LU, degen2LOmega, A, u, a₁₀, α₂₀, q, lamRoot, L, Nat.cast_one,
    altLambda_one, one_zpow, mul_one, one_mul, pow_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hpow : (ξ : ℂ) ^ (-(l₀ - (l 1 + 1))) = (ξ : ℂ) * (ξ : ℂ) ^ (-(l₀ - l 1)) := by
    rw [show -(l₀ - (l 1 + 1)) = 1 + -(l₀ - l 1) by ring, zpow_add₀ hξc, zpow_one]
  rw [hpow]; have hX : (ξ : ℂ) ^ (-(l₀ - l 1)) ≠ 0 := zpow_ne_zero _ hξc
  have hfac : (ξ : ℂ) ^ (-(l₀ - l 1)) -
      (ξ : ℂ) * 2 * ((ξ : ℂ) * (ξ : ℂ) ^ (-(l₀ - l 1))) =
      ((1 : ℂ) - 2 * (ξ : ℂ) ^ 2) * (ξ : ℂ) ^ (-(l₀ - l 1)) := by ring
  rw [hfac]; exact mul_ne_zero h12 hX

end Degeneration2LTo1L1

end

end Papers.arxiv_2312_16431
