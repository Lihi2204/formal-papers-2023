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
# Appendix B.4.1: Limit Degeneration of the $(3, L)$-Pair to the $(2, L+1)$-Pair

Formalization of Appendix B.4.1 (`\label{subsection:(3,L)(2,L)_reductions}`,
`\eqref{eqns:ABS_U_3L}`–`\eqref{eqn:ABS_u_cond_2L+1}`) of Nobutaka Nakazono, *"A higher-order
generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
$\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v3`.

## Main declarations

- `Lambda3`, `degen3LK`, `degen3LA`, `degen3LAlpha`, `degen3LKappa`, `degen3LOmega`, `degen3LU`,
  `degen3LRes12`, `degen3LRes01`, `degen3LRes02`, `degen3LRes03`, `degen3LRes13`, `degen3LRes23`,
  `degen3L_periodic`, `degen3L_param_relations`, `degen3L_tendsto_limits`, `degen3L_to_2L1`,
  `degen3L_to_2L1_nonvacuous`: limit degeneration as $\xi \to 0^+$ from the $(3, L)$-pair
  ($L \ge 1$) to the $(2, L+1)$-pair, together with a concrete $\mathbb{C}$-inhabitation witness.

## Source correspondence

- Appendix B.4.1 (`\label{subsection:(3,L)(2,L)_reductions}`,
  `\eqref{eqns:ABS_U_3L}`–`\eqref{eqn:ABS_u_cond_2L+1}`): `Lambda3`, `degen3LK`, `degen3LA`,
  `degen3LAlpha`, `degen3LKappa`, `degen3LOmega`, `degen3LU`, `degen3LRes12`, `degen3LRes01`,
  `degen3LRes02`, `degen3LRes03`, `degen3LRes13`, `degen3LRes23`, `degen3L_periodic`,
  `degen3L_param_relations`, `degen3L_tendsto_limits`, `degen3L_to_2L1`,
  `degen3L_to_2L1_nonvacuous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

noncomputable section

section Helpers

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
private lemma upd2_0 (a b c : ℤ) : Function.update ![a, b] 0 c = ![c, b] := by
  ext r; fin_cases r <;> simp
private lemma upd2_1 (a b c : ℤ) : Function.update ![a, b] 1 c = ![a, c] := by
  ext r; fin_cases r <;> simp
private lemma vec2_eq (v : Fin 2 → ℤ) : v = ![v 0, v 1] := by ext r; fin_cases r <;> rfl
private lemma vec3_0 (x y z : ℤ) : (![x, y, z] : Fin 3 → ℤ) 0 = x := rfl
private lemma vec3_1 (x y z : ℤ) : (![x, y, z] : Fin 3 → ℤ) 1 = y := rfl
private lemma vec3_2 (x y z : ℤ) : (![x, y, z] : Fin 3 → ℤ) 2 = z := rfl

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

private lemma altLambda_3L_shift (lamRoot : ℂ) (L : ℕ) (heven : Even L → lamRoot = 1) (s : ℤ) :
    altLambda lamRoot (s + L) = (altLambda lamRoot s)⁻¹ := by
  by_cases hL : Even L
  · simp [heven hL, altLambda_def]
  · have hpar : Even (s + (L : ℤ)) ↔ ¬ Even s := by simp [Int.even_add, Int.even_natCast, hL]
    by_cases hs : Even s <;> simp [altLambda_def, hpar, hs]

private lemma altLambda_3L_sub_shift (lamRoot : ℂ) (L : ℕ) (heven : Even L → lamRoot = 1)
    (s : ℤ) : altLambda lamRoot (s - L) = (altLambda lamRoot s)⁻¹ := by
  have h := altLambda_3L_shift lamRoot L heven (s - L); rw [sub_add_cancel] at h
  exact inv_eq_iff_eq_inv.mp h.symm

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

private lemma nlSystemEqs_iff_C (n : ℕ) (U : (Fin n → ℤ) → ℤ → ℂ)
    (α : Fin n → ℤ → ℂ) (κ : ℤ → ℂ) (lam₀ : ℂ) : NLSystemEqs n U α κ lam₀ ↔
      (∀ (l : Fin n → ℤ) (l₀ : ℤ) (i j : Fin n), i < j → altLambda lam₀ (l₀ + ∑ m, l m) ^ 2 *
          (U (Function.update (Function.update l i (l i + 1)) j (l j + 1)) l₀ / U l l₀) =
        (α i (l i) * U (Function.update l i (l i + 1)) l₀ -
          α j (l j) * U (Function.update l j (l j + 1)) l₀) /
        (α j (l j) * U (Function.update l i (l i + 1)) l₀ -
          α i (l i) * U (Function.update l j (l j + 1)) l₀)) ∧
      (∀ (l : Fin n → ℤ) (l₀ : ℤ) (k : Fin n), U (Function.update l k (l k + 1)) (l₀ + 1) / U l l₀ +
        altLambda lam₀ (l₀ + ∑ m, l m) ^ 4 * (U l (l₀ + 1) / U (Function.update l k (l k + 1)) l₀) +
        α k (l k) * κ l₀ * altLambda lam₀ (l₀ + ∑ m, l m) = 0) := Iff.rfl

private lemma nlPairCond_iff_C (n L : ℕ) (U : (Fin n → ℤ) → ℤ → ℂ)
    (α : Fin n → ℤ → ℂ) (κ : ℤ → ℂ) (lam₀ : ℂ) : NLPairCond n L U α κ lam₀ ↔
      NLSystemEqs n U α κ lam₀ ∧ ∀ l l₀, U (fun i ↦ l i + 1) (l₀ + L) = U l l₀ := Iff.rfl

private lemma oneLPairCond_iff_C (L : ℕ) (U : ℤ → ℤ → ℂ) (α₁ κ : ℤ → ℂ) (lam₀ : ℂ) :
    OneLPairCond L U α₁ κ lam₀ ↔
      (∀ l₁ l₀ : ℤ, U (l₁ + 1) (l₀ + 1) / U l₁ l₀ +
        altLambda lam₀ (l₀ + l₁) ^ 4 * (U l₁ (l₀ + 1) / U (l₁ + 1) l₀) +
        α₁ l₁ * κ l₀ * altLambda lam₀ (l₀ + l₁) = 0) ∧
      (∀ l₁ l₀ : ℤ, U (l₁ + 1) (l₀ + L) = U l₁ l₀) := Iff.rfl

end Helpers

section Degeneration3LTo2L1

/-- Rescaled alternating parameter $\Lambda(l) = \lambda(l)^{(2L - 3)/(2L)}$ in the
$(3, L) \to (2, L+1)$ degeneration, expressed via a $(2L)$-th root `lamRoot` of $\lambda_0$. -/
def Lambda3 (lamRoot : ℂ) (L : ℕ) (l : ℤ) : ℂ := altLambda (lamRoot ^ (2 * (L : ℤ) - 3)) l

/-- Rescaled coefficient $k(l) = A(l) K(l) / A(l + 1)$ in the limit degenerations. -/
def degen3LK (A K : ℤ → ℂ) (l : ℤ) : ℂ := A l * K l / A (l + 1)

/-- Definitional expansion of `degen3LK`. -/
theorem degen3LK_apply (A K : ℤ → ℂ) (l : ℤ) :
    degen3LK A K l = A l * K l / A (l + 1) := by rfl

/-- Rescaled coefficient sequences $a^{(1)}(l_1) = q^{-l_1} a_{10}$ and
$a^{(2)}(l_2) = q^{-l_2} a_{20}$ in the $(3, L) \to (2, L+1)$ degeneration. -/
def degen3LA (q a₁₀ a₂₀ : ℂ) : Fin 2 → ℤ → ℂ :=
  ![fun l₁ ↦ q ^ (-l₁) * a₁₀, fun l₂ ↦ q ^ (-l₂) * a₂₀]

/-- $\xi$-dependent spatial parameters $\alpha^{(1)}(l_1) = q^{-l_1} \xi^L a_{10}$,
$\alpha^{(2)}(l_2) = q^{-l_2} \xi^L a_{20}$, $\alpha^{(3)}(l_3) = q^{-l_3} \alpha_{30}$. -/
def degen3LAlpha (q a₁₀ a₂₀ α₃₀ : ℂ) (L : ℕ) (ξ : ℝ) : Fin 3 → ℤ → ℂ :=
  ![fun l₁ ↦ q ^ (-l₁) * (ξ : ℂ) ^ L * a₁₀, fun l₂ ↦ q ^ (-l₂) * (ξ : ℂ) ^ L * a₂₀,
    fun l₃ ↦ q ^ (-l₃) * α₃₀]

/-- $\xi$-dependent auxiliary parameter $\kappa(l_0) = \xi^{-L-1} K(l_0)$. -/
def degen3LKappa (K : ℤ → ℂ) (L : ℕ) (ξ : ℝ) (l₀ : ℤ) : ℂ := (ξ : ℂ) ^ (-(L : ℤ) - 1) * K l₀

/-- Definitional expansion of `degen3LKappa`. -/
theorem degen3LKappa_apply (K : ℤ → ℂ) (L : ℕ) (ξ : ℝ) (l₀ : ℤ) :
    degen3LKappa K L ξ l₀ = (ξ : ℂ) ^ (-(L : ℤ) - 1) * K l₀ := by rfl

/-- Reduced-variable ansatz
$\omega(l_1, l_2, l_0) = \xi^{-l_0} A(l_0) \lambda(l_0 + l_1 + l_2)^{3(2l_0 - l_1 - l_2)/(2L)}
u(l_1, l_2, l_0)$ for the $(3, L) \to (2, L+1)$ degeneration. -/
def degen3LOmega (lamRoot : ℂ) (A : ℤ → ℂ) (u : (Fin 2 → ℤ) → ℤ → ℂ) (ξ : ℝ)
    (l₁ l₂ l₀ : ℤ) : ℂ :=
  (ξ : ℂ) ^ (-l₀) * A l₀ * altLambda lamRoot (l₀ + l₁ + l₂) ^ (3 * (2 * l₀ - l₁ - l₂)) *
    u ![l₁, l₂] l₀

/-- Three-variable $(3, L)$-pair ansatz
$U(l_1, l_2, l_3, l_0) = \omega(l_1 - l_3, l_2 - l_3, l_0 - L l_3)$. -/
def degen3LU (lamRoot : ℂ) (A : ℤ → ℂ) (u : (Fin 2 → ℤ) → ℤ → ℂ) (L : ℕ) (ξ : ℝ)
    (l : Fin 3 → ℤ) (l₀ : ℤ) : ℂ :=
  degen3LOmega lamRoot A u ξ (l 0 - l 2) (l 1 - l 2) (l₀ - (L : ℤ) * l 2)

/-- Residual of the $(1, 2)$ lattice mKdV equation for the $(3, L) \to (2, L+1)$ ansatz. -/
def degen3LRes12 (q a₁₀ a₂₀ α₃₀ lamRoot : ℂ) (A : ℤ → ℂ) (u : (Fin 2 → ℤ) → ℤ → ℂ)
    (L : ℕ) (l : Fin 3 → ℤ) (l₀ : ℤ) (ξ : ℝ) : ℂ :=
  let U := degen3LU lamRoot A u L ξ; let α := degen3LAlpha q a₁₀ a₂₀ α₃₀ L ξ
  altLambda (lamRoot ^ (2 * L)) (l₀ + ∑ m, l m) ^ 2 *
      (U (Function.update (Function.update l 0 (l 0 + 1)) 1 (l 1 + 1)) l₀ / U l l₀) -
    (α 0 (l 0) * U (Function.update l 0 (l 0 + 1)) l₀ -
      α 1 (l 1) * U (Function.update l 1 (l 1 + 1)) l₀) /
    (α 1 (l 1) * U (Function.update l 0 (l 0 + 1)) l₀ -
      α 0 (l 0) * U (Function.update l 1 (l 1 + 1)) l₀)

/-- Scaled residual of the $(0, 1)$ Boll $D_4$ equation for the $(3, L) \to (2, L+1)$ ansatz. -/
def degen3LRes01 (q a₁₀ a₂₀ α₃₀ lamRoot : ℂ) (A K : ℤ → ℂ) (u : (Fin 2 → ℤ) → ℤ → ℂ)
    (L : ℕ) (l : Fin 3 → ℤ) (l₀ : ℤ) (ξ : ℝ) : ℂ :=
  let m₁ := l 0 - l 2; let m₂ := l 1 - l 2; let m₀ := l₀ - (L : ℤ) * l 2
  let U := degen3LU lamRoot A u L ξ; let α := degen3LAlpha q a₁₀ a₂₀ α₃₀ L ξ
  let κ := degen3LKappa K L ξ; let lam₀ := lamRoot ^ (2 * L)
  (ξ : ℂ) * (A m₀ / A (m₀ + 1)) * altLambda lamRoot (m₀ + m₁ + m₂) ^ (-3 : ℤ) *
    (U (Function.update l 0 (l 0 + 1)) (l₀ + 1) / U l l₀ +
      altLambda lam₀ (l₀ + ∑ m, l m) ^ 4 * (U l (l₀ + 1) / U (Function.update l 0 (l 0 + 1)) l₀) +
      α 0 (l 0) * κ l₀ * altLambda lam₀ (l₀ + ∑ m, l m))

/-- Scaled residual of the $(0, 2)$ Boll $D_4$ equation for the $(3, L) \to (2, L+1)$ ansatz. -/
def degen3LRes02 (q a₁₀ a₂₀ α₃₀ lamRoot : ℂ) (A K : ℤ → ℂ) (u : (Fin 2 → ℤ) → ℤ → ℂ)
    (L : ℕ) (l : Fin 3 → ℤ) (l₀ : ℤ) (ξ : ℝ) : ℂ :=
  let m₁ := l 0 - l 2; let m₂ := l 1 - l 2; let m₀ := l₀ - (L : ℤ) * l 2
  let U := degen3LU lamRoot A u L ξ; let α := degen3LAlpha q a₁₀ a₂₀ α₃₀ L ξ
  let κ := degen3LKappa K L ξ; let lam₀ := lamRoot ^ (2 * L)
  (ξ : ℂ) * (A m₀ / A (m₀ + 1)) * altLambda lamRoot (m₀ + m₁ + m₂) ^ (-3 : ℤ) *
    (U (Function.update l 1 (l 1 + 1)) (l₀ + 1) / U l l₀ +
      altLambda lam₀ (l₀ + ∑ m, l m) ^ 4 * (U l (l₀ + 1) / U (Function.update l 1 (l 1 + 1)) l₀) +
      α 1 (l 1) * κ l₀ * altLambda lam₀ (l₀ + ∑ m, l m))

/-- Scaled residual of the $(0, 3)$ Boll $D_4$ equation for the $(3, L) \to (2, L+1)$ ansatz. -/
def degen3LRes03 (q a₁₀ a₂₀ α₃₀ lamRoot : ℂ) (A K : ℤ → ℂ) (u : (Fin 2 → ℤ) → ℤ → ℂ)
    (L : ℕ) (l : Fin 3 → ℤ) (l₀ : ℤ) (ξ : ℝ) : ℂ :=
  let n₁ := l 0 - l 2 - 1; let n₂ := l 1 - l 2 - 1; let n₀ := l₀ - (L : ℤ) * l 2 - L
  let U := degen3LU lamRoot A u L ξ; let α := degen3LAlpha q a₁₀ a₂₀ α₃₀ L ξ
  let κ := degen3LKappa K L ξ; let lam₀ := lamRoot ^ (2 * L);
  -((ξ : ℂ) ^ (L + 1) / (q * K n₀ * α₃₀ * altLambda lamRoot (n₀ + n₁ + n₂) ^ (-2 * (L : ℤ)))) *
    (U (Function.update l 2 (l 2 + 1)) (l₀ + 1) / U l l₀ +
      altLambda lam₀ (l₀ + ∑ m, l m) ^ 4 * (U l (l₀ + 1) / U (Function.update l 2 (l 2 + 1)) l₀) +
      α 2 (l 2) * κ l₀ * altLambda lam₀ (l₀ + ∑ m, l m))

/-- Scaled residual of the $(1, 3)$ lattice mKdV equation for the $(3, L) \to (2, L+1)$ ansatz. -/
def degen3LRes13 (q a₁₀ a₂₀ α₃₀ lamRoot : ℂ) (A : ℤ → ℂ) (u : (Fin 2 → ℤ) → ℤ → ℂ)
    (L : ℕ) (l : Fin 3 → ℤ) (l₀ : ℤ) (ξ : ℝ) : ℂ :=
  let U := degen3LU lamRoot A u L ξ; let α := degen3LAlpha q a₁₀ a₂₀ α₃₀ L ξ
  (ξ : ℂ) ^ (-(L : ℤ)) * (altLambda (lamRoot ^ (2 * L)) (l₀ + ∑ m, l m) ^ 2 *
      (U (Function.update (Function.update l 0 (l 0 + 1)) 2 (l 2 + 1)) l₀ / U l l₀) -
    (α 0 (l 0) * U (Function.update l 0 (l 0 + 1)) l₀ -
      α 2 (l 2) * U (Function.update l 2 (l 2 + 1)) l₀) /
    (α 2 (l 2) * U (Function.update l 0 (l 0 + 1)) l₀ -
      α 0 (l 0) * U (Function.update l 2 (l 2 + 1)) l₀))

/-- Scaled residual of the $(2, 3)$ lattice mKdV equation for the $(3, L) \to (2, L+1)$ ansatz. -/
def degen3LRes23 (q a₁₀ a₂₀ α₃₀ lamRoot : ℂ) (A : ℤ → ℂ) (u : (Fin 2 → ℤ) → ℤ → ℂ)
    (L : ℕ) (l : Fin 3 → ℤ) (l₀ : ℤ) (ξ : ℝ) : ℂ :=
  let U := degen3LU lamRoot A u L ξ; let α := degen3LAlpha q a₁₀ a₂₀ α₃₀ L ξ
  (ξ : ℂ) ^ (-(L : ℤ)) * (altLambda (lamRoot ^ (2 * L)) (l₀ + ∑ m, l m) ^ 2 *
      (U (Function.update (Function.update l 1 (l 1 + 1)) 2 (l 2 + 1)) l₀ / U l l₀) -
    (α 1 (l 1) * U (Function.update l 1 (l 1 + 1)) l₀ -
      α 2 (l 2) * U (Function.update l 2 (l 2 + 1)) l₀) /
    (α 2 (l 2) * U (Function.update l 1 (l 1 + 1)) l₀ -
      α 1 (l 1) * U (Function.update l 2 (l 2 + 1)) l₀))

/-- The ansatz `degen3LU` satisfies the $(3, L)$-periodicity condition
$U(l_1 + 1, l_2 + 1, l_3 + 1, l_0 + L) = U(l_1, l_2, l_3, l_0)$ identically. -/
theorem degen3L_periodic (lamRoot : ℂ) (A : ℤ → ℂ) (u : (Fin 2 → ℤ) → ℤ → ℂ) (L : ℕ) (ξ : ℝ)
    (l : Fin 3 → ℤ) (l₀ : ℤ) :
    degen3LU lamRoot A u L ξ (fun i ↦ l i + 1) (l₀ + L) = degen3LU lamRoot A u L ξ l l₀ := by
  simp only [degen3LU]; congr 1 <;> ring

private lemma degen_k_step {q α₀ : ℂ} {A K : ℤ → ℂ} {L : ℕ}
    (hq : q ≠ 0) (hα₀ : α₀ ≠ 0) (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0)
    (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (l₀ : ℤ) :
    degen3LK A K (l₀ + (L : ℤ) + 1) / degen3LK A K l₀ = q := by
  simp only [degen3LK]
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
  simp only [degen3LK]; rw [h1, hK_rel]; field_simp [hA m₀, hK m₀]

/-- Quasi-periodicity relations $a^{(1)}(l_1)/a^{(1)}(l_1+1) = a^{(2)}(l_2)/a^{(2)}(l_2+1) =
k(l_0 + L + 1)/k(l_0) = q$ and $\Lambda(l + 1) = \Lambda(l)^{-1}$ for the $(2, L+1)$-pair. -/
theorem degen3L_param_relations {q a₁₀ a₂₀ α₃₀ lamRoot : ℂ} {A K : ℤ → ℂ} {L : ℕ}
    (hq : q ≠ 0) (ha₁₀ : a₁₀ ≠ 0) (ha₂₀ : a₂₀ ≠ 0) (hα₃₀ : α₃₀ ≠ 0)
    (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0)
    (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₃₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (l₁ l₂ l₀ l : ℤ) :
    degen3LA q a₁₀ a₂₀ 0 l₁ / degen3LA q a₁₀ a₂₀ 0 (l₁ + 1) = q ∧
    degen3LA q a₁₀ a₂₀ 1 l₂ / degen3LA q a₁₀ a₂₀ 1 (l₂ + 1) = q ∧
    degen3LK A K (l₀ + (L : ℤ) + 1) / degen3LK A K l₀ = q ∧
    Lambda3 lamRoot L (l + 1) = (Lambda3 lamRoot L l)⁻¹ := by
  refine ⟨?_, ?_, degen_k_step hq hα₃₀ hA hK hA_step hK_step l₀, altLambda_add_one _ l⟩
  · simp only [degen3LA, Matrix.cons_val_zero, zpow_add₀ hq, zpow_neg, zpow_one]; field_simp
  · simp only [degen3LA, Matrix.cons_val_one, Matrix.cons_val_zero, zpow_add₀ hq,
      zpow_neg, zpow_one]; field_simp

private lemma degen3L_sum_shift (lamRoot : ℂ) (L : ℕ) (heven : Even L → lamRoot = 1)
    (l : Fin 3 → ℤ) (l₀ : ℤ) : altLambda lamRoot (l₀ + ∑ m : Fin 3, l m) =
      altLambda lamRoot ((l₀ - (L : ℤ) * l 2) + (l 0 - l 2) + (l 1 - l 2)) := by
  rw [show l₀ + ∑ m : Fin 3, l m = ((l₀ - (L : ℤ) * l 2) + (l 0 - l 2) + (l 1 - l 2)) +
    ((L : ℤ) + 3) * l 2 by simp only [Fin.sum_univ_three]; ring]
  set s := (l₀ - (L : ℤ) * l 2) + (l 0 - l 2) + (l 1 - l 2)
  induction l 2 using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show s + ((L : ℤ) + 3) * ((i : ℤ) + 1) =
      ((s + ((L : ℤ) + 3) * (i : ℤ)) + L) + 1 + 2 * (1 : ℕ) by ring,
      altLambda_add_two_mul, altLambda_add_one, altLambda_3L_shift lamRoot L heven, inv_inv, ih]
  | pred i ih =>
    rw [show s + ((L : ℤ) + 3) * (-(i : ℤ) - 1) = s + ((L : ℤ) + 3) * (-(i : ℤ)) - L - 1 -
        2 * (1 : ℕ) by ring, altLambda_sub_two_mul, altLambda_sub_one,
      altLambda_3L_sub_shift lamRoot L heven, inv_inv, ih]

private lemma degen3LOmega_even (lamRoot : ℂ) (A : ℤ → ℂ) (u : (Fin 2 → ℤ) → ℤ → ℂ)
    (ξ : ℝ) (l₁ l₂ l₀ : ℤ) (τ : ℂ) (hτ : altLambda lamRoot (l₀ + l₁ + l₂) = τ) :
    degen3LOmega lamRoot A u ξ l₁ l₂ l₀ =
      (ξ : ℂ) ^ (-l₀) * A l₀ * τ ^ (3 * (2 * l₀ - l₁ - l₂)) * u ![l₁, l₂] l₀ := by
  simp only [degen3LOmega, hτ]

private lemma degen3LOmega_odd (lamRoot : ℂ) (A : ℤ → ℂ) (u : (Fin 2 → ℤ) → ℤ → ℂ)
    (ξ : ℝ) (l₁ l₂ l₀ : ℤ) (τ : ℂ) (hτ : altLambda lamRoot (l₀ + l₁ + l₂) = τ⁻¹) :
    degen3LOmega lamRoot A u ξ l₁ l₂ l₀ =
      (ξ : ℂ) ^ (-l₀) * A l₀ * τ ^ (-(3 * (2 * l₀ - l₁ - l₂))) * u ![l₁, l₂] l₀ := by
  simp only [degen3LOmega, hτ, inv_zpow, zpow_neg]

private lemma degen3LU_upd (lamRoot : ℂ) (A : ℤ → ℂ) (u : (Fin 2 → ℤ) → ℤ → ℂ) (L : ℕ)
    (ξ : ℝ) (l : Fin 3 → ℤ) (l₀ : ℤ) :
    (degen3LU lamRoot A u L ξ (Function.update l 0 (l 0 + 1)) l₀ =
      degen3LOmega lamRoot A u ξ ((l 0 - l 2) + 1) (l 1 - l 2) (l₀ - (L : ℤ) * l 2)) ∧
    (degen3LU lamRoot A u L ξ (Function.update l 1 (l 1 + 1)) l₀ =
      degen3LOmega lamRoot A u ξ (l 0 - l 2) ((l 1 - l 2) + 1) (l₀ - (L : ℤ) * l 2)) ∧
    (degen3LU lamRoot A u L ξ (Function.update l 2 (l 2 + 1)) l₀ =
      degen3LOmega lamRoot A u ξ ((l 0 - l 2) - 1) ((l 1 - l 2) - 1) ((l₀ - (L : ℤ) * l 2) - L)) ∧
    (degen3LU lamRoot A u L ξ (Function.update (Function.update l 0 (l 0 + 1)) 1 (l 1 + 1)) l₀ =
      degen3LOmega lamRoot A u ξ ((l 0 - l 2) + 1) ((l 1 - l 2) + 1) (l₀ - (L : ℤ) * l 2)) ∧
    (degen3LU lamRoot A u L ξ (Function.update (Function.update l 0 (l 0 + 1)) 2 (l 2 + 1)) l₀ =
      degen3LOmega lamRoot A u ξ (l 0 - l 2) ((l 1 - l 2) - 1) ((l₀ - (L : ℤ) * l 2) - L)) ∧
    (degen3LU lamRoot A u L ξ (Function.update (Function.update l 1 (l 1 + 1)) 2 (l 2 + 1)) l₀ =
      degen3LOmega lamRoot A u ξ ((l 0 - l 2) - 1) (l 1 - l 2) ((l₀ - (L : ℤ) * l 2) - L)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [degen3LU, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)];
     congr 1 <;> ring)

private lemma degen3L_alpha_castSucc (q a₁₀ a₂₀ α₃₀ : ℂ) (L : ℕ) (hq : q ≠ 0) (ξ : ℝ)
    (l : Fin 3 → ℤ) (j : Fin 2) : degen3LAlpha q a₁₀ a₂₀ α₃₀ L ξ j.castSucc (l j.castSucc) =
      q ^ (-l 2) * (ξ : ℂ) ^ L * degen3LA q a₁₀ a₂₀ j (l j.castSucc - l 2) := by
  fin_cases j
  · simp only [Fin.zero_eta, Fin.castSucc_zero, degen3LAlpha, degen3LA, Matrix.cons_val_zero]
    rw [show -l 0 = -l 2 + -(l 0 - l 2) by ring, zpow_add₀ hq]; ring
  · simp only [Fin.mk_one, Fin.castSucc_one, degen3LAlpha, degen3LA, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [show -l 1 = -l 2 + -(l 1 - l 2) by ring, zpow_add₀ hq]; ring

private lemma degen3L_ak_prod {q a₁₀ a₂₀ α₃₀ : ℂ} {K : ℤ → ℂ} {L : ℕ} (hq : q ≠ 0)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) {ξ : ℝ} (hξc : (ξ : ℂ) ≠ 0)
    (l : Fin 3 → ℤ) (l₀ : ℤ) (j : Fin 2) :
    degen3LAlpha q a₁₀ a₂₀ α₃₀ L ξ j.castSucc (l j.castSucc) * degen3LKappa K L ξ l₀ =
      (ξ : ℂ)⁻¹ * degen3LA q a₁₀ a₂₀ j (l j.castSucc - l 2) * K (l₀ - (L : ℤ) * l 2) := by
  have hK0 : K l₀ = q ^ (l 2) * K (l₀ - (L : ℤ) * l 2) := by
    conv_lhs => rw [show l₀ = (l₀ - (L : ℤ) * l 2) + (L : ℤ) * l 2 by ring]
    exact quasi_periodic_zpow_C hq hK_step (l₀ - (L : ℤ) * l 2) (l 2)
  rw [degen3L_alpha_castSucc q a₁₀ a₂₀ α₃₀ L hq ξ l j]
  simp only [degen3LKappa, hK0, show -(L : ℤ) - 1 = -1 + -(L : ℤ) by ring, zpow_add₀ hξc,
    zpow_neg, zpow_one, zpow_natCast]
  field_simp

private lemma degen3L_lambda_split {lamRoot : ℂ} {L : ℕ} (hlam : lamRoot ≠ 0) (s : ℤ) :
    Lambda3 lamRoot L s = altLambda lamRoot s ^ (2 * L) * (altLambda lamRoot s ^ (3 : ℕ))⁻¹ := by
  have hτ : altLambda lamRoot s ≠ 0 := altLambda_ne_zero hlam s
  simp only [Lambda3, altLambda_zpow_base]
  rw [zpow_sub₀ hτ, show (2 * (L : ℤ)) = ((2 * L : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, zpow_ofNat, div_eq_mul_inv]

private lemma degen3L_tendsto_0k {q a₁₀ a₂₀ α₃₀ lamRoot : ℂ} {A K : ℤ → ℂ}
    {u : (Fin 2 → ℤ) → ℤ → ℂ} {L : ℕ} (hq : q ≠ 0) (hA : ∀ m, A m ≠ 0) (hlam : lamRoot ≠ 0)
    (heven : Even L → lamRoot = 1) (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l)
    (hu : ∀ m l₀, u m l₀ ≠ 0) (j : Fin 2) (l : Fin 3 → ℤ) (l₀ : ℤ) :
    let m₁ := l 0 - l 2; let m₂ := l 1 - l 2; let m₀ := l₀ - (L : ℤ) * l 2
    let m_j := ![m₁, m₂] j; let m' := Function.update ![m₁, m₂] j (m_j + 1)
    let U := degen3LU lamRoot A u L; let α := degen3LAlpha q a₁₀ a₂₀ α₃₀ L
    let κ := degen3LKappa K L; let lam₀ := lamRoot ^ (2 * L)
    Filter.Tendsto
      (fun ξ : ℝ ↦ (ξ : ℂ) * (A m₀ / A (m₀ + 1)) * altLambda lamRoot (m₀ + m₁ + m₂) ^ (-3 : ℤ) *
        (U ξ (Function.update l j.castSucc (l j.castSucc + 1)) (l₀ + 1) / U ξ l l₀ +
          altLambda lam₀ (l₀ + ∑ m, l m) ^ 4 *
            (U ξ l (l₀ + 1) / U ξ (Function.update l j.castSucc (l j.castSucc + 1)) l₀) +
          α ξ j.castSucc (l j.castSucc) * κ ξ l₀ * altLambda lam₀ (l₀ + ∑ m, l m)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (u m' (m₀ + 1) / u ![m₁, m₂] m₀ +
        Lambda3 lamRoot L (m₀ + m₁ + m₂) ^ 4 * (u ![m₁, m₂] (m₀ + 1) / u m' m₀) +
        degen3LA q a₁₀ a₂₀ j m_j * degen3LK A K m₀ * Lambda3 lamRoot L (m₀ + m₁ + m₂))) := by
  intro m₁ m₂ m₀ m_j m' U α κ lam₀
  apply tendsto_congr_pos (g := fun _ ↦ _) _ tendsto_const_nhds
  intro ξ hξ; have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hξ)
  set τ := altLambda lamRoot (m₀ + m₁ + m₂); have hτ : τ ≠ 0 := altLambda_ne_zero hlam _
  have hlam_s : altLambda lam₀ (l₀ + ∑ m, l m) = τ ^ (2 * L) := by
    simp only [lam₀, altLambda_pow_nat_base, degen3L_sum_shift lamRoot L heven l l₀, τ, m₀, m₁, m₂]
  have hU0 : U ξ l l₀ = (ξ : ℂ) ^ (-m₀) * A m₀ * τ ^ (3 * (2 * m₀ - m₁ - m₂)) * u ![m₁, m₂] m₀ :=
    degen3LOmega_even lamRoot A u ξ m₁ m₂ m₀ τ rfl
  have hU_0 : U ξ l (l₀ + 1) = (ξ : ℂ) ^ (-(m₀ + 1)) * A (m₀ + 1) *
      τ ^ (-(3 * (2 * (m₀ + 1) - m₁ - m₂))) * u ![m₁, m₂] (m₀ + 1) := by
    simpa only [U, degen3LU, show l₀ + 1 - (L : ℤ) * l 2 = m₀ + 1 by simp only [m₀]; ring] using
      degen3LOmega_odd lamRoot A u ξ m₁ m₂ (m₀ + 1) τ
        (by rw [show (m₀ + 1) + m₁ + m₂ = (m₀ + m₁ + m₂) + 1 by ring, altLambda_add_one])
  obtain ⟨u0, u1, _, _, _, _⟩ := degen3LU_upd lamRoot A u L ξ l l₀
  obtain ⟨u0', u1', _, _, _, _⟩ := degen3LU_upd lamRoot A u L ξ l (l₀ + 1)
  have hU_j : U ξ (Function.update l j.castSucc (l j.castSucc + 1)) l₀ =
      (ξ : ℂ) ^ (-m₀) * A m₀ * τ ^ (-(3 * (2 * m₀ - m₁ - m₂ - 1))) * u m' m₀ := by
    fin_cases j
    · rw [show m' = ![m₁ + 1, m₂] by simp [m', m_j, upd2_0]]
      exact u0.trans ((degen3LOmega_odd lamRoot A u ξ (m₁ + 1) m₂ m₀ τ
        (by rw [show m₀ + (m₁ + 1) + m₂ = (m₀ + m₁ + m₂) + 1 by ring, altLambda_add_one])).trans
        (by congr 3; ring))
    · rw [show m' = ![m₁, m₂ + 1] by simp [m', m_j, upd2_1]]
      exact u1.trans ((degen3LOmega_odd lamRoot A u ξ m₁ (m₂ + 1) m₀ τ
        (by rw [show m₀ + m₁ + (m₂ + 1) = (m₀ + m₁ + m₂) + 1 by ring, altLambda_add_one])).trans
        (by congr 3; ring))
  have hU_0j : U ξ (Function.update l j.castSucc (l j.castSucc + 1)) (l₀ + 1) =
      (ξ : ℂ) ^ (-(m₀ + 1)) * A (m₀ + 1) * τ ^ (3 * (2 * (m₀ + 1) - m₁ - m₂ - 1)) *
        u m' (m₀ + 1) := by
    fin_cases j
    · rw [show m' = ![m₁ + 1, m₂] by simp [m', m_j, upd2_0]]; refine u0'.trans ?_
      rw [show l₀ + 1 - (L : ℤ) * l 2 = m₀ + 1 by simp only [m₀]; ring]
      exact (degen3LOmega_even lamRoot A u ξ (m₁ + 1) m₂ (m₀ + 1) τ
        (by rw [show (m₀ + 1) + (m₁ + 1) + m₂ = (m₀ + m₁ + m₂) + 2 by ring,
          altLambda_add_two])).trans (by congr 3; ring)
    · rw [show m' = ![m₁, m₂ + 1] by simp [m', m_j, upd2_1]]; refine u1'.trans ?_
      rw [show l₀ + 1 - (L : ℤ) * l 2 = m₀ + 1 by simp only [m₀]; ring]
      exact (degen3LOmega_even lamRoot A u ξ m₁ (m₂ + 1) (m₀ + 1) τ
        (by rw [show (m₀ + 1) + m₁ + (m₂ + 1) = (m₀ + m₁ + m₂) + 2 by ring,
          altLambda_add_two])).trans (by congr 3; ring)
  have hακ := degen3L_ak_prod (a₁₀ := a₁₀) (a₂₀ := a₂₀) (α₃₀ := α₃₀) hq hK_step hξc l l₀ j
  have hτ_eq : altLambda lamRoot (m₀ + m₁ + m₂) = τ := rfl
  have hm₀ : l₀ - (L : ℤ) * l 2 = m₀ := rfl
  have hmj : l j.castSucc - l 2 = m_j := by fin_cases j <;> rfl
  rw [hlam_s, degen3L_lambda_split hlam, hτ_eq, hU0, hU_0, hU_j, hU_0j, hακ, hm₀, hmj]
  simp only [degen3LK]; set E := 3 * (2 * m₀ - m₁ - m₂)
  rw [show -(3 * (2 * (m₀ + 1) - m₁ - m₂)) = -E - 6 by simp only [E]; ring,
    show -(3 * (2 * m₀ - m₁ - m₂ - 1)) = -E + 3 by simp only [E]; ring,
    show 3 * (2 * (m₀ + 1) - m₁ - m₂ - 1) = E + 3 by simp only [E]; ring,
    show -(m₀ + 1) = -m₀ + -1 by ring]
  simp only [zpow_add₀ hξc, zpow_sub₀ hτ, zpow_add₀ hτ, zpow_neg, pow_two_L]
  field_simp [hA (m₀ + 1), hA m₀, hξc, hτ, hu _ _]

private lemma degen3L_tendsto_03 {q a₁₀ a₂₀ α₃₀ lamRoot : ℂ} {A K : ℤ → ℂ}
    {u : (Fin 2 → ℤ) → ℤ → ℂ} {L : ℕ} (hL : 1 ≤ L) (hq : q ≠ 0) (hα₃₀ : α₃₀ ≠ 0)
    (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0) (hlam : lamRoot ≠ 0)
    (heven : Even L → lamRoot = 1) (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₃₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (hu : ∀ m l₀, u m l₀ ≠ 0)
    (l : Fin 3 → ℤ) (l₀ : ℤ) :
    let n₁ := l 0 - l 2 - 1; let n₂ := l 1 - l 2 - 1; let n₀ := l₀ - (L : ℤ) * l 2 - L
    Filter.Tendsto (degen3LRes03 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (u ![n₁ + 1, n₂ + 1] (n₀ + (L : ℤ) + 1) / u ![n₁, n₂] n₀ - 1)) := by
  intro n₁ n₂ n₀; have hL_pos : 1 ≤ 2 * L := by omega
  set τ := altLambda lamRoot (n₀ + n₁ + n₂)
  let c₀ : ℂ :=
    -(A (n₀ + 1) / (q * K n₀ * α₃₀ * A (n₀ + L)) * τ ^ (8 * (L : ℤ) - 12) *
      (u ![n₁, n₂] (n₀ + 1) / u ![n₁ + 1, n₂ + 1] (n₀ + L)))
  apply tendsto_congr_pos
    (g := fun ξ : ℝ ↦
      (u ![n₁ + 1, n₂ + 1] (n₀ + (L : ℤ) + 1) / u ![n₁, n₂] n₀ - 1) + c₀ * (ξ : ℂ) ^ (2 * L))
    _ (tendsto_const_add_mul_pow hL_pos _ c₀)
  intro ξ hξ; dsimp only [degen3LRes03, degen3LU]
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hξ)
  have hτ : τ ≠ 0 := altLambda_ne_zero hlam _
  have hlam_s : altLambda (lamRoot ^ (2 * L)) (l₀ + ∑ m, l m) = τ ^ (-(2 * (L : ℤ))) := by
    rw [altLambda_pow_nat_base, degen3L_sum_shift lamRoot L heven l l₀,
      show (l₀ - (L : ℤ) * l 2) + (l 0 - l 2) + (l 1 - l 2) =
          ((n₀ + n₁ + n₂) + L) + 2 * (1 : ℕ) by
        simp only [n₀, n₁, n₂]; ring,
      altLambda_add_two_mul, altLambda_3L_shift lamRoot L heven,
      inv_pow, ← zpow_natCast, ← zpow_neg]
    rfl
  obtain ⟨_, _, u2, _, _, _⟩ := degen3LU_upd lamRoot A u L ξ l l₀; dsimp only [degen3LU] at u2
  obtain ⟨_, _, u2', _, _, _⟩ := degen3LU_upd lamRoot A u L ξ l (l₀ + 1)
  dsimp only [degen3LU] at u2'
  have hU0 : degen3LOmega lamRoot A u ξ (l 0 - l 2) (l 1 - l 2) (l₀ - (L : ℤ) * l 2) =
      (ξ : ℂ) ^ (-(n₀ + L)) * A (n₀ + L) * τ ^ (-(3 * (2 * (n₀ + L) - (n₁ + 1) - (n₂ + 1)))) *
        u ![n₁ + 1, n₂ + 1] (n₀ + L) := by
    rw [show l 0 - l 2 = n₁ + 1 by simp only [n₁]; ring,
      show l 1 - l 2 = n₂ + 1 by simp only [n₂]; ring,
      show l₀ - (L : ℤ) * l 2 = n₀ + L by simp only [n₀]; ring]
    exact degen3LOmega_odd lamRoot A u ξ (n₁ + 1) (n₂ + 1) (n₀ + L) τ
      (by rw [show (n₀ + (L : ℤ)) + (n₁ + 1) + (n₂ + 1) =
            ((n₀ + n₁ + n₂) + L) + 2 * (1 : ℕ) by ring,
          altLambda_add_two_mul, altLambda_3L_shift lamRoot L heven])
  have hU_0 : degen3LOmega lamRoot A u ξ (l 0 - l 2) (l 1 - l 2) (l₀ + 1 - (L : ℤ) * l 2) =
      (ξ : ℂ) ^ (-(n₀ + (L : ℤ) + 1)) * A (n₀ + (L : ℤ) + 1) *
        τ ^ (3 * (2 * (n₀ + (L : ℤ) + 1) - (n₁ + 1) - (n₂ + 1))) *
        u ![n₁ + 1, n₂ + 1] (n₀ + (L : ℤ) + 1) := by
    rw [show l 0 - l 2 = n₁ + 1 by simp only [n₁]; ring,
      show l 1 - l 2 = n₂ + 1 by simp only [n₂]; ring,
      show l₀ + 1 - (L : ℤ) * l 2 = n₀ + (L : ℤ) + 1 by simp only [n₀]; ring]
    exact degen3LOmega_even lamRoot A u ξ (n₁ + 1) (n₂ + 1) (n₀ + (L : ℤ) + 1) τ
      (by rw [show (n₀ + (L : ℤ) + 1) + (n₁ + 1) + (n₂ + 1) =
            ((n₀ + n₁ + n₂) + L) + 1 + 2 * (1 : ℕ) by ring,
          altLambda_add_two_mul, altLambda_add_one, altLambda_3L_shift lamRoot L heven, inv_inv])
  have hU_3 : degen3LOmega lamRoot A u ξ
      (Function.update l 2 (l 2 + 1) 0 - Function.update l 2 (l 2 + 1) 2)
      (Function.update l 2 (l 2 + 1) 1 - Function.update l 2 (l 2 + 1) 2)
      (l₀ - (L : ℤ) * Function.update l 2 (l 2 + 1) 2) =
      (ξ : ℂ) ^ (-n₀) * A n₀ * τ ^ (3 * (2 * n₀ - n₁ - n₂)) * u ![n₁, n₂] n₀ :=
    u2.trans (degen3LOmega_even lamRoot A u ξ n₁ n₂ n₀ τ rfl)
  have hU_03 : degen3LOmega lamRoot A u ξ
      (Function.update l 2 (l 2 + 1) 0 - Function.update l 2 (l 2 + 1) 2)
      (Function.update l 2 (l 2 + 1) 1 - Function.update l 2 (l 2 + 1) 2)
      (l₀ + 1 - (L : ℤ) * Function.update l 2 (l 2 + 1) 2) =
      (ξ : ℂ) ^ (-(n₀ + 1)) * A (n₀ + 1) * τ ^ (-(3 * (2 * (n₀ + 1) - n₁ - n₂))) *
        u ![n₁, n₂] (n₀ + 1) := by
    refine u2'.trans ?_
    rw [show l₀ + 1 - (L : ℤ) * l 2 - L = n₀ + 1 by simp only [n₀]; ring]
    exact degen3LOmega_odd lamRoot A u ξ n₁ n₂ (n₀ + 1) τ
      (by rw [show n₀ + 1 + n₁ + n₂ = (n₀ + n₁ + n₂) + 1 by ring, altLambda_add_one])
  have hακ : degen3LAlpha q a₁₀ a₂₀ α₃₀ L ξ 2 (l 2) * degen3LKappa K L ξ l₀ =
      (ξ : ℂ) ^ (-(L : ℤ) - 1) * q * K n₀ * α₃₀ := by
    simp only [degen3LAlpha, degen3LKappa, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [show l₀ = n₀ + (L : ℤ) * (l 2 + 1) by simp only [n₀]; ring,
      quasi_periodic_zpow_C hq hK_step n₀ (l 2 + 1), show l 2 + 1 = 1 + l 2 by ring,
      zpow_add₀ hq, zpow_one, zpow_neg]; field_simp
  have hn₀_eq : l₀ - (L : ℤ) * l 2 - L = n₀ := rfl
  have hτ_eq : altLambda lamRoot (n₀ + (l 0 - l 2 - 1) + (l 1 - l 2 - 1)) = τ := rfl
  rw [hn₀_eq, hτ_eq, hlam_s, hU0, hU_0, hU_3, hU_03, hακ, hA_step n₀]
  set E := 3 * (2 * n₀ - n₁ - n₂); simp only [c₀]
  rw [show -(3 * (2 * (n₀ + (L : ℤ)) - (n₁ + 1) - (n₂ + 1))) =
        -E + -(6 * (L : ℤ)) + 6 by simp only [E]; ring,
    show 3 * (2 * (n₀ + (L : ℤ) + 1) - (n₁ + 1) - (n₂ + 1)) =
      E + 6 * (L : ℤ) by simp only [E]; ring,
    show -(3 * (2 * (n₀ + 1) - n₁ - n₂)) = -E + -6 by simp only [E]; ring,
    show -(n₀ + (L : ℤ)) = -n₀ + -(L : ℤ) by ring,
    show -(n₀ + (L : ℤ) + 1) = -n₀ + -(L : ℤ) + -1 by ring,
    show -(n₀ + 1) = -n₀ + -1 by ring, show -(L : ℤ) - 1 = -(L : ℤ) + -1 by ring,
    show -2 * (L : ℤ) = -(2 * (L : ℤ)) by ring,
    show 8 * (L : ℤ) - 12 = 8 * (L : ℤ) + -12 by ring]
  simp only [zpow_add₀ hξc, zpow_add₀ hτ, zpow_neg, zpow_one,
    zpow_natCast, zpow_eight_L, zpow_six_L, zpow_two_L, pow_two_L]
  field_simp [hA n₀, hA (n₀ + L), hK n₀, hu _ _]; ring

private lemma degen3L_tendsto_k3 {q a₁₀ a₂₀ α₃₀ lamRoot : ℂ} {A K : ℤ → ℂ}
    {u : (Fin 2 → ℤ) → ℤ → ℂ} {L : ℕ} (hL : 1 ≤ L) (hq : q ≠ 0) (hα₃₀ : α₃₀ ≠ 0)
    (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0) (hlam : lamRoot ≠ 0)
    (heven : Even L → lamRoot = 1) (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₃₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (hu : ∀ m l₀, u m l₀ ≠ 0)
    (j : Fin 2) (l : Fin 3 → ℤ) (l₀ : ℤ) :
    let m₁ := l 0 - l 2; let m₂ := l 1 - l 2; let m₀ := l₀ - (L : ℤ) * l 2
    let m_j := ![m₁, m₂] j; let m' := Function.update ![m₁, m₂] j (m_j + 1)
    let m'' := Function.update ![m₁ - 1, m₂ - 1] j ((![m₁ - 1, m₂ - 1] j) + 1)
    let τ := altLambda lamRoot (m₀ + m₁ + m₂); let k := degen3LK A K
    let U := degen3LU lamRoot A u L; let α := degen3LAlpha q a₁₀ a₂₀ α₃₀ L
    Filter.Tendsto
      (fun ξ : ℝ ↦ (ξ : ℂ) ^ (-(L : ℤ)) *
        (altLambda (lamRoot ^ (2 * L)) (l₀ + ∑ m, l m) ^ 2 *
            (U ξ (Function.update (Function.update l j.castSucc (l j.castSucc + 1)) 2 (l 2 + 1))
                l₀ / U ξ l l₀) -
          (α ξ j.castSucc (l j.castSucc) *
              U ξ (Function.update l j.castSucc (l j.castSucc + 1)) l₀ -
            α ξ 2 (l 2) * U ξ (Function.update l 2 (l 2 + 1)) l₀) /
          (α ξ 2 (l 2) * U ξ (Function.update l j.castSucc (l j.castSucc + 1)) l₀ -
            α ξ j.castSucc (l j.castSucc) * U ξ (Function.update l 2 (l 2 + 1)) l₀)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (-(τ ^ (-(2 * (L : ℤ) - 3)) / (α₃₀ * k m₀)) * (u m'' (m₀ - L) / u ![m₁, m₂] m₀) -
        (degen3LA q a₁₀ a₂₀ j m_j * u m' m₀ -
          (-1 / k m₀) * τ ^ (6 * (L : ℤ) - 9) * u ![m₁ - 1, m₂ - 1] (m₀ - L)) /
          (α₃₀ * u m' m₀))) := by
  intro m₁ m₂ m₀ m_j m' m'' τ k U α; have hL_pos : 1 ≤ 2 * L := by omega
  have hτ : τ ≠ 0 := altLambda_ne_zero hlam _
  let num : ℂ := degen3LA q a₁₀ a₂₀ j m_j * u m' m₀ -
    (-1 / k m₀) * τ ^ (6 * (L : ℤ) - 9) * u ![m₁ - 1, m₂ - 1] (m₀ - L)
  let den : ℂ := α₃₀ * u m' m₀
  let c : ℂ := degen3LA q a₁₀ a₂₀ j m_j * (-1 / (α₃₀ * k m₀)) * τ ^ (6 * (L : ℤ) - 9) *
    u ![m₁ - 1, m₂ - 1] (m₀ - L)
  let c₁ : ℂ := (τ ^ L) ^ 6 * (degen3LK A K m₀)⁻¹ * degen3LA q a₁₀ a₂₀ j m_j *
    u ![m₁ - 1, m₂ - 1] (m₀ - L)
  have hden : den ≠ 0 := mul_ne_zero hα₃₀ (hu _ _)
  have hden_ev1 : ∀ᶠ ξ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      τ ^ 9 * α₃₀ ^ 2 * u m' m₀ + c₁ * (ξ : ℂ) ^ (2 * L) ≠ 0 := by
    have ht : Filter.Tendsto (fun ξ : ℝ ↦ τ ^ 9 * α₃₀ ^ 2 * u m' m₀ + c₁ * (ξ : ℂ) ^ (2 * L))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (τ ^ 9 * α₃₀ ^ 2 * u m' m₀)) := by
      simpa using Filter.Tendsto.add tendsto_const_nhds
        ((tendsto_complex_pow_zero hL_pos).const_mul c₁)
    exact ht.eventually_ne
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 9 hτ) (pow_ne_zero 2 hα₃₀)) (hu _ _))
  refine (Filter.Tendsto.sub tendsto_const_nhds
    (tendsto_div_const_sub_mul_pow hL_pos num den c hden)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hden_ev1] with ξ (hξ : 0 < ξ) hden_ne1
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hξ)
  have hlam_s : altLambda (lamRoot ^ (2 * L)) (l₀ + ∑ m, l m) = τ ^ (2 * L) := by
    simp only [altLambda_pow_nat_base, degen3L_sum_shift lamRoot L heven l l₀, τ, m₀, m₁, m₂]
  obtain ⟨u0, u1, u2, _, u02, u12⟩ := degen3LU_upd lamRoot A u L ξ l l₀
  have hU0 : U ξ l l₀ = (ξ : ℂ) ^ (-m₀) * A m₀ * τ ^ (3 * (2 * m₀ - m₁ - m₂)) * u ![m₁, m₂] m₀ :=
    degen3LOmega_even lamRoot A u ξ m₁ m₂ m₀ τ rfl
  have hU3 : U ξ (Function.update l 2 (l 2 + 1)) l₀ = (ξ : ℂ) ^ (-(m₀ - L)) * A (m₀ - L) *
      τ ^ (-(3 * (2 * (m₀ - L) - (m₁ - 1) - (m₂ - 1)))) * u ![m₁ - 1, m₂ - 1] (m₀ - L) :=
    u2.trans (degen3LOmega_odd lamRoot A u ξ (m₁ - 1) (m₂ - 1) (m₀ - L) τ
      (by rw [show (m₀ - (L : ℤ)) + (m₁ - 1) + (m₂ - 1) =
            ((m₀ + m₁ + m₂) - L) - 2 * (1 : ℕ) by ring,
          altLambda_sub_two_mul, altLambda_3L_sub_shift lamRoot L heven]))
  have hUj : U ξ (Function.update l j.castSucc (l j.castSucc + 1)) l₀ =
      (ξ : ℂ) ^ (-m₀) * A m₀ * τ ^ (-(3 * (2 * m₀ - m₁ - m₂ - 1))) * u m' m₀ := by
    fin_cases j
    · rw [show m' = ![m₁ + 1, m₂] by simp [m', m_j, upd2_0]]
      exact u0.trans ((degen3LOmega_odd lamRoot A u ξ (m₁ + 1) m₂ m₀ τ
        (by rw [show m₀ + (m₁ + 1) + m₂ = (m₀ + m₁ + m₂) + 1 by ring, altLambda_add_one])).trans
        (by congr 3; ring))
    · rw [show m' = ![m₁, m₂ + 1] by simp [m', m_j, upd2_1]]
      exact u1.trans ((degen3LOmega_odd lamRoot A u ξ m₁ (m₂ + 1) m₀ τ
        (by rw [show m₀ + m₁ + (m₂ + 1) = (m₀ + m₁ + m₂) + 1 by ring, altLambda_add_one])).trans
        (by congr 3; ring))
  have hUj3 : U ξ
      (Function.update (Function.update l j.castSucc (l j.castSucc + 1)) 2 (l 2 + 1)) l₀ =
      (ξ : ℂ) ^ (-(m₀ - L)) * A (m₀ - L) * τ ^ (3 * (2 * (m₀ - L) - m₁ - m₂ + 1)) *
        u m'' (m₀ - L) := by
    fin_cases j
    · rw [show m'' = ![m₁, m₂ - 1] by simp [m'', upd2_0]]
      exact u02.trans ((degen3LOmega_even lamRoot A u ξ m₁ (m₂ - 1) (m₀ - L) τ
        (by rw [show (m₀ - (L : ℤ)) + m₁ + (m₂ - 1) = ((m₀ + m₁ + m₂) - L) - 1 by ring,
          altLambda_sub_one, altLambda_3L_sub_shift lamRoot L heven, inv_inv])).trans
        (by congr 3; ring))
    · rw [show m'' = ![m₁ - 1, m₂] by simp [m'', upd2_1]]
      exact u12.trans ((degen3LOmega_even lamRoot A u ξ (m₁ - 1) m₂ (m₀ - L) τ
        (by rw [show (m₀ - (L : ℤ)) + (m₁ - 1) + m₂ = ((m₀ + m₁ + m₂) - L) - 1 by ring,
          altLambda_sub_one, altLambda_3L_sub_shift lamRoot L heven, inv_inv])).trans
        (by congr 3; ring))
  have hαj : α ξ j.castSucc (l j.castSucc) =
      q ^ (-l 2) * (ξ : ℂ) ^ L * degen3LA q a₁₀ a₂₀ j (l j.castSucc - l 2) :=
    degen3L_alpha_castSucc q a₁₀ a₂₀ α₃₀ L hq ξ l j
  have hα2 : α ξ 2 (l 2) = q ^ (-l 2) * α₃₀ := by simp [α, degen3LAlpha]
  have hmj : l j.castSucc - l 2 = m_j := by fin_cases j <;> rfl
  rw [hlam_s, hU0, hUj, hU3, hUj3, hαj, hα2, hmj, degen_A_sub_L hq hα₃₀ hA hK hA_step hK_step m₀]
  set E := 3 * (2 * m₀ - m₁ - m₂); simp only [num, den, c, k]
  rw [show -(3 * (2 * m₀ - m₁ - m₂ - 1)) = -E + 3 by simp only [E]; ring,
    show -(3 * (2 * (m₀ - L) - (m₁ - 1) - (m₂ - 1))) =
      -E + 6 * (L : ℤ) + -6 by simp only [E]; ring,
    show 3 * (2 * (m₀ - L) - m₁ - m₂ + 1) = E + -(6 * (L : ℤ)) + 3 by simp only [E]; ring,
    show -(m₀ - (L : ℤ)) = -m₀ + (L : ℤ) by ring,
    show -(2 * (L : ℤ) - 3) = -(2 * (L : ℤ)) + 3 by ring,
    show 6 * (L : ℤ) - 9 = 6 * (L : ℤ) + -9 by ring]
  simp only [zpow_add₀ hξc, zpow_add₀ hτ, zpow_six_L, zpow_two_L, zpow_neg, zpow_natCast]
  change _ - _ / _ = _
  have hden_ne1' : τ ^ 9 * α₃₀ ^ 2 * u m' m₀ +
      τ ^ (L * 6) * (degen3LK A K m₀)⁻¹ * degen3LA q a₁₀ a₂₀ j m_j *
        u ![m₁ - 1, m₂ - 1] (m₀ - ↑L) * ↑ξ ^ (L * 2) ≠ 0 := by
    convert hden_ne1 using 1; dsimp only [c₁]; ring
  field_simp [hA m₀, hden_ne1']; ring

/-- Limit behavior as $\xi \to 0^+$ of all six scaled $(3, L)$-pair residuals ($L \ge 1$). -/
theorem degen3L_tendsto_limits {q a₁₀ a₂₀ α₃₀ lamRoot : ℂ} {A K : ℤ → ℂ}
    {u : (Fin 2 → ℤ) → ℤ → ℂ} {L : ℕ} (hL : 1 ≤ L)
    (hq : q ≠ 0) (hα₃₀ : α₃₀ ≠ 0) (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0)
    (hlam : lamRoot ≠ 0) (heven : Even L → lamRoot = 1)
    (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₃₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (hu : ∀ m l₀, u m l₀ ≠ 0)
    (hden12 : ∀ m₁ m₂ m₀, degen3LA q a₁₀ a₂₀ 1 m₂ * u ![m₁ + 1, m₂] m₀ -
      degen3LA q a₁₀ a₂₀ 0 m₁ * u ![m₁, m₂ + 1] m₀ ≠ 0) :
    let a := degen3LA q a₁₀ a₂₀; let k := degen3LK A K
    (∀ (l : Fin 3 → ℤ) (l₀ : ℤ),
      let m₁ := l 0 - l 2; let m₂ := l 1 - l 2; let m₀ := l₀ - (L : ℤ) * l 2
      Filter.Tendsto (degen3LRes12 q a₁₀ a₂₀ α₃₀ lamRoot A u L l l₀)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (Lambda3 lamRoot L (m₀ + m₁ + m₂) ^ 2 * (u ![m₁ + 1, m₂ + 1] m₀ / u ![m₁, m₂] m₀) -
          (a 0 m₁ * u ![m₁ + 1, m₂] m₀ - a 1 m₂ * u ![m₁, m₂ + 1] m₀) /
          (a 1 m₂ * u ![m₁ + 1, m₂] m₀ - a 0 m₁ * u ![m₁, m₂ + 1] m₀)))) ∧
    (∀ (l : Fin 3 → ℤ) (l₀ : ℤ),
      let m₁ := l 0 - l 2; let m₂ := l 1 - l 2; let m₀ := l₀ - (L : ℤ) * l 2
      Filter.Tendsto (degen3LRes01 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (u ![m₁ + 1, m₂] (m₀ + 1) / u ![m₁, m₂] m₀ +
          Lambda3 lamRoot L (m₀ + m₁ + m₂) ^ 4 * (u ![m₁, m₂] (m₀ + 1) / u ![m₁ + 1, m₂] m₀) +
          a 0 m₁ * k m₀ * Lambda3 lamRoot L (m₀ + m₁ + m₂)))) ∧
    (∀ (l : Fin 3 → ℤ) (l₀ : ℤ),
      let m₁ := l 0 - l 2; let m₂ := l 1 - l 2; let m₀ := l₀ - (L : ℤ) * l 2
      Filter.Tendsto (degen3LRes02 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (u ![m₁, m₂ + 1] (m₀ + 1) / u ![m₁, m₂] m₀ +
          Lambda3 lamRoot L (m₀ + m₁ + m₂) ^ 4 * (u ![m₁, m₂] (m₀ + 1) / u ![m₁, m₂ + 1] m₀) +
          a 1 m₂ * k m₀ * Lambda3 lamRoot L (m₀ + m₁ + m₂)))) ∧
    (∀ (l : Fin 3 → ℤ) (l₀ : ℤ),
      let n₁ := l 0 - l 2 - 1; let n₂ := l 1 - l 2 - 1; let n₀ := l₀ - (L : ℤ) * l 2 - L
      Filter.Tendsto (degen3LRes03 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (u ![n₁ + 1, n₂ + 1] (n₀ + (L : ℤ) + 1) / u ![n₁, n₂] n₀ - 1))) ∧
    (∀ (l : Fin 3 → ℤ) (l₀ : ℤ),
      let m₁ := l 0 - l 2; let m₂ := l 1 - l 2; let m₀ := l₀ - (L : ℤ) * l 2
      let τ := altLambda lamRoot (m₀ + m₁ + m₂)
      Filter.Tendsto (degen3LRes13 q a₁₀ a₂₀ α₃₀ lamRoot A u L l l₀)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (-(τ ^ (-(2 * (L : ℤ) - 3)) / (α₃₀ * k m₀)) *
            (u ![m₁, m₂ - 1] (m₀ - L) / u ![m₁, m₂] m₀) -
          (a 0 m₁ * u ![m₁ + 1, m₂] m₀ -
            (-1 / k m₀) * τ ^ (6 * (L : ℤ) - 9) * u ![m₁ - 1, m₂ - 1] (m₀ - L)) /
            (α₃₀ * u ![m₁ + 1, m₂] m₀)))) ∧
    (∀ (l : Fin 3 → ℤ) (l₀ : ℤ),
      let m₁ := l 0 - l 2; let m₂ := l 1 - l 2; let m₀ := l₀ - (L : ℤ) * l 2
      let τ := altLambda lamRoot (m₀ + m₁ + m₂)
      Filter.Tendsto (degen3LRes23 q a₁₀ a₂₀ α₃₀ lamRoot A u L l l₀)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (-(τ ^ (-(2 * (L : ℤ) - 3)) / (α₃₀ * k m₀)) *
            (u ![m₁ - 1, m₂] (m₀ - L) / u ![m₁, m₂] m₀) -
          (a 1 m₂ * u ![m₁, m₂ + 1] m₀ -
            (-1 / k m₀) * τ ^ (6 * (L : ℤ) - 9) * u ![m₁ - 1, m₂ - 1] (m₀ - L)) /
            (α₃₀ * u ![m₁, m₂ + 1] m₀)))) := by
  intro a k
  refine ⟨fun l l₀ ↦ ?_, fun l l₀ ↦ ?_, fun l l₀ ↦ ?_,
    degen3L_tendsto_03 hL hq hα₃₀ hA hK hlam heven hA_step hK_step hu,
    fun l l₀ ↦ ?_, fun l l₀ ↦ ?_⟩
  · intro m₁ m₂ m₀; apply tendsto_congr_pos (g := fun _ ↦ _) _ tendsto_const_nhds
    intro ξ hξ; simp only [degen3LRes12]; dsimp only [degen3LU]
    have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hξ)
    set τ := altLambda lamRoot (m₀ + m₁ + m₂); have hτ : τ ≠ 0 := altLambda_ne_zero hlam _
    have hlam_s : altLambda (lamRoot ^ (2 * L)) (l₀ + ∑ m, l m) = τ ^ (2 * L) := by
      simp only [altLambda_pow_nat_base, degen3L_sum_shift lamRoot L heven l l₀, τ, m₀, m₁, m₂]
    obtain ⟨u0, u1, _, u01, _, _⟩ := degen3LU_upd lamRoot A u L ξ l l₀
    dsimp only [degen3LU] at u0 u1 u01
    have hU0 := degen3LOmega_even lamRoot A u ξ m₁ m₂ m₀ τ rfl
    have hU1 := u0.trans (degen3LOmega_odd lamRoot A u ξ (m₁ + 1) m₂ m₀ τ
      (by rw [show m₀ + (m₁ + 1) + m₂ = (m₀ + m₁ + m₂) + 1 by ring, altLambda_add_one]))
    have hU2 := u1.trans (degen3LOmega_odd lamRoot A u ξ m₁ (m₂ + 1) m₀ τ
      (by rw [show m₀ + m₁ + (m₂ + 1) = (m₀ + m₁ + m₂) + 1 by ring, altLambda_add_one]))
    have hU12 := u01.trans (degen3LOmega_even lamRoot A u ξ (m₁ + 1) (m₂ + 1) m₀ τ
      (by rw [show m₀ + (m₁ + 1) + (m₂ + 1) = (m₀ + m₁ + m₂) + 2 by ring, altLambda_add_two]))
    have hα0 := degen3L_alpha_castSucc q a₁₀ a₂₀ α₃₀ L hq ξ l 0
    simp only [Fin.castSucc_zero] at hα0
    have hα1 := degen3L_alpha_castSucc q a₁₀ a₂₀ α₃₀ L hq ξ l 1
    simp only [Fin.castSucc_one] at hα1
    have hτ_eq : altLambda lamRoot (m₀ + m₁ + m₂) = τ := rfl
    rw [hlam_s, degen3L_lambda_split hlam, hτ_eq, hU0, hU1, hU2, hU12, hα0, hα1]
    dsimp only [a, m₁, m₂]
    set E := 3 * (2 * m₀ - (l 0 - l 2) - (l 1 - l 2))
    rw [show -(3 * (2 * m₀ - (l 0 - l 2 + 1) - (l 1 - l 2))) = -E + 3 by simp only [E]; ring,
      show -(3 * (2 * m₀ - (l 0 - l 2) - (l 1 - l 2 + 1))) = -E + 3 by simp only [E]; ring,
      show 3 * (2 * m₀ - (l 0 - l 2 + 1) - (l 1 - l 2 + 1)) = E - 6 by simp only [E]; ring]
    simp only [zpow_add₀ hτ, zpow_sub₀ hτ, zpow_neg, zpow_ofNat]
    have hden0 := hden12 (l 0 - l 2) (l 1 - l 2) m₀
    have hden_scaled :
        ((q ^ l 2)⁻¹ * (ξ : ℂ) ^ L * degen3LA q a₁₀ a₂₀ 1 (l 1 - l 2)) *
            (((ξ : ℂ) ^ m₀)⁻¹ * A m₀ * ((τ ^ E)⁻¹ * τ ^ 3) *
              u ![l 0 - l 2 + 1, l 1 - l 2] m₀) -
          ((q ^ l 2)⁻¹ * (ξ : ℂ) ^ L * degen3LA q a₁₀ a₂₀ 0 (l 0 - l 2)) *
            (((ξ : ℂ) ^ m₀)⁻¹ * A m₀ * ((τ ^ E)⁻¹ * τ ^ 3) *
              u ![l 0 - l 2, l 1 - l 2 + 1] m₀) =
        (q ^ l 2)⁻¹ * (ξ : ℂ) ^ L * ((ξ : ℂ) ^ m₀)⁻¹ * A m₀ * (τ ^ E)⁻¹ * τ ^ 3 *
          (degen3LA q a₁₀ a₂₀ 1 (l 1 - l 2) * u ![l 0 - l 2 + 1, l 1 - l 2] m₀ -
            degen3LA q a₁₀ a₂₀ 0 (l 0 - l 2) * u ![l 0 - l 2, l 1 - l 2 + 1] m₀) := by ring
    rw [hden_scaled]
    field_simp [hA m₀, hξc, hu _ _, zpow_ne_zero (l 2) hq, zpow_ne_zero m₀ hξc]
  · intro m₁ m₂ m₀
    change Filter.Tendsto (fun ξ ↦ degen3LRes01 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀ ξ) _ _
    dsimp only [a, k, m₁, m₂, m₀]
    simpa only [degen3LRes01, Fin.castSucc_zero, Matrix.cons_val_zero, upd2_0] using
      degen3L_tendsto_0k (a₁₀ := a₁₀) (a₂₀ := a₂₀) (α₃₀ := α₃₀) hq hA hlam heven hK_step hu 0 l l₀
  · intro m₁ m₂ m₀
    change Filter.Tendsto (fun ξ ↦ degen3LRes02 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀ ξ) _ _
    dsimp only [a, k, m₁, m₂, m₀]
    simpa only [degen3LRes02, Fin.castSucc_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      upd2_1] using
      degen3L_tendsto_0k (a₁₀ := a₁₀) (a₂₀ := a₂₀) (α₃₀ := α₃₀) hq hA hlam heven hK_step hu 1 l l₀
  · intro m₁ m₂ m₀ τ
    change Filter.Tendsto (fun ξ ↦ degen3LRes13 q a₁₀ a₂₀ α₃₀ lamRoot A u L l l₀ ξ) _ _
    dsimp only [a, k, m₁, m₂, m₀, τ]
    simpa only [degen3LRes13, Fin.castSucc_zero, Matrix.cons_val_zero, upd2_0,
      sub_add_cancel] using
      degen3L_tendsto_k3 (a₁₀ := a₁₀) (a₂₀ := a₂₀) hL hq hα₃₀ hA hK hlam heven hA_step hK_step hu
        0 l l₀
  · intro m₁ m₂ m₀ τ
    change Filter.Tendsto (fun ξ ↦ degen3LRes23 q a₁₀ a₂₀ α₃₀ lamRoot A u L l l₀ ξ) _ _
    dsimp only [a, k, m₁, m₂, m₀, τ]
    simpa only [degen3LRes23, Fin.castSucc_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      upd2_1, sub_add_cancel] using
      degen3L_tendsto_k3 (a₁₀ := a₁₀) (a₂₀ := a₂₀) hL hq hα₃₀ hA hK hlam heven hA_step hK_step hu
        1 l l₀

/-- If the scaled $(3, L)$-pair residuals for $(1, 2)$, $(0, 1)$, $(0, 2)$, and $(0, 3)$ vanish
in the limit $\xi \to 0^+$, then the limiting field $u$ satisfies `NLPairCond 2 (L + 1)` with
parameters `degen3LA`, `degen3LK`, and `lamRoot ^ (2 * L - 3)` (matching `Lambda3`), and the
remaining scaled $(1, 3)$ and $(2, 3)$ residuals automatically vanish in the limit $\xi \to 0^+$.
-/
theorem degen3L_to_2L1 {q a₁₀ a₂₀ α₃₀ lamRoot : ℂ} {A K : ℤ → ℂ}
    {u : (Fin 2 → ℤ) → ℤ → ℂ} {L : ℕ} (hL : 1 ≤ L)
    (hq : q ≠ 0) (hα₃₀ : α₃₀ ≠ 0) (hA : ∀ m, A m ≠ 0) (hK : ∀ m, K m ≠ 0)
    (hlam : lamRoot ≠ 0) (heven : Even L → lamRoot = 1)
    (hA_step : ∀ l, A (l + (L : ℤ) + 1) = -q * K l * α₃₀ * A l)
    (hK_step : ∀ l, K (l + (L : ℤ)) = q * K l) (hu : ∀ m l₀, u m l₀ ≠ 0)
    (hden12 : ∀ m₁ m₂ m₀, degen3LA q a₁₀ a₂₀ 1 m₂ * u ![m₁ + 1, m₂] m₀ -
      degen3LA q a₁₀ a₂₀ 0 m₁ * u ![m₁, m₂ + 1] m₀ ≠ 0)
    (hlim12 : ∀ l l₀, Filter.Tendsto (degen3LRes12 q a₁₀ a₂₀ α₃₀ lamRoot A u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hlim01 : ∀ l l₀, Filter.Tendsto (degen3LRes01 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hlim02 : ∀ l l₀, Filter.Tendsto (degen3LRes02 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (hlim03 : ∀ l l₀, Filter.Tendsto (degen3LRes03 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) :
    NLPairCond 2 (L + 1) u (degen3LA q a₁₀ a₂₀) (degen3LK A K)
        (lamRoot ^ (2 * (L : ℤ) - 3)) ∧
      (∀ l l₀, Filter.Tendsto (degen3LRes13 q a₁₀ a₂₀ α₃₀ lamRoot A u L l l₀)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) ∧
      (∀ l l₀, Filter.Tendsto (degen3LRes23 q a₁₀ a₂₀ α₃₀ lamRoot A u L l l₀)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) := by
  obtain ⟨hl12, hl01, hl02, hl03, hl13, hl23⟩ :=
    degen3L_tendsto_limits hL hq hα₃₀ hA hK hlam heven hA_step hK_step hu hden12
  have hper : ∀ (v : Fin 2 → ℤ) (v₀ : ℤ), u (fun i ↦ v i + 1) (v₀ + (L + 1 : ℕ)) = u v v₀ := by
    intro v v₀
    have h0 := tendsto_nhds_unique
      (hl03 ![v 0 + 1, v 1 + 1, 0] (v₀ + L)) (hlim03 ![v 0 + 1, v 1 + 1, 0] (v₀ + L))
    simp only [vec3_0, vec3_1, vec3_2, sub_zero, mul_zero, add_sub_cancel_right,
      sub_eq_zero] at h0
    have hvec : (fun i : Fin 2 ↦ v i + 1) = ![v 0 + 1, v 1 + 1] := by ext r; fin_cases r <;> rfl
    rw [hvec, Nat.cast_add, Nat.cast_one, ← add_assoc]; conv_rhs => rw [vec2_eq v]
    exact (div_eq_one_iff_eq (hu _ _)).mp h0
  have hPair : NLPairCond 2 (L + 1) u (degen3LA q a₁₀ a₂₀) (degen3LK A K)
      (lamRoot ^ (2 * (L : ℤ) - 3)) := by
    rw [nlPairCond_iff_C, nlSystemEqs_iff_C]
    refine ⟨⟨fun l l₀ i j hij ↦ ?_, fun l l₀ k ↦ ?_⟩, hper⟩
    · fin_cases i <;> fin_cases j <;> simp at hij
      have h0 := tendsto_nhds_unique (hl12 ![l 0, l 1, 0] l₀) (hlim12 ![l 0, l 1, 0] l₀)
      have hupd01 : Function.update (Function.update l 0 (l 0 + 1)) 1 (l 1 + 1) =
          ![l 0 + 1, l 1 + 1] := by ext r; fin_cases r <;> simp
      simp only [Fin.zero_eta, Fin.mk_one, vec3_0, vec3_1, vec3_2, sub_zero, mul_zero,
        Fin.sum_univ_two, Lambda3] at h0 ⊢
      rw [hupd01, show l₀ + (l 0 + l 1) = l₀ + l 0 + l 1 by ring]
      conv_lhs => rw [vec2_eq l]
      conv_rhs => rw [vec2_eq l, upd2_0, upd2_1]
      exact sub_eq_zero.mp h0
    · fin_cases k
      · have h0 := tendsto_nhds_unique (hl01 ![l 0, l 1, 0] l₀) (hlim01 ![l 0, l 1, 0] l₀)
        simp only [Fin.zero_eta, vec3_0, vec3_1, vec3_2, sub_zero, mul_zero,
          Fin.sum_univ_two, Lambda3] at h0 ⊢
        rw [show l₀ + (l 0 + l 1) = l₀ + l 0 + l 1 by ring]
        rw [show Function.update l 0 (l 0 + 1) = ![l 0 + 1, l 1] by ext r; fin_cases r <;> simp]
        rw [show u l (l₀ + 1) = u ![l 0, l 1] (l₀ + 1) by conv_lhs => rw [vec2_eq l]]
        rw [show u l l₀ = u ![l 0, l 1] l₀ by conv_lhs => rw [vec2_eq l]]
        exact h0
      · have h0 := tendsto_nhds_unique (hl02 ![l 0, l 1, 0] l₀) (hlim02 ![l 0, l 1, 0] l₀)
        simp only [Fin.mk_one, vec3_0, vec3_1, vec3_2, sub_zero, mul_zero,
          Fin.sum_univ_two, Lambda3] at h0 ⊢
        rw [show l₀ + (l 0 + l 1) = l₀ + l 0 + l 1 by ring]
        rw [show Function.update l 1 (l 1 + 1) = ![l 0, l 1 + 1] by ext r; fin_cases r <;> simp]
        rw [show u l (l₀ + 1) = u ![l 0, l 1] (l₀ + 1) by conv_lhs => rw [vec2_eq l]]
        rw [show u l l₀ = u ![l 0, l 1] l₀ by conv_lhs => rw [vec2_eq l]]
        exact h0
  refine ⟨hPair, fun l l₀ ↦ ?_, fun l l₀ ↦ ?_⟩
  · set m₁ := l 0 - l 2; set m₂ := l 1 - l 2; set m₀ := l₀ - (L : ℤ) * l 2
    set τ := altLambda lamRoot (m₀ + m₁ + m₂); set Λ := Lambda3 lamRoot L (m₀ + m₁ + m₂)
    have hτ : τ ≠ 0 := altLambda_ne_zero hlam _
    have hΛ_eq : Λ = τ ^ (2 * (L : ℤ) - 3) := by simp only [Λ, Lambda3, altLambda_zpow_base, τ]
    have hΛ : Λ ≠ 0 := hΛ_eq ▸ zpow_ne_zero _ hτ
    have hk0 : degen3LK A K m₀ ≠ 0 := div_ne_zero (mul_ne_zero (hA _) (hK _)) (hA _)
    have hp0 : u ![m₁ - 1, m₂ - 1] (m₀ - L) = u ![m₁, m₂] (m₀ + 1) := by
      have hp := hper ![m₁ - 1, m₂ - 1] (m₀ - L)
      rw [show (fun i : Fin 2 ↦ (![m₁ - 1, m₂ - 1] : Fin 2 → ℤ) i + 1) = ![m₁, m₂] by
        ext r; fin_cases r <;> simp,
        show (m₀ - (L : ℤ)) + ((L + 1 : ℕ) : ℤ) = m₀ + 1 by push_cast; ring] at hp
      exact hp.symm
    have hp1 : u ![m₁, m₂ - 1] (m₀ - L) = u ![m₁ + 1, m₂] (m₀ + 1) := by
      have hp := hper ![m₁, m₂ - 1] (m₀ - L)
      rw [show (fun i : Fin 2 ↦ (![m₁, m₂ - 1] : Fin 2 → ℤ) i + 1) = ![m₁ + 1, m₂] by
        ext r; fin_cases r <;> simp,
        show (m₀ - (L : ℤ)) + ((L + 1 : ℕ) : ℤ) = m₀ + 1 by push_cast; ring] at hp
      exact hp.symm
    have heq01 : u ![m₁ + 1, m₂] (m₀ + 1) / u ![m₁, m₂] m₀ +
        Λ ^ 4 * (u ![m₁, m₂] (m₀ + 1) / u ![m₁ + 1, m₂] m₀) +
        degen3LA q a₁₀ a₂₀ 0 m₁ * degen3LK A K m₀ * Λ = 0 :=
      tendsto_nhds_unique (hl01 l l₀) (hlim01 l l₀)
    have hlim_val := hl13 l l₀; dsimp only at hlim_val
    suffices hzero : -(τ ^ (-(2 * (L : ℤ) - 3)) / (α₃₀ * degen3LK A K m₀)) *
          (u ![m₁, m₂ - 1] (m₀ - L) / u ![m₁, m₂] m₀) -
        (degen3LA q a₁₀ a₂₀ 0 m₁ * u ![m₁ + 1, m₂] m₀ -
          (-1 / degen3LK A K m₀) * τ ^ (6 * (L : ℤ) - 9) * u ![m₁ - 1, m₂ - 1] (m₀ - L)) /
          (α₃₀ * u ![m₁ + 1, m₂] m₀) = 0 by
      simpa only [m₁, m₂, m₀, τ, hzero] using hlim_val
    rw [hp0, hp1, show τ ^ (-(2 * (L : ℤ) - 3)) = Λ⁻¹ by rw [hΛ_eq, zpow_neg],
      show τ ^ (6 * (L : ℤ) - 9) = Λ ^ 3 by
        rw [hΛ_eq, show 6 * (L : ℤ) - 9 = (2 * (L : ℤ) - 3) * (3 : ℕ) by push_cast; ring,
          zpow_mul, zpow_natCast]]
    field_simp [hΛ, hk0, hα₃₀, hu _ _] at heq01 ⊢
    linear_combination -heq01
  · set m₁ := l 0 - l 2; set m₂ := l 1 - l 2; set m₀ := l₀ - (L : ℤ) * l 2
    set τ := altLambda lamRoot (m₀ + m₁ + m₂); set Λ := Lambda3 lamRoot L (m₀ + m₁ + m₂)
    have hτ : τ ≠ 0 := altLambda_ne_zero hlam _
    have hΛ_eq : Λ = τ ^ (2 * (L : ℤ) - 3) := by simp only [Λ, Lambda3, altLambda_zpow_base, τ]
    have hΛ : Λ ≠ 0 := hΛ_eq ▸ zpow_ne_zero _ hτ
    have hk0 : degen3LK A K m₀ ≠ 0 := div_ne_zero (mul_ne_zero (hA _) (hK _)) (hA _)
    have hp0 : u ![m₁ - 1, m₂ - 1] (m₀ - L) = u ![m₁, m₂] (m₀ + 1) := by
      have hp := hper ![m₁ - 1, m₂ - 1] (m₀ - L)
      rw [show (fun i : Fin 2 ↦ (![m₁ - 1, m₂ - 1] : Fin 2 → ℤ) i + 1) = ![m₁, m₂] by
        ext r; fin_cases r <;> simp,
        show (m₀ - (L : ℤ)) + ((L + 1 : ℕ) : ℤ) = m₀ + 1 by push_cast; ring] at hp
      exact hp.symm
    have hp2 : u ![m₁ - 1, m₂] (m₀ - L) = u ![m₁, m₂ + 1] (m₀ + 1) := by
      have hp := hper ![m₁ - 1, m₂] (m₀ - L)
      rw [show (fun i : Fin 2 ↦ (![m₁ - 1, m₂] : Fin 2 → ℤ) i + 1) = ![m₁, m₂ + 1] by
        ext r; fin_cases r <;> simp,
        show (m₀ - (L : ℤ)) + ((L + 1 : ℕ) : ℤ) = m₀ + 1 by push_cast; ring] at hp
      exact hp.symm
    have heq02 : u ![m₁, m₂ + 1] (m₀ + 1) / u ![m₁, m₂] m₀ +
        Λ ^ 4 * (u ![m₁, m₂] (m₀ + 1) / u ![m₁, m₂ + 1] m₀) +
        degen3LA q a₁₀ a₂₀ 1 m₂ * degen3LK A K m₀ * Λ = 0 :=
      tendsto_nhds_unique (hl02 l l₀) (hlim02 l l₀)
    have hlim_val := hl23 l l₀; dsimp only at hlim_val
    suffices hzero : -(τ ^ (-(2 * (L : ℤ) - 3)) / (α₃₀ * degen3LK A K m₀)) *
          (u ![m₁ - 1, m₂] (m₀ - L) / u ![m₁, m₂] m₀) -
        (degen3LA q a₁₀ a₂₀ 1 m₂ * u ![m₁, m₂ + 1] m₀ -
          (-1 / degen3LK A K m₀) * τ ^ (6 * (L : ℤ) - 9) * u ![m₁ - 1, m₂ - 1] (m₀ - L)) /
          (α₃₀ * u ![m₁, m₂ + 1] m₀) = 0 by
      simpa only [m₁, m₂, m₀, τ, hzero] using hlim_val
    rw [hp0, hp2, show τ ^ (-(2 * (L : ℤ) - 3)) = Λ⁻¹ by rw [hΛ_eq, zpow_neg],
      show τ ^ (6 * (L : ℤ) - 9) = Λ ^ 3 by
        rw [hΛ_eq, show 6 * (L : ℤ) - 9 = (2 * (L : ℤ) - 3) * (3 : ℕ) by push_cast; ring,
          zpow_mul, zpow_natCast]]
    field_simp [hΛ, hk0, hα₃₀, hu _ _] at heq02 ⊢
    linear_combination -heq02

/-- Concrete non-vacuity witness over $\mathbb{C}$ ($L = 1$, $q = 1$, $\lambda_0 = 1$, $A \equiv 1$,
$K \equiv -1$, $a_{10} = 4$, $a_{20} = 17/2$, $\alpha_{30} = 1$, $u(m, l_0) = 4^{-m_2} 2^{l_0}$)
satisfying all hypotheses of `degen3L_tendsto_limits` and `degen3L_to_2L1`. -/
theorem degen3L_to_2L1_nonvacuous :
    let L : ℕ := 1; let q : ℂ := 1; let a₁₀ : ℂ := 4; let a₂₀ : ℂ := 17 / 2
    let α₃₀ : ℂ := 1; let lamRoot : ℂ := 1; let A : ℤ → ℂ := fun _ ↦ 1
    let K : ℤ → ℂ := fun _ ↦ -1
    let u : (Fin 2 → ℤ) → ℤ → ℂ := fun m l₀ ↦ (1 / 4 : ℂ) ^ m 1 * 2 ^ l₀
    (∀ m₁ m₂ m₀, degen3LA q a₁₀ a₂₀ 1 m₂ * u ![m₁ + 1, m₂] m₀ -
      degen3LA q a₁₀ a₂₀ 0 m₁ * u ![m₁, m₂ + 1] m₀ ≠ 0) ∧
    (∀ l l₀, Filter.Tendsto (degen3LRes12 q a₁₀ a₂₀ α₃₀ lamRoot A u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) ∧
    (∀ l l₀, Filter.Tendsto (degen3LRes01 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) ∧
    (∀ l l₀, Filter.Tendsto (degen3LRes02 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) ∧
    (∀ l l₀, Filter.Tendsto (degen3LRes03 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) ∧
    NLPairCond 2 2 u (degen3LA q a₁₀ a₂₀) (degen3LK A K) (lamRoot ^ (2 * (L : ℤ) - 3)) := by
  intro L q a₁₀ a₂₀ α₃₀ lamRoot A K u
  have h14 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hu : ∀ m l₀, u m l₀ ≠ 0 := fun m l₀ ↦ mul_ne_zero (zpow_ne_zero _ h14) (zpow_ne_zero _ h2)
  have hden : ∀ m₁ m₂ m₀, degen3LA q a₁₀ a₂₀ 1 m₂ * u ![m₁ + 1, m₂] m₀ -
      degen3LA q a₁₀ a₂₀ 0 m₁ * u ![m₁, m₂ + 1] m₀ ≠ 0 := fun m₁ m₂ m₀ ↦ by
    dsimp only [degen3LA, u, a₁₀, a₂₀, q, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp only [one_zpow, one_mul]; rw [zpow_add_one₀ h14]
    have h15 : ((17 / 2 : ℂ) - 4 * (1 / 4)) ≠ 0 := by norm_num
    convert mul_ne_zero h15 (mul_ne_zero (zpow_ne_zero m₂ h14) (zpow_ne_zero m₀ h2)) using 1; ring
  obtain ⟨hl12, hl01, hl02, hl03, _⟩ := degen3L_tendsto_limits (q := q) (a₁₀ := a₁₀) (a₂₀ := a₂₀)
    (α₃₀ := α₃₀) (lamRoot := lamRoot) (A := A) (K := K) (u := u) (L := L) le_rfl one_ne_zero
    one_ne_zero (fun _ ↦ one_ne_zero) (fun _ ↦ by norm_num) one_ne_zero (fun _ ↦ rfl)
    (fun _ ↦ by dsimp [A, K, q, α₃₀]; norm_num) (fun _ ↦ by dsimp [K, q]; norm_num) hu hden
  have hlim12 : ∀ l l₀, Filter.Tendsto (degen3LRes12 q a₁₀ a₂₀ α₃₀ lamRoot A u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := fun l l₀ ↦ by
    have h := hl12 l l₀; convert h using 2; dsimp only [degen3LA, u, a₁₀, a₂₀, q, Lambda3, lamRoot]
    simp only [one_zpow, altLambda_one, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
    rw [zpow_add_one₀ h14]; field_simp [zpow_ne_zero _ h14, zpow_ne_zero _ h2]; norm_num
  have hlim01 : ∀ l l₀, Filter.Tendsto (degen3LRes01 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := fun l l₀ ↦ by
    have h := hl01 l l₀; convert h using 2
    dsimp only [degen3LA, degen3LK, u, a₁₀, A, K, q, Lambda3, lamRoot]
    simp only [one_zpow, altLambda_one, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
    rw [zpow_add_one₀ h2]; field_simp [zpow_ne_zero _ h14, zpow_ne_zero _ h2]; ring
  have hlim02 : ∀ l l₀, Filter.Tendsto (degen3LRes02 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := fun l l₀ ↦ by
    have h := hl02 l l₀; convert h using 2
    dsimp only [degen3LA, degen3LK, u, a₂₀, A, K, q, Lambda3, lamRoot]
    simp only [one_zpow, altLambda_one, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
    rw [zpow_add_one₀ h14, zpow_add_one₀ h2]
    field_simp [zpow_ne_zero _ h14, zpow_ne_zero _ h2]; ring
  have hlim03 : ∀ l l₀, Filter.Tendsto (degen3LRes03 q a₁₀ a₂₀ α₃₀ lamRoot A K u L l l₀)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := fun l l₀ ↦ by
    have h := hl03 l l₀; convert h using 2
    dsimp only [u, L]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one, one_mul]
    rw [zpow_add_one₀ h14, show l₀ - l 2 - 1 + 1 + 1 = (l₀ - l 2 - 1) + 2 by ring,
      zpow_add₀ h2]; field_simp [zpow_ne_zero _ h14, zpow_ne_zero _ h2]; ring
  refine ⟨hden, hlim12, hlim01, hlim02, hlim03, (degen3L_to_2L1 (q := q) (a₁₀ := a₁₀) (a₂₀ := a₂₀)
    (α₃₀ := α₃₀) (lamRoot := lamRoot) (A := A) (K := K) (u := u) (L := L) le_rfl one_ne_zero
    one_ne_zero (fun _ ↦ one_ne_zero) (fun _ ↦ by norm_num) one_ne_zero (fun _ ↦ rfl)
    (fun _ ↦ by dsimp [A, K, q, α₃₀]; norm_num) (fun _ ↦ by dsimp [K, q]; norm_num)
    hu hden hlim12 hlim01 hlim02 hlim03).1⟩

end Degeneration3LTo2L1

end

end Papers.arxiv_2312_16431
