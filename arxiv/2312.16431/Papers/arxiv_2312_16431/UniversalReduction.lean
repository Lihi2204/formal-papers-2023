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

public import PaperLib.FieldTheory.RatFunc.Birational
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2312_16431.Defs
public import Papers.arxiv_2312_16431.StaircaseCoupling
public import Papers.arxiv_2312_16431.StaircaseReduction
public import Papers.arxiv_2312_16431.WeylGeneratorsA2NA1

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal Rational Realization in `RatFuncN K N`

Constructs the universal $(2N + 1, 1)$-periodic staircase parameters `univParams`, the universal
1D ratio sequence `ratF`, the coupled ratio tuple `ratG`, and the universal 1D lattice sequence
`univU` in the ambient multivariate rational function field `RatFuncN K N` for Nobutaka Nakazono,
*"A higher-order generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
$\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v3`.

## Main declarations

- `univParams`, `univParams_nonzero`, `univParams_gamma_ne_delta`, `univ_one_sub_eps_div_c_ne_zero`,
  `univ_hαβ`, `univParams_aExt`: universal `StaircaseParams` in `RatFuncN K N`.
- `ratF`, `ratF_def`, `ratF_ne_zero`, `ratF_natCast`, `piEquiv_ratF`, `piEquiv_symm_ratF`,
  `ratF_redFOdeEq`, `ratG`, `ratG_def`: universal 1D ratio sequence $f(l)$ and coupled ratio tuple
  $(g_1, \dots, g_{2N})$ in `RatFuncN K N`.
- `univU`, `univU_zero`, `univU_one`, `univU_ne_zero`, `seqRatio_univU`, `univU_ode1DA`:
  universal 1D lattice field $U(l)$ satisfying the 1D difference equation `ode1DA`.

## Source correspondence

- Section 2.2 (`\eqref{eqns:ODEs_UV}`, `\eqref{eqns:def_abcqfg}`): `univParams`, `ratF`,
  `ratF_redFOdeEq`, `ratG`, `univU`, `seqRatio_univU`,
  `univU_ode1DA`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

section UniversalParamsAndRatios

private noncomputable def univAlpha (K : Type*) [Field K] (N : ℕ) : ℤ → RatFuncN K N
  | Int.ofNat m => ∏ k : Fin m, varAExt K N ((k.1 : ℤ) + 1) ^ (2 * N + 1)
  | Int.negSucc m => (∏ k : Fin (m + 1), varAExt K N (-(k.1 : ℤ)) ^ (2 * N + 1))⁻¹

private theorem univAlpha_zero (K : Type*) [Field K] (N : ℕ) : univAlpha K N 0 = 1 := by
  change (∏ k : Fin 0, _) = 1
  simp

private theorem univAlpha_ne_zero {K : Type*} [Field K] {N : ℕ} (l : ℤ) :
    univAlpha K N l ≠ 0 := by
  cases l with
  | ofNat m =>
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (varAExt_ne_zero _)
  | negSucc m =>
    exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (varAExt_ne_zero _))

private theorem univAlpha_add_one {K : Type*} [Field K] {N : ℕ} (l : ℤ) :
    univAlpha K N (l + 1) = univAlpha K N l * varAExt K N (l + 1) ^ (2 * N + 1) := by
  cases l with
  | ofNat m =>
    change univAlpha K N (Int.ofNat (m + 1)) =
      univAlpha K N (Int.ofNat m) * varAExt K N ((m : ℤ) + 1) ^ (2 * N + 1)
    dsimp only [univAlpha]
    rw [Fin.prod_univ_castSucc, Fin.val_last]
    rfl
  | negSucc m =>
    cases m with
    | zero =>
      change univAlpha K N 0 = univAlpha K N (Int.negSucc 0) * varAExt K N (-1 + 1) ^ (2 * N + 1)
      rw [univAlpha_zero, show (-1 : ℤ) + 1 = 0 by ring]
      dsimp only [univAlpha]
      rw [Fin.prod_univ_one, Fin.val_zero, Nat.cast_zero, neg_zero,
        inv_mul_cancel₀ (pow_ne_zero _ (varAExt_ne_zero 0))]
    | succ m =>
      have hl1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      have heq : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := rfl
      rw [hl1, heq]
      change (∏ k : Fin (m + 1), varAExt K N (-(k.1 : ℤ)) ^ (2 * N + 1))⁻¹ =
        (∏ k : Fin (m + 2), varAExt K N (-(k.1 : ℤ)) ^ (2 * N + 1))⁻¹ *
          varAExt K N (-((m + 1 : ℕ) : ℤ)) ^ (2 * N + 1)
      conv_rhs => rw [Fin.prod_univ_castSucc, mul_inv]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (varAExt_ne_zero _)), mul_one]

private theorem univAlpha_add_nat {K : Type*} [Field K] {N : ℕ} (l : ℤ) :
    ∀ m : ℕ, univAlpha K N (l + m) =
      univAlpha K N l * ∏ k : Fin m, varAExt K N (l + 1 + k.1) ^ (2 * N + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, univAlpha_add_one, univAlpha_add_nat l m,
      Fin.prod_univ_castSucc, Fin.val_last, ← mul_assoc]
    exact congrArg₂ _ rfl (congrArg (fun z ↦ varAExt K N z ^ (2 * N + 1)) (by ring))

private theorem univAlpha_periodic {K : Type*} [Field K] {N : ℕ} (l : ℤ) :
    univAlpha K N (l + (2 * (N : ℤ) + 1)) =
      (varC K N * (varEps K N / varC K N)) ^ (-2 * (N : ℤ) + 1) * univAlpha K N l := by
  have hm : (2 * (N : ℤ) + 1) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
  have hfp : (∏ k : Fin (2 * N + 1), varAExt K N (l + 1 + k.1) ^ (2 * N + 1)) =
      (∏ k : Fin (2 * N + 1), varAExt K N (l + 1 + k.1)) ^ (2 * N + 1) :=
    Finset.prod_pow Finset.univ (2 * N + 1) _
  rw [hm, univAlpha_add_nat l (2 * N + 1), hfp, prod_varAExt_period (l + 1),
    mul_div_cancel₀ _ varC_ne_zero]
  have hpow : varQ K N ^ (2 * N + 1) = varEps K N ^ (-2 * (N : ℤ) + 1) := by
    change (varT K N ^ (2 * (N : ℤ) - 1)) ^ (2 * N + 1) =
      (varT K N ^ (-(2 * (N : ℤ) + 1))) ^ (-2 * (N : ℤ) + 1)
    rw [← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 1; push_cast; ring
  rw [hpow, mul_comm]

/-- Universal `StaircaseParams` in the ambient rational function field `RatFuncN K N`. -/
noncomputable def univParams (K : Type*) [Field K] (N : ℕ) :
    StaircaseParams (RatFuncN K N) N where
  α := univAlpha K N
  β₀ := varB K N / ∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)
  γ := varC K N
  δ := varEps K N / varC K N
  a := varAFin K N
  b := varB K N
  c := varC K N
  q := varQ K N
  t := varT K N
  alpha_periodic := univAlpha_periodic
  c_eq := rfl
  q_eq := rfl
  eps_eq := mul_div_cancel₀ _ varC_ne_zero
  a_succ_pow i := by
    rw [univAlpha_add_one, mul_div_cancel_left₀ _ (univAlpha_ne_zero (K := K) (N := N) _),
      varAFin_succ, varAExt_succ_nat]
  prod_a := prod_varAFin
  b_eq := by
    rw [univAlpha_zero, one_mul]
    simp only [varAFin_succ]
    exact (div_mul_cancel₀ _
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (varA_ne_zero k))).symm

variable {K : Type*} [Field K] {N : ℕ}

/-- Coordinate `a` of `univParams`. -/
@[simp] theorem univParams_a : (univParams K N).a = varAFin K N := by rfl

/-- Coordinate `b` of `univParams`. -/
@[simp] theorem univParams_b : (univParams K N).b = varB K N := by rfl

/-- Coordinate `c` of `univParams`. -/
@[simp] theorem univParams_c : (univParams K N).c = varC K N := by rfl

/-- Coordinate `q` of `univParams`. -/
@[simp] theorem univParams_q : (univParams K N).q = varQ K N := by rfl

/-- Coordinate `t` of `univParams`. -/
@[simp] theorem univParams_t : (univParams K N).t = varT K N := by rfl

/-- Parameter `γ` of `univParams`. -/
@[simp] theorem univParams_γ : (univParams K N).γ = varC K N := by rfl

/-- Parameter `δ` of `univParams`. -/
@[simp] theorem univParams_δ : (univParams K N).δ = varEps K N / varC K N := by rfl

/-- Parameter `β₀` of `univParams`. -/
@[simp] theorem univParams_β₀ :
    (univParams K N).β₀ = varB K N / ∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1) := by rfl

/-- Base value `α 0 = 1` for `univParams`. -/
@[simp] theorem univParams_α_zero : (univParams K N).α 0 = 1 :=
  univAlpha_zero K N

/-- Step recurrence `α (l + 1) = α l * a_{l+1}^{2N+1}` for `univParams`. -/
theorem univParams_α_add_one (l : ℤ) :
    (univParams K N).α (l + 1) = (univParams K N).α l * varAExt K N (l + 1) ^ (2 * N + 1) :=
  univAlpha_add_one l

/-- Nonvanishing of `(univParams K N).α l` for all $l \in \mathbb{Z}$. -/
@[simp] theorem univParams_α_ne_zero (l : ℤ) : (univParams K N).α l ≠ 0 :=
  univAlpha_ne_zero l

/-- Nonvanishing of all parameters in `univParams K N`. -/
theorem univParams_nonzero : (univParams K N).Nonzero :=
  (StaircaseParams.nonzero_def _).mpr ⟨univAlpha_ne_zero, varC_ne_zero,
    div_ne_zero varEps_ne_zero varC_ne_zero, varT_ne_zero, varAFin_ne_zero⟩

private theorem varC_pow_mul_varT_pow_ne_one {m k : ℕ} (hm : m ≠ 0) :
    varC K N ^ m * varT K N ^ k ≠ 1 := fun h1 ↦ by
  let P : MvPolynomial (SymVar N) K :=
    MvPolynomial.X SymVar.c ^ m * MvPolynomial.X SymVar.t ^ k - 1
  have hP0 : algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) P = 0 := by
    simp only [P, map_sub, map_mul, map_pow, map_one]; exact sub_eq_zero.mpr h1
  have hP : P = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (SymVar N) K) _)).mp hP0
  have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hP
  simp [P, zero_pow hm] at hev

/-- Distinctness $\gamma \neq \delta$ for `univParams K N`. -/
theorem univParams_gamma_ne_delta (_hN : 1 ≤ N) :
    (univParams K N).γ ≠ (univParams K N).δ := by
  change varC K N ≠ varEps K N / varC K N
  intro h
  have hm := congrArg (fun x ↦ x * varC K N * varT K N ^ (2 * N + 1)) h
  rw [div_mul_cancel₀ _ varC_ne_zero] at hm
  have he : varEps K N * varT K N ^ (2 * N + 1) = 1 := by
    change varT K N ^ (-(2 * (N : ℤ) + 1)) * varT K N ^ (2 * N + 1) = 1
    rw [← zpow_natCast, ← zpow_add₀ varT_ne_zero]
    have hz : -(2 * (N : ℤ) + 1) + ((2 * N + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [hz, zpow_zero]
  rw [he, ← sq] at hm
  exact varC_pow_mul_varT_pow_ne_one (by norm_num) hm

/-- Nonvanishing of $1 - \varepsilon^{2N-1} / c^{4N-2}$ in `RatFuncN K N`. -/
theorem univ_one_sub_eps_div_c_ne_zero (hN : 1 ≤ N) :
    1 - varEps K N ^ (2 * (N : ℤ) - 1) / varC K N ^ (4 * (N : ℤ) - 2) ≠ 0 := by
  intro h0
  have h1 : varEps K N ^ (2 * (N : ℤ) - 1) / varC K N ^ (4 * (N : ℤ) - 2) = 1 :=
    (sub_eq_zero.mp h0).symm
  have hc_pow : varC K N ^ (4 * (N : ℤ) - 2) = varC K N ^ (4 * N - 2) := by
    rw [← zpow_natCast]; congr 1; omega
  have he_mul : varEps K N ^ (2 * (N : ℤ) - 1) * varT K N ^ ((2 * N + 1) * (2 * N - 1)) = 1 := by
    change (varT K N ^ (-(2 * (N : ℤ) + 1))) ^ (2 * (N : ℤ) - 1) * _ = 1
    rw [← zpow_mul, ← zpow_natCast, ← zpow_add₀ varT_ne_zero]
    have hz : -(2 * (N : ℤ) + 1) * (2 * (N : ℤ) - 1) +
        (((2 * N + 1) * (2 * N - 1) : ℕ) : ℤ) = 0 := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; ring
    rw [hz, zpow_zero]
  rw [hc_pow, div_eq_one_iff_eq (pow_ne_zero _ varC_ne_zero)] at h1
  have hm := congrArg (· * varT K N ^ ((2 * N + 1) * (2 * N - 1))) h1.symm
  rw [he_mul] at hm
  exact varC_pow_mul_varT_pow_ne_one (by omega) hm

/-- Non-degeneracy of fractional-linear coefficients for `univParams` and
`muParams univParams`. -/
theorem univ_hαβ (hN : 1 ≤ N) :
    (varEps K N ^ (2 * (N : ℤ) - 3) * varC K N ^ (6 - 4 * (N : ℤ)) ≠
      varQ K N ^ (2 * N + 1) * varEps K N ^ (2 * (N : ℤ) - 3) * varC K N ^ 4) ∧
    (varEps K N ^ (2 * (N : ℤ) - 3) * (varEps K N / varC K N) ^ (6 - 4 * (N : ℤ)) ≠
      varQ K N ^ (2 * N + 1) * varEps K N ^ (2 * (N : ℤ) - 3) *
        (varEps K N / varC K N) ^ 4) := by
  have hqp : varQ K N ^ (2 * N + 1) * varEps K N ^ (2 * (N : ℤ) - 3) = (varEps K N ^ 2)⁻¹ := by
    have hq1 := (univParams K N).q_pow_eq_eps_zpow
    rw [univParams_q, univParams_γ, univParams_δ, mul_div_cancel₀ _ varC_ne_zero] at hq1
    rw [hq1, ← zpow_add₀ varEps_ne_zero,
      show (1 - 2 * (N : ℤ)) + (2 * (N : ℤ) - 3) = -2 by ring, zpow_neg, zpow_ofNat]
  have hc_ne : varC K N ≠ 0 := varC_ne_zero
  have he_ne : varEps K N ≠ 0 := varEps_ne_zero
  refine ⟨fun h ↦ univ_one_sub_eps_div_c_ne_zero (K := K) hN ?_,
    fun h ↦ univ_one_sub_eps_div_c_ne_zero (K := K) hN ?_⟩
  · rw [hqp] at h
    have hm := congrArg (fun x ↦ x * varEps K N ^ 2 / varC K N ^ 4) h
    have lhs_eq : varEps K N ^ (2 * (N : ℤ) - 3) * varC K N ^ (6 - 4 * (N : ℤ)) *
        varEps K N ^ 2 / varC K N ^ 4 =
        varEps K N ^ (2 * (N : ℤ) - 1) / varC K N ^ (4 * (N : ℤ) - 2) := by
      rw [mul_right_comm, ← zpow_ofNat (varEps K N) 2, ← zpow_add₀ he_ne,
        show (2 * (N : ℤ) - 3) + (2 : ℤ) = 2 * (N : ℤ) - 1 by ring,
        mul_div_assoc, ← zpow_ofNat (varC K N) 4, ← zpow_sub₀ hc_ne,
        show (6 - 4 * (N : ℤ)) - (4 : ℤ) = -(4 * (N : ℤ) - 2) by ring, zpow_neg, div_eq_mul_inv]
    have rhs_eq : (varEps K N ^ 2)⁻¹ * varC K N ^ 4 * varEps K N ^ 2 / varC K N ^ 4 = 1 := by
      field_simp
    rw [lhs_eq, rhs_eq] at hm
    rw [hm, sub_self]
  · rw [hqp] at h
    have hm := congrArg (fun x ↦ x * (varEps K N ^ 2 / (varEps K N / varC K N) ^ 4)) h
    have hd_ne : varEps K N / varC K N ≠ 0 := div_ne_zero he_ne hc_ne
    have rhs_eq : (varEps K N ^ 2)⁻¹ * (varEps K N / varC K N) ^ 4 *
        (varEps K N ^ 2 / (varEps K N / varC K N) ^ 4) = 1 := by field_simp
    have lhs_eq : varEps K N ^ (2 * (N : ℤ) - 3) * (varEps K N / varC K N) ^ (6 - 4 * (N : ℤ)) *
        (varEps K N ^ 2 / (varEps K N / varC K N) ^ 4) =
        (varEps K N ^ (2 * (N : ℤ) - 1) / varC K N ^ (4 * (N : ℤ) - 2))⁻¹ := by
      rw [← mul_div_assoc, mul_right_comm, ← zpow_ofNat (varEps K N) 2, ← zpow_add₀ he_ne,
        show (2 * (N : ℤ) - 3) + (2 : ℤ) = 2 * (N : ℤ) - 1 by ring,
        mul_div_assoc, ← zpow_ofNat (varEps K N / varC K N) 4, ← zpow_sub₀ hd_ne,
        show (6 - 4 * (N : ℤ)) - (4 : ℤ) = 2 - 4 * (N : ℤ) by ring,
        div_zpow, ← mul_div_assoc, ← zpow_add₀ he_ne,
        show (2 * (N : ℤ) - 1) + (2 - 4 * (N : ℤ)) = -(2 * (N : ℤ) - 1) by ring,
        show (2 - 4 * (N : ℤ) : ℤ) = -(4 * (N : ℤ) - 2) by ring,
        zpow_neg, zpow_neg, inv_div_inv, inv_div]
    rw [lhs_eq, rhs_eq] at hm
    rw [inv_eq_one.mp hm, sub_self]

/-- Agreement between `(univParams K N).aExt` and `varAExt K N`. -/
@[simp] theorem univParams_aExt : (univParams K N).aExt = varAExt K N := by
  funext k
  have hshift : ∀ r d : ℤ,
      (univParams K N).aExt (r + (2 * (N : ℤ) + 1) * d) = (univParams K N).aExt r ∧
      varAExt K N (r + (2 * (N : ℤ) + 1) * d) = varAExt K N r := fun r d ↦ by
    induction d using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show r + (2 * (N : ℤ) + 1) * (m + 1) =
        (r + (2 * (N : ℤ) + 1) * m) + (2 * (N : ℤ) + 1) by ring,
        StaircaseParams.aExt_add_period, varAExt_add_period]
      exact ih
    | pred m ih =>
      rw [show r + (2 * (N : ℤ) + 1) * (-(m : ℤ) - 1) =
        (r + (2 * (N : ℤ) + 1) * (-m)) - (2 * (N : ℤ) + 1) by ring,
        StaircaseParams.aExt_sub_period, varAExt_sub_period]
      exact ih
  set M : ℤ := 2 * (N : ℤ) + 1
  have hM : 0 < M := by omega
  have hr_lt : (k % M).toNat < 2 * N + 1 := by
    have := Int.emod_nonneg k (ne_of_gt hM); have := Int.emod_lt_of_pos k hM; omega
  have hk : k = ((k % M).toNat : ℤ) + M * (k / M) := by
    have := Int.toNat_of_nonneg (Int.emod_nonneg k (ne_of_gt hM))
    linarith [Int.emod_add_mul_ediv k M]
  rw [hk, (hshift _ _).1, (hshift _ _).2,
    StaircaseParams.aExt_natCast _ hr_lt, varAExt_natCast hr_lt, univParams_a]

/-- Universal 1D ratio sequence $f(l) = \pi^{l-1}(f_1)$ in `RatFuncN K N`. -/
noncomputable def ratF (hN : 1 ≤ N) (l : ℤ) : RatFuncN K N :=
  (piEquiv (K := K) hN ^ (l - 1)) (varF K N ⟨0, by omega⟩)

/-- Definitional unfolding of `ratF`. -/
theorem ratF_def (hN : 1 ≤ N) (l : ℤ) :
    ratF (K := K) hN l = (piEquiv (K := K) hN ^ (l - 1)) (varF K N ⟨0, by omega⟩) := by rfl

/-- Every value `ratF hN l` ($l \in \mathbb{Z}$) is nonzero in `RatFuncN K N`. -/
@[simp] theorem ratF_ne_zero (hN : 1 ≤ N) (l : ℤ) : ratF (K := K) hN l ≠ 0 :=
  (map_ne_zero (piEquiv (K := K) hN ^ (l - 1))).mpr (varF_ne_zero _)

/-- Action of `piEquiv` on `ratF` shifts the lattice index by $+1$. -/
@[simp] theorem piEquiv_ratF (hN : 1 ≤ N) (l : ℤ) :
    piEquiv (K := K) hN (ratF hN l) = ratF hN (l + 1) := by
  rw [ratF_def, ratF_def, ← AlgEquiv.mul_apply, ← zpow_one_add]
  congr 2; ring

/-- Action of `(piEquiv hN).symm` on `ratF` shifts the lattice index by $-1$. -/
@[simp] theorem piEquiv_symm_ratF (hN : 1 ≤ N) (l : ℤ) :
    (piEquiv (K := K) hN).symm (ratF hN l) = ratF hN (l - 1) := by
  apply (piEquiv (K := K) hN).injective
  rw [AlgEquiv.apply_symm_apply, piEquiv_ratF, sub_add_cancel]

/-- On `{1, ..., 2N}`, `ratF hN (i.1 + 1)` coincides with the coordinate `varF K N i`. -/
@[simp] theorem ratF_natCast (hN : 1 ≤ N) (i : Fin (2 * N)) :
    ratF (K := K) hN (i.1 + 1) = varF K N i := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero =>
    change ratF hN 1 = varF K N ⟨0, hm⟩
    rw [ratF_def, sub_self, zpow_zero, AlgEquiv.one_apply]
  | succ m ih =>
    have hm' : m < 2 * N := by omega
    have hstep := piEquiv_ratF (K := K) hN ((m : ℤ) + 1)
    rw [ih hm', piEquiv_varF hN ⟨m, hm'⟩] at hstep
    simp only [hm, ↓reduceDIte] at hstep
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hstep.symm

private theorem piEquiv_gammaSeq_varC (hN : 1 ≤ N) (l : ℤ) :
    piEquiv (K := K) hN (gammaSeq (varC K N) l) = gammaSeq (varC K N) (l + 1) := by
  by_cases hl : Even l
  · have hl1 : ¬ Even (l + 1) := by rw [Int.even_add_one]; exact not_not.mpr hl
    rw [gammaSeq_even hl, gammaSeq_odd hl1, piEquiv_varC]
  · have hl1 : Even (l + 1) := by rwa [Int.even_add_one]
    rw [gammaSeq_odd hl, gammaSeq_even hl1, map_inv₀, piEquiv_varC, inv_inv]

private theorem ratF_redFOdeEq_step_iff (hN : 1 ≤ N) (l : ℤ) :
    redFOdeEq N (varAExt K N) (varB K N) (varC K N) (varQ K N) (ratF (K := K) hN) l ↔
      redFOdeEq N (varAExt K N) (varB K N) (varC K N) (varQ K N) (ratF (K := K) hN) (l + 1) := by
  rw [redFOdeEq_def, redFOdeEq_def, ← (piEquiv (K := K) hN).injective.eq_iff]
  simp only [map_add, map_mul, map_pow, map_neg, map_div₀, map_prod, map_zpow₀,
    piEquiv_ratF, piEquiv_gammaSeq_varC, piEquiv_varQ, piEquiv_varAExt, piEquiv_varB]
  have ho : (∏ x ∈ Finset.Icc 1 (N - 1), ratF (K := K) hN (l + 2 * (x : ℤ) + 1 + 1)) =
      ∏ x ∈ Finset.Icc 1 (N - 1), ratF hN (l + 1 + 2 * (x : ℤ) + 1) :=
    Finset.prod_congr rfl fun x _ ↦ congrArg (ratF hN) (by ring)
  have he : (∏ x ∈ Finset.Icc 1 N, ratF (K := K) hN (l + 2 * (x : ℤ) + 1)) =
      ∏ x ∈ Finset.Icc 1 N, ratF hN (l + 1 + 2 * (x : ℤ)) :=
    Finset.prod_congr rfl fun x _ ↦ congrArg (ratF hN) (by ring)
  have ha : (∏ x ∈ Finset.Icc 1 (2 * N - 1), varAExt K N (l + (x : ℤ) + 1) ^ (2 * N - x)) =
      ∏ x ∈ Finset.Icc 1 (2 * N - 1), varAExt K N (l + 1 + (x : ℤ)) ^ (2 * N - x) :=
    Finset.prod_congr rfl fun x _ ↦ congrArg (· ^ (2 * N - x)) (congrArg (varAExt K N) (by ring))
  have hq : varQ K N ^ (l + 2 * (N : ℤ)) * varQ K N = varQ K N ^ (l + 1 + 2 * (N : ℤ)) := by
    rw [← zpow_add_one₀ varQ_ne_zero]; congr 1; ring
  have hrhs : varQ K N ^ (l + 2 * (N : ℤ)) * varAExt K N (l + 1) * (varQ K N * varB K N) *
      gammaSeq (varC K N) (l + 1) ^ 3 =
      varQ K N ^ (l + 1 + 2 * (N : ℤ)) * varAExt K N (l + 1) * varB K N *
        gammaSeq (varC K N) (l + 1) ^ 3 := by
    linear_combination varAExt K N (l + 1) * varB K N * gammaSeq (varC K N) (l + 1) ^ 3 * hq
  rw [ho, he, ha, hrhs, show l + 2 * (N : ℤ) + 1 + 1 = l + 1 + 2 * (N : ℤ) + 1 by ring]

private theorem prod_Icc_one_eq_fin {M : Type*} [CommMonoid M] (m : ℕ) (g : ℕ → M) :
    (∏ k ∈ Finset.Icc 1 m, g k) = ∏ i : Fin m, g (i.1 + 1) := by
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ g (i + 1))]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

/-- The sequence `ratF hN` satisfies `redFOdeEq` for all $l \in \mathbb{Z}$. -/
theorem ratF_redFOdeEq (hN : 1 ≤ N) (l : ℤ) :
    redFOdeEq N (varAExt K N) (varB K N) (varC K N) (varQ K N) (ratF (K := K) hN) l := by
  induction l using Int.induction_on with
  | zero =>
    rw [redFOdeEq_def]
    simp only [zero_add, gammaSeq_even Even.zero]
    have hf2N1 : ratF (K := K) hN (2 * (N : ℤ) + 1) =
        piEquiv hN (varF K N ⟨2 * N - 1, by omega⟩) := by
      rw [← ratF_natCast hN ⟨2 * N - 1, by omega⟩, piEquiv_ratF]
      congr 1; dsimp; omega
    have hfo : ratF (K := K) hN 1 * (∏ k ∈ Finset.Icc 1 (N - 1), ratF hN (2 * (k : ℤ) + 1)) =
        ∏ m : Fin N, varF K N ⟨2 * m.1, by omega⟩ := by
      rw [prod_Icc_one_eq_fin, ← Equiv.prod_comp (finCongr (by omega : (N - 1) + 1 = N))
        (fun m : Fin N ↦ varF K N ⟨2 * m.1, by omega⟩), Fin.prod_univ_succ]
      refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun i _ ↦ ?_)
      · simpa using ratF_natCast (K := K) hN ⟨0, by omega⟩
      · simp only [finCongr_apply, Fin.val_cast, Fin.val_succ]
        have hm := ratF_natCast (K := K) hN ⟨2 * (i.1 + 1), by omega⟩
        dsimp only at hm
        rw [← hm]; congr 1
    have hfe : (∏ k ∈ Finset.Icc 1 N, ratF (K := K) hN (2 * (k : ℤ))) =
        ∏ m : Fin N, varF K N ⟨2 * m.1 + 1, by omega⟩ := by
      rw [prod_Icc_one_eq_fin]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hm := ratF_natCast (K := K) hN ⟨2 * m.1 + 1, by omega⟩
      dsimp only at hm
      rw [← hm]; congr 1
    have haprod : (∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) =
        (∏ k : Fin (2 * N), varA K N k) *
          ∏ k ∈ Finset.Icc 1 (2 * N - 1), varAExt K N (k : ℤ) ^ (2 * N - k) := by
      rw [prod_Icc_one_eq_fin,
        ← Equiv.prod_comp (finCongr (by omega : (2 * N - 1) + 1 = 2 * N))
          (fun k : Fin (2 * N) ↦ varA K N k ^ (2 * N - k.1)),
        ← Equiv.prod_comp (finCongr (by omega : (2 * N - 1) + 1 = 2 * N)) (varA K N),
        Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, finCongr_apply, Fin.val_cast]
      rw [show 2 * N - (2 * N - 1) = 1 by omega, pow_one, mul_right_comm _ (varA K N _),
        ← Finset.prod_mul_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_)
      have hi : i.1 < 2 * N := by omega
      have hfin : Fin.cast (by omega : (2 * N - 1) + 1 = 2 * N) i.castSucc = ⟨i.1, hi⟩ :=
        Fin.ext (by simp)
      have hae : varAExt K N ((i.1 + 1 : ℕ) : ℤ) = varA K N ⟨i.1, hi⟩ := by
        simpa [Nat.cast_add, Nat.cast_one] using varAExt_succ_nat (K := K) (N := N) ⟨i.1, hi⟩
      rw [hfin, hae, ← pow_succ', show 2 * N - (i.1 + 1) + 1 = 2 * N - i.1 by omega]
    have hq_pow : varT K N ^ ((2 * N - 1) * (2 * N + 1)) = varQ K N ^ (2 * N) * varQ K N := by
      have hq1 : varQ K N = varT K N ^ (2 * N - 1) := by
        change varT K N ^ (2 * (N : ℤ) - 1) = varT K N ^ (2 * N - 1)
        rw [← zpow_natCast]; congr 1; omega
      rw [hq1, ← pow_succ, ← pow_mul]
    rw [show 2 * (N : ℤ) = ((2 * N : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      varAExt_zero, mul_assoc (ratF hN (((2 * N : ℕ) : ℤ) + 1)), hfo, hfe,
      show (((2 * N : ℕ) : ℤ) + 1) = 2 * (N : ℤ) + 1 by push_cast; rfl, hf2N1, piEquiv_varF]
    simp only [show ¬ (2 * N - 1) + 1 < 2 * N by omega, ↓reduceDIte]
    have hP_ne : (∏ k : Fin (2 * N), varA K N k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ varA_ne_zero k
    have hI_ne : (∏ k ∈ Finset.Icc 1 (2 * N - 1), varAExt K N (k : ℤ) ^ (2 * N - k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (varAExt_ne_zero _)
    have hFO_ne : (∏ m : Fin N, varF K N ⟨2 * m.1, by omega⟩) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m _ ↦ varF_ne_zero _
    have ha0_mul : varA0 K N * ∏ k : Fin (2 * N), varA K N k = varQ K N :=
      div_mul_cancel₀ _ hP_ne
    rw [haprod, hq_pow]
    field_simp
    rw [← ha0_mul]; ring
  | succ m ih => exact (ratF_redFOdeEq_step_iff hN m).mp ih
  | pred m ih =>
    have h := ratF_redFOdeEq_step_iff (K := K) hN (-(m : ℤ) - 1)
    rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at h
    exact h.mpr ih

/-- Universal coupled ratio tuple $(g_1, \dots, g_{2N})$ in `RatFuncN K N`. -/
noncomputable def ratG (_hN : 1 ≤ N) : Fin (2 * N) → RatFuncN K N :=
  solveGTuple N (varAFin K N) (varB K N) (varC K N) (varQ K N) (varEps K N) (varF K N)

/-- Definitional unfolding of `ratG`. -/
theorem ratG_def (hN : 1 ≤ N) :
    ratG (K := K) hN =
      solveGTuple N (varAFin K N) (varB K N) (varC K N) (varQ K N) (varEps K N) (varF K N) := by
  rfl

private noncomputable def univUNat (hN : 1 ≤ N) : ℕ → RatFuncN K N
  | 0 => 1
  | 1 => 1
  | m + 2 => univUNat hN m / ratF hN ((m : ℤ) + 1)

private noncomputable def univUNeg (hN : 1 ≤ N) : ℕ → RatFuncN K N
  | 0 => ratF hN 0
  | 1 => ratF hN (-1)
  | m + 2 => univUNeg hN m * ratF hN (-(m : ℤ) - 2)

/-- Universal 1D staircase sequence $U(l)$ ($l \in \mathbb{Z}$) with $U(0) = U(1) = 1$ and
$U(l - 1) / U(l + 1) = f(l)$. -/
noncomputable def univU (hN : 1 ≤ N) : ℤ → RatFuncN K N
  | Int.ofNat m => univUNat hN m
  | Int.negSucc m => univUNeg hN m

/-- Base value `univU hN 0 = 1`. -/
@[simp] theorem univU_zero (hN : 1 ≤ N) : univU (K := K) hN 0 = 1 := by rfl

/-- Base value `univU hN 1 = 1`. -/
@[simp] theorem univU_one (hN : 1 ≤ N) : univU (K := K) hN 1 = 1 := by rfl

private theorem univUNat_ne_zero (hN : 1 ≤ N) : ∀ m : ℕ, univUNat (K := K) hN m ≠ 0
  | 0 => one_ne_zero
  | 1 => one_ne_zero
  | m + 2 => div_ne_zero (univUNat_ne_zero hN m) (ratF_ne_zero hN _)

private theorem univUNeg_ne_zero (hN : 1 ≤ N) : ∀ m : ℕ, univUNeg (K := K) hN m ≠ 0
  | 0 => ratF_ne_zero hN 0
  | 1 => ratF_ne_zero hN (-1)
  | m + 2 => mul_ne_zero (univUNeg_ne_zero hN m) (ratF_ne_zero hN _)

/-- Every entry `univU hN l` ($l \in \mathbb{Z}$) is nonzero in `RatFuncN K N`. -/
@[simp] theorem univU_ne_zero (hN : 1 ≤ N) (l : ℤ) : univU (K := K) hN l ≠ 0 := by
  cases l with
  | ofNat m => exact univUNat_ne_zero hN m
  | negSucc m => exact univUNeg_ne_zero hN m

private theorem univU_sub_one_eq (hN : 1 ≤ N) (l : ℤ) :
    univU (K := K) hN (l - 1) = univU hN (l + 1) * ratF hN l := by
  cases l with
  | ofNat m =>
    cases m with
    | zero =>
      change univUNeg (K := K) hN 0 = univUNat (K := K) hN 1 * ratF (K := K) hN 0
      dsimp only [univUNeg, univUNat]; rw [one_mul]
    | succ m =>
      have hsub : Int.ofNat (m + 1) - 1 = Int.ofNat m := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
      have hadd : Int.ofNat (m + 1) + 1 = Int.ofNat (m + 2) := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
      have hmid : Int.ofNat (m + 1) = (m : ℤ) + 1 := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [hsub, hadd, hmid]
      change univUNat (K := K) hN m =
        univUNat (K := K) hN (m + 2) * ratF (K := K) hN ((m : ℤ) + 1)
      dsimp only [univUNat]
      exact (div_mul_cancel₀ _ (ratF_ne_zero hN _)).symm
  | negSucc m =>
    cases m with
    | zero =>
      change univUNeg (K := K) hN 1 = univUNat (K := K) hN 0 * ratF (K := K) hN (-1)
      dsimp only [univUNeg, univUNat]; rw [one_mul]
    | succ m =>
      have hsub : Int.negSucc (m + 1) - 1 = Int.negSucc (m + 2) := by
        simp only [Int.negSucc_eq]; omega
      have hadd : Int.negSucc (m + 1) + 1 = Int.negSucc m := by
        simp only [Int.negSucc_eq]; omega
      rw [hsub, hadd]
      change univUNeg (K := K) hN (m + 2) =
        univUNeg (K := K) hN m * ratF (K := K) hN (Int.negSucc (m + 1))
      dsimp only [univUNeg]
      exact congrArg (univUNeg hN m * ratF hN ·) (by simp only [Int.negSucc_eq]; omega)

/-- The difference ratio `seqRatio (univU hN)` equals `ratF hN` everywhere on $\mathbb{Z}$. -/
theorem seqRatio_univU (hN : 1 ≤ N) (l : ℤ) :
    seqRatio (univU (K := K) hN) l = ratF hN l := by
  rw [seqRatio_apply, univU_sub_one_eq (K := K) hN,
    mul_div_cancel_left₀ _ (univU_ne_zero (K := K) hN _)]

/-- The universal sequence `univU hN` satisfies `ode1DA` for all $l \in \mathbb{Z}$. -/
theorem univU_ode1DA (hN : 1 ≤ N) (l : ℤ) :
    ode1DA N (univParams K N).α (univParams K N).β₀ (univParams K N).γ (univParams K N).δ
      (univU hN) l := by
  rw [ode1DA_iff_redFOdeEq hN (univParams_nonzero (K := K) (N := N)) (univU_ne_zero hN) l,
    univParams_aExt, univParams_b, univParams_c, univParams_q,
    show seqRatio (univU (K := K) hN) = ratF hN from funext (seqRatio_univU hN)]
  exact ratF_redFOdeEq hN l

end UniversalParamsAndRatios

end Papers.arxiv_2312_16431
