module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bairrington, "Bonded Trajectories
   of the $3x+\gamma$ Problem", arXiv:2310.07071 (v1), https://arxiv.org/abs/2310.07071.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGroup.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2310_07071.Defs

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Block
import Papers.arxiv_2310_07071.SeqProdMatrix
import Papers.arxiv_2310_07071.Trajectories

/-!
# Ratio Bounds, Stars-and-Bars Count, SL Transforms, and Stochastic Group

This module formalizes Sections 4.2, 4.3, and 4.4 of Chapter 4 ("Perspectives") of
`arXiv:2310.07071v1` under standard Lean axioms: the repaired non-strict Stars-and-Bars upper
bound on odd-starting integral loops (together with a counterexample to the literal strict
inequality), sharp zero-to-one ratio bounds $\ln 3 / \ln 2 < \rho / \nu \le 2$ for $3x+1$
integral loops, determinant and resolvent identities for $\mathcal{D}_n - 3 I_\nu$, the
$\mathrm{SL}(\nu, \mathbb{R})$ loop transformation, the $\mathcal{M}_{\tilde{n}}
\mathcal{M}_n^{-1}$ one-row-sum transformation, and Poole's stochastic group $S(\nu, \mathbb{R})$
over a field.

## Main declarations

- `Papers.arxiv_2310_07071.oddIntegralLoopStarts`,
  `Papers.arxiv_2310_07071.one_le_loopGapVec`,
  `Papers.arxiv_2310_07071.oddIntegralLoopStarts_finite`,
  `Papers.arxiv_2310_07071.ncard_oddIntegralLoopStarts_le_choose`,
  `Papers.arxiv_2310_07071.errata_starsAndBars_strict_lt_counterexample`: repaired non-strict
  Stars-and-Bars bound $\le \binom{\rho - 1}{\nu - 1}$ for odd-starting integral loops of fixed odd
  $\gamma$, and counterexample to strict `<`.
- `Papers.arxiv_2310_07071.prod_three_mul_integralLoopVec_add_one`,
  `Papers.arxiv_2310_07071.collatz_one_zeroCount_div_oneCount_bounds`,
  `Papers.arxiv_2310_07071.collatz_one_ratio_bound_tight`: product identity and sharp bounds
  $\ln 3 / \ln 2 < \rho / \nu \le 2$ for $3x+1$ integral loops.
- `Papers.arxiv_2310_07071.loopMatrixDReal`, `Papers.arxiv_2310_07071.loopMatrixMReal`,
  `Papers.arxiv_2310_07071.integralLoopVecReal`: real casts of $\mathcal{D}_n$, $\mathcal{M}_n$,
  and $[n]$.
- `Papers.arxiv_2310_07071.loopMatrixD_sub_three_mulVec`,
  `Papers.arxiv_2310_07071.det_loopMatrixD_sub_three`,
  `Papers.arxiv_2310_07071.isUnit_loopMatrixDReal_sub_three`,
  `Papers.arxiv_2310_07071.integralLoopVecReal_eq_sum_loopMatrixDReal_pow`,
  `Papers.arxiv_2310_07071.integralLoopVecReal_eq_smul_loopMatrixDReal_sub_three_inv`,
  `Papers.arxiv_2310_07071.integralLoopVecReal_loopMatrixDReal_identities`,
  `Papers.arxiv_2310_07071.slLoopTransform`,
  `Papers.arxiv_2310_07071.integralLoopVecReal_eq_slLoopTransform_mulVec`: resolvent identities
  and $\mathrm{SL}(\nu, \mathbb{R})$ loop transformations.
- `Papers.arxiv_2310_07071.loopMatrixMReal_mulVec_threeVec`,
  `Papers.arxiv_2310_07071.integralLoopVecReal_eq_smul_loopMatrixMReal_mulVec`,
  `Papers.arxiv_2310_07071.isUnit_loopMatrixM_complex_iff`,
  `Papers.arxiv_2310_07071.ors_loop_transform`,
  `Papers.arxiv_2310_07071.loopMatrixMReal_inv_row_sum`,
  `Papers.arxiv_2310_07071.row_sum_loopMatrixMReal_mul_inv`,
  `Papers.arxiv_2310_07071.IsFieldStochasticMatrix`,
  `Papers.arxiv_2310_07071.isFieldStochasticMatrix_of_mem_colStochastic`,
  `Papers.arxiv_2310_07071.stochasticGroup`,
  `Papers.arxiv_2310_07071.orsTransposeGL`,
  `Papers.arxiv_2310_07071.transpose_ors_mem_stochasticGroup`: row-sum identities and the
  stochastic group $S(n, F)$ over a field.

## Source correspondence

- `Thesis_wo_USTC.tex` (`arXiv:2310.07071v1`):
  - `L2647-2651`: `oddIntegralLoopStarts`, `ncard_oddIntegralLoopStarts_le_choose`,
    `errata_starsAndBars_strict_lt_counterexample`.
  - `L2655-2694`: `prod_three_mul_integralLoopVec_add_one`,
    `collatz_one_zeroCount_div_oneCount_bounds`, `collatz_one_ratio_bound_tight`.
  - `\label{dd_n}` / `\label{central}` (`L2793-2818`): `loopMatrixD_sub_three_mulVec`,
    `det_loopMatrixD_sub_three`, `integralLoopVecReal_loopMatrixDReal_identities`.
  - `\label{sl}` (`L2832-2843`): `slLoopTransform`, `integralLoopVecReal_eq_slLoopTransform_mulVec`.
  - `\label{ors}` (`L2868-2878`), `\label{one_zero}` (`L2897`), `\label{one_sum}` (`L2904`),
    `L2964-2976`: `ors_loop_transform`, `loopMatrixMReal_inv_row_sum`,
    `row_sum_loopMatrixMReal_mul_inv`, `IsFieldStochasticMatrix`, `stochasticGroup`,
    `transpose_ors_mem_stochasticGroup`.

## Formalization Notes

Section 4.2 (`Thesis_wo_USTC.tex:2647-2651`) states `# {integral loops with ρ zeros and ν ones}
< \binom{ρ - 1}{ν - 1}` for `2^ρ - 3^ν ≥ 0` without fixing `γ` or odd starts and with strict
`<`. `errata_starsAndBars_strict_lt_counterexample` shows that for fixed `γ = 1` at `ρ = 2, ν = 1`
the odd-starting loop set `{1}` has cardinality `1 = \binom{1}{0}` (refuting `<`), and across
varying odd `γ = k` every odd `k` gives an integral loop of type `(ρ = 2, ν = 1)`.
`ncard_oddIntegralLoopStarts_le_choose` proves the repaired non-strict bound
`≤ \binom{ρ - 1}{ν - 1}` for odd-starting integral loops of fixed odd `γ`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2310_07071

private def cycSuccEquiv (ν : ℕ) : Fin ν ≃ Fin ν where
  toFun j := ⟨(j.val + 1) % ν, Nat.mod_lt _ (Fin.pos j)⟩
  invFun j := ⟨(j.val + ν - 1) % ν, Nat.mod_lt _ (Fin.pos j)⟩
  left_inv j := Fin.ext <| by
    dsimp only; have hpos : 0 < ν := Fin.pos j
    rw [show (j.val + 1) % ν + ν - 1 = (j.val + 1) % ν + (ν - 1) by omega, Nat.mod_add_mod,
      show j.val + 1 + (ν - 1) = j.val + ν by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  right_inv j := Fin.ext <| by
    dsimp only; have hpos : 0 < ν := Fin.pos j
    rw [Nat.mod_add_mod, show j.val + ν - 1 + 1 = j.val + ν by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]

private lemma reindex_sub_nsmul_one {m n : Type*} [DecidableEq m] [DecidableEq n]
    {R : Type*} [Ring R] (e : m ≃ n) (A : Matrix m m R) (c : ℕ) :
    Matrix.reindex e e A - c • 1 = Matrix.reindex e e (A - c • 1) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-! ### Ratio Bounds for $3x+1$ Integral Loops -/

/-- Along an integral loop of minimal length $N$ started by an odd integer $n$ for the $3x+1$
map, the product $\prod_{j=0}^{\nu-1} (3 [n]_j + 1)$ equals $2^\rho \prod_{j=0}^{\nu-1} [n]_j$. -/
theorem prod_three_mul_integralLoopVec_add_one {n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength 1 n N) :
    ∏ j : Fin (oneCount 1 n N), (3 * integralLoopVec 1 n N j + 1) =
      (2 : ℤ) ^ zeroCount 1 n N * ∏ j : Fin (oneCount 1 n N), integralLoopVec 1 n N j := by
  have hstep : ∀ j : Fin (oneCount 1 n N), 3 * integralLoopVec 1 n N j + 1 =
      (2 : ℤ) ^ loopGapVec 1 n N j * integralLoopVec 1 n N (cycSuccEquiv (oneCount 1 n N) j) :=
    fun j ↦ by
      simpa [cycSuccEquiv] using (two_pow_loopGapVec_mul_integralLoopVec_succ hn hloop j).symm
  simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_loopGapVec_eq_zeroCount hn,
    Equiv.prod_comp (cycSuccEquiv (oneCount 1 n N)) (integralLoopVec 1 n N)]

/-- Along any integral loop of minimal length $N$ started by an odd integer $n$ for the $3x+1$
map, the ratio $\rho / \nu$ of zeros to ones satisfies $\ln 3 / \ln 2 < \rho / \nu \le 2$. -/
theorem collatz_one_zeroCount_div_oneCount_bounds {n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength 1 n N) :
    Real.log 3 / Real.log 2 < (zeroCount 1 n N : ℝ) / (oneCount 1 n N : ℝ) ∧
      (zeroCount 1 n N : ℝ) / (oneCount 1 n N : ℝ) ≤ 2 := by
  set ν := oneCount 1 n N
  set ρ := zeroCount 1 n N
  have hν : 0 < ν := oneCount_pos_of_startsIntegralLoopOfLength hn.pos hloop
  have hνR : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · have hpow : (3 : ℝ) ^ ν < (2 : ℝ) ^ ρ := by
      exact_mod_cast three_pow_lt_two_pow_of_startsIntegralLoopOfLength (by decide : Odd 1)
        hn.pos hloop
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_lt_div_iff₀ hlog2 hνR]
    linarith
  · have hx_pos : ∀ j : Fin ν, 1 ≤ integralLoopVec 1 n N j := fun j ↦ by
      rw [integralLoopVec_apply]
      have hpos := collatzGamma_iterate_pos (γ := 1) hn.pos (oddIndex 1 n N j)
      omega
    have hprod_pos : 0 < ∏ j : Fin ν, integralLoopVec 1 n N j :=
      Finset.prod_pos fun j _ ↦ lt_of_lt_of_le Int.zero_lt_one (hx_pos j)
    have hle_prod : ∏ j : Fin ν, (3 * integralLoopVec 1 n N j + 1) ≤
        ∏ j : Fin ν, (4 * integralLoopVec 1 n N j) := by
      have : ∀ s : Finset (Fin ν), ∏ j ∈ s, (3 * integralLoopVec 1 n N j + 1) ≤
          ∏ j ∈ s, (4 * integralLoopVec 1 n N j) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          refine mul_le_mul (by have := hx_pos a; omega) ih
            (Finset.prod_nonneg fun j _ ↦ by have := hx_pos j; omega)
            (by have := hx_pos a; omega)
      exact this Finset.univ
    rw [prod_three_mul_integralLoopVec_add_one hn hloop, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show (4 : ℤ) ^ ν = (2 : ℤ) ^ (2 * ν) by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]]
      at hle_prod
    have hρ_le : ρ ≤ 2 * ν := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (by exact_mod_cast le_of_mul_le_mul_right hle_prod hprod_pos)
    rw [div_le_iff₀ hνR]
    exact_mod_cast hρ_le

/-- Sharpness of the upper ratio bound $\rho / \nu \le 2$ on the $3x+1$ cycle $(1, 4, 2)$ of
minimal length $3$, where $\nu = 1$ and $\rho = 2$. -/
theorem collatz_one_ratio_bound_tight :
    StartsIntegralLoopOfLength 1 1 3 ∧
      (zeroCount 1 1 3 : ℝ) / (oneCount 1 1 3 : ℝ) = 2 := by
  have h1 : collatzGamma 1 1 = 4 := collatzGamma_of_odd 1 (by decide)
  have h2 : collatzGamma 1 4 = 2 := collatzGamma_of_even 1 (by decide)
  have h3 : collatzGamma 1 2 = 1 := collatzGamma_of_even 1 (by decide)
  have hit1 : (collatzGamma 1)^[1] 1 = 4 := h1
  have hit2 : (collatzGamma 1)^[2] 1 = 2 := by rw [Function.iterate_succ_apply', hit1, h2]
  have hit3 : (collatzGamma 1)^[3] 1 = 1 := by rw [Function.iterate_succ_apply', hit2, h3]
  have hloop : StartsIntegralLoopOfLength 1 1 3 := by
    rw [startsIntegralLoopOfLength_iff]
    refine ⟨by decide, hit3, fun i hi hlt ↦ ?_⟩
    interval_cases i <;> [rw [hit1]; rw [hit2]] <;> omega
  have hone : oneCount 1 1 3 = 1 := by
    rw [oneCount_def, oneIndicesFinset_def, show Finset.range 3 = {0, 1, 2} by decide]
    simp only [Finset.filter_insert, Finset.filter_singleton, charTraj_def, Function.iterate_zero,
      id_eq, hit1, hit2]; decide
  have hzero : zeroCount 1 1 3 = 2 := by have hp := zeroCount_add_oneCount 1 1 3; omega
  exact ⟨hloop, by rw [hzero, hone]; norm_num⟩

/-! ### Stars-and-Bars Upper Bound on Odd-Starting Integral Loops -/

/-- The set of odd positive integers $n$ starting an integral loop of minimal length $\rho + \nu$
for $C_\gamma$ whose characteristic period contains $\rho$ zeros and $\nu$ ones. -/
def oddIntegralLoopStarts (γ ρ ν : ℕ) : Set ℕ :=
  {n : ℕ | Odd n ∧ StartsIntegralLoopOfLength γ n (ρ + ν) ∧
    zeroCount γ n (ρ + ν) = ρ ∧ oneCount γ n (ρ + ν) = ν}

@[simp, grind =]
theorem mem_oddIntegralLoopStarts {γ ρ ν n : ℕ} :
    n ∈ oddIntegralLoopStarts γ ρ ν ↔
      Odd n ∧ StartsIntegralLoopOfLength γ n (ρ + ν) ∧
        zeroCount γ n (ρ + ν) = ρ ∧ oneCount γ n (ρ + ν) = ν := by rfl

/-- For odd $\gamma$ and an odd integer $n$ starting an integral loop of minimal length $N$, every
post-odd zero-gap $m_{j+1}$ is at least $1$, because $3 [n]_j + \gamma$ is even. -/
theorem one_le_loopGapVec {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) (j : Fin (oneCount γ n N)) :
    1 ≤ loopGapVec γ n N j := by
  by_contra hlt
  have hm0 : loopGapVec γ n N j = 0 := by omega
  have hrec := two_pow_loopGapVec_mul_integralLoopVec_succ hn hloop j
  rw [hm0, pow_zero, one_mul] at hrec
  have hodd_next : Odd ((collatzGamma γ)^[oddIndex γ n N
      ⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩] n) :=
    odd_iterate_oddIndex γ n N _
  have hodd_cur : Odd ((collatzGamma γ)^[oddIndex γ n N j] n) :=
    odd_iterate_oddIndex γ n N j
  have heven : Even (3 * (collatzGamma γ)^[oddIndex γ n N j] n + γ) := by
    obtain ⟨a, ha⟩ := hodd_cur; obtain ⟨b, hb⟩ := hγ
    exact ⟨3 * a + b + 2, by omega⟩
  obtain ⟨c, hc⟩ := heven
  have hlhs_eq : (collatzGamma γ)^[oddIndex γ n N
      ⟨(j.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos j)⟩] n = 2 * c := by
    rw [integralLoopVec_apply, integralLoopVec_apply] at hrec; omega
  obtain ⟨d, hd⟩ := hodd_next
  omega

private def gapShiftTuple (γ ρ ν n : ℕ) : Fin ν → ℕ :=
  if h : oneCount γ n (ρ + ν) = ν then
    fun j ↦ loopGapVec γ n (ρ + ν) (j.cast h.symm) - 1
  else 0

private lemma gapShiftTuple_mem_antidiagonalTuple {γ ρ ν n : ℕ} (hγ : Odd γ)
    (hn : n ∈ oddIntegralLoopStarts γ ρ ν) :
    ν ≤ ρ ∧ gapShiftTuple γ ρ ν n ∈ Finset.Nat.antidiagonalTuple ν (ρ - ν) := by
  obtain ⟨hn_odd, hloop, hzero, hone⟩ := hn
  have hge1 : ∀ j : Fin ν, 1 ≤ loopGapVec γ n (ρ + ν) (j.cast hone.symm) :=
    fun j ↦ one_le_loopGapVec hγ hn_odd hloop _
  have hsum_gaps : ∑ j : Fin ν, loopGapVec γ n (ρ + ν) (j.cast hone.symm) = ρ := by
    have heq := Fintype.sum_equiv (finCongr hone.symm)
      (fun j : Fin ν ↦ loopGapVec γ n (ρ + ν) (j.cast hone.symm))
      (loopGapVec γ n (ρ + ν)) fun _ ↦ rfl
    rw [heq, sum_loopGapVec_eq_zeroCount hn_odd, hzero]
  have hplus : (∑ j : Fin ν, gapShiftTuple γ ρ ν n j) + ν = ρ := by
    have hadd : ∀ j : Fin ν,
        gapShiftTuple γ ρ ν n j + 1 = loopGapVec γ n (ρ + ν) (j.cast hone.symm) := by
      intro j
      simp only [gapShiftTuple, hone, ↓reduceDIte]
      exact Nat.sub_add_cancel (hge1 j)
    calc (∑ j : Fin ν, gapShiftTuple γ ρ ν n j) + ν
        = ∑ j : Fin ν, (gapShiftTuple γ ρ ν n j + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
      _ = ∑ j : Fin ν, loopGapVec γ n (ρ + ν) (j.cast hone.symm) :=
            Finset.sum_congr rfl fun j _ ↦ hadd j
      _ = ρ := hsum_gaps
  have hle : ν ≤ ρ := by omega
  refine ⟨hle, Finset.Nat.mem_antidiagonalTuple.mpr (by omega)⟩

private lemma gapShiftTuple_injOn {γ ρ ν : ℕ} (hγ : Odd γ) :
    (oddIntegralLoopStarts γ ρ ν).InjOn (gapShiftTuple γ ρ ν) := by
  intro n₁ hn₁ n₂ hn₂ heq
  obtain ⟨hn₁_odd, hloop₁, hzero₁, hone₁⟩ := hn₁
  obtain ⟨hn₂_odd, hloop₂, hzero₂, hone₂⟩ := hn₂
  have hgap_eq : ∀ j : Fin ν,
      loopGapVec γ n₁ (ρ + ν) (j.cast hone₁.symm) =
        loopGapVec γ n₂ (ρ + ν) (j.cast hone₂.symm) := by
    intro j
    have h1 := one_le_loopGapVec hγ hn₁_odd hloop₁ (j.cast hone₁.symm)
    have h2 := one_le_loopGapVec hγ hn₂_odd hloop₂ (j.cast hone₂.symm)
    have hj := congrFun heq j
    simp only [gapShiftTuple, hone₁, hone₂, ↓reduceDIte] at hj
    omega
  have hzeroGap_eq : ∀ j : ℕ, 1 ≤ j → j < ν →
      zeroGap γ n₁ (ρ + ν) j = zeroGap γ n₂ (ρ + ν) j := by
    intro j hj1 hjν
    have hj := hgap_eq ⟨j - 1, by omega⟩
    simp only [loopGapVec_apply, Fin.val_cast] at hj
    rwa [show j - 1 + 1 = j by omega] at hj
  have hf₁ := integral_loop_formula_int hn₁_odd.pos hloop₁
  have hf₂ := integral_loop_formula_int hn₂_odd.pos hloop₂
  rw [hzero₁, hone₁, leadingZeros_of_odd hn₁_odd] at hf₁
  rw [hzero₂, hone₂, leadingZeros_of_odd hn₂_odd] at hf₂
  have hrhs_eq :
      (∑ r ∈ Finset.Ico 1 ν,
          (3 : ℤ) ^ (ν - 1 - r) *
            (2 : ℤ) ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n₁ (ρ + ν) j)) =
        ∑ r ∈ Finset.Ico 1 ν,
          (3 : ℤ) ^ (ν - 1 - r) *
            (2 : ℤ) ^ (∑ j ∈ Finset.Icc 1 r, zeroGap γ n₂ (ρ + ν) j) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact hzeroGap_eq j hj.1 (lt_of_le_of_lt hj.2 hr.2)
  have hmul_eq :
      (n₁ : ℤ) * ((2 : ℤ) ^ ρ - (3 : ℤ) ^ ν) = (n₂ : ℤ) * ((2 : ℤ) ^ ρ - (3 : ℤ) ^ ν) := by
    rw [hf₁, hf₂, hrhs_eq]
  have hlt := three_pow_lt_two_pow_of_startsIntegralLoopOfLength hγ hn₁_odd.pos hloop₁
  rw [hzero₁, hone₁] at hlt
  have hden_ne : (2 : ℤ) ^ ρ - (3 : ℤ) ^ ν ≠ 0 := by
    have : (3 : ℤ) ^ ν < (2 : ℤ) ^ ρ := by exact_mod_cast hlt
    omega
  exact_mod_cast mul_right_cancel₀ hden_ne hmul_eq

private lemma card_antidiagonalTuple_eq (k s : ℕ) :
    (Finset.Nat.antidiagonalTuple k s).card = (k + s - 1).choose s := by
  have hpi : (Finset.Nat.antidiagonalTuple k s).card =
      (Finset.piAntidiag (Finset.univ : Finset (Fin k)) s).card := by
    rw [Finset.piAntidiag_univ_fin_eq_antidiagonalTuple]
  rw [hpi, ← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_fin]

/-- For every odd $\gamma$ and fixed $(\rho, \nu)$, the set `oddIntegralLoopStarts γ ρ ν` of
odd-starting integral loops is finite. -/
theorem oddIntegralLoopStarts_finite {γ ρ ν : ℕ} (hγ : Odd γ) :
    (oddIntegralLoopStarts γ ρ ν).Finite := by
  by_cases hle : ν ≤ ρ
  · have ht : ((Finset.Nat.antidiagonalTuple ν (ρ - ν) : Finset (Fin ν → ℕ)) :
        Set (Fin ν → ℕ)).Finite := Finset.finite_toSet _
    have himg : (gapShiftTuple γ ρ ν '' oddIntegralLoopStarts γ ρ ν).Finite :=
      ht.subset fun y hy ↦ by
        obtain ⟨n, hn, rfl⟩ := hy
        exact Finset.mem_coe.mpr (gapShiftTuple_mem_antidiagonalTuple hγ hn).2
    exact Set.Finite.of_finite_image himg (gapShiftTuple_injOn hγ)
  · have hemp : oddIntegralLoopStarts γ ρ ν = ∅ := by
      ext n; simp only [Set.mem_empty_iff_false, iff_false]
      intro hn; exact hle (gapShiftTuple_mem_antidiagonalTuple hγ hn).1
    rw [hemp]; exact Set.finite_empty

/-- Repaired Section 4.2 Stars-and-Bars upper bound (`Thesis_wo_USTC.tex:2647-2651`): for any
fixed odd $\gamma$ and $\rho, \nu \in \mathbb{N}$, the number of odd-starting integral loops
of length $\rho + \nu$ with $\rho$ zeros and $\nu$ ones is at most $\binom{\rho - 1}{\nu - 1}$. -/
theorem ncard_oddIntegralLoopStarts_le_choose {γ ρ ν : ℕ} (hγ : Odd γ) :
    (oddIntegralLoopStarts γ ρ ν).ncard ≤ (ρ - 1).choose (ν - 1) := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have hemp : oddIntegralLoopStarts γ ρ 0 = ∅ := by
      ext n; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hn_odd, hloop, _, hone⟩
      have hpos := oneCount_pos_of_startsIntegralLoopOfLength hn_odd.pos hloop
      omega
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _
  · by_cases hle : ν ≤ ρ
    · have ht : ((Finset.Nat.antidiagonalTuple ν (ρ - ν) : Finset (Fin ν → ℕ)) :
          Set (Fin ν → ℕ)).Finite := Finset.finite_toSet _
      have hnc := Set.ncard_le_ncard_of_injOn (gapShiftTuple γ ρ ν)
        (fun n hn ↦ Finset.mem_coe.mpr (gapShiftTuple_mem_antidiagonalTuple hγ hn).2)
        (gapShiftTuple_injOn hγ) ht
      rw [Set.ncard_coe_finset, card_antidiagonalTuple_eq] at hnc
      have hchoose : (ν + (ρ - ν) - 1).choose (ρ - ν) = (ρ - 1).choose (ν - 1) := by
        rw [show ν + (ρ - ν) - 1 = ρ - 1 by omega,
          ← Nat.choose_symm (show ν - 1 ≤ ρ - 1 by omega),
          show ρ - 1 - (ν - 1) = ρ - ν by omega]
      exact hchoose ▸ hnc
    · have hemp : oddIntegralLoopStarts γ ρ ν = ∅ := by
        ext n; simp only [Set.mem_empty_iff_false, iff_false]
        intro hn; exact hle (gapShiftTuple_mem_antidiagonalTuple hγ hn).1
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _

/-- Counterexample refuting the literal strict inequality `< \binom{\rho - 1}{\nu - 1}` and
showing why fixing $\gamma$ is necessary in Section 4.2 (`Thesis_wo_USTC.tex:2647-2651`): at
$\rho = 2, \nu = 1$ (where $2^2 - 3^1 = 1 \ge 0$), fixed $\gamma = 1$ has `oddIntegralLoopStarts 1
2 1 = {1}` of cardinality $1 = \binom{1}{0}$, refuting `<`, while every odd $k$ belongs to
`oddIntegralLoopStarts k 2 1` when $\gamma$ is unfixed. -/
theorem errata_starsAndBars_strict_lt_counterexample :
    (0 : ℤ) ≤ (2 : ℤ) ^ 2 - (3 : ℤ) ^ 1 ∧
    Odd (1 : ℕ) ∧
    oddIntegralLoopStarts 1 2 1 = {1} ∧
    (oddIntegralLoopStarts 1 2 1).Finite ∧
    (oddIntegralLoopStarts 1 2 1).ncard = 1 ∧
    ¬ ((oddIntegralLoopStarts 1 2 1).ncard < (2 - 1).choose (1 - 1)) ∧
    ∀ k : ℕ, Odd k → k ∈ oddIntegralLoopStarts k 2 1 := by
  have hset : oddIntegralLoopStarts 1 2 1 = {1} := by
    ext n; simp only [mem_oddIntegralLoopStarts, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn_odd, hloop, hzero, hone⟩
      have hf := integral_loop_formula_int hn_odd.pos hloop
      rw [show 2 + 1 = 3 by decide, hzero, hone, leadingZeros_of_odd hn_odd] at hf
      simp only [Nat.sub_self, pow_zero, Finset.Ico_self, Finset.sum_empty, add_zero,
        mul_one] at hf
      norm_num at hf
      omega
    · rintro rfl
      have htight := collatz_one_ratio_bound_tight
      have hp := zeroCount_add_oneCount 1 1 3
      have hne : (oneCount 1 1 3 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (oneCount_pos_of_startsIntegralLoopOfLength
          (by decide) htight.1).ne'
      have h1 : (zeroCount 1 1 3 : ℝ) = 2 * (oneCount 1 1 3 : ℝ) := (div_eq_iff hne).mp htight.2
      have h2 : zeroCount 1 1 3 = 2 * oneCount 1 1 3 := by exact_mod_cast h1
      have hzero : zeroCount 1 1 3 = 2 := by omega
      have hone : oneCount 1 1 3 = 1 := by omega
      refine ⟨by decide, htight.1, hzero, hone⟩
  have hfin : (oddIntegralLoopStarts 1 2 1).Finite := by rw [hset]; exact Set.finite_singleton 1
  have hcard : (oddIntegralLoopStarts 1 2 1).ncard = 1 := by rw [hset, Set.ncard_singleton]
  have hnlt : ¬ ((oddIntegralLoopStarts 1 2 1).ncard < (2 - 1).choose (1 - 1)) := by
    rw [hcard]; decide
  have hall : ∀ k : ℕ, Odd k → k ∈ oddIntegralLoopStarts k 2 1 := by
    intro k hk
    have hk_pos : 0 < k := hk.pos
    have h1 : collatzGamma k k = 4 * k := by rw [collatzGamma_of_odd k hk]; ring
    have he4 : Even (4 * k) := ⟨2 * k, by ring⟩
    have h2 : collatzGamma k (4 * k) = 2 * k := by
      rw [collatzGamma_of_even k he4]; omega
    have he2 : Even (2 * k) := ⟨k, by ring⟩
    have h3 : collatzGamma k (2 * k) = k := by
      rw [collatzGamma_of_even k he2]; omega
    have hit1 : (collatzGamma k)^[1] k = 4 * k := h1
    have hit2 : (collatzGamma k)^[2] k = 2 * k := by
      rw [Function.iterate_succ_apply', hit1, h2]
    have hit3 : (collatzGamma k)^[3] k = k := by
      rw [Function.iterate_succ_apply', hit2, h3]
    have hloop : StartsIntegralLoopOfLength k k (2 + 1) := by
      rw [startsIntegralLoopOfLength_iff]
      refine ⟨by decide, hit3, fun i hi hlt ↦ ?_⟩
      interval_cases i <;> [rw [hit1]; rw [hit2]] <;> omega
    have hct0 : charTraj k k 0 = 1 := (charTraj_eq_one_iff k k 0).mpr hk
    have hct1 : charTraj k k 1 = 0 := (charTraj_eq_zero_iff k k 1).mpr (by rw [hit1]; exact he4)
    have hct2 : charTraj k k 2 = 0 := (charTraj_eq_zero_iff k k 2).mpr (by rw [hit2]; exact he2)
    have hone : oneCount k k (2 + 1) = 1 := by
      rw [oneCount_def, oneIndicesFinset_def, show Finset.range (2 + 1) = {0, 1, 2} by decide]
      simp only [Finset.filter_insert, Finset.filter_singleton, hct0, hct1, hct2]
      decide
    have hzero : zeroCount k k (2 + 1) = 2 := by
      have hp := zeroCount_add_oneCount k k (2 + 1); omega
    exact ⟨hk, hloop, hzero, hone⟩
  exact ⟨by norm_num, by decide, hset, hfin, hcard, hnlt, hall⟩

/-! ### Real Loop Matrices and Special Linear Group Transformations -/

/-- The real monomial shift matrix $\mathcal{D}_n \in M_\nu(\mathbb{R})$ obtained by casting
`loopMatrixD` from $\mathbb{Z}$ to $\mathbb{R}$. -/
def loopMatrixDReal (γ n N : ℕ) :
    Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℝ :=
  (loopMatrixD γ n N).map (Int.castRingHom ℝ)

theorem loopMatrixDReal_def (γ n N : ℕ) :
    loopMatrixDReal γ n N = (loopMatrixD γ n N).map (Int.castRingHom ℝ) := by rfl

@[simp, grind =]
theorem loopMatrixDReal_apply (γ n N : ℕ) (i j : Fin (oneCount γ n N)) :
    loopMatrixDReal γ n N i j = (loopMatrixD γ n N i j : ℝ) := by rfl

/-- The real sequential-product matrix $\mathcal{M}_n \in M_\nu(\mathbb{R})$ obtained by casting
`loopMatrixM` from $\mathbb{Z}$ to $\mathbb{R}$. -/
def loopMatrixMReal (γ n N : ℕ) :
    Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℝ :=
  (loopMatrixM γ n N).map (Int.castRingHom ℝ)

theorem loopMatrixMReal_def (γ n N : ℕ) :
    loopMatrixMReal γ n N = (loopMatrixM γ n N).map (Int.castRingHom ℝ) := by rfl

@[simp, grind =]
theorem loopMatrixMReal_apply (γ n N : ℕ) (i j : Fin (oneCount γ n N)) :
    loopMatrixMReal γ n N i j = (loopMatrixM γ n N i j : ℝ) := by rfl

/-- The real integral loop vector $[n] \in \mathbb{R}^\nu$ obtained by casting `integralLoopVec`
from $\mathbb{Z}$ to $\mathbb{R}$. -/
def integralLoopVecReal (γ n N : ℕ) (j : Fin (oneCount γ n N)) : ℝ :=
  (integralLoopVec γ n N j : ℝ)

theorem integralLoopVecReal_def (γ n N : ℕ) :
    integralLoopVecReal γ n N = fun j ↦ (integralLoopVec γ n N j : ℝ) := by rfl

@[simp, grind =]
theorem integralLoopVecReal_apply (γ n N : ℕ) (j : Fin (oneCount γ n N)) :
    integralLoopVecReal γ n N j = (integralLoopVec γ n N j : ℝ) := by rfl

/-- Linear step identity $(\mathcal{D}_n - 3 I_\nu) [n] = \gamma \overrightarrow{\mathfrak{1}}^\nu$
over $\mathbb{Z}$ along an integral loop started by an odd integer $n$. -/
theorem loopMatrixD_sub_three_mulVec {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    (loopMatrixD γ n N - 3 • 1) *ᵥ integralLoopVec γ n N =
      (γ : ℤ) • onesVec (oneCount γ n N) ℤ := by
  ext i
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, onesVec_apply, nsmul_eq_mul, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single ⟨(i.val + 1) % oneCount γ n N, Nat.mod_lt _ (Fin.pos i)⟩]
  · rw [loopMatrixD_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      two_pow_loopGapVec_mul_integralLoopVec_succ hn hloop i]
    push_cast; ring
  · intro j _ hj
    have hne : (i.val + 1) % oneCount γ n N ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    rw [loopMatrixD_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Linear step identity $(\mathcal{D}_n - 3 I_\nu) [n] = \gamma \overrightarrow{\mathfrak{1}}^\nu$
over $\mathbb{R}$ along an integral loop started by an odd integer $n$. -/
theorem loopMatrixDReal_sub_three_mulVec {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    (loopMatrixDReal γ n N - 3 • 1) *ᵥ integralLoopVecReal γ n N =
      (γ : ℝ) • onesVec (oneCount γ n N) ℝ := by
  ext i
  have hi := congrArg (Int.cast : ℤ → ℝ) (congrFun (loopMatrixD_sub_three_mulVec hn hloop) i)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, onesVec_apply, nsmul_eq_mul, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct]
    at hi ⊢
  push_cast at hi
  simpa [loopMatrixDReal_apply, integralLoopVecReal_apply, Nat.cast_ofNat] using hi

private lemma det_monomialShift_sub_scalar {ν : ℕ} (hν : 0 < ν) {R : Type*} [CommRing R]
    (d : Fin ν → R) (c : R) :
    (Matrix.of (fun i j : Fin ν ↦ if (i.val + 1) % ν = j.val then d i else 0) - c • 1).det =
      (-1 : R) ^ (ν + 1) * ((∏ i : Fin ν, d i) - c ^ ν) := by
  rcases ν with _ | _ | k
  · omega
  · rw [Matrix.det_fin_one, Fin.prod_univ_one, Matrix.sub_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply]
    simp only [Fin.val_zero, ↓reduceIte, smul_eq_mul, mul_one]; ring
  · let A : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
      Matrix.of (fun i j : Fin (k + 2) ↦ if (i.val + 1) % (k + 2) = j.val then d i else 0) - c • 1
    have hA : ∀ r s : Fin (k + 2),
        A r s = (if (r.val + 1) % (k + 2) = s.val then d r else 0) - if r = s then c else 0 :=
      fun r s ↦ by simp [A, Matrix.one_apply]
    change A.det = _
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hmid : ∑ x : Fin k, (-1 : R) ^ (x.succ.castSucc : ℕ) * A x.succ.castSucc 0 *
        (A.submatrix x.succ.castSucc.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hval : (x.succ.castSucc.val + 1) % (k + 2) ≠ 0 := by
          rw [Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by omega)]; omega
        have hne0 : x.succ.castSucc ≠ 0 := by
          rw [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero]; omega
        rw [hA x.succ.castSucc 0, Fin.val_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hval,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne0, sub_zero, mul_zero, zero_mul]
    have hA00 : A 0 0 = -c := by
      have hm : (0 + 1) % (k + 2) ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hA, Fin.val_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hm,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_sub]
    have hAlast0 : A (Fin.last (k + 1)) 0 = d (Fin.last (k + 1)) := by
      have hm : ((Fin.last (k + 1)).val + 1) % (k + 2) = 0 := by simp [Fin.last]
      rw [hA, Fin.val_zero, ite_eq_left_iff.mpr fun h ↦ absurd hm h,
        ite_eq_right_iff.mpr fun h ↦ absurd h Fin.last_pos.ne', sub_zero]
    have hM0_up : (A.submatrix (0 : Fin (k + 2)).succAbove Fin.succ).IsUpperTriangular := by
      intro i j hji
      have hne : i.succ ≠ j.succ := fun h ↦ hji.ne (Fin.succ_injective _ h).symm
      have hm : (i.succ.val + 1) % (k + 2) ≠ j.succ.val := by
        have : j.val < i.val := hji
        by_cases hi : i.val < k
        · rw [Fin.val_succ, Fin.val_succ, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Fin.val_succ, show i.val = k by omega, Nat.mod_self, Fin.val_succ]; omega
      rw [Matrix.submatrix_apply, Fin.zero_succAbove, hA,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        sub_zero]
    have hM0_det : (A.submatrix (0 : Fin (k + 2)).succAbove Fin.succ).det = (-c) ^ (k + 1) := by
      rw [Matrix.det_of_isUpperTriangular hM0_up]
      have hdiag : ∀ i : Fin (k + 1),
          (A.submatrix (0 : Fin (k + 2)).succAbove Fin.succ) i i = -c := fun i ↦ by
        have hm : (i.succ.val + 1) % (k + 2) ≠ i.succ.val := by
          by_cases hi : i.val < k
          · rw [Fin.val_succ, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Fin.val_succ, show i.val = k by omega, Nat.mod_self]; omega
        rw [Matrix.submatrix_apply, Fin.zero_succAbove, hA,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          zero_sub]
      simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hMl_lo : (A.submatrix (Fin.last (k + 1)).succAbove Fin.succ).IsLowerTriangular := by
      intro i j hij
      have hij_lt : i.val < j.val := hij
      have hne : i.castSucc ≠ j.succ := by
        rw [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
      have hm : (i.castSucc.val + 1) % (k + 2) ≠ j.succ.val := by
        rw [Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by omega)]; omega
      rw [Matrix.submatrix_apply, Fin.succAbove_last, hA,
        ite_eq_right_iff.mpr fun h ↦ absurd h hm, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        sub_zero]
    have hMl_det :
        (A.submatrix (Fin.last (k + 1)).succAbove Fin.succ).det =
          ∏ i : Fin (k + 1), d i.castSucc := by
      rw [Matrix.det_of_isLowerTriangular _ hMl_lo]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hne : i.castSucc ≠ i.succ := by
        rw [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
      have hm : (i.castSucc.val + 1) % (k + 2) = i.succ.val := by
        rw [Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by omega)]
      rw [Matrix.submatrix_apply, Fin.succAbove_last, hA,
        ite_eq_left_iff.mpr fun h ↦ absurd hm h, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        sub_zero]
    rw [hmid, add_zero, Fin.castSucc_zero, Fin.val_zero, pow_zero, one_mul, hA00, hM0_det,
      Fin.val_last, hAlast0, hMl_det,
      show (-1 : R) ^ (k + 1) * d (Fin.last (k + 1)) * ∏ i : Fin (k + 1), d i.castSucc =
        (-1 : R) ^ (k + 1) * ((∏ i : Fin (k + 1), d i.castSucc) * d (Fin.last (k + 1))) by ring,
      ← Fin.prod_univ_castSucc,
      show (-c) * (-c) ^ (k + 1) = (-1 : R) ^ (k + 2) * c ^ (k + 2) by
        rw [← pow_succ', neg_eq_neg_one_mul, mul_pow],
      show (-1 : R) ^ (k + 1 + 1 + 1) = (-1 : R) ^ (k + 1) * (-1 : R) ^ 2 by
        rw [← pow_add, show k + 1 + 1 + 1 = (k + 1) + 2 by omega],
      show c ^ (k + 1 + 1) = c ^ (k + 2) from rfl, pow_succ (-1 : R) (k + 1)]
    ring

/-- Closed-form determinant identity
$\det(\mathcal{D}_n - 3 I_\nu) = (-1)^{\nu+1} (2^\rho - 3^\nu)$ over $\mathbb{Z}$ along an
integral loop started by an odd integer $n$. -/
theorem det_loopMatrixD_sub_three {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    (loopMatrixD γ n N - 3 • 1).det =
      (-1 : ℤ) ^ (oneCount γ n N + 1) *
        ((2 : ℤ) ^ zeroCount γ n N - (3 : ℤ) ^ oneCount γ n N) := by
  have hν : 0 < oneCount γ n N := oneCount_pos_of_startsIntegralLoopOfLength hn.pos hloop
  have hmat : loopMatrixD γ n N = Matrix.of (fun i j : Fin (oneCount γ n N) ↦
      if (i.val + 1) % oneCount γ n N = j.val then (2 : ℤ) ^ loopGapVec γ n N i else 0) := by
    ext i j; exact loopMatrixD_apply γ n N i j
  have hsmul : (3 : ℕ) • (1 : Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℤ) =
      (3 : ℤ) • 1 := by ext i j; simp [Matrix.one_apply]
  rw [hmat, hsmul, det_monomialShift_sub_scalar hν _ (3 : ℤ), Finset.prod_pow_eq_pow_sum,
    sum_loopGapVec_eq_zeroCount hn]

/-- Closed-form determinant identity
$\det(\mathcal{D}_n - 3 I_\nu) = (-1)^{\nu+1} (2^\rho - 3^\nu)$ over $\mathbb{R}$ along an
integral loop started by an odd integer $n$. -/
theorem det_loopMatrixDReal_sub_three {γ n N : ℕ} (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    (loopMatrixDReal γ n N - 3 • 1).det =
      (-1 : ℝ) ^ (oneCount γ n N + 1) *
        ((2 : ℝ) ^ zeroCount γ n N - (3 : ℝ) ^ oneCount γ n N) := by
  have hmap : loopMatrixDReal γ n N - 3 • 1 =
      (Int.castRingHom ℝ).mapMatrix (loopMatrixD γ n N - 3 • 1) := by
    ext i j
    rw [Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      loopMatrixDReal_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  rw [hmap, ← RingHom.map_det, det_loopMatrixD_sub_three hn hloop]; simp

/-- For odd $\gamma$ and odd $n$ starting an integral loop of length $N$, the matrix
$\mathcal{D}_n - 3 I_\nu$ has nonzero real determinant. -/
theorem det_loopMatrixDReal_sub_three_ne_zero {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    (loopMatrixDReal γ n N - 3 • 1).det ≠ 0 := by
  rw [det_loopMatrixDReal_sub_three hn hloop]
  have hlt : (3 : ℝ) ^ oneCount γ n N < (2 : ℝ) ^ zeroCount γ n N := by
    exact_mod_cast three_pow_lt_two_pow_of_startsIntegralLoopOfLength hγ hn.pos hloop
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (sub_ne_zero.mpr (ne_of_gt hlt))

/-- For odd $\gamma$ and odd $n$ starting an integral loop of length $N$, the real matrix
$\mathcal{D}_n - 3 I_\nu$ is invertible in the matrix ring. -/
theorem isUnit_loopMatrixDReal_sub_three {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    IsUnit (loopMatrixDReal γ n N - 3 • 1) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_loopMatrixDReal_sub_three_ne_zero hγ hn hloop))

private lemma sum_three_pow_mul_pow_mul_sub_three {m : ℕ} {R : Type*} [CommRing R]
    (D : Matrix (Fin m) (Fin m) R) (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ Finset.range k, (3 : R) ^ (k - 1 - i) • D ^ i) * (D - (3 : R) • 1) =
      D ^ k - (3 : R) ^ k • 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction d with
  | zero => simp [one_smul, pow_one]
  | succ d ih =>
    have hsplit : ∑ i ∈ Finset.range (d + 1 + 1), (3 : R) ^ (d + 1 + 1 - 1 - i) • D ^ i =
        (3 : R) • (∑ i ∈ Finset.range (d + 1), (3 : R) ^ (d + 1 - 1 - i) • D ^ i) +
          D ^ (d + 1) := by
      rw [Finset.sum_range_succ, Finset.smul_sum, show d + 1 + 1 - 1 - (d + 1) = 0 by omega,
        pow_zero, one_smul]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      rw [smul_smul, ← pow_succ', show d + 1 - 1 - i + 1 = d + 1 + 1 - 1 - i by omega]
    rw [hsplit, add_mul, smul_mul_assoc, ih (Nat.succ_pos d), mul_sub, mul_smul_comm, mul_one,
      ← pow_succ, smul_sub, smul_smul, ← pow_succ']
    abel

private lemma loopMatrixDReal_pow_oneCount {γ n N : ℕ} (hn : Odd n) :
    loopMatrixDReal γ n N ^ oneCount γ n N =
      (2 : ℝ) ^ zeroCount γ n N •
        (1 : Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℝ) := by
  have hint := loopMatrixD_pow_oneCount_of_sum (sum_loopGapVec_eq_zeroCount (γ := γ) (len := N) hn)
  have hmap : loopMatrixDReal γ n N ^ oneCount γ n N =
      (Int.castRingHom ℝ).mapMatrix (loopMatrixD γ n N ^ oneCount γ n N) := by rw [map_pow]; rfl
  rw [hmap, hint]; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Power-sum representation of the integral loop vector $[n]$ in terms of powers of
$\mathcal{D}_n$ acting on $\overrightarrow{\mathfrak{1}}^\nu$. -/
theorem integralLoopVecReal_eq_sum_loopMatrixDReal_pow {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    integralLoopVecReal γ n N =
      ((γ : ℝ) / ((2 : ℝ) ^ zeroCount γ n N - (3 : ℝ) ^ oneCount γ n N)) •
        ∑ i ∈ Finset.range (oneCount γ n N),
          (3 : ℝ) ^ (oneCount γ n N - 1 - i) •
            ((loopMatrixDReal γ n N ^ i) *ᵥ onesVec (oneCount γ n N) ℝ) := by
  set ν := oneCount γ n N; set ρ := zeroCount γ n N; set D := loopMatrixDReal γ n N
  have hν : 0 < ν := oneCount_pos_of_startsIntegralLoopOfLength hn.pos hloop
  have hlt : (3 : ℝ) ^ ν < (2 : ℝ) ^ ρ := by
    exact_mod_cast three_pow_lt_two_pow_of_startsIntegralLoopOfLength hγ hn.pos hloop
  have hΔ : (2 : ℝ) ^ ρ - (3 : ℝ) ^ ν ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  have hsmul3 : (3 : ℝ) • (1 : Matrix (Fin ν) (Fin ν) ℝ) = 3 • 1 := by
    ext i j; simp only [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
  have htel := sum_three_pow_mul_pow_mul_sub_three D ν hν
  rw [hsmul3, loopMatrixDReal_pow_oneCount hn, ← sub_smul] at htel
  have happ := congrArg (fun M ↦ M *ᵥ integralLoopVecReal γ n N) htel
  rw [← Matrix.mulVec_mulVec, loopMatrixDReal_sub_three_mulVec hn hloop, Matrix.mulVec_smul,
    Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at happ
  rw [Finset.sum_congr rfl fun i _ ↦ Matrix.smul_mulVec _ _ _] at happ
  ext j
  have hj := congrFun happ j
  simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
  rw [div_mul_eq_mul_div, eq_div_iff hΔ]
  linarith

/-- Resolvent representation $[n] = \gamma (\mathcal{D}_n - 3 I_\nu)^{-1}
\overrightarrow{\mathfrak{1}}^\nu$ of the integral loop vector over $\mathbb{R}$. -/
theorem integralLoopVecReal_eq_smul_loopMatrixDReal_sub_three_inv {γ n N : ℕ} (hγ : Odd γ)
    (hn : Odd n) (hloop : StartsIntegralLoopOfLength γ n N) :
    integralLoopVecReal γ n N =
      (γ : ℝ) • ((loopMatrixDReal γ n N - 3 • 1)⁻¹ *ᵥ onesVec (oneCount γ n N) ℝ) := by
  have hu : IsUnit (loopMatrixDReal γ n N - 3 • 1).det :=
    isUnit_iff_ne_zero.mpr (det_loopMatrixDReal_sub_three_ne_zero hγ hn hloop)
  have hstep := congrArg ((loopMatrixDReal γ n N - 3 • 1)⁻¹ *ᵥ ·)
    (loopMatrixDReal_sub_three_mulVec hn hloop)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hstep
  exact hstep

/-- Bundled power-sum and resolvent identities for $[n]$ in terms of $\mathcal{D}_n$ over
$\mathbb{R}$. -/
theorem integralLoopVecReal_loopMatrixDReal_identities {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    integralLoopVecReal γ n N =
        ((γ : ℝ) / ((2 : ℝ) ^ zeroCount γ n N - (3 : ℝ) ^ oneCount γ n N)) •
          ∑ i ∈ Finset.range (oneCount γ n N),
            (3 : ℝ) ^ (oneCount γ n N - 1 - i) •
              ((loopMatrixDReal γ n N ^ i) *ᵥ onesVec (oneCount γ n N) ℝ) ∧
      integralLoopVecReal γ n N =
        (γ : ℝ) • ((loopMatrixDReal γ n N - 3 • 1)⁻¹ *ᵥ onesVec (oneCount γ n N) ℝ) :=
  ⟨integralLoopVecReal_eq_sum_loopMatrixDReal_pow hγ hn hloop,
    integralLoopVecReal_eq_smul_loopMatrixDReal_sub_three_inv hγ hn hloop⟩

/-- The special linear transformation
$(\mathcal{D}_{\tilde{n}} - 3 I_\nu)^{-1} (\mathcal{D}_n - 3 I_\nu) \in
\mathrm{SL}(\nu, \mathbb{R})$ mapping $[n]$ to $[\tilde{n}]$ for two odd integers $n, \tilde{n}$
starting integral loops of the same length $N$ and odd-step count $\nu$. -/
noncomputable def slLoopTransform {γ n n' N : ℕ} (hγ : Odd γ) (hn : Odd n) (hn' : Odd n')
    (hloop : StartsIntegralLoopOfLength γ n N) (hloop' : StartsIntegralLoopOfLength γ n' N)
    (hν : oneCount γ n N = oneCount γ n' N) :
    Matrix.SpecialLinearGroup (Fin (oneCount γ n N)) ℝ :=
  ⟨(Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixDReal γ n' N) - 3 • 1)⁻¹ *
      (loopMatrixDReal γ n N - 3 • 1), by
    have hρ : zeroCount γ n N = zeroCount γ n' N := by
      have hp1 := zeroCount_add_oneCount γ n N; have hp2 := zeroCount_add_oneCount γ n' N; omega
    have hdet_eq :
        (Matrix.reindex (finCongr hν.symm) (finCongr hν.symm)
            (loopMatrixDReal γ n' N) - 3 • 1).det =
          (loopMatrixDReal γ n N - 3 • 1).det := by
      rw [reindex_sub_nsmul_one, Matrix.det_reindex_self,
        det_loopMatrixDReal_sub_three hn' hloop', det_loopMatrixDReal_sub_three hn hloop,
        ← hν, ← hρ]
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdet_eq]
    exact inv_mul_cancel₀ (det_loopMatrixDReal_sub_three_ne_zero hγ hn hloop)⟩

theorem slLoopTransform_def {γ n n' N : ℕ} (hγ : Odd γ) (hn : Odd n) (hn' : Odd n')
    (hloop : StartsIntegralLoopOfLength γ n N) (hloop' : StartsIntegralLoopOfLength γ n' N)
    (hν : oneCount γ n N = oneCount γ n' N) :
    (slLoopTransform hγ hn hn' hloop hloop' hν :
        Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℝ) =
      (Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixDReal γ n' N) - 3 • 1)⁻¹ *
        (loopMatrixDReal γ n N - 3 • 1) := by rfl

@[simp, grind =]
theorem coe_slLoopTransform {γ n n' N : ℕ} (hγ : Odd γ) (hn : Odd n) (hn' : Odd n')
    (hloop : StartsIntegralLoopOfLength γ n N) (hloop' : StartsIntegralLoopOfLength γ n' N)
    (hν : oneCount γ n N = oneCount γ n' N) :
    (slLoopTransform hγ hn hn' hloop hloop' hν :
        Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℝ) =
      (Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixDReal γ n' N) - 3 • 1)⁻¹ *
        (loopMatrixDReal γ n N - 3 • 1) := by rfl

/-- The $\mathrm{SL}(\nu, \mathbb{R})$ matrix `slLoopTransform` maps the integral loop vector $[n]$
to $[\tilde{n}]$. -/
theorem integralLoopVecReal_eq_slLoopTransform_mulVec {γ n n' N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hn' : Odd n') (hloop : StartsIntegralLoopOfLength γ n N)
    (hloop' : StartsIntegralLoopOfLength γ n' N) (hν : oneCount γ n N = oneCount γ n' N) :
    (fun j ↦ integralLoopVecReal γ n' N (j.cast hν)) =
      (slLoopTransform hγ hn hn' hloop hloop' hν :
        Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℝ) *ᵥ integralLoopVecReal γ n N := by
  rw [coe_slLoopTransform, ← Matrix.mulVec_mulVec, loopMatrixDReal_sub_three_mulVec hn hloop]
  set D' := Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixDReal γ n' N)
  have hre : D' - 3 • 1 =
      Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixDReal γ n' N - 3 • 1) :=
    reindex_sub_nsmul_one _ _ _
  have hu' : IsUnit (D' - 3 • 1).det := by
    rw [hre, Matrix.det_reindex_self]
    exact isUnit_iff_ne_zero.mpr (det_loopMatrixDReal_sub_three_ne_zero hγ hn' hloop')
  have hstep' : (D' - 3 • 1) *ᵥ (fun j : Fin (oneCount γ n N) ↦
      integralLoopVecReal γ n' N (j.cast hν)) = (γ : ℝ) • onesVec (oneCount γ n N) ℝ := by
    ext i
    have hi := congrFun (loopMatrixDReal_sub_three_mulVec hn' hloop') (i.cast hν)
    rw [hre]; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
      finCongr_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, onesVec_apply] at hi ⊢
    rw [← hi]; exact Fintype.sum_equiv (finCongr hν) _ _ fun j ↦ rfl
  have hinv := congrArg ((D' - 3 • 1)⁻¹ *ᵥ ·) hstep'
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu', Matrix.one_mulVec] at hinv
  exact hinv

/-! ### One Row Sum Transformations and the Stochastic Group -/

/-- Identity relating $\mathcal{M}_n \overrightarrow{\mathfrak{3}}^\nu$ over $\mathbb{R}$ to the
power sum $\sum_{i=0}^{\nu-1} 3^{\nu-1-i} (\mathcal{D}_n^i \overrightarrow{\mathfrak{1}}^\nu)$. -/
theorem loopMatrixMReal_mulVec_threeVec (γ n N : ℕ) :
    loopMatrixMReal γ n N *ᵥ (fun j ↦ (threeVec (oneCount γ n N) j : ℝ)) =
      ∑ i ∈ Finset.range (oneCount γ n N),
        (3 : ℝ) ^ (oneCount γ n N - 1 - i) •
          ((loopMatrixDReal γ n N ^ i) *ᵥ onesVec (oneCount γ n N) ℝ) := by
  ext r
  rw [Matrix.mulVec, dotProduct]
  have hrhs :
      (∑ i ∈ Finset.range (oneCount γ n N),
          (3 : ℝ) ^ (oneCount γ n N - 1 - i) •
            ((loopMatrixDReal γ n N ^ i) *ᵥ onesVec (oneCount γ n N) ℝ)) r =
        ∑ i ∈ Finset.range (oneCount γ n N), (3 : ℝ) ^ (oneCount γ n N - 1 - i) *
          ((loopMatrixDReal γ n N ^ i) *ᵥ onesVec (oneCount γ n N) ℝ) r := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hpow_ones : ∀ i : ℕ, ((loopMatrixDReal γ n N ^ i) *ᵥ onesVec (oneCount γ n N) ℝ) r =
      (2 : ℝ) ^ (∑ s ∈ Finset.range i,
        loopGapVec γ n N ⟨(r.val + s) % oneCount γ n N, Nat.mod_lt _ (Fin.pos r)⟩) := fun i ↦ by
    have hmap : loopMatrixDReal γ n N ^ i =
        (Int.castRingHom ℝ).mapMatrix (loopMatrixD γ n N ^ i) := by rw [map_pow]; rfl
    rw [Matrix.mulVec, dotProduct, hmap, Finset.sum_eq_single
      ⟨(r.val + i) % oneCount γ n N, Nat.mod_lt _ (Fin.pos r)⟩]
    · simp [onesVec_apply, loopMatrixD_pow_apply]
    · intro j _ hj
      have hne : (r.val + i) % oneCount γ n N ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
      simp [onesVec_apply, loopMatrixD_pow_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hlhs : ∑ k : Fin (oneCount γ n N),
      loopMatrixMReal γ n N r k * (threeVec (oneCount γ n N) k : ℝ) =
      ∑ k : Fin (oneCount γ n N), (2 : ℝ) ^ (∑ s ∈ Finset.range k.val,
        loopGapVec γ n N ⟨(r.val + s) % oneCount γ n N, Nat.mod_lt _ (Fin.pos r)⟩) *
        (3 : ℝ) ^ (oneCount γ n N - 1 - k.val) :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp [loopMatrixMReal_apply, loopMatrixM_apply, threeVec_apply]
  rw [hrhs, hlhs, Fin.sum_univ_eq_sum_range (fun i ↦ (2 : ℝ) ^ (∑ s ∈ Finset.range i,
    loopGapVec γ n N ⟨(r.val + s) % oneCount γ n N, Nat.mod_lt _ (Fin.pos r)⟩) *
    (3 : ℝ) ^ (oneCount γ n N - 1 - i))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hpow_ones i, mul_comm]

/-- Representation $[n] = \frac{\gamma}{2^\rho - 3^\nu} \mathcal{M}_n
\overrightarrow{\mathfrak{3}}^\nu$ over $\mathbb{R}$ along an integral loop started by an odd
integer $n$ for odd $\gamma$. -/
theorem integralLoopVecReal_eq_smul_loopMatrixMReal_mulVec {γ n N : ℕ} (hγ : Odd γ) (hn : Odd n)
    (hloop : StartsIntegralLoopOfLength γ n N) :
    integralLoopVecReal γ n N =
      ((γ : ℝ) / ((2 : ℝ) ^ zeroCount γ n N - (3 : ℝ) ^ oneCount γ n N)) •
        (loopMatrixMReal γ n N *ᵥ fun j ↦ (threeVec (oneCount γ n N) j : ℝ)) := by
  rw [loopMatrixMReal_mulVec_threeVec, ← integralLoopVecReal_eq_sum_loopMatrixDReal_pow hγ hn hloop]

/-- Equivalence between invertibility of $\mathcal{M}_n$ over $\mathbb{C}$ and invertibility of
`loopMatrixMReal` over $\mathbb{R}$. -/
theorem isUnit_loopMatrixM_complex_iff (γ n N : ℕ) :
    IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ)) ↔
      IsUnit (loopMatrixMReal γ n N) := by
  rw [Matrix.isUnit_iff_isUnit_det _, Matrix.isUnit_iff_isUnit_det _,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  have hc : ((loopMatrixM γ n N).map (Int.castRingHom ℂ)).det = ((loopMatrixM γ n N).det : ℂ) := by
    change ((Int.castRingHom ℂ).mapMatrix (loopMatrixM γ n N)).det = _; rw [← RingHom.map_det]; rfl
  have hr : (loopMatrixMReal γ n N).det = ((loopMatrixM γ n N).det : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix (loopMatrixM γ n N)).det = _; rw [← RingHom.map_det]; rfl
  rw [hc, hr, Int.cast_ne_zero, Int.cast_ne_zero]

/-- One-row-sum transformation $[\tilde{n}] = \mathcal{M}_{\tilde{n}} \mathcal{M}_n^{-1} [n]$
mapping $[n]$ to $[\tilde{n}]$ whenever $\mathcal{M}_n$ is invertible over $\mathbb{C}$. -/
theorem ors_loop_transform {γ n n' N : ℕ} (hγ : Odd γ) (hn : Odd n) (hn' : Odd n')
    (hloop : StartsIntegralLoopOfLength γ n N) (hloop' : StartsIntegralLoopOfLength γ n' N)
    (hν : oneCount γ n N = oneCount γ n' N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ))) :
    (fun j ↦ integralLoopVecReal γ n' N (j.cast hν)) =
      (Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixMReal γ n' N) *
        (loopMatrixMReal γ n N)⁻¹) *ᵥ integralLoopVecReal γ n N := by
  have hρ : zeroCount γ n N = zeroCount γ n' N := by
    have hp1 := zeroCount_add_oneCount γ n N; have hp2 := zeroCount_add_oneCount γ n' N; omega
  have hu : IsUnit (loopMatrixMReal γ n N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_loopMatrixM_complex_iff γ n N).mp hM)
  rw [integralLoopVecReal_eq_smul_loopMatrixMReal_mulVec hγ hn hloop, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hform' := integralLoopVecReal_eq_smul_loopMatrixMReal_mulVec hγ hn' hloop'
  ext i
  have hi := congrFun hform' (i.cast hν)
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ← hν, ← hρ] at hi ⊢
  rw [hi]; congr 1
  exact Fintype.sum_equiv (finCongr hν.symm) _ _ fun j ↦ by
    simp [Matrix.reindex_apply, threeVec_apply, hν]

/-- Action of $\mathcal{M}_n^{-1}$ on the all-ones vector: $\mathcal{M}_n^{-1}
\overrightarrow{\mathfrak{1}}^\nu = e_0$ whenever $\nu > 0$ and $\mathcal{M}_n$ is invertible over
$\mathbb{C}$. -/
theorem loopMatrixMReal_inv_mulVec_onesVec {γ n N : ℕ} (hν : 0 < oneCount γ n N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ))) :
    (loopMatrixMReal γ n N)⁻¹ *ᵥ onesVec (oneCount γ n N) ℝ = Pi.single ⟨0, hν⟩ 1 := by
  have hu : IsUnit (loopMatrixMReal γ n N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_loopMatrixM_complex_iff γ n N).mp hM)
  have hcol : loopMatrixMReal γ n N *ᵥ Pi.single ⟨0, hν⟩ (1 : ℝ) =
      onesVec (oneCount γ n N) ℝ := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single ⟨0, hν⟩
      (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
      Pi.single_eq_same, mul_one, onesVec_apply, loopMatrixMReal_apply,
      loopMatrixM_col_zero γ n N i hν, Int.cast_one]
  rw [← hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-- When $\nu > 0$ and $\mathcal{M}_n$ is invertible over $\mathbb{C}$, the initial row of
$\mathcal{M}_n^{-1}$ sums to $1$ and all remaining rows sum to $0$. -/
theorem loopMatrixMReal_inv_row_sum {γ n N : ℕ} (hν : 0 < oneCount γ n N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ))) :
    (∑ k : Fin (oneCount γ n N), (loopMatrixMReal γ n N)⁻¹ ⟨0, hν⟩ k = 1) ∧
      ∀ i : Fin (oneCount γ n N), i ≠ ⟨0, hν⟩ →
        ∑ k : Fin (oneCount γ n N), (loopMatrixMReal γ n N)⁻¹ i k = 0 := by
  have hvec := loopMatrixMReal_inv_mulVec_onesVec hν hM
  have hsum : ∀ i : Fin (oneCount γ n N),
      ∑ k : Fin (oneCount γ n N), (loopMatrixMReal γ n N)⁻¹ i k =
        ((loopMatrixMReal γ n N)⁻¹ *ᵥ onesVec (oneCount γ n N) ℝ) i :=
    fun i ↦ by simp [Matrix.mulVec, dotProduct, onesVec_apply]
  exact ⟨by rw [hsum, hvec, Pi.single_eq_same],
    fun i hi ↦ by rw [hsum, hvec, Pi.single_eq_of_ne hi]⟩

/-- Every row of $\mathcal{M}_{\tilde{n}} \mathcal{M}_n^{-1}$ sums to $1$ whenever $\nu =
\tilde{\nu}$ and $\mathcal{M}_n$ is invertible over $\mathbb{C}$. -/
theorem row_sum_loopMatrixMReal_mul_inv {γ n n' N : ℕ}
    (hν : oneCount γ n N = oneCount γ n' N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ)))
    (i : Fin (oneCount γ n N)) :
    ∑ k : Fin (oneCount γ n N),
      (Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixMReal γ n' N) *
        (loopMatrixMReal γ n N)⁻¹) i k = 1 := by
  have hν_pos : 0 < oneCount γ n N := Fin.pos i
  set M' := Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixMReal γ n' N)
  have h1 : ∑ k : Fin (oneCount γ n N), (M' * (loopMatrixMReal γ n N)⁻¹) i k =
      ((M' * (loopMatrixMReal γ n N)⁻¹) *ᵥ onesVec (oneCount γ n N) ℝ) i := by
    simp [Matrix.mulVec, dotProduct, onesVec_apply]
  rw [h1, ← Matrix.mulVec_mulVec, loopMatrixMReal_inv_mulVec_onesVec hν_pos hM,
    Matrix.mulVec, dotProduct, Fintype.sum_eq_single ⟨0, hν_pos⟩
      (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
    Pi.single_eq_same, mul_one]
  simp only [M', Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
    loopMatrixMReal_apply]
  have hzero_idx : (⟨0, hν_pos⟩ : Fin (oneCount γ n N)).cast hν = ⟨0, hν ▸ hν_pos⟩ := rfl
  rw [hzero_idx, loopMatrixM_col_zero γ n' N (i.cast hν) (hν ▸ hν_pos), Int.cast_one]

/-- A square matrix over a field $F$ is column-stochastic in the sense of Poole (1995) if every
column sums to $1$ (without nonnegativity constraints on entries). -/
def IsFieldStochasticMatrix {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) :
    Prop :=
  ∀ j : Fin n, ∑ i : Fin n, A i j = 1

@[simp, grind =]
theorem isFieldStochasticMatrix_iff {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) :
    IsFieldStochasticMatrix A ↔ ∀ j : Fin n, ∑ i : Fin n, A i j = 1 := by rfl

/-- Every nonnegative column-stochastic matrix in `Matrix.colStochastic ℝ (Fin n)` satisfies
`IsFieldStochasticMatrix`. -/
theorem isFieldStochasticMatrix_of_mem_colStochastic {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ Matrix.colStochastic ℝ (Fin n)) :
    IsFieldStochasticMatrix M :=
  fun j ↦ Matrix.sum_col_of_mem_colStochastic hM j

private lemma isFieldStochasticMatrix_iff_one_vecMul {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) :
    IsFieldStochasticMatrix A ↔ (1 : Fin n → F) ᵥ* A = 1 := by
  simp [IsFieldStochasticMatrix, funext_iff, Matrix.vecMul, dotProduct]

/-- Poole's stochastic group $S(n, F) \le \mathrm{GL}(n, F)$ of nonsingular $n \times n$ matrices
over a field $F$ whose columns each sum to $1$. -/
def stochasticGroup (n : ℕ) (F : Type*) [Field F] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) where
  carrier := {g | IsFieldStochasticMatrix (g : Matrix (Fin n) (Fin n) F)}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, isFieldStochasticMatrix_iff_one_vecMul] at ha hb ⊢
    rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.vecMul_vecMul, ha, hb]
  one_mem' := by
    rw [Set.mem_ofPred_eq, isFieldStochasticMatrix_iff_one_vecMul,
      Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, isFieldStochasticMatrix_iff_one_vecMul] at hg ⊢
    calc (1 : Fin n → F) ᵥ* (↑g⁻¹ : Matrix (Fin n) (Fin n) F)
        = ((1 : Fin n → F) ᵥ* (g : Matrix (Fin n) (Fin n) F)) ᵥ* ↑g⁻¹ := by rw [hg]
      _ = (1 : Fin n → F) ᵥ* ((g : Matrix (Fin n) (Fin n) F) * ↑g⁻¹) := Matrix.vecMul_vecMul _ _ _
      _ = 1 := by rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]

@[simp, grind =]
theorem mem_stochasticGroup_iff {n : ℕ} {F : Type*} [Field F]
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ stochasticGroup n F ↔ IsFieldStochasticMatrix (g : Matrix (Fin n) (Fin n) F) := by rfl

/-- When both $\mathcal{M}_n$ and $\mathcal{M}_{\tilde{n}}$ are invertible over $\mathbb{C}$, the
transposed transformation $(\mathcal{M}_{\tilde{n}} \mathcal{M}_n^{-1})^T$ lifted into
$\mathrm{GL}(\nu, \mathbb{R})$. -/
noncomputable def orsTransposeGL {γ n n' N : ℕ}
    (hν : oneCount γ n N = oneCount γ n' N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ)))
    (hM' : IsUnit ((loopMatrixM γ n' N).map (Int.castRingHom ℂ))) :
    Matrix.GeneralLinearGroup (Fin (oneCount γ n N)) ℝ :=
  Matrix.GeneralLinearGroup.mk''
    (Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixMReal γ n' N) *
      (loopMatrixMReal γ n N)⁻¹)ᵀ
    (by
      rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_reindex_self, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv']
      have hu : (loopMatrixMReal γ n N).det ≠ 0 := isUnit_iff_ne_zero.mp
        ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_loopMatrixM_complex_iff γ n N).mp hM))
      have hu' : (loopMatrixMReal γ n' N).det ≠ 0 := isUnit_iff_ne_zero.mp
        ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_loopMatrixM_complex_iff γ n' N).mp hM'))
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hu' (inv_ne_zero hu)))

@[simp, grind =]
theorem coe_orsTransposeGL {γ n n' N : ℕ}
    (hν : oneCount γ n N = oneCount γ n' N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ)))
    (hM' : IsUnit ((loopMatrixM γ n' N).map (Int.castRingHom ℂ))) :
    (orsTransposeGL hν hM hM' :
        Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℝ) =
      (Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixMReal γ n' N) *
        (loopMatrixMReal γ n N)⁻¹)ᵀ := by rfl

/-- When both $\mathcal{M}_n$ and $\mathcal{M}_{\tilde{n}}$ are invertible over $\mathbb{C}$, the
transposed matrix $(\mathcal{M}_{\tilde{n}} \mathcal{M}_n^{-1})^T$ belongs to the real stochastic
group $S(\nu, \mathbb{R})$. -/
theorem transpose_ors_mem_stochasticGroup {γ n n' N : ℕ}
    (hν : oneCount γ n N = oneCount γ n' N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ)))
    (hM' : IsUnit ((loopMatrixM γ n' N).map (Int.castRingHom ℂ))) :
    orsTransposeGL hν hM hM' ∈ stochasticGroup (oneCount γ n N) ℝ := by
  rw [mem_stochasticGroup_iff, coe_orsTransposeGL, isFieldStochasticMatrix_iff]
  intro j
  simp_rw [Matrix.transpose_apply]
  exact row_sum_loopMatrixMReal_mul_inv hν hM j

/-- Compatibility bridge between `Papers.arxiv_2310_07071.stochasticGroup n ℝ` (column-sum-one)
and the canonical `PaperLib` subgroup `Matrix.stochasticGroup (Fin n)` (row-sum-one):
$g \in S(n, \mathbb{R})$ if and only if $g^T \in \mathrm{Matrix.stochasticGroup}(\mathrm{Fin}\,
  n)$. -/
theorem mem_stochasticGroup_real_iff_transpose_mem {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    g ∈ stochasticGroup n ℝ ↔
      Matrix.GeneralLinearGroup.mk'' (g : Matrix (Fin n) (Fin n) ℝ)ᵀ
        (by
          rw [Matrix.det_transpose]
          exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) ∈ Matrix.stochasticGroup (Fin n) := by
  rw [mem_stochasticGroup_iff, isFieldStochasticMatrix_iff, Matrix.mem_stochasticGroup_iff]
  rfl

/-- Un-transposed one-row-sum transformation $\mathcal{M}_{\tilde{n}} \mathcal{M}_n^{-1}$ lifted
into $\mathrm{GL}(\nu, \mathbb{R})$ as an element of the canonical `Matrix.stochasticGroup`. -/
noncomputable def orsGL {γ n n' N : ℕ}
    (hν : oneCount γ n N = oneCount γ n' N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ)))
    (hM' : IsUnit ((loopMatrixM γ n' N).map (Int.castRingHom ℂ))) :
    Matrix.GeneralLinearGroup (Fin (oneCount γ n N)) ℝ :=
  Matrix.GeneralLinearGroup.mk''
    (Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixMReal γ n' N) *
      (loopMatrixMReal γ n N)⁻¹)
    (by
      rw [Matrix.det_mul, Matrix.det_reindex_self, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have hu : (loopMatrixMReal γ n N).det ≠ 0 := isUnit_iff_ne_zero.mp
        ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_loopMatrixM_complex_iff γ n N).mp hM))
      have hu' : (loopMatrixMReal γ n' N).det ≠ 0 := isUnit_iff_ne_zero.mp
        ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_loopMatrixM_complex_iff γ n' N).mp hM'))
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hu' (inv_ne_zero hu)))

@[simp, grind =]
theorem coe_orsGL {γ n n' N : ℕ}
    (hν : oneCount γ n N = oneCount γ n' N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ)))
    (hM' : IsUnit ((loopMatrixM γ n' N).map (Int.castRingHom ℂ))) :
    (orsGL hν hM hM' :
        Matrix (Fin (oneCount γ n N)) (Fin (oneCount γ n N)) ℝ) =
      Matrix.reindex (finCongr hν.symm) (finCongr hν.symm) (loopMatrixMReal γ n' N) *
        (loopMatrixMReal γ n N)⁻¹ := by rfl

/-- Membership of the un-transposed one-row-sum transformation $\mathcal{M}_{\tilde{n}}
\mathcal{M}_n^{-1}$ in the canonical `PaperLib` subgroup `Matrix.stochasticGroup`. -/
theorem orsGL_mem_matrix_stochasticGroup {γ n n' N : ℕ}
    (hν : oneCount γ n N = oneCount γ n' N)
    (hM : IsUnit ((loopMatrixM γ n N).map (Int.castRingHom ℂ)))
    (hM' : IsUnit ((loopMatrixM γ n' N).map (Int.castRingHom ℂ))) :
    orsGL hν hM hM' ∈ Matrix.stochasticGroup (Fin (oneCount γ n N)) := by
  rw [Matrix.mem_stochasticGroup_iff]
  intro i
  exact row_sum_loopMatrixMReal_mul_inv hν hM i

end Papers.arxiv_2310_07071
