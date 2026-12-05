module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
   "Multivariate Meixner polynomials as Birth and Death polynomials",
   arXiv:2310.04968 (v1), https://arxiv.org/abs/2310.04968v1. Copyright (c) 2023
   Ryu Sasaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2310_04968.MvMeixnerGenFun

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Linear Spectrum, Generating PDE, Eigenpolynomial Equation, and $\mathfrak{S}_n$ Symmetry

Lean 4 formalization of Section 5.4 (`\label{sec:Hteigen}`, `main.tex` lines 659–777) from
Ryu Sasaki, *Multivariate Meixner polynomials as Birth and Death polynomials*
(`arXiv:2310.04968v1`, `main.tex`).

## Main declarations

* `meixnerSpectrum`, `eval_single_mvMeixnerPoly`, `meixnerSpectrum_eq_of_mvMeixnerDiffOpPoly_eq`:
  linear spectrum $\mathcal{E}(\mathbf{m}) = \sum_j m_j \lambda_j$.
* `hasDerivAt_mvMeixnerGenFun_update`, `bdDiffOp_mvMeixnerGenFun`: generating-function PDE
  `\eqref{genform}`, plus `erratum_line739_counterexample` for `main.tex` line 739.
* `mvPolynomial_eq_zero_of_eval_natCast`, `bdDiffOp_mvMeixnerPoly`,
  `mvMeixnerDiffOpPoly_mvMeixnerPoly`: eigenpolynomial equation `\eqref{Pmeigpol}`.
* `mvMeixnerPoly_perm_cols`, `mvMeixnerPoly_meixnerSystemParam_comp`, `rename_mvMeixnerPoly`,
  `rename_mvMeixnerPoly_canonical`: $\mathfrak{S}_n$ symmetry.

## Source correspondence

* Section 5.4 (`main.tex` lines 686–694), `\eqref{eigform}`:
  `meixnerSpectrum`, `eval_single_mvMeixnerPoly`, `meixnerSpectrum_eq_of_mvMeixnerDiffOpPoly_eq`.
* Section 5.4 (`main.tex` lines 697–758), `\eqref{Pmeigpol}`, `\eqref{genform}`:
  `hasDerivAt_mvMeixnerGenFun_update`, `bdDiffOp_mvMeixnerGenFun`,
  `mvPolynomial_eq_zero_of_eval_natCast`, `bdDiffOp_mvMeixnerPoly`,
  `mvMeixnerDiffOpPoly_mvMeixnerPoly`.
* Section 5.4 (`main.tex` lines 769–775), `\label{Snsymm}`: `mvMeixnerPoly_perm_cols`,
  `mvMeixnerPoly_meixnerSystemParam_comp`, `rename_mvMeixnerPoly`,
  `rename_mvMeixnerPoly_canonical`.

## Formalization Notes

* `main.tex` line 739 (`erratum_line739_counterexample`): the death-term rewrite prints
  $(1 - e^{\partial_i})$ instead of $(1 - e^{-\partial_i})$.
-/

public section

namespace Papers.arxiv_2310_04968

open scoped Nat Topology
open Finset Filter Matrix MvPolynomial Polynomial

/-! ### Linear Spectrum (`\label{lineareig}`, `\eqref{eigform}`) -/

section LinearSpectrum

variable {n : ℕ}

/-- Linear eigenvalue $\mathcal{E}(\mathbf{m}) = \sum_{j=1}^n m_j \lambda_j$ (`\eqref{eigform}`)
for the multivariate Meixner difference operator. -/
@[expose] noncomputable def meixnerSpectrum (c : Fin n → ℝ) (m : Fin n → ℕ) : ℝ :=
  ∑ j : Fin n, (m j : ℝ) * meixnerEigenvalue c j

/-- Defining formula for `meixnerSpectrum`. -/
theorem meixnerSpectrum_def (c : Fin n → ℝ) :
    meixnerSpectrum c = fun m ↦ ∑ j : Fin n, (m j : ℝ) * meixnerEigenvalue c j := rfl

/-- Evaluation formula for `meixnerSpectrum`. -/
@[simp, grind =] theorem meixnerSpectrum_apply (c : Fin n → ℝ) (m : Fin n → ℕ) :
    meixnerSpectrum c m = ∑ j : Fin n, (m j : ℝ) * meixnerEigenvalue c j := rfl

/-- Zero multi-index has eigenvalue `0`. -/
theorem meixnerSpectrum_zero (c : Fin n → ℝ) : meixnerSpectrum c 0 = 0 := by simp

/-- Unit multi-index `Pi.single j 1` has eigenvalue `meixnerEigenvalue c j`. -/
theorem meixnerSpectrum_single (c : Fin n → ℝ) (j : Fin n) :
    meixnerSpectrum c (Pi.single j 1) = meixnerEigenvalue c j := by
  classical
  rw [meixnerSpectrum_apply, Finset.sum_eq_single j
    (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (by simp)]; simp

/-- Nonnegativity of `meixnerSpectrum` under standard parameter assumptions. -/
theorem meixnerSpectrum_nonneg {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) (m : Fin n → ℕ) :
    0 ≤ meixnerSpectrum c m :=
  Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Nat.cast_nonneg _) (meixnerEigenvalue_pos hc_pos hc_sum hc_inj j).le

/-- Strict positivity of `meixnerSpectrum` for every nonzero multi-index `m`. -/
theorem meixnerSpectrum_pos {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c)
    {m : Fin n → ℕ} (hm : m ≠ 0) : 0 < meixnerSpectrum c m := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
  exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
    (meixnerEigenvalue_pos hc_pos hc_sum hc_inj j)) (Finset.single_le_sum (fun r _ ↦
      mul_nonneg (Nat.cast_nonneg _) (meixnerEigenvalue_pos hc_pos hc_sum hc_inj r).le)
      (Finset.mem_univ j))

/-- Invariance of `meixnerSpectrum` under coordinate permutations of `c`. -/
theorem meixnerSpectrum_comp_equiv (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    meixnerSpectrum (c ∘ σ) m = meixnerSpectrum c m := by
  simp only [meixnerSpectrum_apply, meixnerEigenvalue_comp_equiv]

private lemma ascPochhammer_eval_neg_one_of_two_le {K : Type*} [Field K] {r : ℕ} (hr : 2 ≤ r) :
    (ascPochhammer K r).eval (-1 : K) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp]; simp

/-- Linear-coordinate evaluation of `mvMeixnerPoly`:
$P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{e}_i) = 1 + \frac{1}{\beta} \sum_j m_j u_{ij}$. -/
theorem eval_single_mvMeixnerPoly {K : Type*} [Field K] (β : K)
    (u : Matrix (Fin n) (Fin n) K) (m : Fin n → ℕ) (i : Fin n) :
    MvPolynomial.eval (Pi.single i (1 : K)) (mvMeixnerPoly β u m) =
      1 + (1 / β) * ∑ j : Fin n, (m j : K) * u i j := by
  classical
  rw [eval_mvMeixnerPoly]
  let term : (Fin n × Fin n → ℕ) → K := fun A ↦
    (∏ r : Fin n, (ascPochhammer K (∑ k : Fin n, A (r, k))).eval (-(Pi.single i (1 : K) r))) *
      (∏ k : Fin n, (ascPochhammer K (∑ r : Fin n, A (r, k))).eval (-(m k : K))) *
      (∏ p : Fin n × Fin n, u p.1 p.2 ^ A p) /
      ((ascPochhammer K (∑ p : Fin n × Fin n, A p)).eval β * ∏ p : Fin n × Fin n, ((A p)! : K))
  let f : Fin n → (Fin n × Fin n → ℕ) := fun j ↦ Pi.single (i, j) 1
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    by_contra hne; have h1 := congr_fun h (i, j₁); simp [f, hne] at h1
  let T : Finset (Fin n) := Finset.univ.filter fun j ↦ 1 ≤ m j
  let S : Finset (Fin n × Fin n → ℕ) := insert 0 (T.image f)
  have hS_sub : S ⊆ mvMeixnerIndexBox m := fun A hA ↦ by
    rw [mem_mvMeixnerIndexBox]; rcases Finset.mem_insert.mp hA with rfl | himg
    · simp
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp himg
      intro ⟨r, k⟩; by_cases hp : (r, k) = (i, j)
      · cases hp; simpa [f] using (Finset.mem_filter.mp hj).2
      · simp [f, hp]
  have hvanish : ∀ A ∈ mvMeixnerIndexBox m, A ∉ S → term A = 0 := fun A hA_box hA_not ↦ by
    suffices h : (∏ r : Fin n,
        (ascPochhammer K (∑ k : Fin n, A (r, k))).eval (-(Pi.single i (1 : K) r))) = 0 by
      simp [term, h]
    by_cases hother : ∃ r ≠ i, ∑ k : Fin n, A (r, k) ≠ 0
    · obtain ⟨r, hri, hr_ne⟩ := hother
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [Pi.single_eq_of_ne hri, hr_ne])
    push Not at hother
    have hrow0 r (hri : r ≠ i) k : A (r, k) = 0 := Nat.le_zero.mp
      ((Finset.single_le_sum (f := fun k ↦ A (r, k)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ k)).trans_eq (hother r hri))
    suffices hi_ge2 : 2 ≤ ∑ j : Fin n, A (i, j) from Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [Pi.single_eq_same]; exact ascPochhammer_eval_neg_one_of_two_le hi_ge2)
    by_contra! hi_lt2
    rcases Nat.eq_zero_or_pos (∑ j : Fin n, A (i, j)) with h0 | hpos
    · have hA0 : A = 0 := funext fun ⟨r, k⟩ ↦ if hri : r = i then
        hri ▸ Finset.sum_eq_zero_iff.mp h0 k (Finset.mem_univ k) else hrow0 r hri k
      exact hA_not (hA0 ▸ Finset.mem_insert_self 0 _)
    · have h1 : ∑ j : Fin n, A (i, j) = 1 := by omega
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, A (i, j₀) ≠ 0 := by
        by_contra hall; push Not at hall
        have := Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ hall j; omega
      have hj₀_one : A (i, j₀) = 1 ∧ ∑ k ∈ Finset.univ.erase j₀, A (i, k) = 0 := by
        have := Finset.add_sum_erase Finset.univ (fun k ↦ A (i, k)) (Finset.mem_univ j₀); omega
      have hcol_0 j (hjj₀ : j ≠ j₀) : A (i, j) = 0 :=
        Finset.sum_eq_zero_iff.mp hj₀_one.2 j (Finset.mem_erase.mpr ⟨hjj₀, Finset.mem_univ j⟩)
      have hAf : A = f j₀ := funext fun ⟨r, k⟩ ↦ by
        by_cases hrk : (r, k) = (i, j₀)
        · cases hrk; simp [f, hj₀_one.1]
        · simp only [f, Pi.single_apply, hrk, ↓reduceIte]
          exact if hri : r = i then
            (by subst hri; exact hcol_0 k fun hk ↦ hrk (by simp [hk])) else hrow0 r hri k
      have hj₀_T : j₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by
        have hle := (mem_mvMeixnerIndexBox.mp hA_box) (i, j₀); dsimp only at hle; omega⟩
      exact hA_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j₀, hj₀_T, hAf.symm⟩))
  have hnot0 : (0 : Fin n × Fin n → ℕ) ∉ T.image f := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j _ hfj; have h1 := congr_fun hfj (i, j); simp [f] at h1
  have hj_term (j : Fin n) : term (f j) = (1 / β) * ((m j : K) * u i j) := by
    have hp_X : (∏ r : Fin n, (ascPochhammer K (∑ k : Fin n, f j (r, k))).eval
        (-(Pi.single i (1 : K) r))) = -1 := (Finset.prod_eq_single i
      (fun r _ hri ↦ by simp [f, hri]) (by simp)).trans (by simp [f, Pi.single_apply])
    have hp_m : (∏ k : Fin n, (ascPochhammer K (∑ r : Fin n, f j (r, k))).eval (-(m k : K))) =
        -(m j : K) := (Finset.prod_eq_single j
      (fun k _ hkj ↦ by simp [f, hkj]) (by simp)).trans (by simp [f, Pi.single_apply])
    have hp_u : (∏ p : Fin n × Fin n, u p.1 p.2 ^ f j p) = u i j := (Finset.prod_eq_single (i, j)
      (fun p _ hp ↦ by simp [f, hp]) (by simp)).trans (by simp [f])
    have hfac : (∏ p : Fin n × Fin n, ((f j p)! : K)) = 1 :=
      Finset.prod_eq_one fun p _ ↦ by by_cases hp : p = (i, j) <;> simp [f, hp]
    simp only [term, hp_X, hp_m, hp_u, hfac, show ∑ p : Fin n × Fin n, f j p = 1 from by simp [f],
      ascPochhammer_one, Polynomial.eval_X, mul_one, neg_mul_neg]; ring
  change ∑ A ∈ mvMeixnerIndexBox m, term A = _
  rw [← Finset.sum_subset hS_sub hvanish, Finset.sum_insert hnot0,
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ hf_inj h), show term 0 = 1 by simp [term],
    Finset.sum_congr rfl fun j _ ↦ hj_term j, ← Finset.mul_sum]; congr 2
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjT ↦ ?_
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjT
  simp [Nat.lt_one_iff.mp hjT]

/-- Linear-spectrum uniqueness (`\label{lineareig}`, `\eqref{eigform}`): if
$P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{X})$ is an eigenpolynomial of `mvMeixnerDiffOpPoly β c`
with eigenvalue `lam`, then `lam = meixnerSpectrum c m`. -/
theorem meixnerSpectrum_eq_of_mvMeixnerDiffOpPoly_eq {β lam : ℝ} (hβ : β ≠ 0)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) {m : Fin n → ℕ}
    (heig : mvMeixnerDiffOpPoly β c (mvMeixnerPoly β (canonicalMeixnerParam c) m) =
      MvPolynomial.C lam * mvMeixnerPoly β (canonicalMeixnerParam c) m) :
    lam = meixnerSpectrum c m := by
  have hev := congrArg (MvPolynomial.eval (0 : Fin n → ℝ)) heig
  rw [map_mul, MvPolynomial.eval_C, eval_zero_mvMeixnerPoly, mul_one,
    show (0 : Fin n → ℝ) = fun i : Fin n ↦ ((0 : Fin n → ℕ) i : ℝ) from by ext; simp,
    eval_natCast_mvMeixnerDiffOpPoly, bdDiffOp_apply] at hev
  rw [Finset.sum_congr rfl fun i _ ↦ show meixnerBirthRate β i 0 * _ + _ =
      -∑ j : Fin n, (m j : ℝ) * canonicalMeixnerParam c i j by
    rw [show (fun r : Fin n ↦ ((0 : Fin n → ℕ) r : ℝ)) = 0 from by ext; simp,
      show (fun r : Fin n ↦ (((0 + Pi.single i 1 : Fin n → ℕ) r) : ℝ)) = Pi.single i (1 : ℝ) from
        by ext r; by_cases hri : r = i <;> simp [hri],
      eval_zero_mvMeixnerPoly, eval_single_mvMeixnerPoly, meixnerBirthRate_apply,
      meixnerDeathRate_apply]
    simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, add_zero, mul_zero, zero_mul]
    field_simp [hβ]; ring, Finset.sum_neg_distrib, Finset.sum_comm] at hev
  refine hev.symm.trans ?_
  simp_rw [← Finset.mul_sum, sum_canonicalMeixnerParam_col hc_pos hc_sum hc_inj,
    meixnerSpectrum_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]

end LinearSpectrum

/-! ### Generating-Function PDE (`\eqref{genform}`) and Line-739 Erratum -/

section GenFunPDE

variable {n : ℕ}

private lemma hasDerivAt_sum_mul_update (a t : Fin n → ℝ) (k : Fin n) (s : ℝ) :
    HasDerivAt (fun r ↦ ∑ j : Fin n, a j * Function.update t k r j) (a k) s := by
  have heq : (fun r ↦ ∑ j : Fin n, a j * Function.update t k r j) =
      fun r ↦ a k * r + ∑ j ∈ Finset.univ.erase k, a j * t j := by
    ext r; rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a j * Function.update t k r j)
      (Finset.mem_univ k), Function.update_self]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  rw [heq]
  simpa using ((hasDerivAt_id s).const_mul (a k)).add_const (∑ j ∈ Finset.univ.erase k, a j * t j)

/-- Explicit partial derivative of `s ↦ mvMeixnerGenFun β u x (Function.update t k s)` at `t k`
whenever `∑ j, t j ≠ 1`. -/
theorem hasDerivAt_mvMeixnerGenFun_update (β : ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℕ) {t : Fin n → ℝ} (ht : ∑ j : Fin n, t j ≠ 1) (k : Fin n) :
    HasDerivAt (fun s ↦ mvMeixnerGenFun β u x (Function.update t k s))
      ((β + ((∑ i : Fin n, x i : ℕ) : ℝ)) *
          (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ i : Fin n, x i : ℕ) : ℝ) - 1) *
          ∏ i : Fin n, (1 - ∑ j : Fin n, (1 - u i j) * t j) ^ x i -
        (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ i : Fin n, x i : ℕ) : ℝ)) *
          ∑ i : Fin n, (x i : ℝ) * (1 - u i k) *
            (1 - ∑ j : Fin n, (1 - u i j) * t j) ^ (x i - 1) *
            ∏ r ∈ Finset.univ.erase i, (1 - ∑ j : Fin n, (1 - u r j) * t j) ^ x r)
      (t k) := by
  let exp : ℝ := -β - ((∑ i : Fin n, x i : ℕ) : ℝ)
  have hf1 : HasDerivAt (fun s ↦ (1 - ∑ j : Fin n, Function.update t k s j) ^ exp)
      ((β + ((∑ i : Fin n, x i : ℕ) : ℝ)) * (1 - ∑ j : Fin n, t j) ^ (exp - 1)) (t k) := by
    refine ((HasDerivAt.rpow_const
      (by simpa using (hasDerivAt_sum_mul_update (fun _ ↦ 1) t k (t k)).const_sub 1 :
        HasDerivAt (fun s ↦ 1 - ∑ j : Fin n, Function.update t k s j) (-1) (t k))
      (Or.inl (by simpa [Function.update_eq_self] using sub_ne_zero.mpr ht.symm)))).congr_deriv
      ?_
    simp only [Function.update_eq_self, exp]; ring
  have hfactor (i : Fin n) :
      HasDerivAt (fun s ↦ (1 - ∑ j : Fin n, (1 - u i j) * Function.update t k s j) ^ x i)
        (-((x i : ℝ) * (1 - u i k) *
          (1 - ∑ j : Fin n, (1 - u i j) * t j) ^ (x i - 1))) (t k) := by
    refine (((hasDerivAt_sum_mul_update (fun j ↦ 1 - u i j) t k (t k)).const_sub 1).pow
      (x i)).congr_deriv ?_; simp only [Function.update_eq_self]; ring
  have hf2 : HasDerivAt
      (fun s ↦ ∏ i : Fin n, (1 - ∑ j : Fin n, (1 - u i j) * Function.update t k s j) ^ x i)
      (-∑ i : Fin n, (x i : ℝ) * (1 - u i k) *
          (1 - ∑ j : Fin n, (1 - u i j) * t j) ^ (x i - 1) *
          ∏ r ∈ Finset.univ.erase i, (1 - ∑ j : Fin n, (1 - u r j) * t j) ^ x r) (t k) := by
    refine (HasDerivAt.fun_finsetProd fun i _ ↦ hfactor i).congr_deriv ?_
    simp only [smul_eq_mul, Function.update_eq_self, mul_neg, Finset.sum_neg_distrib]
    exact congrArg (-·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  refine ((hf1.mul hf2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [mvMeixnerGenFun_def, exp])).congr_deriv ?_
  simp only [Function.update_eq_self, exp]; ring

private lemma mvMeixnerGenFun_add_single (β : ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℕ) (t : Fin n → ℝ) (i : Fin n) :
    mvMeixnerGenFun β u (x + Pi.single i 1) t =
      (1 - ∑ j : Fin n, (1 - u i j) * t j) *
        (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ r : Fin n, x r : ℕ) : ℝ) - 1) *
        ∏ r : Fin n, (1 - ∑ j : Fin n, (1 - u r j) * t j) ^ x r := by
  rw [mvMeixnerGenFun_def, show ∑ r : Fin n, (x + (Pi.single i 1 : Fin n → ℕ)) r =
      (∑ r : Fin n, x r) + 1 by simp [Finset.sum_add_distrib], Nat.cast_add, Nat.cast_one,
    show -β - (((∑ r : Fin n, x r : ℕ) : ℝ) + 1) = -β - ((∑ r : Fin n, x r : ℕ) : ℝ) - 1 by
      ring, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun r ↦ (1 - ∑ j, (1 - u r j) * t j) ^ x r)
      (Finset.mem_univ i),
    show (∏ r ∈ Finset.univ.erase i, (1 - ∑ j : Fin n, (1 - u r j) * t j) ^
        (x + (Pi.single i 1 : Fin n → ℕ)) r) =
      ∏ r ∈ Finset.univ.erase i, (1 - ∑ j : Fin n, (1 - u r j) * t j) ^ x r from
      Finset.prod_congr rfl fun r hr ↦ by simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hr).1]]
  simp only [Pi.add_apply, Pi.single_eq_same, pow_succ']; ring

private lemma mvMeixnerGenFun_sub_single (β : ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin n → ℕ} {t : Fin n → ℝ} (ht : ∑ j : Fin n, t j ≠ 1) {i : Fin n} (hxi : x i ≠ 0) :
    mvMeixnerGenFun β u (x - Pi.single i 1) t =
      (1 - ∑ j : Fin n, t j) *
        (1 - ∑ j : Fin n, t j) ^ (-β - ((∑ r : Fin n, x r : ℕ) : ℝ)) *
        (1 - ∑ j : Fin n, (1 - u i j) * t j) ^ (x i - 1) *
        ∏ r ∈ Finset.univ.erase i, (1 - ∑ j : Fin n, (1 - u r j) * t j) ^ x r := by
  have hnat : ∑ r : Fin n, (x - (Pi.single i 1 : Fin n → ℕ)) r + 1 = ∑ r : Fin n, x r := by
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (x - (Pi.single i 1 : Fin n → ℕ)) r)
        (Finset.mem_univ i), ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i),
      show (∑ r ∈ Finset.univ.erase i, (x - (Pi.single i 1 : Fin n → ℕ)) r) =
        ∑ r ∈ Finset.univ.erase i, x r from
        Finset.sum_congr rfl fun r hr ↦ by simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hr).1]]
    simp only [Pi.sub_apply, Pi.single_eq_same]; omega
  rw [mvMeixnerGenFun_def, show ((∑ r : Fin n, (x - (Pi.single i 1 : Fin n → ℕ)) r : ℕ) : ℝ) =
      ((∑ r : Fin n, x r : ℕ) : ℝ) - 1 by
    linarith [show (((∑ r : Fin n, (x - (Pi.single i 1 : Fin n → ℕ)) r : ℕ) : ℝ) + 1) =
      ((∑ r : Fin n, x r : ℕ) : ℝ) from by exact_mod_cast hnat],
    show -β - (((∑ r : Fin n, x r : ℕ) : ℝ) - 1) = -β - ((∑ r : Fin n, x r : ℕ) : ℝ) + 1 by ring,
    Real.rpow_add_one (sub_ne_zero.mpr ht.symm),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    show (∏ r ∈ Finset.univ.erase i, (1 - ∑ j : Fin n, (1 - u r j) * t j) ^
        (x - (Pi.single i 1 : Fin n → ℕ)) r) =
      ∏ r ∈ Finset.univ.erase i, (1 - ∑ j : Fin n, (1 - u r j) * t j) ^ x r from
      Finset.prod_congr rfl fun r hr ↦ by simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hr).1]]
  simp only [Pi.sub_apply, Pi.single_eq_same]; ring

/-- Generating-function PDE `\eqref{genform}` (`main.tex` lines 706–758):
$\widetilde{\mathcal{H}} G(\beta, \mathbf{u}, \mathbf{x}; \mathbf{t}) =
\sum_{k=1}^n \lambda_k t_k \frac{\partial}{\partial t_k}
G(\beta, \mathbf{u}, \mathbf{x}; \mathbf{t})$. -/
theorem bdDiffOp_mvMeixnerGenFun (β : ℝ) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (x : Fin n → ℕ) {t : Fin n → ℝ}
    (ht : ∑ j : Fin n, t j ≠ 1) :
    bdDiffOp (meixnerBirthRate β) (meixnerDeathRate c)
        (fun y ↦ mvMeixnerGenFun β (canonicalMeixnerParam c) y t) x =
      ∑ k : Fin n, meixnerEigenvalue c k * t k *
        deriv (fun s ↦ mvMeixnerGenFun β (canonicalMeixnerParam c) x (Function.update t k s))
          (t k) := by
  let B : Fin n → ℝ := fun i ↦ 1 - ∑ j : Fin n, (1 - canonicalMeixnerParam c i j) * t j
  set S : ℝ := 1 - ∑ j : Fin n, t j
  set E : ℝ := -β - ((∑ r : Fin n, x r : ℕ) : ℝ)
  let P : ℝ := ∏ r : Fin n, B r ^ x r
  let Q : Fin n → ℝ := fun i ↦ ∏ r ∈ Finset.univ.erase i, B r ^ x r
  have hS : S ≠ 0 := sub_ne_zero.mpr ht.symm
  have hBS (i : Fin n) : B i - S = ∑ k : Fin n, canonicalMeixnerParam c i k * t k := by
    dsimp only [B, S]; simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]; ring
  have hG_eq : mvMeixnerGenFun β (canonicalMeixnerParam c) x t = S * S ^ (E - 1) * P := by
    rw [mvMeixnerGenFun_def]; change S ^ E * P = S * S ^ (E - 1) * P
    rw [Real.rpow_sub_one hS, mul_div_cancel₀ _ hS]
  have hdiff_up (i : Fin n) :
      mvMeixnerGenFun β (canonicalMeixnerParam c) x t -
        mvMeixnerGenFun β (canonicalMeixnerParam c) (x + Pi.single i 1) t =
        (-∑ k : Fin n, canonicalMeixnerParam c i k * t k) * S ^ (E - 1) * P := by
    rw [hG_eq, mvMeixnerGenFun_add_single]; change S * S ^ (E - 1) * P - B i * S ^ (E - 1) * P = _
    rw [← hBS i]; ring
  have hdeath_term (i : Fin n) :
      meixnerDeathRate c i x *
          (mvMeixnerGenFun β (canonicalMeixnerParam c) x t -
            latticeShiftDown i (fun y ↦ mvMeixnerGenFun β (canonicalMeixnerParam c) y t) x) =
        -(S ^ E * ∑ k : Fin n, meixnerEigenvalue c k * t k *
            ((x i : ℝ) * (1 - canonicalMeixnerParam c i k) * B i ^ (x i - 1) * Q i)) := by
    by_cases hxi : x i = 0
    · simp [meixnerDeathRate_apply, hxi]
    · have hG_split : mvMeixnerGenFun β (canonicalMeixnerParam c) x t =
          B i * S ^ E * B i ^ (x i - 1) * Q i := by
        rw [mvMeixnerGenFun_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          show B i ^ x i = B i * B i ^ (x i - 1) from by
            nth_rw 1 [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hxi)]; rw [pow_succ']]
        change S ^ E * _ = _; ring
      have hsum_k : (c i)⁻¹ * (B i - S) =
          -∑ k : Fin n, meixnerEigenvalue c k * (1 - canonicalMeixnerParam c i k) * t k := by
        rw [hBS i, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          linear_combination t k * mul_one_sub_canonicalMeixnerParam hc_pos hc_sum hc_inj i k
      rw [latticeShiftDown_of_ne_zero i _ hxi, hG_split,
        mvMeixnerGenFun_sub_single β (canonicalMeixnerParam c) ht hxi,
        show meixnerDeathRate c i x * (B i * S ^ E * B i ^ (x i - 1) * Q i -
              S * S ^ E * B i ^ (x i - 1) * Q i) =
            (x i : ℝ) * S ^ E * B i ^ (x i - 1) * Q i * ((c i)⁻¹ * (B i - S)) from by
          rw [meixnerDeathRate_apply]; ring,
        hsum_k, mul_neg, Finset.mul_sum, Finset.mul_sum]
      exact congrArg (-·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hderiv (k : Fin n) :
      deriv (fun s ↦ mvMeixnerGenFun β (canonicalMeixnerParam c) x (Function.update t k s))
          (t k) =
        (β + ((∑ r : Fin n, x r : ℕ) : ℝ)) * S ^ (E - 1) * P -
          S ^ E * ∑ i : Fin n, (x i : ℝ) * (1 - canonicalMeixnerParam c i k) *
            B i ^ (x i - 1) * Q i :=
    (hasDerivAt_mvMeixnerGenFun_update β (canonicalMeixnerParam c) x ht k).deriv
  have hR (f g : Fin n → ℝ) : (∑ k : Fin n, meixnerEigenvalue c k * t k * (f k - g k)) =
      (∑ k : Fin n, meixnerEigenvalue c k * t k * f k) -
        ∑ k : Fin n, meixnerEigenvalue c k * t k * g k := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
  rw [bdDiffOp_apply, Finset.sum_add_distrib]
  simp_rw [hdiff_up, hdeath_term, hderiv, meixnerBirthRate_apply]
  rw [hR, Finset.sum_neg_distrib, ← sub_eq_add_neg]; congr 1
  · rw [show (∑ r : Fin n, (x r : ℝ)) = ((∑ r : Fin n, x r : ℕ) : ℝ) from by simp]
    simp_rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (∑ i : Fin n, (β + ((∑ r : Fin n, x r : ℕ) : ℝ)) *
          (-(canonicalMeixnerParam c i k * t k) * S ^ (E - 1) * P)) =
        (∑ i : Fin n, canonicalMeixnerParam c i k) *
          (-t k * ((β + ((∑ r : Fin n, x r : ℕ) : ℝ)) * S ^ (E - 1) * P)) from by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
      sum_canonicalMeixnerParam_col hc_pos hc_sum hc_inj k]; ring
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Counterexample witnessing the typographical error in `main.tex` line 739: at `n = 1`, `β = 1`,
`c = ![1/2]`, `x = ![1]`, `t = ![1/4]`, the printed upward-shift sum `(1 - e^{\partial_i})`
(`16/27`) differs from the actual downward-shift death term `(1 - e^{-\partial_i})` (`-8/9`) used
on lines 719 and 741. -/
theorem erratum_line739_counterexample :
    let n := 1
    let β : ℝ := 1
    let c : Fin n → ℝ := ![1 / 2]
    let x : Fin n → ℕ := ![1]
    let t : Fin n → ℝ := ![1 / 4]
    let G : (Fin n → ℕ) → ℝ := fun y ↦ mvMeixnerGenFun β (canonicalMeixnerParam c) y t
    (∑ i : Fin n, meixnerDeathRate c i x * (G x - latticeShiftUp i G x)) = 16 / 27 ∧
      (∑ i : Fin n, meixnerDeathRate c i x * (G x - latticeShiftDown i G x)) = -8 / 9 ∧
      (∑ i : Fin n, meixnerDeathRate c i x * (G x - latticeShiftUp i G x)) ≠
        (∑ i : Fin n, meixnerDeathRate c i x * (G x - latticeShiftDown i G x)) := by
  intro n β c x t G
  have hc_pos : ∀ i : Fin 1, 0 < c i := fun i ↦ by fin_cases i; norm_num [c]
  have hc_inj : Function.Injective c := fun i j _ ↦ by fin_cases i; fin_cases j; rfl
  obtain ⟨j, hj⟩ := (eval_meixnerCharPoly_eq_zero_iff_exists_meixnerEigenvalue hc_pos
    (by norm_num [c] : ∑ i : Fin 1, c i < 1) hc_inj 1).mp
    (by rw [eval_meixnerCharPoly]; norm_num [c])
  have heig0 : meixnerEigenvalue c 0 = 1 := by rwa [← Fin.eq_zero j]
  have hG_val (k : ℕ) : G ![k] = (3 / 4 : ℝ) ^ (-1 - (k : ℝ)) * (1 / 2 : ℝ) ^ k := by
    dsimp only [G]; rw [mvMeixnerGenFun_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.prod_singleton, Matrix.cons_val_fin_one, canonicalMeixnerParam_apply, heig0]
    norm_num [β, c, t]
  have hL : (∑ i : Fin 1, meixnerDeathRate c i x * (G x - latticeShiftUp i G x)) = 16 / 27 := by
    rw [Finset.sum_eq_single (0 : Fin 1) (fun i _ hi ↦ absurd (Fin.eq_zero i) hi) (by simp),
      meixnerDeathRate_apply, latticeShiftUp_apply,
      show x + Pi.single 0 1 = ![2] from by ext i; fin_cases i; norm_num [x],
      show x = ![1] from rfl, hG_val 1, hG_val 2]; norm_num [c]
  have hR : (∑ i : Fin 1, meixnerDeathRate c i x * (G x - latticeShiftDown i G x)) = -8 / 9 := by
    rw [Finset.sum_eq_single (0 : Fin 1) (fun i _ hi ↦ absurd (Fin.eq_zero i) hi) (by simp),
      meixnerDeathRate_apply, latticeShiftDown_of_ne_zero (n := 1) 0 G (by norm_num [x]),
      show x - Pi.single 0 1 = ![0] from by ext i; fin_cases i; norm_num [x],
      show x = ![1] from rfl, hG_val 1, hG_val 0]; norm_num [c]
  exact ⟨hL, hR, by rw [hL, hR]; norm_num⟩

end GenFunPDE

/-! ### Eigenpolynomial Equation `\eqref{Pmeigpol}` -/

section EigenpolynomialEquation

variable {n : ℕ}

/-- A multivariate polynomial over a characteristic-zero field vanishing on $\mathbb{N}_0^n$ is
identically zero. -/
theorem mvPolynomial_eq_zero_of_eval_natCast {K : Type*} [Field K] [CharZero K]
    {P : MvPolynomial (Fin n) K}
    (h : ∀ x : Fin n → ℕ, MvPolynomial.eval (fun i : Fin n ↦ (x i : K)) P = 0) : P = 0 := by
  classical
  let S : Finset K := Finset.image Nat.cast (Finset.range (P.totalDegree + 1))
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ S) (fun i ↦ ?_) fun x hx ↦ ?_
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (P.degreeOf_le_totalDegree i)
  · simp only [S, Finset.mem_image, Finset.mem_range] at hx
    choose y hy using hx; exact (funext fun i ↦ (hy i).2.symm) ▸ h y

private noncomputable def meixnerEigenPolyRadius {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  1 / (2 * ((n : ℝ) + 1) * (∑ i : Fin n, ∑ j : Fin n, |1 - u i j| + 1))

private lemma meixnerEigenPolyRadius_pos (u : Matrix (Fin n) (Fin n) ℝ) :
    0 < meixnerEigenPolyRadius u := by
  have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |1 - u i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  dsimp only [meixnerEigenPolyRadius]; positivity

private lemma meixnerEigenPolyRadius_bounds (u : Matrix (Fin n) (Fin n) ℝ) {t : Fin n → ℝ}
    (ht : ∀ j : Fin n, |t j| < meixnerEigenPolyRadius u) :
    ∑ j : Fin n, |t j| < 1 := by
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin n, |1 - u i j| + 1
  have hB0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |1 - u i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hden : 0 < 2 * ((n : ℝ) + 1) * B := by dsimp only [B]; positivity
  refine (Finset.sum_le_sum fun j _ ↦ (ht j).le).trans_lt ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    meixnerEigenPolyRadius, mul_one_div]
  rw [div_lt_one hden]; nlinarith

private lemma nat_mul_pow_sub_one_le {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') (k₀ : ℕ) :
    (k₀ : ℝ) * r ^ (k₀ - 1) ≤ r' ^ k₀ / (r' - r) := by
  have hdiff : 0 < r' - r := sub_pos.mpr hrr'
  rcases k₀ with _ | k₁
  · simp only [Nat.cast_zero, zero_mul, pow_zero]; positivity
  · have hbinom : r' ^ (k₁ + 1) = ∑ d ∈ Finset.range (k₁ + 2),
        r ^ d * (r' - r) ^ (k₁ + 1 - d) * ((k₁ + 1).choose d : ℝ) := by
      nth_rw 1 [show r' = r + (r' - r) by ring]; rw [add_pow]
    have hterm : r ^ k₁ * (r' - r) ^ (k₁ + 1 - k₁) * ((k₁ + 1).choose k₁ : ℝ) ≤ r' ^ (k₁ + 1) :=
      hbinom ▸ Finset.single_le_sum (f := fun d ↦
          r ^ d * (r' - r) ^ (k₁ + 1 - d) * ((k₁ + 1).choose d : ℝ))
        (fun _ _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hr.le _) (pow_nonneg hdiff.le _))
          (Nat.cast_nonneg _)) (by rw [Finset.mem_range]; omega)
    rw [show (k₁ + 1).choose k₁ = k₁ + 1 from by rw [← Nat.choose_symm (Nat.le_succ k₁)]; simp,
      show k₁ + 1 - k₁ = 1 by omega, pow_one] at hterm
    simp only [Nat.add_sub_cancel]; rw [le_div_iff₀ hdiff]; linarith

private lemma hasDerivAt_tsum_mvMeixnerGenFun_update {β : ℝ} (hβ : 0 < β)
    (u : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℕ) {t : Fin n → ℝ}
    (ht : ∀ j : Fin n, |t j| < meixnerEigenPolyRadius u) (k : Fin n) :
    HasSum (fun m : Fin n → ℕ ↦
        (m k : ℝ) * ((ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ)) *
          MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
          ∏ j : Fin n, t j ^ m j))
      (t k * deriv (fun s ↦ mvMeixnerGenFun β u x (Function.update t k s)) (t k)) := by
  let δ := meixnerEigenPolyRadius u; let r : ℝ := (|t k| + δ) / 2; let r' : ℝ := (r + δ) / 2
  have htk : |t k| < δ := ht k; have htk_lt_r : |t k| < r := by dsimp only [r]; linarith
  have hrr' : r < r' := by dsimp only [r', r]; linarith
  have hr'_lt_δ : r' < δ := by dsimp only [r', r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg _) htk_lt_r
  have hr'_pos : 0 < r' := lt_trans hr_pos hrr'
  let a : (Fin n → ℕ) → ℝ := fun m ↦
    (ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ)) *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m)
  let p_k : (Fin n → ℕ) → ℝ := fun m ↦ ∏ j ∈ Finset.univ.erase k, t j ^ m j
  let g : (Fin n → ℕ) → ℝ → ℝ := fun m s ↦ a m * ∏ j : Fin n, Function.update t k s j ^ m j
  let g' : (Fin n → ℕ) → ℝ → ℝ := fun m y ↦ a m * p_k m * ((m k : ℝ) * y ^ (m k - 1))
  let t' : Fin n → ℝ := Function.update t k r'
  have ht'_bd (j : Fin n) : |t' j| < δ := by
    by_cases hjk : j = k
    · subst hjk; simp only [t', Function.update_self, abs_of_pos hr'_pos]; exact hr'_lt_δ
    · simp only [t', Function.update_of_ne hjk]; exact ht j
  obtain ⟨habs_le, habs_sum⟩ :=
    hasSum_mvMeixnerGenFun_abs_bound hβ u x (meixnerEigenPolyRadius_bounds u ht'_bd)
  let u_dom : (Fin n → ℕ) → ℝ := fun m ↦ (1 / (r' - r)) *
    ((ascPochhammer ℝ (∑ j : Fin n, m j)).eval β / (∏ j : Fin n, ((m j)! : ℝ)) *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β (u.map abs) m) *
      ∏ j : Fin n, |t' j| ^ m j)
  have hu_summ : Summable u_dom := habs_sum.summable.mul_left (1 / (r' - r))
  have hg_deriv m y (_ : y ∈ Set.Ioo (-r) r) : HasDerivAt (g m) (g' m y) y := by
    rw [show g m = fun s ↦ (a m * p_k m) * s ^ m k from funext fun s ↦ by
      dsimp only [g, p_k]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
        Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]]
      ring]
    exact (hasDerivAt_pow (m k) y).const_mul (a m * p_k m)
  have hg'_bound m y (hy : y ∈ Set.Ioo (-r) r) : ‖g' m y‖ ≤ u_dom m := by
    have hprod_t' : (∏ j : Fin n, |t' j| ^ m j) =
        r' ^ m k * ∏ j ∈ Finset.univ.erase k, |t j| ^ m j := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ |t' j| ^ m j) (Finset.mem_univ k)]
      simp only [t', Function.update_self, abs_of_pos hr'_pos]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (Finset.mem_erase.mp hj).1])
    calc ‖g' m y‖
        = |a m| * (∏ j ∈ Finset.univ.erase k, |t j| ^ m j) * ((m k : ℝ) * |y| ^ (m k - 1)) := by
          simp only [g', p_k, Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_pow,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m k))]
      _ ≤ |a m| * (∏ j ∈ Finset.univ.erase k, |t j| ^ m j) * (r' ^ m k / (r' - r)) :=
          mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le _) (Nat.cast_nonneg _))
            (nat_mul_pow_sub_one_le hr_pos hrr' (m k)))
            (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _))
      _ = (1 / (r' - r)) * ‖a m * ∏ j : Fin n, t' j ^ m j‖ := by
          simp only [a, Real.norm_eq_abs, abs_mul, Finset.abs_prod, abs_pow, hprod_t']; ring
      _ ≤ u_dom m :=
          mul_le_mul_of_nonneg_left (habs_le m) (div_nonneg zero_le_one (sub_pos.mpr hrr').le)
  have htk_mem : t k ∈ Set.Ioo (-r) r := abs_lt.mp htk_lt_r
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_summ isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound htk_mem
    ((hasSum_mvMeixnerGenFun hβ u x (meixnerEigenPolyRadius_bounds u ht)).summable.congr
      fun m ↦ by simp [g, a, Function.update_eq_self]) htk_mem
  have htsum_eq : (fun s ↦ ∑' m, g m s) =ᶠ[𝓝 (t k)]
      fun s ↦ mvMeixnerGenFun β u x (Function.update t k s) := by
    filter_upwards [Ioo_mem_nhds htk_mem.1 htk_mem.2] with s hs
    have hs_bd (j : Fin n) : |Function.update t k s j| < δ := if hjk : j = k then
      (by subst hjk; simp only [Function.update_self]; linarith [abs_lt.mpr hs])
      else by rw [Function.update_of_ne hjk]; exact ht j
    exact tsum_mvMeixnerGenFun_eq hβ u x (meixnerEigenPolyRadius_bounds u hs_bd)
  rw [(htsum_deriv.congr_of_eventuallyEq htsum_eq.symm).deriv]
  refine ((hu_summ.of_norm_bounded fun m ↦ hg'_bound m (t k) htk_mem).hasSum.mul_left
    (t k)).congr_fun fun m ↦ ?_
  dsimp only [g', p_k]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ t j ^ m j) (Finset.mem_univ k)]
  rcases Nat.eq_zero_or_pos (m k) with h0 | hpos
  · simp [h0]
  · rw [← show t k * t k ^ (m k - 1) = t k ^ m k from by
      nth_rw 2 [← Nat.sub_add_cancel hpos]; rw [pow_succ']]; ring

private lemma hasSum_bdDiffOp_mvMeixnerGenFun {β : ℝ} (hβ : 0 < β) (c : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℕ) {t : Fin n → ℝ}
    (ht_sum : ∑ j : Fin n, |t j| < 1) :
    HasSum (fun r : Fin n → ℕ ↦
        (ascPochhammer ℝ (∑ j : Fin n, r j)).eval β / (∏ j : Fin n, ((r j)! : ℝ)) *
          bdDiffOp (meixnerBirthRate β) (meixnerDeathRate c)
            (fun y ↦ MvPolynomial.eval (fun i : Fin n ↦ (y i : ℝ)) (mvMeixnerPoly β u r)) x *
          ∏ j : Fin n, t j ^ r j)
      (bdDiffOp (meixnerBirthRate β) (meixnerDeathRate c)
        (fun y ↦ mvMeixnerGenFun β u y t) x) := by
  let coeffP : (Fin n → ℕ) → (Fin n → ℕ) → ℝ := fun y r ↦
    (ascPochhammer ℝ (∑ j : Fin n, r j)).eval β / (∏ j : Fin n, ((r j)! : ℝ)) *
      MvPolynomial.eval (fun i : Fin n ↦ (y i : ℝ)) (mvMeixnerPoly β u r) * ∏ j : Fin n, t j ^ r j
  have hG (y : Fin n → ℕ) : HasSum (coeffP y) (mvMeixnerGenFun β u y t) :=
    hasSum_mvMeixnerGenFun hβ u y ht_sum
  have hdn (i : Fin n) : HasSum (fun r ↦ if x i = 0 then 0 else coeffP (x - Pi.single i 1) r)
      (latticeShiftDown i (fun y ↦ mvMeixnerGenFun β u y t) x) := by
    by_cases hxi : x i = 0
    · simp only [hxi, ↓reduceIte, latticeShiftDown_of_eq_zero i _ hxi]; exact hasSum_zero
    · simp only [hxi, ↓reduceIte, latticeShiftDown_of_ne_zero i _ hxi]; exact hG _
  rw [bdDiffOp_apply]
  refine (hasSum_sum (s := Finset.univ) fun i _ ↦ (((hG x).sub (hG _)).mul_left _).add
    (((hG x).sub (hdn i)).mul_left _)).congr_fun fun r ↦ ?_
  rw [bdDiffOp_apply, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i = 0
  · simp only [coeffP, hxi, ↓reduceIte, latticeShiftDown_of_eq_zero i _ hxi]; ring
  · simp only [coeffP, hxi, ↓reduceIte, latticeShiftDown_of_ne_zero i _ hxi]; ring

/-- Lattice eigenpolynomial equation `\eqref{Pmeigpol}` on $\mathbb{N}_0^n$: for `0 < β`,
`0 < c i`, `∑ i, c i < 1`, and injective `c`, every multivariate Meixner polynomial satisfies
$\widetilde{\mathcal{H}} P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{x}) =
\mathcal{E}(\mathbf{m}) P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{x})$. -/
theorem bdDiffOp_mvMeixnerPoly {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (m x : Fin n → ℕ) :
    bdDiffOp (meixnerBirthRate β) (meixnerDeathRate c)
        (fun y ↦ MvPolynomial.eval (fun i : Fin n ↦ (y i : ℝ))
          (mvMeixnerPoly β (canonicalMeixnerParam c) m)) x =
      meixnerSpectrum c m *
        MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ))
          (mvMeixnerPoly β (canonicalMeixnerParam c) m) := by
  let u := canonicalMeixnerParam c
  let coeff : (Fin n → ℕ) → ℝ := fun r ↦
    (ascPochhammer ℝ (∑ j : Fin n, r j)).eval β / (∏ j : Fin n, ((r j)! : ℝ)) *
      (bdDiffOp (meixnerBirthRate β) (meixnerDeathRate c)
          (fun y ↦ MvPolynomial.eval (fun i : Fin n ↦ (y i : ℝ)) (mvMeixnerPoly β u r)) x -
        meixnerSpectrum c r *
          MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u r))
  have hzero : ∀ r : Fin n → ℕ, coeff r = 0 := by
    refine mvPowerSeries_eq_zero_of_ball (meixnerEigenPolyRadius_pos u) fun t ht ↦ ?_
    have ht_sum := meixnerEigenPolyRadius_bounds u ht
    have h1t : ∑ j : Fin n, t j ≠ 1 := by
      have := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ le_abs_self (t j); linarith
    let D : Fin n → ℝ := fun k ↦
      deriv (fun s ↦ mvMeixnerGenFun β u x (Function.update t k s)) (t k)
    have hRHS : HasSum (fun r : Fin n → ℕ ↦
        (ascPochhammer ℝ (∑ j : Fin n, r j)).eval β / (∏ j : Fin n, ((r j)! : ℝ)) *
          (meixnerSpectrum c r *
            MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u r)) *
          ∏ j : Fin n, t j ^ r j)
        (∑ k : Fin n, meixnerEigenvalue c k * t k * D k) := by
      have hsum_k := hasSum_sum (s := Finset.univ) fun k _ ↦
        (hasDerivAt_tsum_mvMeixnerGenFun_update hβ u x ht k).mul_left (meixnerEigenvalue c k)
      rw [show (∑ k : Fin n, meixnerEigenvalue c k * t k * D k) =
          ∑ k : Fin n, meixnerEigenvalue c k * (t k * D k) from
        Finset.sum_congr rfl fun k _ ↦ by ring]
      refine hsum_k.congr_fun fun r ↦ ?_
      rw [meixnerSpectrum_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hdiff := (hasSum_bdDiffOp_mvMeixnerGenFun hβ c u x ht_sum).sub hRHS
    rw [bdDiffOp_mvMeixnerGenFun β hc_pos hc_sum hc_inj x h1t, sub_self] at hdiff
    exact hdiff.congr_fun fun r ↦ by dsimp only [coeff]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hzero m)).resolve_left (div_ne_zero
    (ascPochhammer_pos _ β hβ).ne'
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))

/-- Algebraic polynomial eigenpolynomial equation `\eqref{Pmeigpol}`:
for `0 < β`, `0 < c i`, `∑ i, c i < 1`, and injective `c`, every multivariate Meixner polynomial
$P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{X}) \in \mathrm{MvPolynomial}\,(\mathrm{Fin}\,n)\,
\mathbb{R}$ is an eigenpolynomial of `mvMeixnerDiffOpPoly β c` with eigenvalue
`meixnerSpectrum c m`. -/
theorem mvMeixnerDiffOpPoly_mvMeixnerPoly {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (m : Fin n → ℕ) :
    mvMeixnerDiffOpPoly β c (mvMeixnerPoly β (canonicalMeixnerParam c) m) =
      MvPolynomial.C (meixnerSpectrum c m) * mvMeixnerPoly β (canonicalMeixnerParam c) m := by
  refine sub_eq_zero.mp (mvPolynomial_eq_zero_of_eval_natCast fun x ↦ ?_)
  rw [map_sub, map_mul, MvPolynomial.eval_C, eval_natCast_mvMeixnerDiffOpPoly,
    bdDiffOp_mvMeixnerPoly hβ hc_pos hc_sum hc_inj m x, sub_self]

end EigenpolynomialEquation

/-! ### $\mathfrak{S}_n$ Symmetry -/

section SymmetricGroupSymmetry

variable {n : ℕ}

private def permMatrixIdx {n : ℕ} (τ σ : Equiv.Perm (Fin n)) :
    (Fin n × Fin n → ℕ) ≃ (Fin n × Fin n → ℕ) where
  toFun A p := A (τ⁻¹ p.1, σ⁻¹ p.2)
  invFun B p := B (τ p.1, σ p.2)
  left_inv _ := funext fun ⟨_, _⟩ ↦ by simp
  right_inv _ := funext fun ⟨_, _⟩ ↦ by simp

private lemma mem_map_mvMeixnerIndexBox_perm {n : ℕ} (τ σ : Equiv.Perm (Fin n))
    (m : Fin n → ℕ) (A : Fin n × Fin n → ℕ)
    (hA : ∀ j : Fin n, ∑ i : Fin n, A (i, j) ≤ (m ∘ ⇑σ⁻¹) j) :
    A ∈ (mvMeixnerIndexBox m).map (permMatrixIdx τ σ).toEmbedding :=
  Finset.mem_map.mpr ⟨(permMatrixIdx τ σ).symm A, mem_mvMeixnerIndexBox.mpr fun ⟨i, j⟩ ↦
    (Finset.single_le_sum (f := fun r ↦ A (r, σ j)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (τ i))).trans (by simpa using hA (σ j)),
    (permMatrixIdx τ σ).apply_symm_apply A⟩

private lemma mvMeixnerPoly_rename_comp {K : Type*} [Field K] (β : K)
    (u : Matrix (Fin n) (Fin n) K) (τ σ : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    MvPolynomial.rename τ (mvMeixnerPoly β (Matrix.of fun i j ↦ u (τ i) (σ j)) m) =
      mvMeixnerPoly β u (m ∘ ⇑σ⁻¹) := by
  rw [mvMeixnerPoly_def, map_sum,
    mvMeixnerPoly_eq_sum_of_subset β u (m ∘ ⇑σ⁻¹) (mem_map_mvMeixnerIndexBox_perm τ σ m),
    Finset.sum_map]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [mvMeixnerTerm_def, mvMeixnerTerm_def, map_mul, MvPolynomial.rename_C, map_prod]
  dsimp only [Equiv.coe_toEmbedding]
  have hcol : (∏ j : Fin n, (ascPochhammer K (∑ i : Fin n, permMatrixIdx τ σ A (i, j))).eval
      (-((m ∘ ⇑σ⁻¹) j : K))) =
      ∏ j : Fin n, (ascPochhammer K (∑ i : Fin n, A (i, j))).eval (-(m j : K)) := by
    simp_rw [show ∀ j : Fin n, ∑ i : Fin n, permMatrixIdx τ σ A (i, j) =
        ∑ i : Fin n, A (i, σ⁻¹ j) from fun j ↦ Equiv.sum_comp τ⁻¹ (fun i ↦ A (i, σ⁻¹ j))]
    exact Equiv.prod_comp σ⁻¹
      (fun j ↦ (ascPochhammer K (∑ i : Fin n, A (i, j))).eval (-(m j : K)))
  have hu : (∏ p : Fin n × Fin n, u p.1 p.2 ^ permMatrixIdx τ σ A p) =
      ∏ p : Fin n × Fin n, (Matrix.of fun i j ↦ u (τ i) (σ j)) p.1 p.2 ^ A p :=
    (Fintype.prod_equiv (τ.prodCongr σ) _ _ fun p ↦ by simp [permMatrixIdx]).symm
  have htot : ∑ p : Fin n × Fin n, permMatrixIdx τ σ A p = ∑ p : Fin n × Fin n, A p :=
    Equiv.sum_comp (τ⁻¹.prodCongr σ⁻¹) A
  have hfac : (∏ p : Fin n × Fin n, ((permMatrixIdx τ σ A p)! : K)) =
      ∏ p : Fin n × Fin n, ((A p)! : K) :=
    Equiv.prod_comp (τ⁻¹.prodCongr σ⁻¹) (fun p ↦ ((A p)! : K))
  have hX : (∏ i : Fin n, MvPolynomial.rename τ
      (Polynomial.aeval (-X i : MvPolynomial (Fin n) K)
        (ascPochhammer K (∑ j : Fin n, A (i, j))))) =
      ∏ i : Fin n, Polynomial.aeval (-X i : MvPolynomial (Fin n) K)
        (ascPochhammer K (∑ j : Fin n, permMatrixIdx τ σ A (i, j))) := by
    refine Fintype.prod_equiv τ _ _ fun i ↦ ?_
    rw [← Polynomial.aeval_algHom_apply (MvPolynomial.rename (R := K) τ), map_neg,
      MvPolynomial.rename_X,
      show ∑ j : Fin n, permMatrixIdx τ σ A (τ i, j) = ∑ j : Fin n, A (i, j) from by
        simpa [permMatrixIdx] using Equiv.sum_comp σ⁻¹ (fun j ↦ A (i, j))]
  rw [hcol, hu, htot, hfac, hX]

/-- Column permutation symmetry of `mvMeixnerPoly`: permuting the columns of `u` by `σ`
corresponds to permuting the multi-index `m` by `σ⁻¹`. -/
theorem mvMeixnerPoly_perm_cols {K : Type*} [Field K] (β : K)
    (u : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    mvMeixnerPoly β (Matrix.of fun i j ↦ u i (σ j)) m = mvMeixnerPoly β u (m ∘ ⇑σ⁻¹) := by
  simpa only [Equiv.Perm.coe_one, id_eq, MvPolynomial.rename_id, AlgHom.id_apply] using
    mvMeixnerPoly_rename_comp β u 1 σ m

/-- Ordering symmetry of the eigenvalues in `meixnerSystemParam`: permuting `lam` by `σ`
permutes the multi-index `m` by `σ⁻¹`. -/
theorem mvMeixnerPoly_meixnerSystemParam_comp (β : ℝ) (c lam : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    mvMeixnerPoly β (meixnerSystemParam c (lam ∘ σ)) m =
      mvMeixnerPoly β (meixnerSystemParam c lam) (m ∘ ⇑σ⁻¹) := by
  rw [show meixnerSystemParam c (lam ∘ σ) = Matrix.of fun i j ↦ meixnerSystemParam c lam i (σ j)
    from by ext i j; simp [meixnerSystemParam_apply], mvMeixnerPoly_perm_cols]

/-- Variable-permutation equivariance of `mvMeixnerPoly` under `MvPolynomial.rename σ`. -/
theorem rename_mvMeixnerPoly {K : Type*} [Field K] (β : K) (u : Matrix (Fin n) (Fin n) K)
    (σ : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    MvPolynomial.rename σ (mvMeixnerPoly β u m) =
      mvMeixnerPoly β (Matrix.of fun i j ↦ u (σ⁻¹ i) (σ⁻¹ j)) (m ∘ ⇑σ⁻¹) := by
  have h := mvMeixnerPoly_rename_comp β (Matrix.of fun i j ↦ u (σ⁻¹ i) (σ⁻¹ j)) σ σ m
  rwa [show (Matrix.of fun i j ↦ (Matrix.of fun a b ↦ u (σ⁻¹ a) (σ⁻¹ b)) (σ i) (σ j)) = u
    from by ext i j; simp] at h

/-- Full $\mathfrak{S}_n$ invariance of canonical multivariate Meixner polynomials: permuting
`c` to `c ∘ σ` and renaming the variables by `σ` leaves
`mvMeixnerPoly β (canonicalMeixnerParam c) m` invariant. -/
theorem rename_mvMeixnerPoly_canonical (β : ℝ) (c : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    MvPolynomial.rename σ (mvMeixnerPoly β (canonicalMeixnerParam (c ∘ σ)) m) =
      mvMeixnerPoly β (canonicalMeixnerParam c) m := by
  rw [rename_mvMeixnerPoly,
    show (Matrix.of fun i j ↦ canonicalMeixnerParam (c ∘ σ) (σ⁻¹ i) (σ⁻¹ j)) =
      Matrix.of fun i j ↦ canonicalMeixnerParam c i (σ⁻¹ j) from by
        ext i j; simp [canonicalMeixnerParam_apply, meixnerEigenvalue_comp_equiv],
    mvMeixnerPoly_perm_cols]; congr 1; ext d; simp

end SymmetricGroupSymmetry

end Papers.arxiv_2310_04968
