module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "New results on the
   associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials", arXiv:2306.05371 (v1),
   https://arxiv.org/abs/2306.05371. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05371.AssociatedLaguerreRep

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Associated Laguerre Polynomials: Generating Functions and Askey–Wimp Convolution

This module formalizes under standard Lean axioms the Humbert $\Phi_1$ generating function for the
associated Laguerre polynomials $\mathscr{L}_n^{(\alpha)}(x; \gamma)$, the classical Laguerre
exponential generating function, the weighted Laguerre generating function in terms of $\Phi_1$,
and the Askey–Wimp bilinear convolution formula from Section 4 (with Section 7 proof) of Khalid
Ahbli, *New results on the associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials*
(`arXiv:2306.05371v1`).

## Main declarations

* `Papers.«arxiv-2306.05371».hasSum_assocLaguerrePoly_genFun`,
  `Papers.«arxiv-2306.05371».tsum_assocLaguerrePoly_genFun`,
  `Papers.«arxiv-2306.05371».hasSum_assocLaguerrePoly_genFun_of_nonneg`: Humbert $\Phi_1$
  generating function for $\mathscr{L}_n^{(\alpha)}(x; \gamma)$ on $|t| < 1/2$ (Proposition 4.1,
  `\eqref{gen_ALP_1}`).
* `Papers.«arxiv-2306.05371».hasSum_genLaguerre_genFun`,
  `Papers.«arxiv-2306.05371».tsum_genLaguerre_genFun`: classical Laguerre generating function on
  $|t| < 1$ (`\eqref{gener_LP}`).
* `Papers.«arxiv-2306.05371».hasSum_weighted_genLaguerre`,
  `Papers.«arxiv-2306.05371».tsum_weighted_genLaguerre`,
  `Papers.«arxiv-2306.05371».hasSum_weighted_genLaguerre_self`: weighted Laguerre generating
  function in terms of Humbert's $\Phi_1$ (Corollary 4.1, `\eqref{Cor_gener_ALP_1}`) and its
  $\gamma = \alpha$ Kummer ${}_1F_1$ specialization.
* `Papers.«arxiv-2306.05371».eval_assocLaguerrePoly_eq_sum_genLaguerre_mul_of_ne_zero`,
  `Papers.«arxiv-2306.05371».eval_assocLaguerrePoly_eq_sum_genLaguerre_mul`: Askey–Wimp bilinear
  convolution formula expressing $\mathscr{L}_n^{(\alpha)}(x; \gamma)$ in terms of
  $L_{n - k}^{(\alpha)}(x) L_k^{(-\alpha)}(-x)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2306.05371v1`):
* Section 4 (Proposition 4.1 `\eqref{gen_ALP_1}`–`\eqref{gener_LP}`, Askey–Wimp connection
  formula, Corollary 4.1 `\eqref{Cor_gener_ALP_1}`, lines 503–520) and Section 7 proof of
  Proposition 4.1 (lines 809–845).

-/

public section

namespace Papers.arxiv_2306_05371

open Filter Finset Polynomial
open scoped Nat Topology

section LaguerreGenFunHelpers

private def antidiagEquivLag : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun s := (s.2.1, s.1 - s.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv := fun ⟨n, ⟨k, hk⟩⟩ ↦ by
    have hn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)
    exact Sigma.ext hn ((Fin.heq_ext_iff (congrArg Nat.succ hn)).mpr rfl)
  right_inv := fun ⟨_, _⟩ ↦ by simp

private lemma summable_norm_cauchy_diag_lag {E : Type*} [NormedAddCommGroup E]
    (A : ℕ → ℕ → E) (hA : Summable (fun p : ℕ × ℕ ↦ ‖A p.1 p.2‖)) :
    Summable (fun n : ℕ ↦ ‖∑ k ∈ range (n + 1), A k (n - k)‖) := by
  have hsig : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ ‖A s.2.1 (s.1 - s.2.1)‖) :=
    (Equiv.summable_iff antidiagEquivLag).mpr hA
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)] at hsig
  refine hsig.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦ ‖A k (n - k)‖) (n + 1)]
  exact norm_sum_le _ _

private lemma hasSum_cauchy_diag_lag {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (A : ℕ → ℕ → E) (hA : Summable (fun p : ℕ × ℕ ↦ ‖A p.1 p.2‖)) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ range (n + 1), A k (n - k)) (∑' n : ℕ, ∑' k : ℕ, A k n) := by
  rw [tsum_cauchy_diag A hA]
  exact (summable_norm_cauchy_diag_lag A hA).of_norm.hasSum

private lemma triSigma_ext_lag (n₁ n₂ : ℕ) (hn : n₁ = n₂)
    {k₁ : Fin (n₁ + 1)} {k₂ : Fin (n₂ + 1)} (hk : k₁.1 = k₂.1)
    {j₁ : Fin (n₁ - k₁.1 + 1)} {j₂ : Fin (n₂ - k₂.1 + 1)} (hj : j₁.1 = j₂.1) :
    (⟨n₁, ⟨k₁, j₁⟩⟩ : Σ n : ℕ, Σ k : Fin (n + 1), Fin (n - k.1 + 1)) = ⟨n₂, ⟨k₂, j₂⟩⟩ := by
  subst hn
  cases k₁; cases k₂; cases j₁; cases j₂
  simp only at hk hj
  subst hk hj
  rfl

private def triEquivLag : (Σ n : ℕ, Σ k : Fin (n + 1), Fin (n - k.1 + 1)) ≃ ℕ × ℕ × ℕ where
  toFun s := (s.2.2.1, (s.2.1.1, s.1 - s.2.1.1 - s.2.2.1))
  invFun p := ⟨p.2.2 + p.2.1 + p.1, ⟨p.2.1, Nat.lt_succ_of_le (by omega)⟩,
    ⟨p.1, Nat.lt_succ_of_le (by dsimp only; omega)⟩⟩
  left_inv := fun ⟨n, ⟨k, hk⟩, ⟨j, hj⟩⟩ ↦ by
    dsimp only at hk hj ⊢
    exact triSigma_ext_lag (n - k - j + k + j) n
      (by have := Nat.lt_succ_iff.mp hk; have := Nat.lt_succ_iff.mp hj; omega) rfl rfl
  right_inv := fun ⟨j, k, m⟩ ↦ by ext <;> dsimp only; omega

private lemma summable_norm_triple_diag_lag {E : Type*} [NormedAddCommGroup E]
    (A : ℕ → ℕ → ℕ → E)
    (hA : Summable (fun p : ℕ × ℕ × ℕ ↦ ‖A p.1 p.2.1 (p.2.2 + p.2.1 + p.1)‖)) :
    Summable (fun n : ℕ ↦
      ‖∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), A j k n‖) := by
  have hsig : Summable (fun s : Σ n : ℕ, Σ k : Fin (n + 1), Fin (n - k.1 + 1) ↦
      ‖A s.2.2.1 s.2.1.1 s.1‖) := by
    refine ((Equiv.summable_iff triEquivLag).mpr hA).congr fun ⟨n, ⟨k, hk⟩, ⟨j, hj⟩⟩ ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
    have hj' : j ≤ n - k := Nat.lt_succ_iff.mp hj
    simp only [triEquivLag, Equiv.coe_fn_mk, Function.comp_apply]
    rw [show n - k - j + k + j = n by omega]
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)] at hsig
  refine hsig.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [tsum_fintype, Fintype.sum_sigma]
  have h1 : (∑ x : Fin (n + 1), ∑ y : Fin (n - ↑x + 1), ‖A (↑y) (↑x) n‖) =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), ‖A j k n‖ := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∑ y : Fin (n - k + 1), ‖A (↑y) k n‖) (n + 1)]
    exact sum_congr rfl fun k _ ↦ Fin.sum_univ_eq_sum_range (fun j ↦ ‖A j k n‖) (n - k + 1)
  rw [h1]
  exact (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ norm_sum_le _ _)

private lemma hasSum_triple_diag_lag {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (A : ℕ → ℕ → ℕ → E)
    (hA : Summable (fun p : ℕ × ℕ × ℕ ↦ ‖A p.1 p.2.1 (p.2.2 + p.2.1 + p.1)‖)) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), A j k n)
      (∑' n : ℕ, ∑' k : ℕ, ∑' j : ℕ, A j k (n + k + j)) := by
  rw [← tsum_triple_diag A hA]
  exact (summable_norm_triple_diag_lag A hA).of_norm.hasSum

private lemma ascPochhammer_ne_zero_of_forall_lag {K : Type*} [Field K] {a : K}
    (ha : ∀ k : ℕ, a + (k : K) ≠ 0) (n : ℕ) : (ascPochhammer K n).eval a ≠ 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (ha m)

private lemma ascPochhammer_eval_one_eq_fact (K : Type*) [CommSemiring K] (n : ℕ) :
    (ascPochhammer K n).eval 1 = (n ! : K) := by
  induction n with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma abs_ascPochhammer_le_of_abs_le_lag {u M : ℝ} (hu : |u| ≤ M) (n : ℕ) :
    |(ascPochhammer ℝ n).eval u| ≤ (ascPochhammer ℝ n).eval M := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have hstep : |u + (m : ℝ)| ≤ M + (m : ℝ) :=
      (abs_add_le u (m : ℝ)).trans (add_le_add hu (by simp [abs_of_nonneg]))
    exact mul_le_mul ih hstep (abs_nonneg _) ((abs_nonneg _).trans ih)

private lemma ascPochhammer_mul_fact_le_add_natCast_lag {M : ℝ} (hM : 1 ≤ M) (j k : ℕ) :
    (ascPochhammer ℝ j).eval M * (k ! : ℝ) ≤ (ascPochhammer ℝ (j + k)).eval M := by
  rw [ascPochhammer_add_eq M j k]
  have hM0 : 0 < M := by linarith
  have hk_ge_fact : (k ! : ℝ) ≤ (ascPochhammer ℝ k).eval (M + (j : ℝ)) := by
    induction k with
    | zero => simp
    | succ r ih =>
      have h1 : (r : ℝ) + 1 ≤ M + (j : ℝ) + (r : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) j]
      calc (((r + 1)! : ℕ) : ℝ) = (r ! : ℝ) * ((r : ℝ) + 1) := by
            rw [Nat.factorial_succ]; push_cast; ring
        _ ≤ (ascPochhammer ℝ r).eval (M + (j : ℝ)) * (M + (j : ℝ) + (r : ℝ)) :=
            mul_le_mul ih h1 (by positivity) (ascPochhammer_pos r (M + (j : ℝ)) (by positivity)).le
        _ = (ascPochhammer ℝ (r + 1)).eval (M + (j : ℝ)) :=
            (ascPochhammer_succ_eval r (M + (j : ℝ))).symm
  exact mul_le_mul_of_nonneg_left hk_ge_fact (ascPochhammer_pos j M hM0).le

private lemma hasSum_one_sub_rpow_neg_lag (b : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * r ^ n) ((1 - r) ^ (-b)) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := b) hr
  rw [Real.rpow_neg (by linarith [(abs_lt.mp hr).2]), ← one_div]
  refine h.congr_fun fun n ↦ ?_
  have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer b n
  rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at hmc
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hrb : (ascPochhammer ℝ n).eval b / (n ! : ℝ) = Ring.multichoose b n := by
    rw [div_eq_iff hn, ← hmc, mul_comm]
  rw [hrb]

private lemma real_kummerM_eq_tsum_lag (a b y : ℝ) :
    Real.kummerM a b y =
      ∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * y ^ n := by
  have hC := Real.complex_kummerM_ofReal a b y
  have hpoch : ∀ r : ℝ, ∀ n : ℕ,
      (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (r : ℂ) := fun r n ↦ by
    induction n with
    | zero => simp
    | succ _ ih => simp [ascPochhammer_succ_eval, ih]
  have hterm : (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a : ℂ) /
      ((ascPochhammer ℂ n).eval (b : ℂ) * (n ! : ℂ)) * (y : ℂ) ^ n) =
      fun n : ℕ ↦ ((((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * y ^ n : ℝ)) : ℂ) := by ext n; simp [hpoch]
  have htsum : Complex.kummerM (a : ℂ) (b : ℂ) (y : ℂ) =
      ((∑' n : ℕ, (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * y ^ n : ℝ) : ℂ) := by
    rw [Complex.kummerM_def, hterm, Complex.ofReal_tsum]
  exact Complex.ofReal_injective (hC.symm.trans htsum)

private lemma abs_div_sub_one_lt_one_of_abs_lt_half {t : ℝ} (ht : |t| < 1 / 2) :
    |t / (t - 1)| < 1 := by
  have ht_bounds := abs_lt.mp ht
  have h1t_pos : 0 < 1 - t := by linarith
  rw [abs_div, abs_sub_comm, abs_of_pos h1t_pos, div_lt_one h1t_pos]
  linarith

private lemma tsum_comm_norm_lag {f : ℕ → ℕ → ℝ} (hf : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖)) :
    (∑' m : ℕ, ∑' n : ℕ, f m n) = ∑' n : ℕ, ∑' m : ℕ, f m n :=
  Summable.tsum_comm' ((Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr hf).of_norm
    (fun _ ↦ hf.of_norm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1)
    (fun _ ↦ hf.of_norm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)

private noncomputable def alpTripleTerm (α γ x t : ℝ) (j k n : ℕ) : ℝ :=
  t ^ n / (ascPochhammer ℝ n).eval (γ + 1) * x ^ k * alpTerm ℝ α γ n k j

private noncomputable def alpBivarTerm (α γ x t : ℝ) (k j : ℕ) : ℝ :=
  ((ascPochhammer ℝ j).eval (γ + α) * (ascPochhammer ℝ j).eval γ) /
    ((ascPochhammer ℝ (k + j)).eval (γ + 1) * (j ! : ℝ)) *
    (x * t / (t - 1)) ^ k * (t / (t - 1)) ^ j

private lemma alpTripleTerm_sum_n {α γ x t : ℝ} (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0)
    (ht : |t| < 1 / 2) (j k : ℕ) :
    HasSum (fun m : ℕ ↦ alpTripleTerm α γ x t j k (m + k + j))
      ((1 - t) ^ (-γ - α - 1) * alpBivarTerm α γ x t k j) ∧
    Summable (fun m : ℕ ↦ ‖alpTripleTerm α γ x t j k (m + k + j)‖) ∧
    (∑' m : ℕ, ‖alpTripleTerm α γ x t j k (m + k + j)‖) ≤
      (1 - |t|) ^ (-(|γ + α + 1| + 1)) *
        ‖humbertPhi1Coeff (|γ| + |α| + 1) (|γ| + |α| + 1) (γ + 1) (|t| / (1 - |t|))
          (|x| * |t| / (1 - |t|)) j k‖ := by
  have ht1 : |t| < 1 := by linarith
  have h1t_pos : 0 < 1 - t := by linarith [(abs_lt.mp ht1).2]
  have h1at_pos : 0 < 1 - |t| := by linarith
  let cKJ : ℝ :=
    ((ascPochhammer ℝ j).eval (γ + α) * (ascPochhammer ℝ j).eval γ) /
      ((ascPochhammer ℝ (k + j)).eval (γ + 1) * (j ! : ℝ)) * (-x * t) ^ k * (-t) ^ j
  have hterm : ∀ m : ℕ, alpTripleTerm α γ x t j k (m + k + j) =
      ((ascPochhammer ℝ m).eval (γ + α + 1 + (k : ℝ) + (j : ℝ)) / (m ! : ℝ) * t ^ m) * cKJ := by
    intro m; dsimp only [alpTripleTerm, cKJ]
    rw [alpTerm_of_le ℝ α γ (by omega), show m + k + j - k - j = m by omega,
      show m + k + j = k + j + m by omega,
      ascPochhammer_add_eq (γ + 1) (k + j) m, Nat.cast_add,
      show γ + 1 + ((k : ℝ) + (j : ℝ)) = γ + 1 + (k : ℝ) + (j : ℝ) by ring]
    have hγ1_kj := ascPochhammer_ne_zero_of_forall_lag hγ (k + j)
    have hγ1_m := ascPochhammer_ne_zero_of_forall_lag (a := γ + 1 + (k : ℝ) + (j : ℝ))
      (fun r ↦ by simpa [add_assoc, ← Nat.cast_add] using hγ (k + j + r)) m
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [show (-1 : ℝ) ^ (k + j) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ j from pow_add (-1) k j,
      show (-x * t) ^ k = (-1 : ℝ) ^ k * x ^ k * t ^ k by
        rw [show -x * t = (-1 : ℝ) * x * t by ring, mul_pow, mul_pow],
      show (-t) ^ j = (-1 : ℝ) ^ j * t ^ j by rw [neg_eq_neg_one_mul t, mul_pow],
      pow_add t (k + j) m, pow_add t k j]
    field_simp [hγ1_kj, hγ1_m, hmf, hjf]
  have hs := (hasSum_one_sub_rpow_neg_lag (γ + α + 1 + (k : ℝ) + (j : ℝ)) ht1).mul_right cKJ
  have hrhs : (1 - t) ^ (-(γ + α + 1 + (k : ℝ) + (j : ℝ))) * cKJ =
      (1 - t) ^ (-γ - α - 1) * alpBivarTerm α γ x t k j := by
    rw [show -(γ + α + 1 + (k : ℝ) + (j : ℝ)) = (-γ - α - 1) + (-(k : ℝ) + -(j : ℝ)) by ring,
      Real.rpow_add h1t_pos (-γ - α - 1), Real.rpow_add h1t_pos (-(k : ℝ)),
      Real.rpow_neg h1t_pos.le (k : ℝ), Real.rpow_neg h1t_pos.le (j : ℝ),
      Real.rpow_natCast, Real.rpow_natCast]
    dsimp only [cKJ, alpBivarTerm]
    have hxk : ((1 - t) ^ k)⁻¹ * (-x * t) ^ k = (x * t / (t - 1)) ^ k := by
      rw [← inv_pow, ← mul_pow]; congr 1
      field_simp [h1t_pos.ne', show t - 1 ≠ 0 by linarith]; ring
    have htj : ((1 - t) ^ j)⁻¹ * (-t) ^ j = (t / (t - 1)) ^ j := by
      rw [← inv_pow, ← mul_pow]; congr 1
      field_simp [h1t_pos.ne', show t - 1 ≠ 0 by linarith]; ring
    rw [← hxk, ← htj]; ring
  rw [hrhs] at hs
  let M : ℝ := |γ| + |α| + 1
  let G : ℝ := |γ + α + 1| + 1
  have habs_s := (hasSum_one_sub_rpow_neg_lag (G + (k : ℝ) + (j : ℝ)) (r := |t|)
    (by rwa [abs_abs])).mul_right ‖cKJ‖
  have hle : ∀ m : ℕ, ‖alpTripleTerm α γ x t j k (m + k + j)‖ ≤
      ((ascPochhammer ℝ m).eval (G + (k : ℝ) + (j : ℝ)) / (m ! : ℝ) * |t| ^ m) * ‖cKJ‖ := by
    intro m
    have hmf_m : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
    rw [hterm m, norm_mul, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hmf_m]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_ascPochhammer_le_of_abs_le_lag ?_ m)
        (Nat.cast_nonneg _)) (pow_nonneg (abs_nonneg t) m)) (norm_nonneg cKJ)
    dsimp only [G]
    have h1 := abs_add_le (γ + α + 1) ((k : ℝ) + (j : ℝ))
    rw [← add_assoc, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + (j : ℝ))] at h1
    linarith
  have hnorm_sum := habs_s.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  refine ⟨hs.congr_fun hterm, hnorm_sum,
    (Summable.tsum_le_tsum hle hnorm_sum habs_s.summable).trans ?_⟩
  rw [habs_s.tsum_eq, show -(G + (k : ℝ) + (j : ℝ)) = -G + (-(k : ℝ) + -(j : ℝ)) by ring,
    Real.rpow_add h1at_pos (-G), Real.rpow_add h1at_pos (-(k : ℝ)),
    Real.rpow_neg h1at_pos.le (k : ℝ), Real.rpow_neg h1at_pos.le (j : ℝ),
    Real.rpow_natCast, Real.rpow_natCast, Real.norm_eq_abs, humbertPhi1Coeff_def,
    Nat.add_comm j k]
  have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg γ, abs_nonneg α]
  have hM_pos : 0 < M := by linarith
  have hjf_pos : (0 : ℝ) < j ! := Nat.cast_pos.mpr j.factorial_pos
  have hkf_pos : (0 : ℝ) < k ! := Nat.cast_pos.mpr k.factorial_pos
  have hj_le : |(ascPochhammer ℝ j).eval γ| ≤ (ascPochhammer ℝ j).eval M :=
    abs_ascPochhammer_le_of_abs_le_lag (by dsimp [M]; linarith [abs_nonneg α]) j
  have hja_le : |(ascPochhammer ℝ j).eval (γ + α)| * (k ! : ℝ) ≤
      (ascPochhammer ℝ (j + k)).eval M :=
    (mul_le_mul_of_nonneg_right (abs_ascPochhammer_le_of_abs_le_lag (by
      dsimp [M]; linarith [abs_add_le γ α]) j) hkf_pos.le).trans
      (ascPochhammer_mul_fact_le_add_natCast_lag hM_ge1 j k)
  have hden_pos : 0 < |(ascPochhammer ℝ (j + k)).eval (γ + 1)| :=
    abs_pos.mpr (ascPochhammer_ne_zero_of_forall_lag hγ (j + k))
  dsimp only [cKJ]
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hjf_pos,
    abs_of_pos hkf_pos, abs_of_pos h1at_pos,
    abs_of_pos (ascPochhammer_pos j (|γ| + |α| + 1) hM_pos), div_pow, mul_pow]
  have hfrac : |(ascPochhammer ℝ j).eval (γ + α)| * |(ascPochhammer ℝ j).eval γ| /
      (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ)) ≤
      ((ascPochhammer ℝ (j + k)).eval M * (ascPochhammer ℝ j).eval M) /
        (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ) * (k ! : ℝ)) := by
    rw [div_le_div_iff₀ (mul_pos hden_pos hjf_pos) (mul_pos (mul_pos hden_pos hjf_pos) hkf_pos)]
    calc |(ascPochhammer ℝ j).eval (γ + α)| * |(ascPochhammer ℝ j).eval γ| *
          (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ) * (k ! : ℝ))
        = (|(ascPochhammer ℝ j).eval (γ + α)| * (k ! : ℝ)) * |(ascPochhammer ℝ j).eval γ| *
            (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ)) := by ring
      _ ≤ (ascPochhammer ℝ (j + k)).eval M * (ascPochhammer ℝ j).eval M *
            (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hja_le hj_le (abs_nonneg _) (ascPochhammer_pos (j + k) M hM_pos).le)
            (mul_nonneg hden_pos.le hjf_pos.le)
  calc _ = (|(ascPochhammer ℝ j).eval (γ + α)| * |(ascPochhammer ℝ j).eval γ| /
          (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ))) *
          (|t| / (1 - |t|)) ^ j * (|x| * |t| / (1 - |t|)) ^ k * (1 - |t|) ^ (-G) := by
        rw [Nat.add_comm k j, div_pow, div_pow, ← inv_pow, ← inv_pow, mul_pow]
        simp only [inv_pow]
        field_simp [h1at_pos.ne', hden_pos.ne', hjf_pos.ne', hkf_pos.ne']
    _ ≤ (((ascPochhammer ℝ (j + k)).eval M * (ascPochhammer ℝ j).eval M) /
          (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ) * (k ! : ℝ))) *
          (|t| / (1 - |t|)) ^ j * (|x| * |t| / (1 - |t|)) ^ k * (1 - |t|) ^ (-G) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfrac
              (pow_nonneg (div_nonneg (abs_nonneg t) h1at_pos.le) j))
            (pow_nonneg (div_nonneg (mul_nonneg (abs_nonneg x) (abs_nonneg t)) h1at_pos.le) k))
          (Real.rpow_nonneg h1at_pos.le (-G))
    _ = _ := by
        dsimp only [M, G]
        rw [Nat.add_comm j k, abs_abs, abs_abs,
          abs_of_pos (ascPochhammer_pos (k + j) (|γ| + |α| + 1) hM_pos),
          div_pow, div_pow, mul_pow]
        field_simp [h1at_pos.ne', hden_pos.ne', hjf_pos.ne', hkf_pos.ne']

private lemma summable_norm_alpTripleTerm {α γ x t : ℝ} (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0)
    (ht : |t| < 1 / 2) :
    Summable (fun p : ℕ × ℕ × ℕ ↦ ‖alpTripleTerm α γ x t p.1 p.2.1 (p.2.2 + p.2.1 + p.1)‖) := by
  have h1at : 0 < 1 - |t| := by linarith
  have ht_rat : |(|t| / (1 - |t|))| < 1 := by
    rw [abs_of_nonneg (div_nonneg (abs_nonneg t) h1at.le), div_lt_one h1at]; linarith
  let M : ℝ := |γ| + |α| + 1
  let G : ℝ := |γ + α + 1| + 1
  have hF1 := (summable_norm_humbertPhi1Coeff M M (γ + 1) ht_rat (|x| * |t| / (1 - |t|))).mul_left
    ((1 - |t|) ^ (-G))
  let e : (ℕ × ℕ) × ℕ ≃ ℕ × ℕ × ℕ :=
    ⟨fun q ↦ (q.1.1, (q.1.2, q.2)), fun p ↦ ((p.1, p.2.1), p.2.2),
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [← Equiv.summable_iff e]
  change Summable
    (fun q : (ℕ × ℕ) × ℕ ↦ ‖alpTripleTerm α γ x t q.1.1 q.1.2 (q.2 + q.1.2 + q.1.1)‖)
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  exact ⟨fun ⟨j, k⟩ ↦ (alpTripleTerm_sum_n hγ ht j k).2.1,
    hF1.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      fun ⟨j, k⟩ ↦ (alpTripleTerm_sum_n hγ ht j k).2.2⟩

private lemma summable_norm_alpBivarTerm {α γ x t : ℝ} (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0)
    (ht : |t| < 1 / 2) :
    Summable (fun p : ℕ × ℕ ↦ ‖alpBivarTerm α γ x t p.2 p.1‖) := by
  have ht_sub := abs_div_sub_one_lt_one_of_abs_lt_half ht
  let M : ℝ := |γ| + |α| + 1
  refine (summable_norm_humbertPhi1Coeff M M (γ + 1) ht_sub (x * t / (t - 1))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rcases p with ⟨j, k⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, humbertPhi1Coeff_def, Nat.add_comm j k]
  have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg γ, abs_nonneg α]
  have hM_pos : 0 < M := by linarith
  have hjf_pos : (0 : ℝ) < j ! := Nat.cast_pos.mpr j.factorial_pos
  have hkf_pos : (0 : ℝ) < k ! := Nat.cast_pos.mpr k.factorial_pos
  have hj_le : |(ascPochhammer ℝ j).eval γ| ≤ (ascPochhammer ℝ j).eval M :=
    abs_ascPochhammer_le_of_abs_le_lag (by dsimp [M]; linarith [abs_nonneg α]) j
  have hja_le : |(ascPochhammer ℝ j).eval (γ + α)| * (k ! : ℝ) ≤
      (ascPochhammer ℝ (j + k)).eval M :=
    (mul_le_mul_of_nonneg_right (abs_ascPochhammer_le_of_abs_le_lag (by
      dsimp [M]; linarith [abs_add_le γ α]) j) hkf_pos.le).trans
      (ascPochhammer_mul_fact_le_add_natCast_lag hM_ge1 j k)
  have hden_pos : 0 < |(ascPochhammer ℝ (j + k)).eval (γ + 1)| :=
    abs_pos.mpr (ascPochhammer_ne_zero_of_forall_lag hγ (j + k))
  dsimp only [alpBivarTerm]
  simp only [abs_mul, abs_pow, abs_div, Nat.add_comm k j]
  have hfrac : |(ascPochhammer ℝ j).eval (γ + α)| * |(ascPochhammer ℝ j).eval γ| /
      (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ)) ≤
      ((ascPochhammer ℝ (j + k)).eval M * (ascPochhammer ℝ j).eval M) /
        (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ) * (k ! : ℝ)) := by
    rw [div_le_div_iff₀ (mul_pos hden_pos hjf_pos) (mul_pos (mul_pos hden_pos hjf_pos) hkf_pos)]
    calc |(ascPochhammer ℝ j).eval (γ + α)| * |(ascPochhammer ℝ j).eval γ| *
          (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ) * (k ! : ℝ))
        = (|(ascPochhammer ℝ j).eval (γ + α)| * (k ! : ℝ)) * |(ascPochhammer ℝ j).eval γ| *
            (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ)) := by ring
      _ ≤ (ascPochhammer ℝ (j + k)).eval M * (ascPochhammer ℝ j).eval M *
            (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hja_le hj_le (abs_nonneg _) (ascPochhammer_pos (j + k) M hM_pos).le)
            (mul_nonneg hden_pos.le hjf_pos.le)
  calc _ = (|(ascPochhammer ℝ j).eval (γ + α)| * |(ascPochhammer ℝ j).eval γ| /
          (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ))) *
          (|t| / |t - 1|) ^ j * (|x| * |t| / |t - 1|) ^ k := by
        rw [abs_of_pos hjf_pos]; ring
    _ ≤ (((ascPochhammer ℝ (j + k)).eval M * (ascPochhammer ℝ j).eval M) /
          (|(ascPochhammer ℝ (j + k)).eval (γ + 1)| * (j ! : ℝ) * (k ! : ℝ))) *
          (|t| / |t - 1|) ^ j * (|x| * |t| / |t - 1|) ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfrac
            (pow_nonneg (div_nonneg (abs_nonneg t) (abs_nonneg (t - 1))) j))
          (pow_nonneg
            (div_nonneg (mul_nonneg (abs_nonneg x) (abs_nonneg t)) (abs_nonneg (t - 1))) k)
    _ = _ := by
        dsimp only [M]
        rw [abs_of_pos (ascPochhammer_pos (j + k) (|γ| + |α| + 1) hM_pos),
          abs_of_pos (ascPochhammer_pos j (|γ| + |α| + 1) hM_pos),
          abs_of_pos hjf_pos, abs_of_pos hkf_pos]

private lemma tsum_alpBivarTerm_row {α γ x t : ℝ} (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0)
    (j : ℕ) :
    (∑' k : ℕ, alpBivarTerm α γ x t k j) =
      Real.exp (x * t / (t - 1)) *
        (((ascPochhammer ℝ j).eval γ * (ascPochhammer ℝ j).eval (γ + α)) /
          ((ascPochhammer ℝ j).eval (γ + 1) * (j ! : ℝ)) *
          Real.kummerM (γ + (j : ℝ)) (γ + 1 + (j : ℝ)) (-x * t / (t - 1)) *
          (t / (t - 1)) ^ j) := by
  have hγ1_j := ascPochhammer_ne_zero_of_forall_lag hγ j
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hγj : ∀ k : ℕ, (γ + 1 + (j : ℝ)) + (k : ℝ) ≠ 0 := fun k ↦ by
    simpa [add_assoc, ← Nat.cast_add] using hγ (j + k)
  have hterm : ∀ k : ℕ, alpBivarTerm α γ x t k j =
      (((ascPochhammer ℝ j).eval γ * (ascPochhammer ℝ j).eval (γ + α)) /
          ((ascPochhammer ℝ j).eval (γ + 1) * (j ! : ℝ)) * (t / (t - 1)) ^ j) *
        ((ascPochhammer ℝ k).eval 1 /
          ((ascPochhammer ℝ k).eval (γ + 1 + (j : ℝ)) * (k ! : ℝ)) *
          (x * t / (t - 1)) ^ k) := fun k ↦ by
    have hγjk := ascPochhammer_ne_zero_of_forall_lag hγj k
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    dsimp only [alpBivarTerm]
    rw [ascPochhammer_add_eq_comm (γ + 1) k j, ascPochhammer_eval_one_eq_fact]
    field_simp [hγ1_j, hjf, hγjk, hkf]
  have hkum := Real.kummerM_kummer_transform 1 (b := γ + 1 + (j : ℝ)) hγj (x * t / (t - 1))
  rw [show γ + 1 + (j : ℝ) - 1 = γ + (j : ℝ) by ring,
    show -(x * t / (t - 1)) = -x * t / (t - 1) by ring] at hkum
  simp_rw [hterm, tsum_mul_left, ← real_kummerM_eq_tsum_lag, hkum]
  ring

end LaguerreGenFunHelpers

private lemma tsum_swap_triple_lag (F : ℕ → ℕ → ℕ → ℝ)
    (hF : Summable (fun p : ℕ × ℕ × ℕ ↦ ‖F p.1 p.2.1 p.2.2‖)) :
    (∑' m : ℕ, ∑' k : ℕ, ∑' j : ℕ, F j k m) = ∑' j : ℕ, ∑' k : ℕ, ∑' m : ℕ, F j k m := by
  let e₁ : (ℕ × ℕ) × ℕ ≃ ℕ × ℕ × ℕ :=
    ⟨fun q ↦ (q.1.1, (q.1.2, q.2)), fun p ↦ ((p.1, p.2.1), p.2.2),
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  have hprod_jk_m : Summable (fun q : (ℕ × ℕ) × ℕ ↦ ‖F q.1.1 q.1.2 q.2‖) :=
    (Equiv.summable_iff e₁).mpr hF
  have h_inner_m : ∀ n : ℕ, (∑' k : ℕ, ∑' j : ℕ, F j k n) = ∑' j : ℕ, ∑' k : ℕ, F j k n :=
    fun n ↦ tsum_comm_norm_lag (hF.comp_injective (i := fun p : ℕ × ℕ ↦ (p.2, (p.1, n)))
      fun p q h ↦ by
        have h1 := Prod.mk.inj h
        have h2 := Prod.mk.inj h1.2
        exact Prod.ext h2.1 h1.1)
  simp_rw [h_inner_m]
  have hprod_m_jk : Summable (fun q : ℕ × (ℕ × ℕ) ↦ ‖F q.2.1 q.2.2 q.1‖) :=
    (Equiv.summable_iff (Equiv.prodComm ℕ (ℕ × ℕ))).mpr hprod_jk_m
  have hp_m := (summable_prod_of_nonneg (f := fun q : ℕ × (ℕ × ℕ) ↦ ‖F q.2.1 q.2.2 q.1‖)
    (fun _ ↦ norm_nonneg _)).mp hprod_m_jk
  have hp_jk := (summable_prod_of_nonneg (f := fun q : (ℕ × ℕ) × ℕ ↦ ‖F q.1.1 q.1.2 q.2‖)
    (fun _ ↦ norm_nonneg _)).mp hprod_jk_m
  have hswap1 : (∑' m : ℕ, ∑' p : ℕ × ℕ, F p.1 p.2 m) = ∑' p : ℕ × ℕ, ∑' m : ℕ, F p.1 p.2 m :=
    Summable.tsum_comm' hprod_jk_m.of_norm
      (fun p ↦ (hp_jk.1 p).of_norm) (fun m ↦ (hp_m.1 m).of_norm)
  have hleft_prod : (∑' m : ℕ, ∑' j : ℕ, ∑' k : ℕ, F j k m) =
      ∑' m : ℕ, ∑' p : ℕ × ℕ, F p.1 p.2 m :=
    tsum_congr fun m ↦ ((hp_m.1 m).of_norm.tsum_prod).symm
  have hsum_jk : Summable (fun p : ℕ × ℕ ↦ ∑' m : ℕ, F p.1 p.2 m) :=
    Summable.of_norm ((hp_jk.2).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun p ↦ norm_tsum_le_tsum_norm (hp_jk.1 p))
  have hright_prod : (∑' j : ℕ, ∑' k : ℕ, ∑' m : ℕ, F j k m) =
      ∑' p : ℕ × ℕ, ∑' m : ℕ, F p.1 p.2 m :=
    (hsum_jk.tsum_prod).symm
  rw [hleft_prod, hright_prod, hswap1]

/-! ### Section 4.3: Humbert $\Phi_1$ Generating Function for ALPs (`\eqref{gen_ALP_1}`) -/

/-- Generating function for the associated Laguerre polynomials in terms of Humbert's confluent
hypergeometric function $\Phi_1$ (Proposition 4.1, `\eqref{gen_ALP_1}`): for $|t| < 1/2$ and
$\gamma + 1 + k \ne 0$ ($\forall k \in \mathbb{N}$),
$\sum_{n=0}^\infty t^n \mathscr{L}_n^{(\alpha)}(x; \gamma) =
(1 - t)^{-\gamma - \alpha - 1} \exp\left(\frac{x t}{t - 1}\right)
\Phi_1\left[\gamma, \gamma + \alpha; \gamma + 1; \frac{t}{t - 1}, \frac{-x t}{t - 1}\right]$. -/
theorem hasSum_assocLaguerrePoly_genFun {α γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ t ^ n * (assocLaguerrePoly ℝ α γ n).eval x)
      ((1 - t) ^ (-γ - α - 1) * Real.exp (x * t / (t - 1)) *
        humbertPhi1 γ (γ + α) (γ + 1) (t / (t - 1)) (-x * t / (t - 1))) := by
  have ht_sub := abs_div_sub_one_lt_one_of_abs_lt_half ht
  have hdiag := hasSum_triple_diag_lag (alpTripleTerm α γ x t) (summable_norm_alpTripleTerm hγ ht)
  have hn_eq : (fun n : ℕ ↦ t ^ n * (assocLaguerrePoly ℝ α γ n).eval x) =
      fun n : ℕ ↦ ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), alpTripleTerm α γ x t j k n := by
    ext n; dsimp only [alpTripleTerm]
    rw [eval_assocLaguerrePoly_eq_doubleSum ℝ α γ x n
      (ascPochhammer_ne_zero_of_forall_lag hγ n)]
    calc t ^ n * (((ascPochhammer ℝ n).eval (γ + 1))⁻¹ *
          ∑ k ∈ range (n + 1), x ^ k * ∑ j ∈ range (n - k + 1), alpTerm ℝ α γ n k j)
        = (t ^ n * ((ascPochhammer ℝ n).eval (γ + 1))⁻¹) *
            ∑ k ∈ range (n + 1), x ^ k * ∑ j ∈ range (n - k + 1), alpTerm ℝ α γ n k j := by ring
      _ = ∑ k ∈ range (n + 1), (t ^ n * ((ascPochhammer ℝ n).eval (γ + 1))⁻¹) *
            (x ^ k * ∑ j ∈ range (n - k + 1), alpTerm ℝ α γ n k j) := Finset.mul_sum _ _ _
      _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1),
            t ^ n / (ascPochhammer ℝ n).eval (γ + 1) * x ^ k * alpTerm ℝ α γ n k j := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]
          exact sum_congr rfl fun j _ ↦ by ring
  have htriple_swap : (∑' m : ℕ, ∑' k : ℕ, ∑' j : ℕ, alpTripleTerm α γ x t j k (m + k + j)) =
      ∑' j : ℕ, ∑' k : ℕ, ∑' m : ℕ, alpTripleTerm α γ x t j k (m + k + j) :=
    tsum_swap_triple_lag (fun j k m ↦ alpTripleTerm α γ x t j k (m + k + j))
      (summable_norm_alpTripleTerm hγ ht)
  have hlim_eq : (∑' m : ℕ, ∑' k : ℕ, ∑' j : ℕ, alpTripleTerm α γ x t j k (m + k + j)) =
      (1 - t) ^ (-γ - α - 1) * Real.exp (x * t / (t - 1)) *
        humbertPhi1 γ (γ + α) (γ + 1) (t / (t - 1)) (-x * t / (t - 1)) := by
    rw [htriple_swap]
    have hstep1 : (∑' j : ℕ, ∑' k : ℕ, ∑' m : ℕ, alpTripleTerm α γ x t j k (m + k + j)) =
        (1 - t) ^ (-γ - α - 1) * ∑' j : ℕ, ∑' k : ℕ, alpBivarTerm α γ x t k j := by
      rw [tsum_congr fun j ↦ tsum_congr fun k ↦ (alpTripleTerm_sum_n hγ ht j k).1.tsum_eq,
        ← tsum_mul_left]
      exact tsum_congr fun j ↦ tsum_mul_left (a := (1 - t) ^ (-γ - α - 1))
    rw [hstep1]
    simp_rw [tsum_alpBivarTerm_row (α := α) (x := x) (t := t) hγ, tsum_mul_left]
    rw [humbertPhi1_eq_tsum_kummerM γ (γ + α) hγ ht_sub (-x * t / (t - 1))]
    ring
  rwa [hn_eq, ← hlim_eq]

/-- `tsum` form of the Humbert $\Phi_1$ generating function for associated Laguerre polynomials
(Proposition 4.1, `\eqref{gen_ALP_1}`). -/
theorem tsum_assocLaguerrePoly_genFun {α γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < 1 / 2) :
    (∑' n : ℕ, t ^ n * (assocLaguerrePoly ℝ α γ n).eval x) =
      (1 - t) ^ (-γ - α - 1) * Real.exp (x * t / (t - 1)) *
        humbertPhi1 γ (γ + α) (γ + 1) (t / (t - 1)) (-x * t / (t - 1)) :=
  (hasSum_assocLaguerrePoly_genFun x hγ ht).tsum_eq

/-- Positivity-regime specialization (`0 ≤ γ`) of `hasSum_assocLaguerrePoly_genFun`. -/
theorem hasSum_assocLaguerrePoly_genFun_of_nonneg {α γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : 0 ≤ γ) (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ t ^ n * (assocLaguerrePoly ℝ α γ n).eval x)
      ((1 - t) ^ (-γ - α - 1) * Real.exp (x * t / (t - 1)) *
        humbertPhi1 γ (γ + α) (γ + 1) (t / (t - 1)) (-x * t / (t - 1))) :=
  hasSum_assocLaguerrePoly_genFun x (fun k ↦ by positivity) ht

/-! ### Section 4.4: Classical Laguerre Generating Function (`\eqref{gener_LP}`) -/

private lemma eval_genLaguerre_eq_sum_pochhammer {K : Type*} [Field K] [CharZero K]
    (α x : K) (n : ℕ) :
    (Polynomial.genLaguerre K α n).eval x =
      ∑ k ∈ range (n + 1),
        (ascPochhammer K (n - k)).eval (α + 1 + (k : K)) / (((n - k)! : K)) *
          ((-x) ^ k / (k ! : K)) := by
  have h1p : ∀ s : ℕ, (ascPochhammer K s).eval 1 = (s ! : K) := ascPochhammer_eval_one_eq_fact K
  have h1n : (ascPochhammer K n).eval ((0 : K) + 1) ≠ 0 := by
    rw [zero_add, h1p n]; exact Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← assocLaguerrePoly_zero_eq_genLaguerre K α n,
    eval_assocLaguerrePoly_eq_doubleSum K α 0 x n h1n, zero_add, h1p n, Finset.mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [sum_eq_single 0]
  · rw [alpTerm_of_le K α 0 (by omega)]
    simp only [Nat.cast_zero, zero_add, add_zero, Nat.sub_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, ascPochhammer_zero, Polynomial.eval_one]
    have hsplit := ascPochhammer_add_eq (1 : K) k (n - k)
    rw [Nat.add_sub_of_le hkn, h1p n, h1p k] at hsplit
    have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnkf : (((n - k)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    rw [neg_eq_neg_one_mul x, mul_pow]
    field_simp [hnf, hkf, hnkf]
    rw [hsplit]
    ring
  · intro j _ hj0
    by_cases hle : k + j ≤ n
    · rw [alpTerm_of_le K α 0 hle, ascPochhammer_ne_zero_eval_zero K hj0, mul_zero]
    · rw [alpTerm_of_gt K α 0 (not_le.mp hle)]
  · intro hnot
    exact (hnot (mem_range.mpr (Nat.succ_pos (n - k)))).elim

private noncomputable def laguerreBivarTerm (α x t : ℝ) (k m : ℕ) : ℝ :=
  ((ascPochhammer ℝ m).eval (α + 1 + (k : ℝ)) / (m ! : ℝ) * t ^ m) *
    ((-x * t) ^ k / (k ! : ℝ))

private lemma summable_norm_laguerreBivarTerm (α x : ℝ) {t : ℝ} (ht : |t| < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖laguerreBivarTerm α x t p.1 p.2‖) := by
  have h1at : 0 < 1 - |t| := by linarith
  let M : ℝ := |α| + 1
  have hrow : ∀ k : ℕ, HasSum
      (fun m : ℕ ↦ ((ascPochhammer ℝ m).eval (M + (k : ℝ)) / (m ! : ℝ) * |t| ^ m) *
        ((|x| * |t|) ^ k / (k ! : ℝ)))
      ((1 - |t|) ^ (-M) * ((|x| * |t| / (1 - |t|)) ^ k / (k ! : ℝ))) := fun k ↦ by
    have hs := (hasSum_one_sub_rpow_neg_lag (M + (k : ℝ)) (r := |t|) (by rwa [abs_abs])).mul_right
      ((|x| * |t|) ^ k / (k ! : ℝ))
    have hrhs : (1 - |t|) ^ (-(M + (k : ℝ))) * ((|x| * |t|) ^ k / (k ! : ℝ)) =
        (1 - |t|) ^ (-M) * ((|x| * |t| / (1 - |t|)) ^ k / (k ! : ℝ)) := by
      rw [show -(M + (k : ℝ)) = -M + -(k : ℝ) by ring, Real.rpow_add h1at (-M),
        Real.rpow_neg h1at.le (k : ℝ), Real.rpow_natCast, div_pow, ← inv_pow]
      ring
    rwa [hrhs] at hs
  have hdom : Summable (fun p : ℕ × ℕ ↦
      ((ascPochhammer ℝ p.2).eval (M + (p.1 : ℝ)) / (p.2 ! : ℝ) * |t| ^ p.2) *
        ((|x| * |t|) ^ p.1 / (p.1 ! : ℝ))) := by
    rw [summable_prod_of_nonneg
      (f := fun p : ℕ × ℕ ↦
        ((ascPochhammer ℝ p.2).eval (M + (p.1 : ℝ)) / (p.2 ! : ℝ) * |t| ^ p.2) *
          ((|x| * |t|) ^ p.1 / (p.1 ! : ℝ)))
      (fun p ↦ mul_nonneg
        (mul_nonneg (div_nonneg (ascPochhammer_pos p.2 (M + (p.1 : ℝ)) (by positivity)).le
          (Nat.cast_nonneg (α := ℝ) (p.2 !))) (pow_nonneg (abs_nonneg t) p.2))
        (div_nonneg (pow_nonneg (mul_nonneg (abs_nonneg x) (abs_nonneg t)) p.1)
          (Nat.cast_nonneg (α := ℝ) (p.1 !))))]
    refine ⟨fun k ↦ (hrow k).summable, ?_⟩
    have houter := (Real.summable_pow_div_factorial (|x| * |t| / (1 - |t|))).mul_left
      ((1 - |t|) ^ (-M))
    exact houter.congr fun k ↦ (hrow k).tsum_eq.symm
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨k, m⟩ ↦ ?_
  have hmf : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
  have hkf : (0 : ℝ) < k ! := Nat.cast_pos.mpr k.factorial_pos
  have htri : |α + 1 + (k : ℝ)| ≤ M + (k : ℝ) := by
    dsimp [M]; have h1 := abs_add_le (α + 1) (k : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at h1
    linarith [abs_add_le α 1, (abs_one : |(1 : ℝ)| = 1)]
  dsimp only [laguerreBivarTerm]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_pow, abs_mul, abs_neg,
    abs_of_pos hmf, abs_of_pos hkf]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_ascPochhammer_le_of_abs_le_lag htri m) hmf.le)
      (pow_nonneg (abs_nonneg t) m))
    (div_nonneg (pow_nonneg (mul_nonneg (abs_nonneg x) (abs_nonneg t)) k) hkf.le)

private lemma sum_laguerreBivarTerm_diag (α x t : ℝ) (n : ℕ) :
    (∑ k ∈ range (n + 1), laguerreBivarTerm α x t k (n - k)) =
      t ^ n * (Polynomial.genLaguerre ℝ α n).eval x := by
  rw [eval_genLaguerre_eq_sum_pochhammer, Finset.mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hpow : t ^ n = t ^ (n - k) * t ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
  dsimp only [laguerreBivarTerm]
  rw [hpow, neg_eq_neg_one_mul x, mul_pow, mul_pow]; ring

private lemma summable_norm_genLaguerre_genFun {α : ℝ} (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    Summable (fun n : ℕ ↦ ‖t ^ n * (Polynomial.genLaguerre ℝ α n).eval x‖) := by
  refine (summable_norm_cauchy_diag_lag (laguerreBivarTerm α x t)
    (summable_norm_laguerreBivarTerm α x ht)).congr fun n ↦ ?_
  congr 1; exact sum_laguerreBivarTerm_diag α x t n

/-- Classical Laguerre generating function (`\eqref{gener_LP}`), valid for all $\alpha, x \in
\mathbb{R}$ and $|t| < 1$:
$\sum_{n=0}^\infty t^n L_n^{(\alpha)}(x) =
(1 - t)^{-\alpha - 1} \exp\left(\frac{x t}{t - 1}\right)$. -/
theorem hasSum_genLaguerre_genFun {α : ℝ} (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ t ^ n * (Polynomial.genLaguerre ℝ α n).eval x)
      ((1 - t) ^ (-α - 1) * Real.exp (x * t / (t - 1))) := by
  have h1t_pos : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have ht1_ne : t - 1 ≠ 0 := by linarith
  have hB_norm := summable_norm_laguerreBivarTerm α x ht
  have hdiag := hasSum_cauchy_diag_lag (laguerreBivarTerm α x t) hB_norm
  have hn_eq : (fun n : ℕ ↦ ∑ k ∈ range (n + 1), laguerreBivarTerm α x t k (n - k)) =
      fun n : ℕ ↦ t ^ n * (Polynomial.genLaguerre ℝ α n).eval x :=
    funext (sum_laguerreBivarTerm_diag α x t)
  have hrow_sum : ∀ k : ℕ, (∑' m : ℕ, laguerreBivarTerm α x t k m) =
      (1 - t) ^ (-α - 1) * ((x * t / (t - 1)) ^ k / (k ! : ℝ)) := fun k ↦ by
    have hs := (hasSum_one_sub_rpow_neg_lag (α + 1 + (k : ℝ)) ht).mul_right
      ((-x * t) ^ k / (k ! : ℝ))
    dsimp only [laguerreBivarTerm]
    rw [hs.tsum_eq, show -(α + 1 + (k : ℝ)) = (-α - 1) + -(k : ℝ) by ring,
      Real.rpow_add h1t_pos (-α - 1), Real.rpow_neg h1t_pos.le (k : ℝ), Real.rpow_natCast]
    have hxk : ((1 - t) ^ k)⁻¹ * (-x * t) ^ k = (x * t / (t - 1)) ^ k := by
      rw [← inv_pow, ← mul_pow]; congr 1
      field_simp [h1t_pos.ne', ht1_ne]; ring
    calc (1 - t) ^ (-α - 1) * ((1 - t) ^ k)⁻¹ * ((-x * t) ^ k / (k ! : ℝ))
        = (1 - t) ^ (-α - 1) * ((((1 - t) ^ k)⁻¹ * (-x * t) ^ k) / (k ! : ℝ)) := by ring
      _ = _ := by rw [hxk]
  have hsum_eq : (∑' n : ℕ, ∑' k : ℕ, laguerreBivarTerm α x t k n) =
      (1 - t) ^ (-α - 1) * Real.exp (x * t / (t - 1)) := by
    rw [← tsum_comm_norm_lag hB_norm]
    simp_rw [hrow_sum, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rwa [hn_eq, hsum_eq] at hdiag

/-- `tsum` form of the classical Laguerre generating function (`\eqref{gener_LP}`). -/
theorem tsum_genLaguerre_genFun {α : ℝ} (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, t ^ n * (Polynomial.genLaguerre ℝ α n).eval x) =
      (1 - t) ^ (-α - 1) * Real.exp (x * t / (t - 1)) :=
  (hasSum_genLaguerre_genFun x ht).tsum_eq

/-! ### Section 4.5: Weighted Laguerre Generating Function and Askey–Wimp Convolution -/

section WeightedLaguerreHelpers

private lemma gamma_div_add_eq_poch_ratio_lag {K : Type*} [Field K] {γ : K}
    (hγ : ∀ n : ℕ, γ + (n : K) ≠ 0) (n : ℕ) :
    γ / (γ + (n : K)) = (ascPochhammer K n).eval γ / (ascPochhammer K n).eval (γ + 1) := by
  induction n with
  | zero =>
    have hγ0 : γ ≠ 0 := by simpa using hγ 0
    simp [div_self hγ0]
  | succ m ih =>
    have hγ1 : ∀ k : ℕ, γ + 1 + (k : K) ≠ 0 := fun k ↦ by
      have heq : γ + 1 + (k : K) = γ + ((k + 1 : ℕ) : K) := by push_cast; ring
      rw [heq]; exact hγ (k + 1)
    have hden_m : (ascPochhammer K m).eval (γ + 1) ≠ 0 :=
      ascPochhammer_ne_zero_of_forall_lag hγ1 m
    have hm1 : γ + ((m + 1 : ℕ) : K) ≠ 0 := hγ (m + 1)
    have hshift : γ + 1 + (m : K) = γ + ((m + 1 : ℕ) : K) := by push_cast; ring
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, hshift, ← div_mul_div_comm, ← ih,
      div_mul_div_cancel₀ (by simpa using hγ m)]

end WeightedLaguerreHelpers

/-- Weighted Laguerre generating function in terms of Humbert's $\Phi_1$ (Corollary 4.1,
`\eqref{Cor_gener_ALP_1}`), valid for all $\alpha, \gamma, x \in \mathbb{R}$ with
$\gamma + n \ne 0$ ($\forall n \in \mathbb{N}$) and $|t| < 1/2$:
$\sum_{n=0}^\infty \frac{\gamma}{\gamma + n} L_n^{(\alpha)}(x) t^n =
(1 - t)^{-\gamma} \Phi_1\left[\gamma, \gamma - \alpha; \gamma + 1; \frac{t}{t - 1},
\frac{x t}{t - 1}\right]$. -/
theorem hasSum_weighted_genLaguerre {α γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ n : ℕ, γ + (n : ℝ) ≠ 0) (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ γ / (γ + (n : ℝ)) * (Polynomial.genLaguerre ℝ α n).eval x * t ^ n)
      ((1 - t) ^ (-γ) *
        humbertPhi1 γ (γ - α) (γ + 1) (t / (t - 1)) (x * t / (t - 1))) := by
  have ht1 : |t| < 1 := by linarith
  have ht_sub : |t / (t - 1)| < 1 := abs_div_sub_one_lt_one_of_abs_lt_half ht
  have h1t_pos : 0 < 1 - t := by linarith [(abs_lt.mp ht1).2]
  have ht1_ne : t - 1 ≠ 0 := by linarith
  have hγ1 : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    have heq : γ + 1 + (k : ℝ) = γ + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq]; exact hγ (k + 1)
  let W : ℕ → ℕ → ℝ := fun k m ↦
    ((ascPochhammer ℝ (m + k)).eval γ / (ascPochhammer ℝ (m + k)).eval (γ + 1)) *
      laguerreBivarTerm α x t k m
  have hW_norm : Summable (fun p : ℕ × ℕ ↦ ‖W p.1 p.2‖) := by
    have htend : Tendsto (fun n : ℕ ↦ ‖γ / (γ + (n : ℝ))‖) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ γ + (n : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop γ tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := γ)).div_atTop hden |>.norm
    obtain ⟨C, hC⟩ := htend.bddAbove_range
    refine ((summable_norm_laguerreBivarTerm α x ht1).mul_left (max C 0)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun ⟨k, m⟩ ↦ ?_
    dsimp only [W]
    rw [norm_mul, ← gamma_div_add_eq_poch_ratio_lag hγ (m + k)]
    exact mul_le_mul_of_nonneg_right
      ((hC (Set.mem_range_self (m + k))).trans (le_max_left C 0)) (norm_nonneg _)
  have hdiag := hasSum_cauchy_diag_lag W hW_norm
  have hn_eq : (fun n : ℕ ↦ ∑ k ∈ range (n + 1), W k (n - k)) =
      fun n : ℕ ↦ γ / (γ + (n : ℝ)) * (Polynomial.genLaguerre ℝ α n).eval x * t ^ n := by
    ext n; dsimp only [W]
    have hsub_add : ∀ k ∈ range (n + 1), n - k + k = n := fun k hk ↦
      Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hk))
    calc ∑ k ∈ range (n + 1),
            ((ascPochhammer ℝ (n - k + k)).eval γ /
              (ascPochhammer ℝ (n - k + k)).eval (γ + 1)) *
              laguerreBivarTerm α x t k (n - k)
        = ∑ k ∈ range (n + 1),
            ((ascPochhammer ℝ n).eval γ / (ascPochhammer ℝ n).eval (γ + 1)) *
              laguerreBivarTerm α x t k (n - k) :=
          sum_congr rfl fun k hk ↦ by rw [hsub_add k hk]
      _ = _ := by
          rw [← Finset.mul_sum, ← gamma_div_add_eq_poch_ratio_lag hγ n,
            sum_laguerreBivarTerm_diag]; ring
  have hrow_sum : ∀ k : ℕ, (∑' m : ℕ, W k m) =
      (1 - t) ^ (-γ) *
        ((ascPochhammer ℝ k).eval γ / ((ascPochhammer ℝ k).eval (γ + 1) * (k ! : ℝ)) *
          ordinaryHypergeometric (γ + (k : ℝ)) (γ - α) (γ + 1 + (k : ℝ)) (t / (t - 1)) *
          (x * t / (t - 1)) ^ k) := fun k ↦ by
    have hγ1_k := ascPochhammer_ne_zero_of_forall_lag hγ1 k
    have hγ1_sh : ∀ m : ℕ, (γ + 1 + (k : ℝ)) + (m : ℝ) ≠ 0 := fun m ↦ by
      simpa [add_assoc, ← Nat.cast_add] using hγ1 (k + m)
    have hterm : ∀ m : ℕ, W k m =
        ((ascPochhammer ℝ k).eval γ / ((ascPochhammer ℝ k).eval (γ + 1) * (k ! : ℝ)) *
          (-x * t) ^ k) *
          (ordinaryHypergeometricCoefficient (γ + (k : ℝ)) (α + 1 + (k : ℝ))
            (γ + 1 + (k : ℝ)) m * t ^ m) := fun m ↦ by
      have hγ1_m := ascPochhammer_ne_zero_of_forall_lag hγ1_sh m
      have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      dsimp only [W, laguerreBivarTerm, ordinaryHypergeometricCoefficient]
      rw [ascPochhammer_add_eq_comm γ m k, ascPochhammer_add_eq_comm (γ + 1) m k]
      field_simp [hγ1_k, hγ1_m, hmf, hkf]
    have hW_row : (∑' m : ℕ, W k m) =
        ((ascPochhammer ℝ k).eval γ / ((ascPochhammer ℝ k).eval (γ + 1) * (k ! : ℝ)) *
          (-x * t) ^ k) *
          ordinaryHypergeometric (γ + (k : ℝ)) (α + 1 + (k : ℝ)) (γ + 1 + (k : ℝ)) t := by
      simp_rw [hterm, tsum_mul_left,
        (hasSum_ordinaryHypergeometric (γ + (k : ℝ)) (α + 1 + (k : ℝ))
          (γ + 1 + (k : ℝ)) ht1).tsum_eq]
    rw [hW_row,
      Real.ordinaryHypergeometric_pfaff_transform (γ + (k : ℝ)) (α + 1 + (k : ℝ))
        hγ1_sh (abs_lt.mp ht1).1 (abs_lt.mp ht).2,
      show (γ + 1 + (k : ℝ)) - (α + 1 + (k : ℝ)) = γ - α by ring,
      show -(γ + (k : ℝ)) = -γ + -(k : ℝ) by ring, Real.rpow_add h1t_pos (-γ),
      Real.rpow_neg h1t_pos.le (k : ℝ), Real.rpow_natCast]
    have hxk : ((1 - t) ^ k)⁻¹ * (-x * t) ^ k = (x * t / (t - 1)) ^ k := by
      rw [← inv_pow, ← mul_pow]; congr 1
      field_simp [h1t_pos.ne', ht1_ne]; ring
    calc (ascPochhammer ℝ k).eval γ / ((ascPochhammer ℝ k).eval (γ + 1) * (k ! : ℝ)) *
            (-x * t) ^ k *
            ((1 - t) ^ (-γ) * ((1 - t) ^ k)⁻¹ *
              ordinaryHypergeometric (γ + (k : ℝ)) (γ - α) (γ + 1 + (k : ℝ)) (t / (t - 1)))
        = (1 - t) ^ (-γ) *
            ((ascPochhammer ℝ k).eval γ / ((ascPochhammer ℝ k).eval (γ + 1) * (k ! : ℝ)) *
              ordinaryHypergeometric (γ + (k : ℝ)) (γ - α) (γ + 1 + (k : ℝ)) (t / (t - 1)) *
              (((1 - t) ^ k)⁻¹ * (-x * t) ^ k)) := by ring
      _ = _ := by rw [hxk]
  have hsum_eq : (∑' n : ℕ, ∑' k : ℕ, W k n) =
      (1 - t) ^ (-γ) *
        humbertPhi1 γ (γ - α) (γ + 1) (t / (t - 1)) (x * t / (t - 1)) := by
    rw [← tsum_comm_norm_lag hW_norm]
    simp_rw [hrow_sum, tsum_mul_left,
      humbertPhi1_eq_tsum_ordinaryHypergeometric γ (γ - α) hγ1 ht_sub (x * t / (t - 1))]
  rwa [hn_eq, hsum_eq] at hdiag

/-- `tsum` form of the weighted Laguerre generating function (Corollary 4.1,
`\eqref{Cor_gener_ALP_1}`). -/
theorem tsum_weighted_genLaguerre {α γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ n : ℕ, γ + (n : ℝ) ≠ 0) (ht : |t| < 1 / 2) :
    (∑' n : ℕ, γ / (γ + (n : ℝ)) * (Polynomial.genLaguerre ℝ α n).eval x * t ^ n) =
      (1 - t) ^ (-γ) *
        humbertPhi1 γ (γ - α) (γ + 1) (t / (t - 1)) (x * t / (t - 1)) :=
  (hasSum_weighted_genLaguerre x hγ ht).tsum_eq

/-- Special case $\gamma = \alpha$ of Corollary 4.1 (`\eqref{Cor_gener_ALP_1}`), reducing
Humbert's $\Phi_1$ to Kummer's confluent hypergeometric function ${}_1F_1(\alpha; \alpha + 1;
x t / (t - 1))$:
$\sum_{n=0}^\infty \frac{\alpha}{\alpha + n} L_n^{(\alpha)}(x) t^n =
(1 - t)^{-\alpha} {}_1F_1\left(\alpha; \alpha + 1 \;\middle|\; \frac{x t}{t - 1}\right)$. -/
theorem hasSum_weighted_genLaguerre_self {α : ℝ} (x : ℝ) {t : ℝ}
    (hα : ∀ n : ℕ, α + (n : ℝ) ≠ 0) (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ α / (α + (n : ℝ)) * (Polynomial.genLaguerre ℝ α n).eval x * t ^ n)
      ((1 - t) ^ (-α) * Real.kummerM α (α + 1) (x * t / (t - 1))) := by
  have hw := hasSum_weighted_genLaguerre (α := α) (γ := α) x hα ht
  have ht_sub : |t / (t - 1)| < 1 := abs_div_sub_one_lt_one_of_abs_lt_half ht
  have hα1 : ∀ k : ℕ, α + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    have heq : α + 1 + (k : ℝ) = α + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq]; exact hα (k + 1)
  have hphi : humbertPhi1 α (α - α) (α + 1) (t / (t - 1)) (x * t / (t - 1)) =
      Real.kummerM α (α + 1) (x * t / (t - 1)) := by
    rw [sub_self, humbertPhi1_eq_tsum_kummerM α 0 hα1 ht_sub (x * t / (t - 1)),
      tsum_eq_single 0]
    · simp
    · intro m hm0
      simp [ascPochhammer_ne_zero_eval_zero ℝ hm0]
  rwa [hphi] at hw

/-- Askey–Wimp bilinear convolution formula expressing $\mathscr{L}_n^{(\alpha)}(x; \gamma)$ in
terms of classical Laguerre polynomials under $\gamma + k \ne 0$ ($\forall k \in \mathbb{N}$):
$\mathscr{L}_n^{(\alpha)}(x; \gamma) =
\sum_{k=0}^n \frac{\gamma}{\gamma + k} L_{n - k}^{(\alpha)}(x) L_k^{(-\alpha)}(-x)$. -/
theorem eval_assocLaguerrePoly_eq_sum_genLaguerre_mul_of_ne_zero {α γ : ℝ} (x : ℝ) (n : ℕ)
    (hγ : ∀ k : ℕ, γ + (k : ℝ) ≠ 0) :
    (assocLaguerrePoly ℝ α γ n).eval x =
      ∑ k ∈ range (n + 1), γ / ((k : ℝ) + γ) *
        (Polynomial.genLaguerre ℝ α (n - k)).eval x *
        (Polynomial.genLaguerre ℝ (-α) k).eval (-x) := by
  have hγ1 : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    have heq : γ + 1 + (k : ℝ) = γ + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq]; exact hγ (k + 1)
  let c₁ : ℕ → ℝ := fun m ↦ (assocLaguerrePoly ℝ α γ m).eval x
  let c₂ : ℕ → ℝ := fun m ↦
    ∑ k ∈ range (m + 1), γ / ((k : ℝ) + γ) *
      (Polynomial.genLaguerre ℝ α (m - k)).eval x *
      (Polynomial.genLaguerre ℝ (-α) k).eval (-x)
  let f : ℝ → ℝ := fun z ↦
    (1 - z) ^ (-γ - α - 1) * Real.exp (x * z / (z - 1)) *
      humbertPhi1 γ (γ + α) (γ + 1) (z / (z - 1)) (-x * z / (z - 1))
  have h₁ : ∀ z : ℝ, |z| < 1 / 2 → HasSum (fun m : ℕ ↦ c₁ m * z ^ m) (f z) := fun z hz ↦
    (hasSum_assocLaguerrePoly_genFun x hγ1 hz).congr_fun fun m ↦ by dsimp only [c₁]; ring
  have h₂ : ∀ z : ℝ, |z| < 1 / 2 → HasSum (fun m : ℕ ↦ c₂ m * z ^ m) (f z) := by
    intro z hz
    have hz1 : |z| < 1 := by linarith
    have h1z_pos : 0 < 1 - z := by linarith [(abs_lt.mp hz1).2]
    let p₁ : ℕ → ℝ := fun m ↦ z ^ m * (Polynomial.genLaguerre ℝ α m).eval x
    let p₂ : ℕ → ℝ := fun k ↦
      γ / (γ + (k : ℝ)) * (Polynomial.genLaguerre ℝ (-α) k).eval (-x) * z ^ k
    have hp₁_sum : HasSum p₁ ((1 - z) ^ (-α - 1) * Real.exp (x * z / (z - 1))) :=
      hasSum_genLaguerre_genFun x hz1
    have hp₂_sum : HasSum p₂
        ((1 - z) ^ (-γ) * humbertPhi1 γ (γ + α) (γ + 1) (z / (z - 1)) (-x * z / (z - 1))) := by
      have hw := hasSum_weighted_genLaguerre (α := -α) (γ := γ) (-x) hγ hz
      rwa [show γ - -α = γ + α by ring] at hw
    have hp₁_norm : Summable (fun m : ℕ ↦ ‖p₁ m‖) :=
      summable_norm_genLaguerre_genFun x hz1
    have hp₂_norm : Summable (fun k : ℕ ↦ ‖p₂ k‖) := by
      have htend : Tendsto (fun k : ℕ ↦ ‖γ / (γ + (k : ℝ))‖) atTop (𝓝 0) := by
        have hden : Tendsto (fun k : ℕ ↦ γ + (k : ℝ)) atTop atTop :=
          tendsto_atTop_add_const_left atTop γ tendsto_natCast_atTop_atTop
        simpa using (tendsto_const_nhds (x := γ)).div_atTop hden |>.norm
      obtain ⟨C, hC⟩ := htend.bddAbove_range
      refine ((summable_norm_genLaguerre_genFun (α := -α) (-x) hz1).mul_left
        (max C 0)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      dsimp only [p₂]
      rw [norm_mul, norm_mul, norm_mul]
      have hCk : ‖γ / (γ + (k : ℝ))‖ ≤ max C 0 :=
        (hC (Set.mem_range_self k)).trans (le_max_left C 0)
      calc ‖γ / (γ + (k : ℝ))‖ * ‖(Polynomial.genLaguerre ℝ (-α) k).eval (-x)‖ * ‖z ^ k‖
          ≤ max C 0 * ‖(Polynomial.genLaguerre ℝ (-α) k).eval (-x)‖ * ‖z ^ k‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCk (norm_nonneg _)) (norm_nonneg _)
        _ = max C 0 * (‖z ^ k‖ * ‖(Polynomial.genLaguerre ℝ (-α) k).eval (-x)‖) := by ring
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hp₂_norm hp₁_norm
    change HasSum (fun m ↦ ∑ k ∈ range (m + 1), p₂ k * p₁ (m - k)) _ at hcauchy
    rw [hp₂_sum.tsum_eq, hp₁_sum.tsum_eq] at hcauchy
    have hrhs : (1 - z) ^ (-γ) *
        humbertPhi1 γ (γ + α) (γ + 1) (z / (z - 1)) (-x * z / (z - 1)) *
        ((1 - z) ^ (-α - 1) * Real.exp (x * z / (z - 1))) = f z := by
      dsimp only [f]
      rw [show -γ - α - 1 = -γ + (-α - 1) by ring, Real.rpow_add h1z_pos (-γ) (-α - 1)]
      ring
    rw [hrhs] at hcauchy
    refine hcauchy.congr_fun fun m ↦ ?_
    dsimp only [c₂, p₁, p₂]; rw [Finset.sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpow : z ^ m = z ^ k * z ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [hpow, add_comm (k : ℝ) γ]; ring
  have hsum_eq : ∀ M : ℕ, ∑ k ∈ range (M + 1), c₁ k = ∑ k ∈ range (M + 1), c₂ k := fun M ↦ by
    have ht₁ := taylorPartialSum_of_hasSum_nhds_zero M (by norm_num : (0 : ℝ) < 1 / 2) h₁ 1
    have ht₂ := taylorPartialSum_of_hasSum_nhds_zero M (by norm_num : (0 : ℝ) < 1 / 2) h₂ 1
    simpa using ht₁.symm.trans ht₂
  cases n with
  | zero => simpa [c₁, c₂] using hsum_eq 0
  | succ m =>
    have hm1 := hsum_eq (m + 1); have hm0 := hsum_eq m
    rw [sum_range_succ c₁ (m + 1), sum_range_succ c₂ (m + 1)] at hm1
    dsimp only [c₁, c₂] at hm1 hm0; linarith

/-- Askey–Wimp bilinear convolution formula expressing $\mathscr{L}_n^{(\alpha)}(x; \gamma)$ in
terms of classical Laguerre polynomials for $\gamma > 0$:
$\mathscr{L}_n^{(\alpha)}(x; \gamma) =
\sum_{k=0}^n \frac{\gamma}{\gamma + k} L_{n - k}^{(\alpha)}(x) L_k^{(-\alpha)}(-x)$. -/
theorem eval_assocLaguerrePoly_eq_sum_genLaguerre_mul {α γ : ℝ} (x : ℝ) (n : ℕ) (hγ : 0 < γ) :
    (assocLaguerrePoly ℝ α γ n).eval x =
      ∑ k ∈ range (n + 1), γ / ((k : ℝ) + γ) *
        (Polynomial.genLaguerre ℝ α (n - k)).eval x *
        (Polynomial.genLaguerre ℝ (-α) k).eval (-x) :=
  eval_assocLaguerrePoly_eq_sum_genLaguerre_mul_of_ne_zero x n fun k ↦ by positivity

end Papers.arxiv_2306_05371
