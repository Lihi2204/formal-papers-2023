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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2306_05371.AssociatedCharlierRep

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.Binomial

/-!
# Associated Charlier Polynomials: Generating Functions, ODEs, Integral Formulas, and Convolutions

This module formalizes under standard Lean axioms the generating functions, differential equations,
Euler integral representations, and bilinear Charlier convolution formulas for the associated
Charlier polynomials $\mathscr{C}_n(x; a, \gamma)$ from Khalid Ahbli, *New results on the
associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials* (`arXiv:2306.05371v1`):

1. **Humbert $\Phi_1$ and classical Charlier generating functions**:
   $\sum_{n=0}^\infty \frac{t^n}{(\gamma + 1)_n} \mathscr{C}_n(x; a, \gamma) =
   e^t (1 - t / a)^x \Phi_1[\gamma, x + 1; \gamma + 1; t / a, -t]$ on $|t| < |a|$, specializing at
   $\gamma = 0$ to $\sum_{n=0}^\infty \frac{t^n}{n!} C_n(x; a) = e^t (1 - t / a)^x$.
2. **Differential equations and Euler integral representations**:
   first-order linear ODEs and Euler integrals on $|t| < |a|$ for $\mathscr{G}_\gamma(x, t)$ and
   the auxiliary factor $\mathscr{H}_\gamma(x, t)$.
3. **Weighted Charlier generating function and bilinear convolution**:
   $\sum_{n=0}^\infty \frac{\gamma}{\gamma + n} C_n(x; a) \frac{t^n}{n!} =
   \Phi_1[\gamma, -x; \gamma + 1; t / a, t]$ and the bilinear convolution formula expressing
   $\mathscr{C}_n(x; a, \gamma)$ in terms of $C_{n-k}(x; a) C_k(-x - 1; -a)$.

## Main declarations

* `Papers.«arxiv-2306.05371».hasSum_assocCharlierPoly_genFun`, `tsum_assocCharlierPoly_genFun`,
  `hasSum_charlierPoly_genFun`, `tsum_charlierPoly_genFun`: generating functions for
  $\mathscr{C}_n(x; a, \gamma)$ and $C_n(x; a)$.
* `Papers.«arxiv-2306.05371».assocCharlierGenFun`, `assocCharlierGenFun_def`,
  `assocCharlierGenFun_zero_right`, `assocCharlierAuxFun`, `assocCharlierAuxFun_def`,
  `assocCharlierAuxFun_zero_right`, `assocCharlierAuxFun_zero_gamma`,
  `assocCharlierGenFun_eq_mul_auxFun`, `assocCharlierAuxFun_eq_integral`,
  `assocCharlierGenFun_eq_integral`, `differentiableAt_assocCharlierAuxFun`,
  `assocCharlierAuxFun_ode`, `differentiableAt_assocCharlierGenFun`, `assocCharlierGenFun_ode`:
  integral representations and first-order differential equations.
* `Papers.«arxiv-2306.05371».hasSum_weighted_charlierPoly`, `tsum_weighted_charlierPoly`,
  `eval_assocCharlierPoly_eq_sum_charlierPoly_mul_of_ne_zero`,
  `eval_assocCharlierPoly_eq_sum_charlierPoly_mul`: weighted Charlier generating function and
  bilinear Charlier convolution formula for $\mathscr{C}_n(x; a, \gamma)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2306.05371v1`):
* Section 3 (Proposition 3.1 `\eqref{gener_ACP}`–`\eqref{gener_CP}`, `\eqref{equ-diff-ACP}`,
  `\eqref{int_repr_GF_ACP}`, Corollary 3.1 `\eqref{gener_2_CP}`, lines 411–463) and Section 7
  proof of Proposition 3.1 (lines 761–807).

-/

public section

namespace Papers.arxiv_2306_05371

open Filter Finset MeasureTheory Polynomial
open scoped Interval Nat Topology

/-! ### Series Rearrangement and Real Power-Series Helpers -/

section SeriesHelpers

private def antidiagEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun s := (s.2.1, s.1 - s.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv := fun ⟨n, ⟨k, hk⟩⟩ ↦ by
    have hn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)
    exact Sigma.ext hn ((Fin.heq_ext_iff (congrArg Nat.succ hn)).mpr rfl)
  right_inv := fun ⟨_, _⟩ ↦ by simp

private lemma summable_norm_cauchy_diag {E : Type*} [NormedAddCommGroup E]
    (A : ℕ → ℕ → E) (hA : Summable (fun p : ℕ × ℕ ↦ ‖A p.1 p.2‖)) :
    Summable (fun n : ℕ ↦ ‖∑ k ∈ range (n + 1), A k (n - k)‖) := by
  have hsig : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ ‖A s.2.1 (s.1 - s.2.1)‖) :=
    (Equiv.summable_iff antidiagEquiv).mpr hA
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)] at hsig
  refine hsig.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦ ‖A k (n - k)‖) (n + 1)]
  exact norm_sum_le _ _

private lemma hasSum_cauchy_diag {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (A : ℕ → ℕ → E) (hA : Summable (fun p : ℕ × ℕ ↦ ‖A p.1 p.2‖)) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ range (n + 1), A k (n - k)) (∑' n : ℕ, ∑' k : ℕ, A k n) := by
  rw [tsum_cauchy_diag A hA]
  exact (summable_norm_cauchy_diag A hA).of_norm.hasSum

private lemma triSigma_ext (n₁ n₂ : ℕ) (hn : n₁ = n₂)
    {k₁ : Fin (n₁ + 1)} {k₂ : Fin (n₂ + 1)} (hk : k₁.1 = k₂.1)
    {j₁ : Fin (n₁ - k₁.1 + 1)} {j₂ : Fin (n₂ - k₂.1 + 1)} (hj : j₁.1 = j₂.1) :
    (⟨n₁, ⟨k₁, j₁⟩⟩ : Σ n : ℕ, Σ k : Fin (n + 1), Fin (n - k.1 + 1)) = ⟨n₂, ⟨k₂, j₂⟩⟩ := by
  subst hn
  cases k₁; cases k₂; cases j₁; cases j₂
  simp only at hk hj
  subst hk hj
  rfl

private def triEquiv : (Σ n : ℕ, Σ k : Fin (n + 1), Fin (n - k.1 + 1)) ≃ ℕ × ℕ × ℕ where
  toFun s := (s.2.2.1, (s.2.1.1, s.1 - s.2.1.1 - s.2.2.1))
  invFun p := ⟨p.2.2 + p.2.1 + p.1, ⟨p.2.1, Nat.lt_succ_of_le (by omega)⟩,
    ⟨p.1, Nat.lt_succ_of_le (by dsimp only; omega)⟩⟩
  left_inv := fun ⟨n, ⟨k, hk⟩, ⟨j, hj⟩⟩ ↦ by
    dsimp only at hk hj ⊢
    exact triSigma_ext (n - k - j + k + j) n
      (by have := Nat.lt_succ_iff.mp hk; have := Nat.lt_succ_iff.mp hj; omega) rfl rfl
  right_inv := fun ⟨j, k, m⟩ ↦ by ext <;> dsimp only; omega

private lemma summable_norm_triple_diag {E : Type*} [NormedAddCommGroup E]
    (A : ℕ → ℕ → ℕ → E)
    (hA : Summable (fun p : ℕ × ℕ × ℕ ↦ ‖A p.1 p.2.1 (p.2.2 + p.2.1 + p.1)‖)) :
    Summable (fun n : ℕ ↦
      ‖∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), A j k n‖) := by
  have hsig : Summable (fun s : Σ n : ℕ, Σ k : Fin (n + 1), Fin (n - k.1 + 1) ↦
      ‖A s.2.2.1 s.2.1.1 s.1‖) := by
    refine ((Equiv.summable_iff triEquiv).mpr hA).congr fun ⟨n, ⟨k, hk⟩, ⟨j, hj⟩⟩ ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
    have hj' : j ≤ n - k := Nat.lt_succ_iff.mp hj
    simp only [triEquiv, Equiv.coe_fn_mk, Function.comp_apply]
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

private lemma hasSum_triple_diag {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (A : ℕ → ℕ → ℕ → E)
    (hA : Summable (fun p : ℕ × ℕ × ℕ ↦ ‖A p.1 p.2.1 (p.2.2 + p.2.1 + p.1)‖)) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), A j k n)
      (∑' n : ℕ, ∑' k : ℕ, ∑' j : ℕ, A j k (n + k + j)) := by
  rw [← tsum_triple_diag A hA]
  exact (summable_norm_triple_diag A hA).of_norm.hasSum

private lemma eq_of_hasSum_pow_nhds_zero {f : ℝ → ℝ} {c₁ c₂ : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h₁ : ∀ z : ℝ, |z| < r → HasSum (fun n : ℕ ↦ c₁ n * z ^ n) (f z))
    (h₂ : ∀ z : ℝ, |z| < r → HasSum (fun n : ℕ ↦ c₂ n * z ^ n) (f z)) (n : ℕ) :
    c₁ n = c₂ n := by
  have hsum : ∀ M : ℕ, ∑ k ∈ range (M + 1), c₁ k = ∑ k ∈ range (M + 1), c₂ k := fun M ↦ by
    have ht₁ := taylorPartialSum_of_hasSum_nhds_zero M hr h₁ 1
    have ht₂ := taylorPartialSum_of_hasSum_nhds_zero M hr h₂ 1
    simpa using ht₁.symm.trans ht₂
  cases n with
  | zero => simpa using hsum 0
  | succ m =>
    have hm1 := hsum (m + 1); have hm0 := hsum m
    rw [sum_range_succ c₁ (m + 1), sum_range_succ c₂ (m + 1)] at hm1; linarith

private lemma ascPochhammer_eval_eq_prod {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R n).eval a = ∏ j ∈ range n, (a + (j : R)) := by
  induction n with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma ascPochhammer_ne_zero_of_forall {K : Type*} [Field K] {a : K}
    (ha : ∀ k : ℕ, a + (k : K) ≠ 0) (n : ℕ) : (ascPochhammer K n).eval a ≠ 0 := by
  rw [ascPochhammer_eval_eq_prod]; exact prod_ne_zero_iff.mpr fun k _ ↦ ha k

private lemma ascPochhammer_eval_one_eq_factorial (K : Type*) [CommSemiring K] (n : ℕ) :
    (ascPochhammer K n).eval 1 = (n ! : K) := by
  induction n with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma ascPochhammer_pos_of_pos (n : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma abs_ascPochhammer_le_of_abs_le {u M : ℝ} (hu : |u| ≤ M) (n : ℕ) :
    |(ascPochhammer ℝ n).eval u| ≤ (ascPochhammer ℝ n).eval M := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have hstep : |u + (m : ℝ)| ≤ M + (m : ℝ) :=
      (abs_add_le u (m : ℝ)).trans (add_le_add hu (by simp [abs_of_nonneg]))
    exact mul_le_mul ih hstep (abs_nonneg _) ((abs_nonneg _).trans ih)

private lemma hasSum_one_sub_rpow_neg_real (b : ℝ) {r : ℝ} (hr : |r| < 1) :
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

private lemma summable_norm_binom_mul_real (β : ℝ) {z : ℝ} (hz : |z| < 1) :
    Summable (fun m : ℕ ↦ ‖(ascPochhammer ℝ m).eval β / (m ! : ℝ) * z ^ m‖) := by
  have hdom := (hasSum_one_sub_rpow_neg_real (|β| + 1) (r := |z|) (by rwa [abs_abs])).summable
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have hmf : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hmf]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (abs_ascPochhammer_le_of_abs_le (by linarith) m) hmf.le)
    (pow_nonneg (abs_nonneg z) m)

private lemma hasSum_exp_real (z : ℝ) :
    HasSum (fun n : ℕ ↦ z ^ n / (n ! : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial z).hasSum

private lemma summable_norm_exp_real (z : ℝ) :
    Summable (fun n : ℕ ↦ ‖z ^ n / (n ! : ℝ)‖) :=
  (Real.summable_pow_div_factorial |z|).congr fun n ↦ by
    have hnf : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
    simp only [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hnf]

private lemma tsum_comm_norm {f : ℕ → ℕ → ℝ} (hf : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖)) :
    (∑' m : ℕ, ∑' n : ℕ, f m n) = ∑' n : ℕ, ∑' m : ℕ, f m n :=
  Summable.tsum_comm' ((Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr hf).of_norm
    (fun _ ↦ hf.of_norm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1)
    (fun _ ↦ hf.of_norm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)

private lemma summable_prod_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun q : α × β ↦ f q.1 * g q.2) := by
  rw [summable_prod_of_nonneg (fun q ↦ mul_nonneg (hf0 q.1) (hg0 q.2))]
  refine ⟨fun a ↦ hg.mul_left (f a), ?_⟩
  have hconst : Summable (fun a ↦ f a * ∑' b, g b) := hf.mul_right _
  exact hconst.congr fun a ↦ tsum_mul_left.symm

private lemma summable_norm_pow_of_summable_larger {q : ℕ → ℝ} {z R : ℝ}
    (hR0 : 0 < R) (hzR : |z| < R) (hq : Summable (fun n : ℕ ↦ q n * R ^ n)) :
    Summable (fun n : ℕ ↦ ‖q n * z ^ n‖) := by
  have hqt : Tendsto (fun n : ℕ ↦ ‖q n * R ^ n‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hq.tendsto_cofinite_zero.norm
  obtain ⟨B, hB⟩ := hqt.bddAbove_range
  refine ((summable_geometric_of_lt_one (div_nonneg (abs_nonneg z) hR0.le)
    ((div_lt_one hR0).mpr hzR)).mul_left B).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hbd : ‖q n * R ^ n‖ ≤ B := hB (Set.mem_range_self n)
  have hpow : |z| ^ n = R ^ n * (|z| / R) ^ n := by rw [← mul_pow, mul_div_cancel₀ _ hR0.ne']
  have hRabs : R ^ n = |R| ^ n := by rw [abs_of_pos hR0]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, hpow, ← mul_assoc, hRabs, ← abs_pow,
    ← abs_mul, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hbd (pow_nonneg (div_nonneg (abs_nonneg z) hR0.le) n)

end SeriesHelpers

/-! ### Section 3.3: Generating Functions (`\eqref{gener_ACP}` & `\eqref{gener_CP}`) -/

section GenFunHelpers

private noncomputable def acpTripleTerm (a γ x t : ℝ) (j k n : ℕ) : ℝ :=
  t ^ n / (ascPochhammer ℝ n).eval (γ + 1) * a⁻¹ ^ k * acpTerm ℝ x γ n k j

private noncomputable def acpBivarTerm (a γ x t : ℝ) (k j : ℕ) : ℝ :=
  ((ascPochhammer ℝ j).eval γ * (ascPochhammer ℝ k).eval (γ - x + (j : ℝ))) /
    ((ascPochhammer ℝ (k + j)).eval (γ + 1) * (j ! : ℝ)) * (t / a) ^ k * (-t) ^ j

private lemma acpTripleTerm_eq_mul_acpBivarTerm {a γ : ℝ} (x t : ℝ)
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (j k m : ℕ) :
    acpTripleTerm a γ x t j k (m + k + j) = (t ^ m / (m ! : ℝ)) * acpBivarTerm a γ x t k j := by
  have hsplit : (ascPochhammer ℝ (m + k + j)).eval (γ + 1) =
      (ascPochhammer ℝ (k + j)).eval (γ + 1) *
        (ascPochhammer ℝ m).eval (γ + 1 + (k : ℝ) + (j : ℝ)) := by
    rw [show m + k + j = (k + j) + m by omega, ascPochhammer_add_eq,
      show γ + 1 + ((k + j : ℕ) : ℝ) = γ + 1 + (k : ℝ) + (j : ℝ) by push_cast; ring]
  have hkj_ne := ascPochhammer_ne_zero_of_forall hγ (k + j)
  have hm_ne := ascPochhammer_ne_zero_of_forall
    (a := γ + 1 + (k : ℝ) + (j : ℝ))
    (fun r ↦ by simpa [add_assoc, ← Nat.cast_add] using hγ (k + j + r)) m
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hpow : t ^ (m + k + j) * a⁻¹ ^ k * (-1 : ℝ) ^ j =
      t ^ m * (t / a) ^ k * (-t) ^ j := by
    rw [pow_add, pow_add, div_eq_mul_inv, mul_pow, neg_eq_neg_one_mul t, mul_pow]; ring
  dsimp only [acpTripleTerm, acpBivarTerm]
  rw [acpTerm_of_le ℝ x γ (by omega), show m + k + j - k - j = m by omega, hsplit]
  field_simp [hkj_ne, hm_ne, hmf, hjf]
  linear_combination (ascPochhammer ℝ (k + j)).eval (γ + 1) *
    (ascPochhammer ℝ m).eval (γ + 1 + (k : ℝ) + (j : ℝ)) *
    (ascPochhammer ℝ k).eval (γ - x + (j : ℝ)) * (ascPochhammer ℝ j).eval γ * hpow

private lemma summable_norm_acpBivarTerm {a γ : ℝ} (x : ℝ) {t : ℝ} (ht : |t| < |a|) :
    Summable (fun p : ℕ × ℕ ↦ ‖acpBivarTerm a γ x t p.1 p.2‖) := by
  have ha_pos : 0 < |a| := (abs_nonneg t).trans_lt ht
  have hta : |t / a| < 1 := by rw [abs_div]; exact (div_lt_one ha_pos).mpr ht
  let M : ℝ := |γ| + |x| + 1
  refine (summable_norm_humbertPhi1Coeff M 1 (γ + 1) hta (-t)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun ⟨k, j⟩ ↦ ?_
  have hj_le : |(ascPochhammer ℝ j).eval γ| ≤ (ascPochhammer ℝ j).eval M :=
    abs_ascPochhammer_le_of_abs_le (by dsimp only [M]; linarith [abs_nonneg x]) j
  have hk_le : |(ascPochhammer ℝ k).eval (γ - x + (j : ℝ))| ≤
      (ascPochhammer ℝ k).eval (M + (j : ℝ)) :=
    abs_ascPochhammer_le_of_abs_le
      (by
        dsimp only [M]
        have h1 := abs_add_le (γ - x) (j : ℝ)
        have h2 := abs_sub γ x
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] at h1
        linarith) k
  have hprod_le : |(ascPochhammer ℝ j).eval γ * (ascPochhammer ℝ k).eval (γ - x + (j : ℝ))| ≤
      (ascPochhammer ℝ (k + j)).eval M * (ascPochhammer ℝ k).eval 1 / (k ! : ℝ) := by
    rw [abs_mul, ascPochhammer_eval_one_eq_factorial,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero),
      ascPochhammer_add_eq_comm M k j]
    exact mul_le_mul hj_le hk_le (abs_nonneg _)
      (ascPochhammer_pos_of_pos j (by dsimp only [M]; positivity)).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, humbertPhi1Coeff_def]
  dsimp only [acpBivarTerm]
  have hrew : ((ascPochhammer ℝ (k + j)).eval M * (ascPochhammer ℝ k).eval 1) /
      ((ascPochhammer ℝ (k + j)).eval (γ + 1) * (k ! : ℝ) * (j ! : ℝ)) =
      ((ascPochhammer ℝ (k + j)).eval M * (ascPochhammer ℝ k).eval 1 / (k ! : ℝ)) /
        ((ascPochhammer ℝ (k + j)).eval (γ + 1) * (j ! : ℝ)) := by ring
  have hnum_nn : 0 ≤ (ascPochhammer ℝ (k + j)).eval M * (ascPochhammer ℝ k).eval 1 / (k ! : ℝ) :=
    div_nonneg (mul_nonneg (ascPochhammer_pos_of_pos (k + j) (by dsimp only [M]; positivity)).le
      (ascPochhammer_pos_of_pos k zero_lt_one).le) (Nat.cast_nonneg _)
  rw [hrew, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_div, abs_of_nonneg hnum_nn]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hprod_le (abs_nonneg _)) (abs_nonneg _))
    (abs_nonneg _)

private lemma summable_norm_acpTripleTerm {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < |a|) :
    Summable (fun p : ℕ × ℕ × ℕ ↦ ‖acpTripleTerm a γ x t p.1 p.2.1 (p.2.2 + p.2.1 + p.1)‖) := by
  let e : (ℕ × (ℕ × ℕ)) ≃ ℕ × ℕ × ℕ :=
    ⟨fun q ↦ (q.2.2, (q.2.1, q.1)), fun p ↦ (p.2.2, (p.2.1, p.1)),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  rw [← Equiv.summable_iff e]
  have hprod := summable_prod_mul_of_nonneg (summable_norm_exp_real t)
    (summable_norm_acpBivarTerm (a := a) (γ := γ) x ht)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  refine hprod.congr fun ⟨m, k, j⟩ ↦ ?_
  change ‖t ^ m / (m ! : ℝ)‖ * ‖acpBivarTerm a γ x t k j‖ =
    ‖acpTripleTerm a γ x t j k (m + k + j)‖
  rw [acpTripleTerm_eq_mul_acpBivarTerm x t hγ j k m, norm_mul]

private lemma tsum_acpBivarTerm_col {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < |a|) (j : ℕ) :
    (∑' k : ℕ, acpBivarTerm a γ x t k j) =
      (1 - t / a) ^ x *
        ((ascPochhammer ℝ j).eval γ / ((ascPochhammer ℝ j).eval (γ + 1) * (j ! : ℝ)) *
          ordinaryHypergeometric (γ + (j : ℝ)) (x + 1) ((γ + 1) + (j : ℝ)) (t / a) *
          (-t) ^ j) := by
  have ha_pos : 0 < |a| := (abs_nonneg t).trans_lt ht
  have hta : |t / a| < 1 := by rw [abs_div]; exact (div_lt_one ha_pos).mpr ht
  have hγ1_j := ascPochhammer_ne_zero_of_forall hγ j
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hγj : ∀ s : ℕ, (γ + 1 + (j : ℝ)) + (s : ℝ) ≠ 0 := fun s ↦ by
    simpa [add_assoc, ← Nat.cast_add] using hγ (j + s)
  have hcol : ∀ k : ℕ, acpBivarTerm a γ x t k j =
      ((ascPochhammer ℝ j).eval γ / ((ascPochhammer ℝ j).eval (γ + 1) * (j ! : ℝ)) * (-t) ^ j) *
        (ordinaryHypergeometricCoefficient (γ - x + (j : ℝ)) 1 (γ + 1 + (j : ℝ)) k *
          (t / a) ^ k) := fun k ↦ by
    have hγjk := ascPochhammer_ne_zero_of_forall hγj k
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    dsimp only [acpBivarTerm, ordinaryHypergeometricCoefficient]
    rw [ascPochhammer_add_eq_comm (γ + 1) k j, ascPochhammer_eval_one_eq_factorial]
    field_simp [hγ1_j, hjf, hγjk, hkf]
  have heuler := Real.ordinaryHypergeometric_euler_transform (γ - x + (j : ℝ)) 1 hγj hta
  rw [show (γ + 1 + (j : ℝ)) - (γ - x + (j : ℝ)) - 1 = x by ring,
    show (γ + 1 + (j : ℝ)) - (γ - x + (j : ℝ)) = x + 1 by ring,
    show (γ + 1 + (j : ℝ)) - 1 = γ + (j : ℝ) by ring,
    ordinaryHypergeometric_symm (x + 1) (γ + (j : ℝ))] at heuler
  simp_rw [hcol, tsum_mul_left,
    (hasSum_ordinaryHypergeometric (γ - x + (j : ℝ)) 1 (γ + 1 + (j : ℝ))
      (Real.norm_eq_abs (t / a) ▸ hta)).tsum_eq, heuler]
  ring

end GenFunHelpers

/-- Generating function for the associated Charlier polynomials in terms of Humbert's confluent
hypergeometric function $\Phi_1$: for $|t| < |a|$ and $\gamma + 1 + k \ne 0$ ($\forall k \in
\mathbb{N}$),
$\sum_{n=0}^\infty \frac{t^n}{(\gamma + 1)_n} \mathscr{C}_n(x; a, \gamma) =
e^t (1 - t / a)^x \Phi_1[\gamma, x + 1; \gamma + 1; t / a, -t]$. -/
theorem hasSum_assocCharlierPoly_genFun {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < |a|) :
    HasSum (fun n : ℕ ↦
      t ^ n / (ascPochhammer ℝ n).eval (γ + 1) * (assocCharlierPoly ℝ a γ n).eval x)
      (Real.exp t * (1 - t / a) ^ x * humbertPhi1 γ (x + 1) (γ + 1) (t / a) (-t)) := by
  have ha_pos : 0 < |a| := (abs_nonneg t).trans_lt ht
  have ha : a ≠ 0 := abs_pos.mp ha_pos
  have hta : |t / a| < 1 := by rw [abs_div]; exact (div_lt_one ha_pos).mpr ht
  have hdiag := hasSum_triple_diag (acpTripleTerm a γ x t) (summable_norm_acpTripleTerm x hγ ht)
  have hn_eq : (fun n : ℕ ↦
      t ^ n / (ascPochhammer ℝ n).eval (γ + 1) * (assocCharlierPoly ℝ a γ n).eval x) =
      fun n : ℕ ↦ ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), acpTripleTerm a γ x t j k n := by
    ext n; dsimp only [acpTripleTerm]
    rw [eval_assocCharlierPoly_eq_doubleSum ℝ γ x n ha, mul_sum]
    exact sum_congr rfl fun k _ ↦ by rw [← mul_assoc, mul_sum]
  have hlim_eq : (∑' m : ℕ, ∑' k : ℕ, ∑' j : ℕ, acpTripleTerm a γ x t j k (m + k + j)) =
      Real.exp t * (1 - t / a) ^ x * humbertPhi1 γ (x + 1) (γ + 1) (t / a) (-t) := by
    simp_rw [acpTripleTerm_eq_mul_acpBivarTerm x t hγ, tsum_mul_left]
    rw [tsum_mul_right, (hasSum_exp_real t).tsum_eq,
      tsum_comm_norm (summable_norm_acpBivarTerm x ht),
      humbertPhi1_eq_tsum_ordinaryHypergeometric γ (x + 1) hγ hta (-t), mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ tsum_acpBivarTerm_col x hγ ht j
  rwa [hn_eq, ← hlim_eq]

/-- `tsum` form of the associated Charlier generating function for $|t| < |a|$. -/
theorem tsum_assocCharlierPoly_genFun {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < |a|) :
    (∑' n : ℕ, t ^ n / (ascPochhammer ℝ n).eval (γ + 1) *
      (assocCharlierPoly ℝ a γ n).eval x) =
      Real.exp t * (1 - t / a) ^ x * humbertPhi1 γ (x + 1) (γ + 1) (t / a) (-t) :=
  (hasSum_assocCharlierPoly_genFun x hγ ht).tsum_eq

/-- Generating function for the classical Charlier polynomials $C_n(x; a)$ on $|t| < |a|$:
$\sum_{n=0}^\infty \frac{t^n}{n!} C_n(x; a) = e^t (1 - t / a)^x$. -/
theorem hasSum_charlierPoly_genFun {a : ℝ} (x : ℝ) {t : ℝ} (ht : |t| < |a|) :
    HasSum (fun n : ℕ ↦ t ^ n / (n ! : ℝ) * (Polynomial.charlierPoly ℝ a n).eval x)
      (Real.exp t * (1 - t / a) ^ x) := by
  have ha : a ≠ 0 := abs_pos.mp ((abs_nonneg t).trans_lt ht)
  have h0 := hasSum_assocCharlierPoly_genFun (γ := 0) x
    (fun k ↦ by positivity) ht
  rw [humbertPhi1_zero_first, mul_one] at h0
  refine h0.congr_fun fun n ↦ ?_
  rw [zero_add, ascPochhammer_eval_one_eq_factorial, assocCharlierPoly_zero_eq_charlierPoly ℝ n ha]

/-- `tsum` form of the classical Charlier generating function on $|t| < |a|$. -/
theorem tsum_charlierPoly_genFun {a : ℝ} (x : ℝ) {t : ℝ} (ht : |t| < |a|) :
    (∑' n : ℕ, t ^ n / (n ! : ℝ) * (Polynomial.charlierPoly ℝ a n).eval x) =
      Real.exp t * (1 - t / a) ^ x :=
  (hasSum_charlierPoly_genFun x ht).tsum_eq

/-! ### Section 3.4: Differential Equations and Integral Representations
(`\eqref{equ-diff-ACP}` & `\eqref{int_repr_GF_ACP}`) -/

/-- The associated Charlier generating function
$\mathscr{G}_\gamma(x, t) = \sum_{n=0}^\infty \frac{t^n}{(\gamma + 1)_n}
\mathscr{C}_n(x; a, \gamma)$. -/
noncomputable def assocCharlierGenFun (a γ x t : ℝ) : ℝ :=
  ∑' n : ℕ, t ^ n / (ascPochhammer ℝ n).eval (γ + 1) * (assocCharlierPoly ℝ a γ n).eval x

/-- Definitional unfolding of `assocCharlierGenFun`. -/
theorem assocCharlierGenFun_def (a γ x t : ℝ) :
    assocCharlierGenFun a γ x t =
      ∑' n : ℕ, t ^ n / (ascPochhammer ℝ n).eval (γ + 1) *
        (assocCharlierPoly ℝ a γ n).eval x := by rfl

/-- Evaluation at $t = 0$: $\mathscr{G}_\gamma(x, 0) = 1$. -/
@[simp, grind =]
theorem assocCharlierGenFun_zero_right (a γ x : ℝ) : assocCharlierGenFun a γ x 0 = 1 := by
  rw [assocCharlierGenFun_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- The auxiliary Humbert factor
$\mathscr{H}_\gamma(x, t) = \Phi_1[\gamma, x + 1; \gamma + 1; t / a, -t]$. -/
noncomputable def assocCharlierAuxFun (a γ x t : ℝ) : ℝ :=
  humbertPhi1 γ (x + 1) (γ + 1) (t / a) (-t)

/-- Definitional unfolding of `assocCharlierAuxFun`. -/
theorem assocCharlierAuxFun_def (a γ x t : ℝ) :
    assocCharlierAuxFun a γ x t = humbertPhi1 γ (x + 1) (γ + 1) (t / a) (-t) := by rfl

/-- Evaluation at $t = 0$: $\mathscr{H}_\gamma(x, 0) = 1$. -/
@[simp, grind =]
theorem assocCharlierAuxFun_zero_right (a γ x : ℝ) : assocCharlierAuxFun a γ x 0 = 1 := by
  simp [assocCharlierAuxFun_def]

/-- Evaluation at $\gamma = 0$: $\mathscr{H}_0(x, t) = 1$. -/
@[simp, grind =]
theorem assocCharlierAuxFun_zero_gamma (a x t : ℝ) : assocCharlierAuxFun a 0 x t = 1 := by
  simp [assocCharlierAuxFun_def]

/-- Factorization $\mathscr{G}_\gamma(x, t) = e^t (1 - t / a)^x \mathscr{H}_\gamma(x, t)$ on
$|t| < |a|$. -/
theorem assocCharlierGenFun_eq_mul_auxFun {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < |a|) :
    assocCharlierGenFun a γ x t =
      Real.exp t * (1 - t / a) ^ x * assocCharlierAuxFun a γ x t := by
  rw [assocCharlierGenFun_def, assocCharlierAuxFun_def, tsum_assocCharlierPoly_genFun x hγ ht]

/-- Euler integral representation of the auxiliary factor $\mathscr{H}_\gamma(x, t)$ for
$\gamma > 0$ and $|t| < |a|$. -/
theorem assocCharlierAuxFun_eq_integral {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : 0 < γ) (ht : |t| < |a|) :
    assocCharlierAuxFun a γ x t =
      γ * ∫ u in (0 : ℝ)..1,
        u ^ (γ - 1) * Real.exp (-u * t) * (1 - u * t / a) ^ (-x - 1) := by
  have ha_pos : 0 < |a| := (abs_nonneg t).trans_lt ht
  have hta : |t / a| < 1 := by rw [abs_div]; exact (div_lt_one ha_pos).mpr ht
  rw [assocCharlierAuxFun_def, humbertPhi1_add_one_eq_integral (x + 1) hγ hta (-t)]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with u _
  rw [show -(x + 1) = -x - 1 by ring, show (t / a) * u = u * t / a by ring,
    show (-t) * u = -u * t by ring]
  ring

/-- Euler integral representation of the associated Charlier generating function
$\mathscr{G}_\gamma(x, t)$ for $\gamma > 0$ and $|t| < |a|$. -/
theorem assocCharlierGenFun_eq_integral {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : 0 < γ) (ht : |t| < |a|) :
    assocCharlierGenFun a γ x t =
      γ * Real.exp t * (1 - t / a) ^ x *
        ∫ u in (0 : ℝ)..1,
          u ^ (γ - 1) * Real.exp (-t * u) * (1 - t * u / a) ^ (-x - 1) := by
  have hγ1 : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0 := fun k ↦ by positivity
  rw [assocCharlierGenFun_eq_mul_auxFun x hγ1 ht, assocCharlierAuxFun_eq_integral x hγ ht]
  have hint : (∫ u in (0 : ℝ)..1,
      u ^ (γ - 1) * Real.exp (-u * t) * (1 - u * t / a) ^ (-x - 1)) =
      ∫ u in (0 : ℝ)..1,
        u ^ (γ - 1) * Real.exp (-t * u) * (1 - t * u / a) ^ (-x - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u _
    rw [show -u * t = -t * u by ring, show u * t = t * u by ring]
  rw [hint]; ring

section CharlierODE

private lemma add_gamma_mul_poch_ratio {γ : ℝ} (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (k : ℕ) :
    ((k : ℝ) + γ) * ((ascPochhammer ℝ k).eval γ / (ascPochhammer ℝ k).eval (γ + 1)) = γ := by
  cases k with
  | zero => simp
  | succ r =>
    have hpr := ascPochhammer_ne_zero_of_forall hγ r
    rw [Hypergeometric.ascPochhammer_eval_succ_left r γ, ascPochhammer_succ_eval r (γ + 1)]
    push_cast; field_simp [hpr, hγ r]; ring

private lemma hasDerivAt_assocCharlierAuxFun {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < |a|) :
    ∃ d : ℕ → ℝ,
      HasSum (fun k : ℕ ↦ d k * t ^ k) (assocCharlierAuxFun a γ x t) ∧
      HasDerivAt (assocCharlierAuxFun a γ x) (∑' k : ℕ, (k : ℝ) * d k * t ^ (k - 1)) t ∧
      HasSum (fun k : ℕ ↦ (k : ℝ) * d k * t ^ k) (t * deriv (assocCharlierAuxFun a γ x) t) ∧
      HasSum (fun k : ℕ ↦ ((k : ℝ) + γ) * d k * t ^ k)
        (γ * Real.exp (-t) * (1 - t / a) ^ (-x - 1)) := by
  have ha_pos : 0 < |a| := (abs_nonneg t).trans_lt ht
  let c : ℕ → ℝ := fun k ↦ ∑ m ∈ range (k + 1),
    ((ascPochhammer ℝ m).eval (x + 1) / (m ! : ℝ) * a⁻¹ ^ m) *
      ((-1 : ℝ) ^ (k - m) / ((k - m)! : ℝ))
  let d : ℕ → ℝ := fun k ↦
    (ascPochhammer ℝ k).eval γ / (ascPochhammer ℝ k).eval (γ + 1) * c k
  have hc_hasSum : ∀ w : ℝ, |w| < |a| →
      HasSum (fun k : ℕ ↦ c k * w ^ k) (Real.exp (-w) * (1 - w / a) ^ (-x - 1)) := by
    intro w hw
    have hwa : |w / a| < 1 := by rw [abs_div]; exact (div_lt_one ha_pos).mpr hw
    let u₁ : ℕ → ℝ := fun m ↦ (ascPochhammer ℝ m).eval (x + 1) / (m ! : ℝ) * (w / a) ^ m
    let u₂ : ℕ → ℝ := fun n ↦ (-w) ^ n / (n ! : ℝ)
    have hu₁ : HasSum u₁ ((1 - w / a) ^ (-x - 1)) := by
      simpa only [u₁, show -(x + 1) = -x - 1 by ring] using
        hasSum_one_sub_rpow_neg_real (x + 1) hwa
    have hcauchy := hasSum_sum_range_mul_of_summable_norm
      (summable_norm_binom_mul_real (x + 1) hwa) (summable_norm_exp_real (-w))
    change HasSum (fun k ↦ ∑ m ∈ range (k + 1), u₁ m * u₂ (k - m)) _ at hcauchy
    rw [hu₁.tsum_eq, (hasSum_exp_real (-w)).tsum_eq, mul_comm] at hcauchy
    refine hcauchy.congr_fun fun k ↦ ?_
    dsimp only [c, u₁, u₂]; rw [sum_mul]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hpow : w ^ k = w ^ m * w ^ (k - m) := by rw [← pow_add, Nat.add_sub_of_le hmk]
    rw [hpow, div_eq_mul_inv w a, mul_pow, neg_eq_neg_one_mul w, mul_pow]; ring
  have hd_hasSum : ∀ w : ℝ, |w| < |a| →
      HasSum (fun k : ℕ ↦ d k * w ^ k) (assocCharlierAuxFun a γ x w) := by
    intro w hw
    have hwa : |w / a| < 1 := by rw [abs_div]; exact (div_lt_one ha_pos).mpr hw
    have hp := summable_norm_humbertPhi1Coeff γ (x + 1) (γ + 1) hwa (-w)
    have hdiag := hasSum_cauchy_diag
      (fun m n ↦ humbertPhi1Coeff γ (x + 1) (γ + 1) (w / a) (-w) m n) hp
    rw [← tsum_comm_norm hp, ← humbertPhi1_eq_tsum_tsum γ (x + 1) (γ + 1) hwa (-w),
      ← assocCharlierAuxFun_def] at hdiag
    refine hdiag.congr_fun fun k ↦ ?_
    dsimp only [d, c]; rw [mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hpow : w ^ k = w ^ m * w ^ (k - m) := by rw [← pow_add, Nat.add_sub_of_le hmk]
    rw [humbertPhi1Coeff_def, Nat.add_sub_of_le hmk, hpow, div_eq_mul_inv w a, mul_pow,
      neg_eq_neg_one_mul w, mul_pow]; ring
  have hrel : ∀ k : ℕ, ((k : ℝ) + γ) * d k = γ * c k := fun k ↦ by
    dsimp only [d]; rw [← mul_assoc, add_gamma_mul_poch_ratio hγ k]
  have hkd : ∀ k : ℕ, (k : ℝ) * d k = γ * c k - γ * d k := fun k ↦ by linear_combination hrel k
  set R : ℝ := (|t| + |a|) / 2 with hR_def
  set R₁ : ℝ := (R + |a|) / 2 with hR₁_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hRa : R < |a| := by rw [hR_def]; linarith
  have hR₁0 : 0 < R₁ := by rw [hR₁_def]; positivity
  have hRR₁ : |R| < R₁ := by rw [abs_of_pos hR0, hR₁_def]; linarith
  have hR₁a : |R₁| < |a| := by rw [abs_of_pos hR₁0, hR₁_def]; linarith
  have htR : t ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hR_def]; linarith
  have hcR_norm := summable_norm_pow_of_summable_larger hR₁0 hRR₁ (hc_hasSum R₁ hR₁a).summable
  have hdR_norm := summable_norm_pow_of_summable_larger hR₁0 hRR₁ (hd_hasSum R₁ hR₁a).summable
  let g : ℕ → ℝ → ℝ := fun k w ↦ d k * w ^ k
  let g' : ℕ → ℝ → ℝ := fun k w ↦ (k : ℝ) * d k * w ^ (k - 1)
  let u : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | n + 1 => R⁻¹ * |γ| * (‖c (n + 1) * R ^ (n + 1)‖ + ‖d (n + 1) * R ^ (n + 1)‖)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (hcR_norm.comp_injective (add_left_injective 1) |>.add
      (hdR_norm.comp_injective (add_left_injective 1))).mul_left (R⁻¹ * |γ|)
  have hg_deriv : ∀ k w, w ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g k) (g' k w) w :=
    fun k w _ ↦ ((hasDerivAt_pow k w).const_mul (d k)).congr_deriv (by dsimp only [g']; ring)
  have hg_bound : ∀ k w, w ∈ Metric.ball (0 : ℝ) R → ‖g' k w‖ ≤ u k := by
    intro k w hw
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
    cases k with
    | zero => simp [g', u]
    | succ n =>
      dsimp only [g', u]
      rw [Nat.add_sub_cancel, Nat.cast_succ, ← Nat.cast_succ, hkd (n + 1), Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
      generalize d (n + 1) = dn; generalize c (n + 1) = cn
      have hsub : |γ * cn - γ * dn| ≤ |γ| * (|cn| + |dn|) := by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg γ)
      have hRn_eq : |γ| * (|cn| + |dn|) * R ^ n =
          R⁻¹ * |γ| * (|cn * R ^ (n + 1)| + |dn * R ^ (n + 1)|) := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_pos hR0, pow_succ, mul_add]; field_simp [hR0.ne']
      rw [← hRn_eq]
      exact mul_le_mul hsub (pow_le_pow_left₀ (abs_nonneg w) hw.le n)
        (pow_nonneg (abs_nonneg w) n) (by positivity)
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) R) (y₀ := 0)
    hu Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hR0) (hd_hasSum 0 (by simpa using ha_pos)).summable htR
  have hev : (fun w : ℝ ↦ ∑' k, g k w) =ᶠ[𝓝 t] assocCharlierAuxFun a γ x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds htR] with w hw
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
    exact (hd_hasSum w (hw.trans hRa)).tsum_eq
  have hderiv_aux : HasDerivAt (assocCharlierAuxFun a γ x) (∑' k : ℕ, g' k t) t :=
    htsum_deriv.congr_of_eventuallyEq hev.symm
  have hmul_t : HasSum (fun k : ℕ ↦ (k : ℝ) * d k * t ^ k)
      (t * deriv (assocCharlierAuxFun a γ x) t) := by
    rw [hderiv_aux.deriv]
    refine (((Summable.of_norm_bounded hu fun k ↦ hg_bound k t htR).hasSum).mul_left
      t).congr_fun fun k ↦ ?_
    cases k with
    | zero => simp [g']
    | succ n => dsimp only [g']; rw [Nat.add_sub_cancel, pow_succ]; ring
  have hadd_γ : HasSum (fun k : ℕ ↦ ((k : ℝ) + γ) * d k * t ^ k)
      (γ * Real.exp (-t) * (1 - t / a) ^ (-x - 1)) := by
    have h1 : HasSum (fun k : ℕ ↦ ((k : ℝ) + γ) * d k * t ^ k)
        (γ * (Real.exp (-t) * (1 - t / a) ^ (-x - 1))) :=
      ((hc_hasSum t ht).mul_left γ).congr_fun fun k ↦ by rw [hrel k]; ring
    rwa [mul_assoc]
  exact ⟨d, hd_hasSum t ht, hderiv_aux, hmul_t, hadd_γ⟩

private lemma assocCharlierGenFun_eventuallyEq {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < |a|) :
    (fun w : ℝ ↦ Real.exp w * (1 - w / a) ^ x * assocCharlierAuxFun a γ x w) =ᶠ[𝓝 t]
      assocCharlierGenFun a γ x := by
  have hmem : Metric.ball (0 : ℝ) |a| ∈ 𝓝 t :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  filter_upwards [hmem] with w hw
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
  exact (assocCharlierGenFun_eq_mul_auxFun x hγ hw).symm

end CharlierODE

/-- Differentiability of the auxiliary factor $t \mapsto \mathscr{H}_\gamma(x, t)$ on
$|t| < |a|$. -/
theorem differentiableAt_assocCharlierAuxFun {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < |a|) :
    DifferentiableAt ℝ (assocCharlierAuxFun a γ x) t := by
  obtain ⟨_, _, hderiv, _, _⟩ := hasDerivAt_assocCharlierAuxFun x hγ ht
  exact hderiv.differentiableAt

/-- First-order linear differential equation for $\mathscr{H}_\gamma(x, t)$ on $|t| < |a|$:
$t \partial_t \mathscr{H}_\gamma(x, t) + \gamma \mathscr{H}_\gamma(x, t) =
\gamma e^{-t} (1 - t / a)^{-x - 1}$. -/
theorem assocCharlierAuxFun_ode {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < |a|) :
    t * deriv (assocCharlierAuxFun a γ x) t + γ * assocCharlierAuxFun a γ x t =
      γ * Real.exp (-t) * (1 - t / a) ^ (-x - 1) := by
  obtain ⟨d, hd_sum, _, hmul_t, hadd_γ⟩ := hasDerivAt_assocCharlierAuxFun x hγ ht
  have hlhs : HasSum (fun k : ℕ ↦ ((k : ℝ) + γ) * d k * t ^ k)
      (t * deriv (assocCharlierAuxFun a γ x) t + γ * assocCharlierAuxFun a γ x t) :=
    (hmul_t.add (hd_sum.mul_left γ)).congr_fun fun k ↦ by ring
  exact hlhs.unique hadd_γ

/-- Differentiability of the generating function $t \mapsto \mathscr{G}_\gamma(x, t)$ on
$|t| < |a|$. -/
theorem differentiableAt_assocCharlierGenFun {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < |a|) :
    DifferentiableAt ℝ (assocCharlierGenFun a γ x) t := by
  have ha_pos : 0 < |a| := (abs_nonneg t).trans_lt ht
  have hta : |t / a| < 1 := by rw [abs_div]; exact (div_lt_one ha_pos).mpr ht
  have h1ta : 0 < 1 - t / a := by linarith [(abs_lt.mp hta).2]
  have hd_pow : DifferentiableAt ℝ (fun w : ℝ ↦ (1 - w / a) ^ x) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_id t).div_const a)).rpow_const (Or.inl h1ta.ne')).differentiableAt
  exact ((Real.differentiable_exp.differentiableAt.mul hd_pow).mul
    (differentiableAt_assocCharlierAuxFun x hγ ht)).congr_of_eventuallyEq
    (assocCharlierGenFun_eventuallyEq x hγ ht).symm

/-- First-order linear differential equation for the associated Charlier generating function
$\mathscr{G}_\gamma(x, t)$ on $|t| < |a|$:
$t (a - t) \partial_t \mathscr{G}_\gamma(x, t) + (t^2 + (x - a - \gamma) t + a \gamma)
\mathscr{G}_\gamma(x, t) = a \gamma$. -/
theorem assocCharlierGenFun_ode {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0) (ht : |t| < |a|) :
    t * (a - t) * deriv (assocCharlierGenFun a γ x) t +
      (t ^ 2 + (x - a - γ) * t + a * γ) * assocCharlierGenFun a γ x t = a * γ := by
  have ha_pos : 0 < |a| := (abs_nonneg t).trans_lt ht
  have ha : a ≠ 0 := abs_pos.mp ha_pos
  have hta : |t / a| < 1 := by rw [abs_div]; exact (div_lt_one ha_pos).mpr ht
  have h1ta : 0 < 1 - t / a := by linarith [(abs_lt.mp hta).2]
  have hd_pow : HasDerivAt (fun w : ℝ ↦ (1 - w / a) ^ x)
      ((0 - 1 / a) * x * (1 - t / a) ^ (x - 1)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const a)).rpow_const
      (Or.inl h1ta.ne')
  have hd_aux : HasDerivAt (assocCharlierAuxFun a γ x)
      (deriv (assocCharlierAuxFun a γ x) t) t :=
    (differentiableAt_assocCharlierAuxFun x hγ ht).hasDerivAt
  have hd_G := ((((Real.hasDerivAt_exp t).mul hd_pow).mul hd_aux).congr_of_eventuallyEq
    (assocCharlierGenFun_eventuallyEq x hγ ht).symm).deriv
  have hpow_step : (a - t) * ((0 - 1 / a) * x * (1 - t / a) ^ (x - 1)) =
      -x * (1 - t / a) ^ x := by
    have hat : a - t = a * (1 - t / a) := by field_simp [ha]
    have hrp : (1 - t / a) * (1 - t / a) ^ (x - 1) = (1 - t / a) ^ x := by
      calc (1 - t / a) * (1 - t / a) ^ (x - 1)
          = (1 - t / a) ^ (1 : ℝ) * (1 - t / a) ^ (x - 1) := by rw [Real.rpow_one]
        _ = (1 - t / a) ^ ((1 : ℝ) + (x - 1)) := (Real.rpow_add h1ta 1 (x - 1)).symm
        _ = (1 - t / a) ^ x := by congr 1; ring
    calc (a - t) * ((0 - 1 / a) * x * (1 - t / a) ^ (x - 1))
        = (a * (0 - 1 / a) * x) * ((1 - t / a) * (1 - t / a) ^ (x - 1)) := by rw [hat]; ring
      _ = -x * (1 - t / a) ^ x := by rw [hrp]; field_simp [ha]; ring
  have hrp_cancel : (a - t) * ((1 - t / a) ^ x * (1 - t / a) ^ (-x - 1)) = a := by
    have hat : a - t = a * (1 - t / a) := by field_simp [ha]
    rw [← Real.rpow_add h1ta, show x + (-x - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one, hat,
      mul_assoc, mul_inv_cancel₀ h1ta.ne', mul_one]
  have hexp_cancel : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hH_ode := assocCharlierAuxFun_ode x hγ ht
  rw [hd_G, assocCharlierGenFun_eq_mul_auxFun x hγ ht]
  calc t * (a - t) *
        ((Real.exp t * (1 - t / a) ^ x +
            Real.exp t * ((0 - 1 / a) * x * (1 - t / a) ^ (x - 1))) *
            assocCharlierAuxFun a γ x t +
          Real.exp t * (1 - t / a) ^ x * deriv (assocCharlierAuxFun a γ x) t) +
        (t ^ 2 + (x - a - γ) * t + a * γ) *
          (Real.exp t * (1 - t / a) ^ x * assocCharlierAuxFun a γ x t)
      = t * Real.exp t * ((a - t) * ((0 - 1 / a) * x * (1 - t / a) ^ (x - 1))) *
          assocCharlierAuxFun a γ x t +
        (a - t) * Real.exp t * (1 - t / a) ^ x *
          (t * deriv (assocCharlierAuxFun a γ x) t + γ * assocCharlierAuxFun a γ x t) +
        (t * (a - t) + (t ^ 2 + (x - a - γ) * t + a * γ) - γ * (a - t)) *
          (Real.exp t * (1 - t / a) ^ x * assocCharlierAuxFun a γ x t) := by ring
    _ = γ * (Real.exp t * Real.exp (-t)) *
          ((a - t) * ((1 - t / a) ^ x * (1 - t / a) ^ (-x - 1))) := by
          rw [hpow_step, hH_ode]; ring
    _ = a * γ := by rw [hexp_cancel, hrp_cancel]; ring

/-! ### Section 3.5: Weighted Charlier Generating Function and Bilinear Convolution
(Corollary 3.1, `\eqref{gener_2_CP}`) -/

private lemma gamma_div_add_eq_poch_ratio {γ : ℝ} (hγ : ∀ n : ℕ, γ + (n : ℝ) ≠ 0) (n : ℕ) :
    γ / (γ + (n : ℝ)) = (ascPochhammer ℝ n).eval γ / (ascPochhammer ℝ n).eval (γ + 1) := by
  have hγ1 : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    have heq : γ + 1 + (k : ℝ) = γ + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq]; exact hγ (k + 1)
  have hrel := add_gamma_mul_poch_ratio hγ1 n; rw [add_comm] at hrel
  exact (div_eq_iff (hγ n)).mpr (by linear_combination -hrel)

/-- Weighted generating function for the classical Charlier polynomials $C_n(x; a)$ on
$|t| < |a|$: when $\gamma + n \ne 0$ for all $n \in \mathbb{N}$,
$\sum_{n=0}^\infty \frac{\gamma}{\gamma + n} C_n(x; a) \frac{t^n}{n!} =
\Phi_1[\gamma, -x; \gamma + 1; t / a, t]$. -/
theorem hasSum_weighted_charlierPoly {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ n : ℕ, γ + (n : ℝ) ≠ 0) (ht : |t| < |a|) :
    HasSum (fun n : ℕ ↦
      γ / (γ + (n : ℝ)) * (Polynomial.charlierPoly ℝ a n).eval x * (t ^ n / (n ! : ℝ)))
      (humbertPhi1 γ (-x) (γ + 1) (t / a) t) := by
  have ha_pos : 0 < |a| := (abs_nonneg t).trans_lt ht
  have hta : |t / a| < 1 := by rw [abs_div]; exact (div_lt_one ha_pos).mpr ht
  have hp := summable_norm_humbertPhi1Coeff γ (-x) (γ + 1) hta t
  have hdiag := hasSum_cauchy_diag
    (fun k m ↦ humbertPhi1Coeff γ (-x) (γ + 1) (t / a) t k m) hp
  rw [← tsum_comm_norm hp, ← humbertPhi1_eq_tsum_tsum γ (-x) (γ + 1) hta t] at hdiag
  refine hdiag.congr_fun fun n ↦ ?_
  rw [gamma_div_add_eq_poch_ratio hγ n, Polynomial.eval_charlierPoly, mul_sum, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hch : (n.choose k : ℝ) * (k ! : ℝ) * (((n - k)! : ℝ)) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hchn : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : (((n - k)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hγ1_n : (ascPochhammer ℝ n).eval (γ + 1) ≠ 0 :=
    ascPochhammer_ne_zero_of_forall
      (fun r ↦ by
        have heq : γ + 1 + (r : ℝ) = γ + ((r + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [heq]; exact hγ (r + 1)) n
  have hpow : t ^ n = t ^ k * t ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [humbertPhi1Coeff_def, Nat.add_sub_of_le hkn, div_eq_mul_inv t a, mul_pow, hpow, ← hch]
  field_simp [hkf, hnkf, hnf, hγ1_n, hchn]

/-- `tsum` form of the weighted Charlier generating function on $|t| < |a|$. -/
theorem tsum_weighted_charlierPoly {a γ : ℝ} (x : ℝ) {t : ℝ}
    (hγ : ∀ n : ℕ, γ + (n : ℝ) ≠ 0) (ht : |t| < |a|) :
    (∑' n : ℕ,
      γ / (γ + (n : ℝ)) * (Polynomial.charlierPoly ℝ a n).eval x * (t ^ n / (n ! : ℝ))) =
      humbertPhi1 γ (-x) (γ + 1) (t / a) t :=
  (hasSum_weighted_charlierPoly x hγ ht).tsum_eq

/-- Bilinear convolution representation of the associated Charlier polynomials in terms of
classical Charlier polynomials under $\gamma + k \ne 0$ ($\forall k \in \mathbb{N}$) and
$a \ne 0$:
$\frac{n! \, \mathscr{C}_n(x; a, \gamma)}{(\gamma + 1)_n} =
\sum_{k=0}^n \binom{n}{k} \frac{\gamma (-1)^k}{\gamma + k} C_{n - k}(x; a) C_k(-x - 1; -a)$. -/
theorem eval_assocCharlierPoly_eq_sum_charlierPoly_mul_of_ne_zero {a γ : ℝ} (x : ℝ) (n : ℕ)
    (ha : a ≠ 0) (hγ : ∀ k : ℕ, γ + (k : ℝ) ≠ 0) :
    (n ! : ℝ) * (assocCharlierPoly ℝ a γ n).eval x / (ascPochhammer ℝ n).eval (γ + 1) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (γ * (-1 : ℝ) ^ k / (γ + (k : ℝ))) *
        (Polynomial.charlierPoly ℝ a (n - k)).eval x *
        (Polynomial.charlierPoly ℝ (-a) k).eval (-x - 1) := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hγ1 : ∀ k : ℕ, γ + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    have heq : γ + 1 + (k : ℝ) = γ + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq]; exact hγ (k + 1)
  let c₁ : ℕ → ℝ := fun m ↦
    (assocCharlierPoly ℝ a γ m).eval x / (ascPochhammer ℝ m).eval (γ + 1)
  let c₂ : ℕ → ℝ := fun m ↦ (m ! : ℝ)⁻¹ *
    ∑ k ∈ range (m + 1), (m.choose k : ℝ) * (γ * (-1 : ℝ) ^ k / (γ + (k : ℝ))) *
      (Polynomial.charlierPoly ℝ a (m - k)).eval x *
      (Polynomial.charlierPoly ℝ (-a) k).eval (-x - 1)
  let f : ℝ → ℝ := fun z ↦
    Real.exp z * (1 - z / a) ^ x * humbertPhi1 γ (x + 1) (γ + 1) (z / a) (-z)
  have h₁ : ∀ z : ℝ, |z| < |a| → HasSum (fun m : ℕ ↦ c₁ m * z ^ m) (f z) := fun z hz ↦
    (hasSum_assocCharlierPoly_genFun x hγ1 hz).congr_fun fun m ↦ by dsimp only [c₁]; ring
  have h₂ : ∀ z : ℝ, |z| < |a| → HasSum (fun m : ℕ ↦ c₂ m * z ^ m) (f z) := by
    intro z hz
    let R : ℝ := (|z| + |a|) / 2
    have hR0 : 0 < R := by dsimp only [R]; positivity
    have hRa : R < |a| := by dsimp only [R]; linarith
    have hzR : |z| < R := by dsimp only [R]; linarith
    let q₁ : ℕ → ℝ := fun m ↦ (Polynomial.charlierPoly ℝ a m).eval x / (m ! : ℝ)
    let q₂ : ℕ → ℝ := fun k ↦
      γ * (-1 : ℝ) ^ k / (γ + (k : ℝ)) *
        (Polynomial.charlierPoly ℝ (-a) k).eval (-x - 1) / (k ! : ℝ)
    let p₁ : ℕ → ℝ := fun m ↦ q₁ m * z ^ m
    let p₂ : ℕ → ℝ := fun k ↦ q₂ k * z ^ k
    have hp₁_sum : HasSum p₁ (Real.exp z * (1 - z / a) ^ x) :=
      (hasSum_charlierPoly_genFun x hz).congr_fun fun m ↦ by dsimp only [p₁, q₁]; ring
    have hp₂_sum : HasSum p₂ (humbertPhi1 γ (x + 1) (γ + 1) (z / a) (-z)) := by
      have hw := hasSum_weighted_charlierPoly (a := -a) (-x - 1) (t := -z) hγ (by simpa using hz)
      rw [show -(-x - 1) = x + 1 by ring, neg_div_neg_eq] at hw
      exact hw.congr_fun fun k ↦ by dsimp only [p₂, q₂]; rw [neg_eq_neg_one_mul z, mul_pow]; ring
    have hp₁_norm : Summable (fun m : ℕ ↦ ‖p₁ m‖) :=
      summable_norm_pow_of_summable_larger hR0 hzR
        ((hasSum_charlierPoly_genFun (a := a) x (t := R)
          (by rw [abs_of_pos hR0]; exact hRa)).summable.congr
          fun m ↦ by dsimp only [q₁]; ring)
    have hp₂_norm : Summable (fun k : ℕ ↦ ‖p₂ k‖) :=
      summable_norm_pow_of_summable_larger hR0 hzR
        ((hasSum_weighted_charlierPoly (a := -a) (-x - 1) (t := -R) hγ
            (by rw [abs_neg, abs_neg, abs_of_pos hR0]; exact hRa)).summable.congr
          fun k ↦ by dsimp only [q₂]; rw [neg_eq_neg_one_mul R, mul_pow]; ring)
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hp₂_norm hp₁_norm
    change HasSum (fun m ↦ ∑ k ∈ range (m + 1), p₂ k * p₁ (m - k)) _ at hcauchy
    rw [hp₂_sum.tsum_eq, hp₁_sum.tsum_eq, mul_comm] at hcauchy
    refine hcauchy.congr_fun fun m ↦ ?_
    dsimp only [c₂, p₁, p₂, q₁, q₂]; rw [mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch : (m.choose k : ℝ) * (k ! : ℝ) * (((m - k)! : ℝ)) = (m ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hchn : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hmkf : (((m - k)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hpow : z ^ m = z ^ k * z ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [hpow, ← hch]
    field_simp [hkf, hmkf, hmf, hchn, hγ k]
  have heq := eq_of_hasSum_pow_nhds_zero ha_pos h₁ h₂ n
  dsimp only [c₁, c₂] at heq
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [mul_div_assoc, heq, mul_inv_cancel_left₀ hnf]

/-- Bilinear convolution representation of $\mathscr{C}_n(x; a, \gamma)$ for $\gamma > 0$ and
$a \ne 0$:
$\frac{n! \, \mathscr{C}_n(x; a, \gamma)}{(\gamma + 1)_n} =
\sum_{k=0}^n \binom{n}{k} \frac{\gamma (-1)^k}{\gamma + k} C_{n - k}(x; a) C_k(-x - 1; -a)$. -/
theorem eval_assocCharlierPoly_eq_sum_charlierPoly_mul {a γ : ℝ} (x : ℝ) (n : ℕ)
    (ha : a ≠ 0) (hγ : 0 < γ) :
    (n ! : ℝ) * (assocCharlierPoly ℝ a γ n).eval x / (ascPochhammer ℝ n).eval (γ + 1) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (γ * (-1 : ℝ) ^ k / (γ + (k : ℝ))) *
        (Polynomial.charlierPoly ℝ a (n - k)).eval x *
        (Polynomial.charlierPoly ℝ (-a) k).eval (-x - 1) :=
  eval_assocCharlierPoly_eq_sum_charlierPoly_mul_of_ne_zero x n ha fun k ↦ by positivity

end Papers.arxiv_2306_05371
