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

public import Papers.arxiv_2306_05371.AssociatedKrawtchoukRep
public import Papers.arxiv_2306_05371.BivariateHypergeom

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.Analytic.Binomial

/-!
# Appell `F₁` Generating Function for Associated Krawtchouk Polynomials

This module formalizes under standard Lean axioms the Appell $F_1$ generating function for the
associated Krawtchouk polynomials $\mathscr{K}_n(x; p, N, \gamma)$ (Theorem 5.1) together with a
counterexample demonstrating the necessity of the domain condition $|t| < 1$.

## Main declarations

* `Papers.«arxiv-2306.05371».hasSum_assocKrawtchoukPoly_genFun_natCast`,
  `Papers.«arxiv-2306.05371».tsum_assocKrawtchoukPoly_genFun_natCast`: Appell $F_1$ generating
  function at discrete grid points $x = j \in \mathbb{N}$ under $|t| < 1$, $|t(p - 1)/p| < 1$,
  and $|t/(p(t - 1))| < 1$.
* `Papers.«arxiv-2306.05371».hasSum_assocKrawtchoukPoly_genFun_of_abs_lt`,
  `Papers.«arxiv-2306.05371».tsum_assocKrawtchoukPoly_genFun_of_abs_lt`,
  `Papers.«arxiv-2306.05371».hasSum_assocKrawtchoukPoly_genFun_of_nonneg`: Appell $F_1$ generating
  function for arbitrary $x \in \mathbb{R}$.
* `Papers.«arxiv-2306.05371».not_summable_assocKrawtchoukPoly_genFun_counterexample`: counterexample
  in the global Favard positivity regime showing divergence when $|t| \ge 1$ despite both Appell
  arguments having modulus less than $1$.

## Source correspondence

Source file: `main.tex` (`arXiv:2306.05371v1`), Section 5:
* Theorem 5.1, `\eqref{gen_AKP}` (lines 573–579): Appell $F_1$ generating function.

## Formalization notes

* **Theorem 5.1 (`\eqref{gen_AKP}`, lines 573–579, `arXiv:2306.05371v1`)**: The domain condition
  $\max\{|t(p - 1)/p|, |t/(p(t - 1))|\} < 1$ omits $|t| < 1$, which does not follow when $p > 1$ or
  $p < -1$. At $p = 3$, $N = -2$, $\gamma = 1$, $x = 1$, and $t = -5/4$, both Appell arguments have
  modulus at most $5/6 < 1$ while $\sum_n t^n \mathscr{K}_n(1; 3, -2, 1)$ diverges
  (`not_summable_assocKrawtchoukPoly_genFun_counterexample`).
-/

public section

namespace Papers.arxiv_2306_05371

open Filter Finset Polynomial
open scoped Nat Topology

/-! ### 2. Appell `F₁` Generating Function and Domain Counterexample -/

section GeneratingFunction

private lemma ascPochhammer_ne_zero_of_forall {σ : ℝ} (hσ : ∀ k : ℕ, σ + (k : ℝ) ≠ 0) (m : ℕ) :
    (ascPochhammer ℝ m).eval σ ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩; exact hσ k (by linear_combination hkc)

private lemma abs_ascPochhammer_le_of_le (a : ℝ) {A : ℝ} (hA : |a| + 1 ≤ A) (k : ℕ) :
    |(ascPochhammer ℝ k).eval a| ≤ (ascPochhammer ℝ k).eval A := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    exact mul_le_mul ih
      (by linarith [abs_add_le a (m : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)])
      (abs_nonneg _) (ascPochhammer_pos m A (by linarith [abs_nonneg a])).le

private lemma hasSum_one_sub_rpow_neg_of_abs_lt_one (b : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * r ^ n) ((1 - r) ^ (-b)) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := b) hr
  rw [Real.rpow_neg (by linarith [(abs_lt.mp hr).2]), ← one_div]
  refine h.congr_fun fun n ↦ ?_
  have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer b n
  rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at hmc
  rw [show (ascPochhammer ℝ n).eval b / (n ! : ℝ) = Ring.multichoose b n by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), ← hmc, mul_comm]]

private lemma ascPochhammer_add_one_div_factorial (l r : ℕ) :
    (ascPochhammer ℝ r).eval ((l : ℝ) + 1) / (r ! : ℝ) = ((r + l).choose l : ℝ) := by
  have h1 := ascPochhammer_add_eq (1 : ℝ) l r
  rw [ascPochhammer_eval_one, ascPochhammer_eval_one, add_comm (1 : ℝ)] at h1
  have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left l r)
  rw [Nat.add_sub_cancel] at hnat
  have hch : ((r + l).choose l : ℝ) * (l ! : ℝ) * (r ! : ℝ) = ((l + r)! : ℝ) := by
    rw [Nat.add_comm l r]; exact_mod_cast hnat
  rw [div_eq_iff (Nat.cast_ne_zero.mpr r.factorial_ne_zero)]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr l.factorial_ne_zero)
    (by linear_combination h1.symm.trans hch.symm)

private lemma hasSum_choose_add_mul_pow (l : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun r : ℕ ↦ ((r + l).choose l : ℝ) * z ^ r) (((1 - z) ^ (l + 1))⁻¹) := by
  have h := hasSum_one_sub_rpow_neg_of_abs_lt_one ((l : ℝ) + 1) hz
  have hpow : (1 - z) ^ (-((l : ℝ) + 1)) = ((1 - z) ^ (l + 1))⁻¹ := by
    rw [Real.rpow_neg (by linarith [(abs_lt.mp hz).2]),
      show (l : ℝ) + 1 = ((l + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [hpow] at h
  exact h.congr_fun fun r ↦ by rw [ascPochhammer_add_one_div_factorial]

private lemma hasSum_cauchy_and_norm_le {f g : ℕ → ℝ} {S T : ℝ}
    (hf : HasSum f S) (hg : HasSum g T)
    (hf_norm : Summable (fun m ↦ ‖f m‖)) (hg_norm : Summable (fun r ↦ ‖g r‖)) :
    HasSum (fun s : ℕ ↦ ∑ m ∈ range (s + 1), f m * g (s - m)) (S * T) ∧
    Summable (fun s : ℕ ↦ ‖∑ m ∈ range (s + 1), f m * g (s - m)‖) ∧
    (∑' s : ℕ, ‖∑ m ∈ range (s + 1), f m * g (s - m)‖) ≤
      (∑' m : ℕ, ‖f m‖) * (∑' r : ℕ, ‖g r‖) := by
  have hprod : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 * g p.2‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun m ↦ (hg_norm.mul_left ‖f m‖).congr fun r ↦ (norm_mul _ _).symm, ?_⟩
    refine (hf_norm.mul_right (∑' r, ‖g r‖)).congr fun m ↦ ?_
    rw [← tsum_mul_left]; exact tsum_congr fun r ↦ (norm_mul _ _).symm
  let antiEquiv : (Σ s : ℕ, Fin (s + 1)) ≃ ℕ × ℕ :=
    { toFun := fun x ↦ (x.2.1, x.1 - x.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      left_inv := fun ⟨s, ⟨m, hm⟩⟩ ↦ by
        have h : m + (s - m) = s := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm)
        exact Sigma.ext h ((Fin.heq_ext_iff (congrArg Nat.succ h)).mpr rfl)
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  have hsig : Summable (fun x : Σ s : ℕ, Fin (s + 1) ↦ ‖f x.2.1 * g (x.1 - x.2.1)‖) :=
    (Equiv.summable_iff antiEquiv).mpr hprod
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)] at hsig
  have hle : ∀ s : ℕ, ‖∑ m ∈ range (s + 1), f m * g (s - m)‖ ≤
      ∑ i : Fin (s + 1), ‖f i.1 * g (s - i.1)‖ := fun s ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ ‖f m * g (s - m)‖) (s + 1)]; exact norm_sum_le _ _
  have hmaj_sum : Summable (fun s : ℕ ↦ ∑ i : Fin (s + 1), ‖f i.1 * g (s - i.1)‖) :=
    hsig.2.congr fun s ↦ tsum_fintype _
  have hnorm_s := hmaj_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  have hsum_s := hnorm_s.of_norm
  refine ⟨?_, hnorm_s, (Summable.tsum_le_tsum hle hnorm_s hmaj_sum).trans ?_⟩
  · rw [hsum_s.hasSum_iff, ← tsum_cauchy_diag (fun m r ↦ f m * g r) hprod]
    simp_rw [tsum_mul_right, tsum_mul_left, hf.tsum_eq, hg.tsum_eq]
  · refine le_of_eq ?_
    have hmaj_eq : (∑' s : ℕ, ∑ i : Fin (s + 1), ‖f i.1 * g (s - i.1)‖) =
        ∑' s : ℕ, ∑ m ∈ range (s + 1), ‖f m‖ * ‖g (s - m)‖ :=
      tsum_congr fun s ↦ (Fin.sum_univ_eq_sum_range (fun m ↦ ‖f m * g (s - m)‖) (s + 1)).trans
        (sum_congr rfl fun m _ ↦ norm_mul _ _)
    rw [hmaj_eq, ← tsum_cauchy_diag (fun m r ↦ ‖f m‖ * ‖g r‖)
      (hprod.congr fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), norm_mul])]
    simp_rw [tsum_mul_right, tsum_mul_left]

private lemma real_neg_pow (a : ℝ) (n : ℕ) : (-a) ^ n = (-1 : ℝ) ^ n * a ^ n := by
  rw [show -a = (-1 : ℝ) * a by ring, mul_pow]

private noncomputable def akpTermKJ (p N γ t x : ℝ) (k j n : ℕ) : ℝ :=
  t ^ n * (((p - 1) / p) ^ n / (ascPochhammer ℝ n).eval (γ - N)) *
    (p - 1)⁻¹ ^ k * ampTerm ℝ (N - x) (-N) γ n k j

private noncomputable def akpRowKJ (p N γ t x : ℝ) (j k : ℕ) : ℝ :=
  let u : ℝ := t * (p - 1) / p
  let x₁ : ℝ := u / (u - 1)
  let y₁ : ℝ := t / (p * (1 - u))
  (((ascPochhammer ℝ j).eval (γ - N - 1) * (ascPochhammer ℝ j).eval γ) /
      ((ascPochhammer ℝ j).eval (γ - N) * (j ! : ℝ)) * x₁ ^ j) *
    (ordinaryHypergeometricCoefficient (γ - N + x + (j : ℝ)) 1 (γ - N + (j : ℝ)) k * y₁ ^ k)

private lemma hasSum_akpTermKJ {p N γ t : ℝ} (x : ℝ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hN : ∀ k : ℕ, γ - N + (k : ℝ) ≠ 0)
    (hu_half : |t * (p - 1) / p| < 1 / 2) (k j : ℕ) :
    let u : ℝ := t * (p - 1) / p
    let B : ℝ := |γ - N + x| + |γ - N - 1| + 2
    let G : ℝ := |γ + 1| + 1
    let x₀ : ℝ := |u| / (1 - |u|)
    let y₀ : ℝ := |t / p| / (1 - |u|)
    HasSum (fun n : ℕ ↦ akpTermKJ p N γ t x k j n) ((1 - u) ^ (-γ - 1) * akpRowKJ p N γ t x j k) ∧
    Summable (fun n : ℕ ↦ ‖akpTermKJ p N γ t x k j n‖) ∧
    (∑' n : ℕ, ‖akpTermKJ p N γ t x k j n‖) ≤
      (1 - |u|) ^ (-G) * ‖appellF1Coeff B 1 γ (γ - N) y₀ x₀ k j‖ := by
  intro u B G x₀ y₀
  have hp_sub : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hu1 : |u| < 1 := by dsimp [u]; linarith
  have h1u_pos : 0 < 1 - u := by linarith [(abs_lt.mp hu1).2]
  have hu_sub : u - 1 ≠ 0 := by linarith
  have h1au_pos : 0 < 1 - |u| := by linarith
  let x₁ : ℝ := u / (u - 1)
  let y₁ : ℝ := t / (p * (1 - u))
  let cKJ : ℝ :=
    ((ascPochhammer ℝ k).eval (γ - N + x + (j : ℝ)) *
        (ascPochhammer ℝ j).eval (γ - N - 1) * (ascPochhammer ℝ j).eval γ) /
      ((ascPochhammer ℝ (k + j)).eval (γ - N) * (j ! : ℝ)) * (t / p) ^ k * (-u) ^ j
  have hterm_shift : ∀ r : ℕ, akpTermKJ p N γ t x k j (r + (k + j)) =
      ((ascPochhammer ℝ r).eval (γ + 1 + (k : ℝ) + (j : ℝ)) / (r ! : ℝ) * u ^ r) * cKJ := by
    intro r; dsimp only [akpTermKJ, cKJ, u]
    rw [ampTerm_of_le ℝ (N - x) (-N) γ (by omega), show r + (k + j) - k - j = r by omega,
      show γ - (N - x) + (j : ℝ) = γ - N + x + (j : ℝ) by ring, show γ + -N = γ - N by ring,
      show r + (k + j) = (k + j) + r by omega, ascPochhammer_add_eq (γ - N) (k + j) r, Nat.cast_add,
      show γ - N + ((k : ℝ) + (j : ℝ)) = γ - N + (k : ℝ) + (j : ℝ) by ring]
    have hN_kj := ascPochhammer_ne_zero_of_forall hN (k + j)
    have hN_r := ascPochhammer_ne_zero_of_forall (σ := γ - N + (k : ℝ) + (j : ℝ))
      (fun m ↦ by simpa [add_assoc, ← Nat.cast_add] using hN (k + j + m)) r
    have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [real_neg_pow (t * (p - 1) / p) j]
    simp only [div_pow, inv_pow]
    field_simp [hp0, hp_sub, hN_kj, hN_r, hrf, hjf]
    simp only [pow_add, mul_pow]; ring
  have hinit : ∀ f : ℕ → ℝ, (∀ n < k + j, f n = 0) → ∑ n ∈ range (k + j), f n = 0 :=
    fun f hf ↦ sum_eq_zero fun n hn ↦ hf n (mem_range.mp hn)
  have hzero_lt : ∀ n < k + j, akpTermKJ p N γ t x k j n = 0 := fun n hn ↦ by
    simp [akpTermKJ, ampTerm_of_gt ℝ (N - x) (-N) γ hn]
  have hr_hasSum : HasSum (fun n : ℕ ↦ akpTermKJ p N γ t x k j n)
      ((1 - u) ^ (-(γ + 1 + (k : ℝ) + (j : ℝ))) * cKJ) := by
    rw [← hasSum_nat_add_iff' (k + j), hinit _ hzero_lt, sub_zero]
    exact ((hasSum_one_sub_rpow_neg_of_abs_lt_one _ hu1).mul_right cKJ).congr_fun hterm_shift
  have hr_val : (1 - u) ^ (-(γ + 1 + (k : ℝ) + (j : ℝ))) * cKJ =
      (1 - u) ^ (-γ - 1) * akpRowKJ p N γ t x j k := by
    rw [show -(γ + 1 + (k : ℝ) + (j : ℝ)) = (-γ - 1) + (-(k : ℝ) + -(j : ℝ)) by ring,
      Real.rpow_add h1u_pos (-γ - 1), Real.rpow_add h1u_pos (-(k : ℝ)),
      Real.rpow_neg h1u_pos.le (k : ℝ), Real.rpow_neg h1u_pos.le (j : ℝ),
      Real.rpow_natCast, Real.rpow_natCast]
    dsimp only [cKJ, akpRowKJ, ordinaryHypergeometricCoefficient]
    rw [ascPochhammer_add_eq_comm (γ - N) k j, ascPochhammer_eval_one]
    have hx₁_p : ((1 - u) ^ j)⁻¹ * (-u) ^ j = x₁ ^ j := by
      dsimp [x₁]; rw [← inv_pow, ← mul_pow]; congr 1
      field_simp [h1u_pos.ne', hu_sub]; ring
    have hy₁_p : ((1 - u) ^ k)⁻¹ * (t / p) ^ k = y₁ ^ k := by
      dsimp [y₁]; rw [← inv_pow, ← mul_pow]; congr 1; field_simp [hp0, h1u_pos.ne']
    have hNj := ascPochhammer_ne_zero_of_forall hN j
    have hNjk := ascPochhammer_ne_zero_of_forall (σ := γ - N + (j : ℝ))
      (fun m ↦ by simpa [add_assoc, ← Nat.cast_add] using hN (j + m)) k
    rw [← hx₁_p, ← hy₁_p]
    field_simp [hNj, hNjk, (Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k ! : ℝ) ≠ 0),
      (Nat.cast_ne_zero.mpr j.factorial_ne_zero : (j ! : ℝ) ≠ 0)]
  rw [hr_val] at hr_hasSum
  have hr_abs := hasSum_one_sub_rpow_neg_of_abs_lt_one (G + (k : ℝ) + (j : ℝ))
    (r := |u|) (by rwa [abs_abs])
  let K_maj : ℝ := ((ascPochhammer ℝ (k + j)).eval B * |(ascPochhammer ℝ j).eval γ|) /
    (|(ascPochhammer ℝ (k + j)).eval (γ - N)| * (j ! : ℝ)) * |t / p| ^ k * |u| ^ j
  have hmaj_n : HasSum (fun n : ℕ ↦ if k + j ≤ n then
      ((ascPochhammer ℝ (n - (k + j))).eval (G + (k : ℝ) + (j : ℝ)) /
        (((n - (k + j))! : ℝ)) * |u| ^ (n - (k + j))) * K_maj else 0)
      ((1 - |u|) ^ (-(G + (k : ℝ) + (j : ℝ))) * K_maj) := by
    rw [← hasSum_nat_add_iff' (k + j), hinit _ fun n hn ↦ by simp [not_le.mpr hn], sub_zero]
    exact (hr_abs.mul_right K_maj).congr_fun fun r ↦ by simp [Nat.le_add_left (k + j) r]
  have hle_n : ∀ n : ℕ, ‖akpTermKJ p N γ t x k j n‖ ≤ if k + j ≤ n then
      ((ascPochhammer ℝ (n - (k + j))).eval (G + (k : ℝ) + (j : ℝ)) /
        (((n - (k + j))! : ℝ)) * |u| ^ (n - (k + j))) * K_maj else 0 := by
    intro n
    by_cases hle : k + j ≤ n
    · rw [ite_eq_left hle]
      obtain ⟨r, rfl⟩ : ∃ r, n = r + (k + j) := ⟨n - (k + j), by omega⟩
      rw [Nat.add_sub_cancel, hterm_shift r, Real.norm_eq_abs, abs_mul]
      have hrf : (0 : ℝ) < r ! := Nat.cast_pos.mpr r.factorial_pos
      have hjf : (0 : ℝ) < j ! := Nat.cast_pos.mpr j.factorial_pos
      have hr_b := abs_ascPochhammer_le_of_le (γ + 1 + (k : ℝ) + (j : ℝ)) (A := G + k + j) (by
        dsimp [G]; have htri := abs_add_le (γ + 1) ((k : ℝ) + (j : ℝ))
        rw [← add_assoc, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + (j : ℝ))] at htri
        linarith) r
      have hk_b := abs_ascPochhammer_le_of_le (γ - N + x + (j : ℝ)) (A := B + j) (by
        dsimp [B]; have htri := abs_add_le (γ - N + x) (j : ℝ)
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] at htri
        linarith [abs_nonneg (γ - N - 1)]) k
      have hj_b := abs_ascPochhammer_le_of_le (γ - N - 1) (A := B)
        (by dsimp [B]; linarith [abs_nonneg (γ - N + x)]) j
      have hB_prod : |(ascPochhammer ℝ k).eval (γ - N + x + (j : ℝ))| *
          |(ascPochhammer ℝ j).eval (γ - N - 1)| ≤ (ascPochhammer ℝ (k + j)).eval B := by
        rw [ascPochhammer_add_eq_comm B k j, mul_comm ((ascPochhammer ℝ j).eval B)]
        exact mul_le_mul hk_b hj_b (abs_nonneg _) (ascPochhammer_pos k (B + j) (by positivity)).le
      dsimp only [cKJ, K_maj]
      simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hrf, abs_of_pos hjf]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr_b hrf.le)
          (pow_nonneg (abs_nonneg u) r))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB_prod (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) hjf.le))
            (pow_nonneg (by positivity) k))
          (pow_nonneg (abs_nonneg u) j))
        (by positivity)
        (mul_nonneg (div_nonneg (ascPochhammer_pos r _ (by positivity)).le hrf.le)
          (pow_nonneg (abs_nonneg u) r))
    · simp [hzero_lt n (not_le.mp hle), hle]
  have hnorm_sum := hmaj_n.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_n
  refine ⟨hr_hasSum, hnorm_sum, (Summable.tsum_le_tsum hle_n hnorm_sum hmaj_n.summable).trans ?_⟩
  rw [hmaj_n.tsum_eq, show -(G + (k : ℝ) + (j : ℝ)) = -G + (-(k : ℝ) + -(j : ℝ)) by ring,
    Real.rpow_add h1au_pos (-G), Real.rpow_add h1au_pos (-(k : ℝ)),
    Real.rpow_neg h1au_pos.le (k : ℝ), Real.rpow_neg h1au_pos.le (j : ℝ),
    Real.rpow_natCast, Real.rpow_natCast, Real.norm_eq_abs, appellF1Coeff_def,
    ascPochhammer_eval_one]
  refine le_of_eq ?_
  have hB_pos : 0 < (ascPochhammer ℝ (k + j)).eval B :=
    ascPochhammer_pos (k + j) B (by dsimp [B]; positivity)
  have hkf : (0 : ℝ) < k ! := Nat.cast_pos.mpr k.factorial_pos
  have hjf : (0 : ℝ) < j ! := Nat.cast_pos.mpr j.factorial_pos
  dsimp only [K_maj, x₀, y₀]
  simp only [abs_mul, abs_div, abs_pow, abs_abs, abs_of_pos hB_pos, abs_of_pos hkf,
    abs_of_pos hjf, abs_of_pos h1au_pos, div_pow]
  field_simp [hkf.ne', hjf.ne', h1au_pos.ne']

private lemma hasSum_assocKrawtchoukPoly_genFun_small {p N γ t : ℝ} (x : ℝ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hN : ∀ k : ℕ, γ - N + (k : ℝ) ≠ 0)
    (ht : |t| < 1) (hu_half : |t * (p - 1) / p| < 1 / 2)
    (htp : |t / p| + |t * (p - 1) / p| < 1) (hv : |t / (p * (t - 1))| < 1) :
    HasSum (fun n : ℕ ↦ t ^ n * (assocKrawtchoukPoly ℝ p N γ n).eval x)
      ((1 - t)⁻¹ * appellF1 1 γ (-x) (γ - N) (t * (p - 1) / p) (t / (p * (t - 1)))) := by
  let u : ℝ := t * (p - 1) / p
  let v : ℝ := t / (p * (t - 1))
  have hu_half' : |u| < 1 / 2 := hu_half
  have htp' : |t / p| + |u| < 1 := htp
  have hu1 : |u| < 1 := by linarith
  have h1u_pos : 0 < 1 - u := by linarith [(abs_lt.mp hu1).2]
  have hu_sub : u - 1 ≠ 0 := by linarith
  have h1au_pos : 0 < 1 - |u| := by linarith
  let x₁ : ℝ := u / (u - 1)
  let y₁ : ℝ := t / (p * (1 - u))
  have hx₁ : |x₁| < 1 := by
    rw [show x₁ = -u / (1 - u) by dsimp [x₁]; field_simp [h1u_pos.ne', hu_sub]; ring,
      abs_div, abs_neg, abs_of_pos h1u_pos, div_lt_one h1u_pos]
    linarith [le_abs_self u]
  have hy₁ : |y₁| < 1 := by
    rw [show y₁ = (t / p) / (1 - u) from (div_div t p (1 - u)).symm,
      abs_div, abs_of_pos h1u_pos, div_lt_one h1u_pos]
    linarith [le_abs_self u]
  let x₀ : ℝ := |u| / (1 - |u|)
  let y₀ : ℝ := |t / p| / (1 - |u|)
  have hx₀ : |x₀| < 1 := by
    rw [abs_of_nonneg (div_nonneg (abs_nonneg u) h1au_pos.le), div_lt_one h1au_pos]; linarith
  have hy₀ : |y₀| < 1 := by
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) h1au_pos.le), div_lt_one h1au_pos]; linarith
  let B : ℝ := |γ - N + x| + |γ - N - 1| + 2
  let G : ℝ := |γ + 1| + 1
  have hprod_norm : Summable (fun w : (ℕ × ℕ) × ℕ ↦ ‖akpTermKJ p N γ t x w.1.1 w.1.2 w.2‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun ⟨k, j⟩ ↦ (hasSum_akpTermKJ x hp0 hp1 hN hu_half k j).2.1,
      ((summable_norm_appellF1Coeff B 1 γ (γ - N) hy₀ hx₀).mul_left
        ((1 - |u|) ^ (-G))).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        fun ⟨k, j⟩ ↦ (hasSum_akpTermKJ x hp0 hp1 hN hu_half k j).2.2⟩
  have hprod : Summable (fun w : (ℕ × ℕ) × ℕ ↦ akpTermKJ p N γ t x w.1.1 w.1.2 w.2) :=
    hprod_norm.of_norm
  have hprod_comm : Summable (fun w : ℕ × (ℕ × ℕ) ↦ akpTermKJ p N γ t x w.2.1 w.2.2 w.1) :=
    (Equiv.summable_iff (Equiv.prodComm ℕ (ℕ × ℕ))).mpr hprod
  have hn_fiber : ∀ n : ℕ, HasSum (fun q : ℕ × ℕ ↦ akpTermKJ p N γ t x q.1 q.2 n)
      (t ^ n * (assocKrawtchoukPoly ℝ p N γ n).eval x) := fun n ↦ by
    let S : Finset (ℕ × ℕ) := (range (n + 1)).biUnion fun k ↦
      (range (n - k + 1)).map ⟨Prod.mk k, Prod.mk_right_injective k⟩
    have hfin : ∑ q ∈ S, akpTermKJ p N γ t x q.1 q.2 n =
        t ^ n * (assocKrawtchoukPoly ℝ p N γ n).eval x := by
      rw [sum_biUnion, eval_assocKrawtchoukPoly_eq_doubleSum ℝ x hp0 hp1
        (ascPochhammer_ne_zero_of_forall hN n), ← mul_assoc, mul_sum]
      · refine sum_congr rfl fun k _ ↦ ?_
        simp only [sum_map, Function.Embedding.coeFn_mk, mul_sum]
        exact sum_congr rfl fun j _ ↦ by dsimp [akpTermKJ]; ring
      · intro k₁ _ k₂ _ hne s hs₁ hs₂ q hq
        obtain ⟨_, _, hq₁⟩ := mem_map.mp (hs₁ hq)
        obtain ⟨_, _, hq₂⟩ := mem_map.mp (hs₂ hq)
        exact (hne (congrArg Prod.fst (hq₁.trans hq₂.symm))).elim
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun ⟨k, j⟩ hnot ↦ by
      have hgt : n < k + j := by
        by_contra hle; push Not at hle; apply hnot
        exact mem_biUnion.mpr ⟨k, mem_range.mpr (by omega),
          mem_map.mpr ⟨j, mem_range.mpr (by omega), rfl⟩⟩
      simp [akpTermKJ, ampTerm_of_gt ℝ (N - x) (-N) γ hgt]
  have hsum_lhs := hprod_comm.hasSum.prod_fiberwise hn_fiber
  have hsum_kj : HasSum (fun q : ℕ × ℕ ↦ (1 - u) ^ (-γ - 1) * akpRowKJ p N γ t x q.2 q.1)
      (∑' w : (ℕ × ℕ) × ℕ, akpTermKJ p N γ t x w.1.1 w.1.2 w.2) :=
    hprod.hasSum.prod_fiberwise fun ⟨k, j⟩ ↦ (hasSum_akpTermKJ x hp0 hp1 hN hu_half k j).1
  have htot_eq : (∑' w : ℕ × (ℕ × ℕ), akpTermKJ p N γ t x w.2.1 w.2.2 w.1) =
      ∑' j : ℕ, ∑' k : ℕ, (1 - u) ^ (-γ - 1) * akpRowKJ p N γ t x j k := by
    have hswap_kj : Summable (fun q : ℕ × ℕ ↦ (1 - u) ^ (-γ - 1) * akpRowKJ p N γ t x q.1 q.2) :=
      (Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr hsum_kj.summable
    calc (∑' w : ℕ × (ℕ × ℕ), akpTermKJ p N γ t x w.2.1 w.2.2 w.1)
        = ∑' w : (ℕ × ℕ) × ℕ, akpTermKJ p N γ t x w.1.1 w.1.2 w.2 :=
            Equiv.tsum_eq (Equiv.prodComm ℕ (ℕ × ℕ))
              (fun w : (ℕ × ℕ) × ℕ ↦ akpTermKJ p N γ t x w.1.1 w.1.2 w.2)
      _ = ∑' q : ℕ × ℕ, (1 - u) ^ (-γ - 1) * akpRowKJ p N γ t x q.2 q.1 := hsum_kj.tsum_eq.symm
      _ = ∑' q : ℕ × ℕ, (1 - u) ^ (-γ - 1) * akpRowKJ p N γ t x q.1 q.2 := by
            simpa [Equiv.prodComm_apply] using
              (Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)
                (fun q : ℕ × ℕ ↦ (1 - u) ^ (-γ - 1) * akpRowKJ p N γ t x q.1 q.2))
      _ = ∑' j : ℕ, ∑' k : ℕ, (1 - u) ^ (-γ - 1) * akpRowKJ p N γ t x j k :=
            hswap_kj.tsum_prod' fun j ↦ hswap_kj.comp_injective (Prod.mk_right_injective j)
  suffices hrhs_val : (∑' j : ℕ, ∑' k : ℕ, (1 - u) ^ (-γ - 1) * akpRowKJ p N γ t x j k) =
      (1 - t)⁻¹ * appellF1 1 γ (-x) (γ - N) u v by
    rwa [htot_eq, hrhs_val] at hsum_lhs
  have hsum_k_step : ∀ j : ℕ,
      (∑' k : ℕ, (1 - u) ^ (-γ - 1) * akpRowKJ p N γ t x j k) =
      (1 - u) ^ (-γ - 1) *
        (((ascPochhammer ℝ j).eval (γ - N - 1) * (ascPochhammer ℝ j).eval γ) /
          ((ascPochhammer ℝ j).eval (γ - N) * (j ! : ℝ)) * x₁ ^ j) *
        ((1 - y₁) ^ (-x - 1) *
          ordinaryHypergeometric (γ - N - 1 + (j : ℝ)) (-x) (γ - N + (j : ℝ)) y₁) := by
    intro j
    have hNj_all : ∀ m : ℕ, (γ - N + (j : ℝ)) + (m : ℝ) ≠ 0 := fun m ↦ by
      simpa [add_assoc, ← Nat.cast_add] using hN (j + m)
    dsimp only [akpRowKJ]
    simp_rw [← mul_assoc ((1 - u) ^ (-γ - 1)), tsum_mul_left]
    rw [(hasSum_ordinaryHypergeometric (γ - N + x + (j : ℝ)) 1 (γ - N + (j : ℝ))
        (by rw [Real.norm_eq_abs]; exact hy₁)).tsum_eq,
      Real.ordinaryHypergeometric_euler_transform _ _ hNj_all hy₁,
      show (γ - N + (j : ℝ)) - (γ - N + x + (j : ℝ)) - 1 = -x - 1 by ring,
      show (γ - N + (j : ℝ)) - (γ - N + x + (j : ℝ)) = -x by ring,
      show (γ - N + (j : ℝ)) - 1 = γ - N - 1 + (j : ℝ) by ring,
      ordinaryHypergeometric_symm (-x) (γ - N - 1 + (j : ℝ))]
  simp_rw [hsum_k_step]
  have hx₁_div : x₁ / (x₁ - 1) = u := by dsimp [x₁]; field_simp [hu_sub]; ring
  have hy₁_div : y₁ / (y₁ - 1) = v := by
    have htp_sub : t * p - p ≠ 0 := by
      rw [show t * p - p = (t - 1) * p by ring]
      exact mul_ne_zero (by linarith [(abs_lt.mp ht).2]) hp0
    dsimp [y₁, v]; field_simp [hp0, h1u_pos.ne', show t - 1 ≠ 0 by linarith [(abs_lt.mp ht).2]]
    dsimp [u]; field_simp [hp0]
    exact mul_right_cancel₀ htp_sub
      (by linear_combination (t ^ 2 * p - t * p) * mul_inv_cancel₀ htp_sub)
  have hpic := appellF1_picard_transform (γ - N - 1) γ (-x) hN hx₁ hy₁
    (hx₁_div.symm ▸ hu1) (hy₁_div.symm ▸ hv)
  rw [hx₁_div, hy₁_div, show (γ - N) - (γ - N - 1) = 1 by ring, neg_neg] at hpic
  have hrow_match : (∑' j : ℕ, (1 - u) ^ (-γ - 1) *
      (((ascPochhammer ℝ j).eval (γ - N - 1) * (ascPochhammer ℝ j).eval γ) /
        ((ascPochhammer ℝ j).eval (γ - N) * (j ! : ℝ)) * x₁ ^ j) *
      ((1 - y₁) ^ (-x - 1) *
        ordinaryHypergeometric (γ - N - 1 + (j : ℝ)) (-x) (γ - N + (j : ℝ)) y₁)) =
      (1 - u) ^ (-γ - 1) * (1 - y₁) ^ (-x - 1) *
        appellF1 (γ - N - 1) γ (-x) (γ - N) x₁ y₁ := by
    rw [appellF1_eq_tsum_ordinaryHypergeometric (γ - N - 1) γ (-x) hN hx₁ hy₁, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by ring
  rw [hrow_match, hpic]
  have h1x₁ : 1 - x₁ = (1 - u)⁻¹ := by dsimp [x₁]; field_simp [hu_sub, h1u_pos.ne']; ring
  have h1y₁_pos : 0 < 1 - y₁ := by linarith [(abs_lt.mp hy₁).2]
  have h1x₁_rpow : (1 - x₁) ^ (-γ) = (1 - u) ^ γ := by
    rw [h1x₁, Real.inv_rpow h1u_pos.le, ← Real.rpow_neg h1u_pos.le, neg_neg]
  have hpref_u : (1 - u) ^ (-γ - 1) * (1 - u) ^ γ = (1 - u)⁻¹ := by
    rw [← Real.rpow_add h1u_pos, show (-γ - 1) + γ = -1 by ring, Real.rpow_neg_one]
  have hpref_y : (1 - y₁) ^ (-x - 1) * (1 - y₁) ^ x = (1 - y₁)⁻¹ := by
    rw [← Real.rpow_add h1y₁_pos, show (-x - 1) + x = -1 by ring, Real.rpow_neg_one]
  have hprod_inv : (1 - u)⁻¹ * (1 - y₁)⁻¹ = (1 - t)⁻¹ := by
    rw [← mul_inv]; congr 1; dsimp [y₁]; field_simp [hp0, h1u_pos.ne']
    dsimp [u]; field_simp [hp0]; ring
  calc (1 - u) ^ (-γ - 1) * (1 - y₁) ^ (-x - 1) *
          ((1 - x₁) ^ (-γ) * (1 - y₁) ^ x * appellF1 1 γ (-x) (γ - N) u v)
      = ((1 - u) ^ (-γ - 1) * (1 - x₁) ^ (-γ)) * ((1 - y₁) ^ (-x - 1) * (1 - y₁) ^ x) *
          appellF1 1 γ (-x) (γ - N) u v := by ring
    _ = (1 - t)⁻¹ * appellF1 1 γ (-x) (γ - N) u v := by
          rw [h1x₁_rpow, hpref_u, hpref_y, hprod_inv]

private noncomputable def akpRowTerm (p N γ x : ℝ) (l n : ℕ) : ℝ :=
  if l ≤ n then
    ((ascPochhammer ℝ l).eval (-x) * (-p⁻¹) ^ l / (ascPochhammer ℝ l).eval (γ - N)) *
      ∑ m ∈ range (n - l + 1),
        ((n - m).choose l : ℝ) *
          (((ascPochhammer ℝ m).eval (1 + (l : ℝ)) * (ascPochhammer ℝ m).eval γ) /
            ((ascPochhammer ℝ m).eval (γ - N + (l : ℝ)) * (m ! : ℝ)) * ((p - 1) / p) ^ m)
  else 0

private noncomputable def akpGenCoeff (p N γ x : ℝ) (n : ℕ) : ℝ :=
  ∑ l ∈ range (n + 1), akpRowTerm p N γ x l n

private lemma hasSum_akpRowTerm {p N γ t : ℝ} (x : ℝ) (l : ℕ)
    (hp0 : p ≠ 0) (hN : ∀ k : ℕ, γ - N + (k : ℝ) ≠ 0)
    (ht : |t| < 1) (hu : |t * (p - 1) / p| < 1) :
    HasSum (fun n : ℕ ↦ t ^ n * akpRowTerm p N γ x l n)
      ((1 - t)⁻¹ *
        ((((ascPochhammer ℝ l).eval 1 * (ascPochhammer ℝ l).eval (-x)) /
            ((ascPochhammer ℝ l).eval (γ - N) * (l ! : ℝ))) *
          ordinaryHypergeometric (1 + (l : ℝ)) γ (γ - N + (l : ℝ)) (t * (p - 1) / p) *
          (t / (p * (t - 1))) ^ l)) ∧
    Summable (fun n : ℕ ↦ ‖t ^ n * akpRowTerm p N γ x l n‖) ∧
    (∑' n : ℕ, ‖t ^ n * akpRowTerm p N γ x l n‖) ≤
      (1 - |t|)⁻¹ *
        ∑' m : ℕ, ‖appellF1Coeff 1 γ (-x) (γ - N) |t * (p - 1) / p|
          (|t| / (|p| * (1 - |t|))) m l‖ := by
  let u : ℝ := t * (p - 1) / p
  let v : ℝ := t / (p * (t - 1))
  let f : ℕ → ℝ := fun m ↦
    ordinaryHypergeometricCoefficient (1 + (l : ℝ)) γ (γ - N + (l : ℝ)) m * u ^ m
  let g : ℕ → ℝ := fun r ↦ ((r + l).choose l : ℝ) * t ^ r
  have hf_sum : HasSum f (ordinaryHypergeometric (1 + (l : ℝ)) γ (γ - N + (l : ℝ)) u) :=
    hasSum_ordinaryHypergeometric _ _ _ (by simpa [Real.norm_eq_abs] using hu)
  have hf_norm : Summable (fun m ↦ ‖f m‖) := by
    have hF1 := (summable_norm_appellF1Coeff (1 + (l : ℝ)) γ 0 (γ - N + (l : ℝ)) hu
      (by norm_num : |(0 : ℝ)| < 1)).comp_injective (Prod.mk_left_injective 0)
    refine hF1.congr fun m ↦ congrArg norm ?_
    dsimp only [Function.comp_def, f, ordinaryHypergeometricCoefficient]
    rw [appellF1Coeff_def]
    simp only [add_zero, ascPochhammer_zero, eval_one, mul_one, Nat.factorial_zero, Nat.cast_one,
      pow_zero]
    ring
  have hg_sum : HasSum g (((1 - t) ^ (l + 1))⁻¹) := hasSum_choose_add_mul_pow l ht
  have hg_abs : HasSum (fun r : ℕ ↦ ((r + l).choose l : ℝ) * |t| ^ r)
      (((1 - |t|) ^ (l + 1))⁻¹) :=
    hasSum_choose_add_mul_pow l (by rwa [abs_abs])
  have hg_norm : Summable (fun r ↦ ‖g r‖) :=
    hg_abs.summable.congr fun r ↦ by
      have hnn : (0 : ℝ) ≤ ((r + l).choose l : ℝ) := Nat.cast_nonneg _
      simp only [g, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]
  obtain ⟨hcauchy, hcauchy_norm, hcauchy_le⟩ :=
    hasSum_cauchy_and_norm_le hf_sum hg_sum hf_norm hg_norm
  let pref : ℝ := (ascPochhammer ℝ l).eval (-x) * (-t / p) ^ l / (ascPochhammer ℝ l).eval (γ - N)
  have hrow_eq : ∀ s : ℕ, t ^ (s + l) * akpRowTerm p N γ x l (s + l) =
      pref * ∑ m ∈ range (s + 1), f m * g (s - m) := by
    intro s
    dsimp only [akpRowTerm, pref, f, g, u, ordinaryHypergeometricCoefficient]
    rw [ite_eq_left (Nat.le_add_left l s), Nat.add_sub_cancel, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hms : m ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [show s - m + l = s + l - m by omega]
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hNlm := ascPochhammer_ne_zero_of_forall (σ := γ - N + (l : ℝ))
      (fun k ↦ by simpa [add_assoc, ← Nat.cast_add] using hN (l + k)) m
    rw [real_neg_pow (p⁻¹) l, div_pow (-t) p l, real_neg_pow t l]
    simp only [div_pow, inv_pow]
    field_simp [hp0, hmf, hNlm, ascPochhammer_ne_zero_of_forall hN l]
    rw [show s + l - m = s - m + l by omega]
    conv_lhs => rw [show s + l = m + (s - m) + l by omega]
    simp only [pow_add, mul_pow]; ring
  have hshift : HasSum (fun n : ℕ ↦ t ^ n * akpRowTerm p N γ x l n)
      ((1 - t)⁻¹ * ((((ascPochhammer ℝ l).eval 1 * (ascPochhammer ℝ l).eval (-x)) /
          ((ascPochhammer ℝ l).eval (γ - N) * (l ! : ℝ))) *
        ordinaryHypergeometric (1 + (l : ℝ)) γ (γ - N + (l : ℝ)) u * v ^ l)) := by
    have hrhs_eq : pref * (ordinaryHypergeometric (1 + (l : ℝ)) γ (γ - N + (l : ℝ)) u *
          ((1 - t) ^ (l + 1))⁻¹) =
        (1 - t)⁻¹ * ((((ascPochhammer ℝ l).eval 1 * (ascPochhammer ℝ l).eval (-x)) /
            ((ascPochhammer ℝ l).eval (γ - N) * (l ! : ℝ))) *
          ordinaryHypergeometric (1 + (l : ℝ)) γ (γ - N + (l : ℝ)) u * v ^ l) := by
      have h1t_ne : 1 - t ≠ 0 := by linarith [(abs_lt.mp ht).2]
      have hlf : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
      have hNl := ascPochhammer_ne_zero_of_forall hN l
      have hneg1 : ((-1 : ℝ) ^ l) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm l 2, pow_mul]; norm_num
      dsimp only [pref, v]
      rw [ascPochhammer_eval_one, pow_succ' (1 - t) l, mul_inv,
        show t - 1 = -(1 - t) by ring, div_pow (-t) p l, real_neg_pow t l,
        div_pow t (p * -(1 - t)) l, mul_pow p (-(1 - t)) l, real_neg_pow (1 - t) l]
      field_simp [hp0, hlf, hNl, h1t_ne]
      rw [hneg1]; ring
    rw [← hrhs_eq, ← hasSum_nat_add_iff' l,
      sum_eq_zero fun n hn ↦ by simp [akpRowTerm, not_le.mpr (mem_range.mp hn)], sub_zero]
    exact (hcauchy.mul_left pref).congr_fun hrow_eq
  have hnorm_shift : HasSum (fun n : ℕ ↦ ‖t ^ n * akpRowTerm p N γ x l n‖)
      (‖pref‖ * ∑' s : ℕ, ‖∑ m ∈ range (s + 1), f m * g (s - m)‖) := by
    rw [← hasSum_nat_add_iff' l,
      sum_eq_zero fun n hn ↦ by simp [akpRowTerm, not_le.mpr (mem_range.mp hn)], sub_zero]
    exact (hcauchy_norm.hasSum.mul_left ‖pref‖).congr_fun fun s ↦ by rw [hrow_eq s, norm_mul]
  refine ⟨hshift, hnorm_shift.summable, hnorm_shift.tsum_eq.le.trans ?_⟩
  have hg_norm_tsum : (∑' r : ℕ, ‖g r‖) = ((1 - |t|) ^ (l + 1))⁻¹ :=
    (hg_abs.congr_fun fun r ↦ by
      have hnn : (0 : ℝ) ≤ ((r + l).choose l : ℝ) := Nat.cast_nonneg _
      simp only [g, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]).tsum_eq
  refine (mul_le_mul_of_nonneg_left hcauchy_le (norm_nonneg pref)).trans ?_
  rw [hg_norm_tsum, pow_succ' (1 - |t|) l, mul_inv]
  refine le_of_eq ?_
  rw [show ‖pref‖ * ((∑' m, ‖f m‖) * ((1 - |t|)⁻¹ * ((1 - |t|) ^ l)⁻¹)) =
    (1 - |t|)⁻¹ * ∑' m, (‖pref‖ * ((1 - |t|) ^ l)⁻¹ * ‖f m‖) by rw [tsum_mul_left]; ring]
  congr 1; refine tsum_congr fun m ↦ ?_
  have h1at : 0 < 1 - |t| := by linarith
  dsimp only [pref, f, u, ordinaryHypergeometricCoefficient]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, appellF1Coeff_def,
    ascPochhammer_add_eq_comm 1 m l, ascPochhammer_add_eq_comm (γ - N) m l, ascPochhammer_eval_one]
  have hlf : (0 : ℝ) < l ! := Nat.cast_pos.mpr l.factorial_pos
  have hmf : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
  have hp_pos : 0 < |p| := abs_pos.mpr hp0
  have hNl := abs_pos.mpr (ascPochhammer_ne_zero_of_forall hN l)
  have hNlm := abs_pos.mpr (ascPochhammer_ne_zero_of_forall (σ := γ - N + (l : ℝ))
    (fun k ↦ by simpa [add_assoc, ← Nat.cast_add] using hN (l + k)) m)
  simp only [abs_mul, abs_div, abs_inv, abs_pow, abs_neg, abs_abs, abs_of_pos hlf,
    abs_of_pos hmf, abs_of_pos h1at, abs_of_pos hp_pos, div_pow, mul_pow]
  field_simp [hlf.ne', hmf.ne', h1at.ne', hp_pos.ne', hNl.ne', hNlm.ne']

private lemma hasSum_akpGenCoeff_of_abs_lt {p N γ t : ℝ} (x : ℝ)
    (hp0 : p ≠ 0) (hN : ∀ k : ℕ, γ - N + (k : ℝ) ≠ 0)
    (ht : |t| < 1) (hu : |t * (p - 1) / p| < 1) (htp : |t| / (|p| * (1 - |t|)) < 1) :
    HasSum (fun n : ℕ ↦ t ^ n * akpGenCoeff p N γ x n)
      ((1 - t)⁻¹ * appellF1 1 γ (-x) (γ - N) (t * (p - 1) / p) (t / (p * (t - 1)))) := by
  have h1at : 0 < 1 - |t| := by linarith
  have hv : |t / (p * (t - 1))| < 1 := by
    have h1t : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    rw [abs_div, abs_mul, abs_sub_comm, abs_of_pos h1t]
    exact (div_le_div_of_nonneg_left (abs_nonneg t) (mul_pos (abs_pos.mpr hp0) h1at)
      (mul_le_mul_of_nonneg_left (by linarith [le_abs_self t]) (abs_nonneg p))).trans_lt htp
  have hF_abs := summable_norm_appellF1Coeff 1 γ (-x) (γ - N)
    (x := |t * (p - 1) / p|) (y := |t| / (|p| * (1 - |t|))) (by rwa [abs_abs])
    (by rw [abs_of_nonneg (div_nonneg (abs_nonneg t) (mul_pos (abs_pos.mpr hp0) h1at).le)]
        exact htp)
  have hF_swap : Summable (fun q : ℕ × ℕ ↦ ‖appellF1Coeff 1 γ (-x) (γ - N)
      |t * (p - 1) / p| (|t| / (|p| * (1 - |t|))) q.2 q.1‖) :=
    (Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr hF_abs
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)] at hF_swap
  have hprod_norm : Summable (fun q : ℕ × ℕ ↦ ‖t ^ q.2 * akpRowTerm p N γ x q.1 q.2‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun l ↦ (hasSum_akpRowTerm x l hp0 hN ht hu).2.1,
      (hF_swap.2.mul_left (1 - |t|)⁻¹).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        fun l ↦ (hasSum_akpRowTerm x l hp0 hN ht hu).2.2⟩
  have hprod := hprod_norm.of_norm
  have hprod_comm : Summable (fun q : ℕ × ℕ ↦ t ^ q.1 * akpRowTerm p N γ x q.2 q.1) :=
    (Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr hprod
  have hsum_n : HasSum (fun n : ℕ ↦ t ^ n * akpGenCoeff p N γ x n)
      (∑' q : ℕ × ℕ, t ^ q.1 * akpRowTerm p N γ x q.2 q.1) :=
    hprod_comm.hasSum.prod_fiberwise fun n ↦ by
      dsimp only [akpGenCoeff]; rw [mul_sum]
      exact hasSum_sum_of_ne_finset_zero fun l hl ↦ by
        simp [akpRowTerm, show ¬ l ≤ n from fun hle ↦ hl (mem_range.mpr (Nat.lt_succ_of_le hle))]
  have hsum_l := hprod.hasSum.prod_fiberwise fun l ↦ (hasSum_akpRowTerm x l hp0 hN ht hu).1
  have heq_prod := Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)
    (fun q : ℕ × ℕ ↦ t ^ q.2 * akpRowTerm p N γ x q.1 q.2)
  rw [appellF1_eq_tsum_ordinaryHypergeometric_symm 1 γ (-x) hN hu hv, ← tsum_mul_left,
    hsum_l.tsum_eq, ← heq_prod]
  exact hsum_n

private lemma eq_of_hasSum_pow_nhds_zero {a b : ℕ → ℝ} {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ z : ℝ, |z| < r → HasSum (fun n : ℕ ↦ a n * z ^ n) (f z))
    (hb : ∀ z : ℝ, |z| < r → HasSum (fun n : ℕ ↦ b n * z ^ n) (f z)) (n : ℕ) :
    a n = b n := by
  have hsum_eq : ∀ M : ℕ, ∑ k ∈ range (M + 1), a k = ∑ k ∈ range (M + 1), b k := fun M ↦ by
    simpa using (taylorPartialSum_of_hasSum_nhds_zero M hr ha 1).symm.trans
      (taylorPartialSum_of_hasSum_nhds_zero M hr hb 1)
  cases n with
  | zero => simpa using hsum_eq 0
  | succ m =>
    have hm1 := hsum_eq (m + 1)
    rw [sum_range_succ _ (m + 1), sum_range_succ _ (m + 1), hsum_eq m] at hm1
    exact add_left_cancel hm1

private lemma akpGenCoeff_eq_eval_assocKrawtchoukPoly {p N γ : ℝ} (x : ℝ) (n : ℕ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hN : ∀ k : ℕ, γ - N + (k : ℝ) ≠ 0) :
    akpGenCoeff p N γ x n = (assocKrawtchoukPoly ℝ p N γ n).eval x := by
  have hp_pos : 0 < |p| := abs_pos.mpr hp0
  have hp1_pos : 0 < |p - 1| := abs_pos.mpr (sub_ne_zero.mpr hp1)
  let δ : ℝ := min (1 / 4) (min (|p| / (4 * |p - 1|)) (|p| / 4))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hbounds : ∀ z : ℝ, |z| < δ → |z| < 1 ∧ |z * (p - 1) / p| < 1 / 2 ∧
      |z / p| < 1 / 4 ∧ |z| / (|p| * (1 - |z|)) < 1 ∧ |z / (p * (z - 1))| < 1 := by
    intro z hz
    have hz1 : |z| < 1 / 4 := lt_of_lt_of_le hz (min_le_left _ _)
    have h1az : 3 / 4 < 1 - |z| := by linarith
    have hz2 := (lt_div_iff₀ (by positivity : 0 < 4 * |p - 1|)).mp
      (lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _)))
    have hz3 := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp
      (lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
    · rw [abs_div, abs_mul, div_lt_iff₀ hp_pos]; nlinarith [abs_nonneg z]
    · rw [abs_div, div_lt_iff₀ hp_pos]; linarith
    · rw [div_lt_one (mul_pos hp_pos (by linarith))]; nlinarith
    · have h1z : 3 / 4 < 1 - z := by linarith [(abs_lt.mp hz1).2]
      rw [abs_div, abs_mul, abs_sub_comm, abs_of_pos (by linarith : 0 < 1 - z),
        div_lt_one (mul_pos hp_pos (by linarith))]
      nlinarith
  refine eq_of_hasSum_pow_nhds_zero (a := akpGenCoeff p N γ x)
    (b := fun m ↦ (assocKrawtchoukPoly ℝ p N γ m).eval x)
    (f := fun z ↦ (1 - z)⁻¹ * appellF1 1 γ (-x) (γ - N) (z * (p - 1) / p) (z / (p * (z - 1))))
    hδ_pos
    (fun z hz ↦ by
      obtain ⟨hz1, hu2, _, htp, _⟩ := hbounds z hz
      exact (hasSum_akpGenCoeff_of_abs_lt x hp0 hN hz1 (by linarith) htp).congr_fun
        fun m ↦ mul_comm _ _)
    (fun z hz ↦ by
      obtain ⟨hz1, hu2, hzp, _, hv⟩ := hbounds z hz
      exact (hasSum_assocKrawtchoukPoly_genFun_small x hp0 hp1 hN hz1 hu2 (by linarith)
        hv).congr_fun fun m ↦ mul_comm _ _) n

/-- Binomial double-sum expansion of $\mathscr{K}_n(x; p, N, \gamma)$ over $\mathbb{R}$ when
$p \ne 0$, $p \ne 1$, and $\gamma - N + k \ne 0$ for all $k \in \mathbb{N}$. -/
theorem eval_assocKrawtchoukPoly_eq_doubleSum_binomial {p N γ : ℝ} (x : ℝ) (n : ℕ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hN : ∀ k : ℕ, γ - N + (k : ℝ) ≠ 0) :
    (assocKrawtchoukPoly ℝ p N γ n).eval x =
      ∑ l ∈ range (n + 1),
        ((ascPochhammer ℝ l).eval (-x) * (-p⁻¹) ^ l / (ascPochhammer ℝ l).eval (γ - N)) *
          ∑ m ∈ range (n - l + 1),
            ((n - m).choose l : ℝ) *
              (((ascPochhammer ℝ m).eval (1 + (l : ℝ)) * (ascPochhammer ℝ m).eval γ) /
                ((ascPochhammer ℝ m).eval (γ - N + (l : ℝ)) * (m ! : ℝ)) * ((p - 1) / p) ^ m) := by
  rw [← akpGenCoeff_eq_eval_assocKrawtchoukPoly x n hp0 hp1 hN]
  dsimp only [akpGenCoeff, akpRowTerm]
  exact sum_congr rfl fun l hl ↦ by rw [ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hl))]

/-- Appell $F_1$ generating function of the associated Krawtchouk polynomials at discrete grid
points $x = j \in \mathbb{N}$ whenever $p \ne 0$, $p \ne 1$, $\gamma - N + k \ne 0$ for all
$k \in \mathbb{N}$, $|t| < 1$, $|t(p - 1)/p| < 1$, and $|t/(p(t - 1))| < 1$. -/
theorem hasSum_assocKrawtchoukPoly_genFun_natCast {p N γ t : ℝ} (j : ℕ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hN : ∀ k : ℕ, γ - N + (k : ℝ) ≠ 0)
    (ht : |t| < 1) (hu : |t * (p - 1) / p| < 1) (hv : |t / (p * (t - 1))| < 1) :
    HasSum (fun n : ℕ ↦ t ^ n * (assocKrawtchoukPoly ℝ p N γ n).eval (j : ℝ))
      ((1 - t)⁻¹ * appellF1 1 γ (-(j : ℝ)) (γ - N) (t * (p - 1) / p) (t / (p * (t - 1)))) := by
  have hsum_fin := hasSum_sum (s := range (j + 1)) fun l _ ↦
    (hasSum_akpRowTerm (j : ℝ) l hp0 hN ht hu).1
  have hlhs : ∀ n : ℕ, (∑ l ∈ range (j + 1), t ^ n * akpRowTerm p N γ (j : ℝ) l n) =
      t ^ n * (assocKrawtchoukPoly ℝ p N γ n).eval (j : ℝ) := fun n ↦ by
    rw [← mul_sum, ← akpGenCoeff_eq_eval_assocKrawtchoukPoly (j : ℝ) n hp0 hp1 hN]
    congr 1; dsimp only [akpGenCoeff]
    by_cases hjn : j ≤ n
    · refine sum_subset (range_mono (Nat.succ_le_succ hjn)) fun l _ hnot ↦ ?_
      have hgt : j < l := by have : ¬ l < j + 1 := fun h ↦ hnot (mem_range.mpr h); omega
      simp [akpRowTerm, ascPochhammer_eval_neg_natCast_of_lt hgt]
    · refine (sum_subset (range_mono (by omega)) fun l _ hnot ↦ ?_).symm
      simp [akpRowTerm, show ¬ l ≤ n from fun hle ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le hle))]
  have hrhs : (∑ l ∈ range (j + 1), (1 - t)⁻¹ *
      ((((ascPochhammer ℝ l).eval 1 * (ascPochhammer ℝ l).eval (-(j : ℝ))) /
          ((ascPochhammer ℝ l).eval (γ - N) * (l ! : ℝ))) *
        ordinaryHypergeometric (1 + (l : ℝ)) γ (γ - N + (l : ℝ)) (t * (p - 1) / p) *
        (t / (p * (t - 1))) ^ l)) =
      (1 - t)⁻¹ * appellF1 1 γ (-(j : ℝ)) (γ - N) (t * (p - 1) / p) (t / (p * (t - 1))) := by
    rw [← mul_sum, appellF1_eq_tsum_ordinaryHypergeometric_symm 1 γ (-(j : ℝ)) hN hu hv,
      tsum_eq_sum (s := range (j + 1))]
    intro l hl; rw [mem_range, not_lt] at hl
    simp [ascPochhammer_eval_neg_natCast_of_lt (by omega : j < l)]
  rw [← hrhs]; exact hsum_fin.congr_fun fun n ↦ (hlhs n).symm

/-- Infinite-sum `tsum` form of `hasSum_assocKrawtchoukPoly_genFun_natCast`. -/
theorem tsum_assocKrawtchoukPoly_genFun_natCast {p N γ t : ℝ} (j : ℕ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hN : ∀ k : ℕ, γ - N + (k : ℝ) ≠ 0)
    (ht : |t| < 1) (hu : |t * (p - 1) / p| < 1) (hv : |t / (p * (t - 1))| < 1) :
    (∑' n : ℕ, t ^ n * (assocKrawtchoukPoly ℝ p N γ n).eval (j : ℝ)) =
      (1 - t)⁻¹ * appellF1 1 γ (-(j : ℝ)) (γ - N) (t * (p - 1) / p) (t / (p * (t - 1))) :=
  (hasSum_assocKrawtchoukPoly_genFun_natCast j hp0 hp1 hN ht hu hv).tsum_eq

/-- Appell $F_1$ generating function of $\mathscr{K}_n(x; p, N, \gamma)$ for arbitrary $x \in
\mathbb{R}$ when $|t| < 1$, $|t(p - 1)/p| < 1$, and $|t| / (|p|(1 - |t|)) < 1$. -/
theorem hasSum_assocKrawtchoukPoly_genFun_of_abs_lt {p N γ t : ℝ} (x : ℝ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hN : ∀ k : ℕ, γ - N + (k : ℝ) ≠ 0)
    (ht : |t| < 1) (hu : |t * (p - 1) / p| < 1) (htp : |t| / (|p| * (1 - |t|)) < 1) :
    HasSum (fun n : ℕ ↦ t ^ n * (assocKrawtchoukPoly ℝ p N γ n).eval x)
      ((1 - t)⁻¹ * appellF1 1 γ (-x) (γ - N) (t * (p - 1) / p) (t / (p * (t - 1)))) :=
  (hasSum_akpGenCoeff_of_abs_lt x hp0 hN ht hu htp).congr_fun fun n ↦ by
    rw [akpGenCoeff_eq_eval_assocKrawtchoukPoly x n hp0 hp1 hN]

/-- Infinite-sum `tsum` form of `hasSum_assocKrawtchoukPoly_genFun_of_abs_lt`. -/
theorem tsum_assocKrawtchoukPoly_genFun_of_abs_lt {p N γ t : ℝ} (x : ℝ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hN : ∀ k : ℕ, γ - N + (k : ℝ) ≠ 0)
    (ht : |t| < 1) (hu : |t * (p - 1) / p| < 1) (htp : |t| / (|p| * (1 - |t|)) < 1) :
    (∑' n : ℕ, t ^ n * (assocKrawtchoukPoly ℝ p N γ n).eval x) =
      (1 - t)⁻¹ * appellF1 1 γ (-x) (γ - N) (t * (p - 1) / p) (t / (p * (t - 1))) :=
  (hasSum_assocKrawtchoukPoly_genFun_of_abs_lt x hp0 hp1 hN ht hu htp).tsum_eq

/-- Appell $F_1$ generating function of $\mathscr{K}_n(x; p, N, \gamma)$ for arbitrary $x \in
\mathbb{R}$ and $0 \le t < 1$ whenever $|t(p - 1)/p| < 1$ and $|t/(p(t - 1))| < 1$. -/
theorem hasSum_assocKrawtchoukPoly_genFun_of_nonneg {p N γ t : ℝ} (x : ℝ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hN : ∀ k : ℕ, γ - N + (k : ℝ) ≠ 0)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hu : |t * (p - 1) / p| < 1) (hv : |t / (p * (t - 1))| < 1) :
    HasSum (fun n : ℕ ↦ t ^ n * (assocKrawtchoukPoly ℝ p N γ n).eval x)
      ((1 - t)⁻¹ * appellF1 1 γ (-x) (γ - N) (t * (p - 1) / p) (t / (p * (t - 1)))) := by
  have ht_abs : |t| < 1 := by rwa [abs_of_nonneg ht0]
  have heq : |t| / (|p| * (1 - |t|)) = |t / (p * (t - 1))| := by
    rw [abs_div, abs_mul, abs_sub_comm, abs_of_pos (by linarith : 0 < 1 - t), abs_of_nonneg ht0]
  exact hasSum_assocKrawtchoukPoly_genFun_of_abs_lt x hp0 hp1 hN ht_abs hu (heq.symm ▸ hv)

/-- Counterexample showing that $\max\{|t(p - 1)/p|, |t/(p(t - 1))|\} < 1$ without $|t| < 1$ does
not imply convergence of $\sum_{n=0}^\infty t^n \mathscr{K}_n(x; p, N, \gamma)$: in the global
Favard positivity regime $p = 3 > 1$, $N = -2$, $\gamma = 1$ ($N - \gamma = -3 < 0$) at $x = 1$
and $t = -5/4$, the maximum of the two Appell argument moduli equals $5/6 < 1$, yet
$\mathscr{K}_n(1; 3, -2, 1) \ge 1$ for every $n \in \mathbb{N}$ and the series diverges. -/
theorem not_summable_assocKrawtchoukPoly_genFun_counterexample :
    SatisfiesFavardPositivity (fun m ↦ (3 : ℝ) * ((-2 : ℝ) - (m : ℝ) - 1)) (fun _ ↦ -1)
      (fun m ↦ ((m : ℝ) + 1) * (1 - 3)) ∧
    max |(-5 / 4 : ℝ) * ((3 : ℝ) - 1) / 3| |(-5 / 4 : ℝ) / (3 * (-5 / 4 - 1))| = 5 / 6 ∧
    (∀ n : ℕ, 1 ≤ (assocKrawtchoukPoly ℝ 3 (-2) 1 n).eval 1) ∧
    ¬ Summable (fun n : ℕ ↦ (-5 / 4 : ℝ) ^ n * (assocKrawtchoukPoly ℝ 3 (-2) 1 n).eval 1) := by
  have hfav := satisfiesFavardPositivity_assocKrawtchouk_of_one_lt (p := 3) (N := -2) (γ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  let q : ℕ → ℝ := fun n ↦ (assocKrawtchoukPoly ℝ 3 (-2) 1 n).eval 1
  have hmono : ∀ n : ℕ, 1 ≤ q n ∧ q n ≤ q (n + 1) := fun n ↦ by
    induction n with
    | zero =>
      have h0 : q 0 = 1 := by simp [q]
      have hrec0 := mul_eval_assocKrawtchoukPoly_succ ℝ (p := (3 : ℝ)) (N := (-2 : ℝ))
        (γ := (1 : ℝ)) 1 (n := 0) (by norm_num)
      simp only [Nat.cast_zero, sub_zero, zero_add, ↓reduceIte, mul_zero] at hrec0
      change 3 * (-2 - 1) * q 1 = (-1 + (3 * -2 + 1 * (1 - 2 * 3))) * q 0 at hrec0
      rw [h0] at hrec0 ⊢; constructor <;> linarith
    | succ m ih =>
      refine ⟨ih.1.trans ih.2, ?_⟩
      have hrec := mul_eval_assocKrawtchoukPoly_succ ℝ (p := (3 : ℝ)) (N := (-2 : ℝ))
        (γ := (1 : ℝ)) 1 (n := m + 1) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hrec
      change 3 * (-2 - ((m + 1 : ℕ) : ℝ) - 1) * q (m + 2) =
        (-1 + (3 * -2 + (((m + 1 : ℕ) : ℝ) + 1) * (1 - 2 * 3))) * q (m + 1) -
          ((((m + 1 : ℕ) : ℝ) + 1) * (1 - 3)) * q m at hrec
      push_cast at hrec; nlinarith [ih.1, ih.2]
  have hge1 : ∀ n : ℕ, 1 ≤ q n := fun n ↦ (hmono n).1
  refine ⟨hfav, by norm_num, hge1, fun hsum ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ ‖(-5 / 4 : ℝ) ^ n * q n‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hsum.tendsto_cofinite_zero.norm
  have hnorm_ge : ∀ n : ℕ, (1 : ℝ) ≤ ‖(-5 / 4 : ℝ) ^ n * q n‖ := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, show |(-5 / 4 : ℝ)| = 5 / 4 by norm_num,
      abs_of_nonneg (zero_le_one.trans (hge1 n))]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hge1 n)
  linarith [ge_of_tendsto htend (Eventually.of_forall hnorm_ge)]

end GeneratingFunction

end Papers.arxiv_2306_05371
