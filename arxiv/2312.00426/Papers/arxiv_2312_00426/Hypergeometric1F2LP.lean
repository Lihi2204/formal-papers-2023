module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Integral representations
   and zeros of the Lommel function and the hypergeometric $_1F_2$ function", arXiv:2312.00426v3,
   https://arxiv.org/abs/2312.00426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo
public import Papers.arxiv_2312_00426.Defs

import PaperLib.Analysis.Complex.HadamardFactorization.Factorization
import PaperLib.Analysis.Complex.HadamardFactorization.WeierstrassFactor
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Laguerre--Pólya Class `LP⁺`, Parameter Continuity, and `₁F₂` Shift Lemmas (`arXiv:2312.00426v3`)

General complex-analytic machinery supporting Section 4 (`Lommel.tex:516-569`) of Federico Zullo's
*Integral representations and zeros of the Lommel function and the hypergeometric $_1F_2$ function*
(`arXiv:2312.00426v3`): Hadamard factorization of order `< 1` functions with negative real zeros
into `LaguerrePolyaPlus`, Hurwitz nonvanishing and Laguerre's inequality for `LP⁺`, uniform
convergence of `Complex.hypergeometric1F2 1 b₁ b₂` on `(0, ∞)²`, closed trigonometric cases
`sin` and `cos`, and the `b₁`-shift differential, Hurwitz, and Rolle transfer lemmas.

## Main declarations

* `Papers.arxiv_2312_00426.laguerrePolyaPlus_of_orderLE_lt_one`: entire functions of order
  `< 1` positive at `0` with only negative real zeros belong to `LaguerrePolyaPlus`.
* `Papers.arxiv_2312_00426.no_zero_re_pos_of_laguerrePolyaPlus`,
  `Papers.arxiv_2312_00426.laguerre_inequality_of_laguerrePolyaPlus`: right half-plane
  nonvanishing and Laguerre's derivative inequality at `0` for `LP⁺` functions.
* `Papers.arxiv_2312_00426.tendstoLocallyUniformly_hypergeometric1F2`,
  `Papers.arxiv_2312_00426.hypergeometric1F2_lp_of_tendsto`: locally uniform parameter
  continuity on `(0, ∞)²` and Hurwitz closure into `LP⁺`.
* `Papers.arxiv_2312_00426.mul_hypergeometric1F2_one_three_halves_eq_sin`,
  `Papers.arxiv_2312_00426.hypergeometric1F2_half_one_eq_cos`: trigonometric closed forms.
* `Papers.arxiv_2312_00426.hypergeometric1F2_b1_shift`,
  `Papers.arxiv_2312_00426.hypergeometric1F2_zeros_real_shift_down`,
  `Papers.arxiv_2312_00426.exists_neg_zeros_hypergeometric1F2_shift_down`: `b₁`-shift
  differential, Hurwitz realness, and Rolle infinite-negative-zeros transfer lemmas.

## Source correspondence

* `Lommel.tex:518-523`: `hypergeometric1F2_zeros_real_shift_down`,
  `exists_neg_zeros_hypergeometric1F2_shift_down`, `laguerrePolyaPlus_of_orderLE_lt_one`.
* `Lommel.tex:533-536`: `hypergeometric1F2_lp_of_tendsto`,
  `laguerre_inequality_of_laguerrePolyaPlus`.
-/

public section

noncomputable section

open Complex Filter PaperLib Polynomial Set Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2312_00426

/-! ### 1. Hadamard Order `< 1` to `LP⁺` and `LP⁺` Inequalities -/

private lemma ofReal_ascPochhammer_eval_lp (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma ascPochhammer_eval_one_lp (R : Type*) [CommSemiring R] (n : ℕ) :
    (ascPochhammer R n).eval 1 = (n ! : R) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

private lemma ascPochhammer_eval_ne_zero_lp {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval b ≠ 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (hb m)

private lemma ascPochhammer_succ_left_eval_lp (b : ℂ) (n : ℕ) :
    (ascPochhammer ℂ (n + 1)).eval b = b * (ascPochhammer ℂ n).eval (b + 1) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

/-- Hadamard factorization (`Complex.exists_hadamard_factorization_of_orderLE`) for an entire
function `f` of order `< 1` with `f 0 ≠ 0`: `f z = f 0 * Complex.divisorCanonicalProduct 0 D z`.
-/
private theorem eq_zero_mul_divisorCanonicalProduct_of_orderLE_lt_one {f : ℂ → ℂ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (ho : TauCeti.OrderLE f ρ) :
    ∀ z : ℂ, f z = f 0 * Complex.divisorCanonicalProduct 0 (Complex.nonzeroZeroDivisor f) z := by
  have hne : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hfloor : ⌊ρ⌋₊ = 0 := Nat.floor_eq_zero.mpr hρ1
  have hord0 : analyticOrderNatAt f 0 = 0 := by
    have h0 : analyticOrderAt f 0 = 0 := (hf.analyticAt 0).analyticOrderAt_eq_zero.mpr hf0
    simp [analyticOrderNatAt, h0]
  obtain ⟨P, hdeg, hfac⟩ := Complex.exists_hadamard_factorization_of_orderLE hρ0 hf hne ho
  rw [hfloor, hord0] at hfac
  have hP0 : P.natDegree = 0 := Nat.le_zero.mp (by simpa [hfloor] using hdeg)
  have hP_const : ∀ z : ℂ, P.eval z = P.eval 0 := fun z ↦ by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hP0]
    simp
  have hexp : Complex.exp (P.eval 0) = f 0 := by
    have h0 := hfac 0
    simp only [pow_zero, one_mul, Complex.canonicalProduct_zero, mul_one] at h0
    exact h0.symm
  intro z
  have hz := hfac z
  rw [pow_zero, one_mul, hP_const z, hexp, Complex.canonicalProduct_def] at hz
  exact hz

/-- An entire function `f` of growth order `< 1` with `(f 0).im = 0`, `0 < (f 0).re`, and only
negative real zeros belongs to `LaguerrePolyaPlus` (`Lommel.tex:521, 533`). -/
theorem laguerrePolyaPlus_of_orderLE_lt_one {f : ℂ → ℂ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hf : Differentiable ℂ f)
    (h0_im : (f 0).im = 0) (h0_re : 0 < (f 0).re) (ho : TauCeti.OrderLE f ρ)
    (hzeros : ∀ w : ℂ, f w = 0 → w.im = 0 ∧ w.re < 0) :
    LaguerrePolyaPlus f := by
  have hf0 : f 0 ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at h0_re; exact lt_irrefl 0 h0_re
  have hne : f ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hfac := eq_zero_mul_divisorCanonicalProduct_of_orderLE_lt_one hρ0 hρ1 hf hf0 ho
  let D : ℂ → ℕ := Complex.nonzeroZeroDivisor f
  have hD : Complex.IsCanonicalDivisor D := Complex.isCanonicalDivisor_nonzeroZeroDivisor f
  have hsum :
      Summable (fun u : Function.support D ↦ (D u : ℝ) * ‖(u : ℂ)‖ ^ (-(↑(0 : ℕ) + 1 : ℝ))) := by
    have hs := Complex.summable_nonzeroZeroDivisor_mul_norm_rpow hf hne ho hρ1
    simpa [D] using hs
  have hprod_fin : ∀ n : ℕ, ∃ s : Finset (Function.support D),
      ∀ z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 1),
        ‖f 0 * ∏ u ∈ s, Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u - f z‖ <
          1 / ((n : ℝ) + 1) := by
    intro n
    have hloc :=
      @Complex.hasProdLocallyUniformlyOn_divisorCanonicalProduct 0 D hD hsum ((n : ℝ) + 2)
    have hK_sub :
        Metric.closedBall (0 : ℂ) ((n : ℝ) + 1) ⊆ Metric.ball (0 : ℂ) ((n : ℝ) + 2) :=
      fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right]
        linarith
    have hunif : TendstoUniformlyOn
        (fun (s : Finset (Function.support D)) (z : ℂ) ↦
          ∏ u ∈ s, Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u)
        (Complex.divisorCanonicalProduct 0 D) atTop (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1)) :=
      hasProdUniformlyOn_iff_tendstoUniformlyOn.mp
        ((hloc.mono hK_sub).hasProdUniformlyOn_of_isCompact
          (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)))
    have hε : 0 < (1 / ((n : ℝ) + 1)) / ‖f 0‖ :=
      div_pos (by positivity) (norm_pos_iff.mpr hf0)
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif _ hε)
    refine ⟨s₀, fun z hz ↦ ?_⟩
    have hdz := hs₀ s₀ le_rfl z hz
    rw [dist_eq_norm, norm_sub_rev] at hdz
    have hdiff :
        f 0 * ∏ u ∈ s₀, Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u - f z =
        f 0 * (∏ u ∈ s₀, Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u -
          Complex.divisorCanonicalProduct 0 D z) := by
      rw [hfac z]; ring
    rw [hdiff, norm_mul]
    calc ‖f 0‖ * ‖∏ u ∈ s₀, Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u -
            Complex.divisorCanonicalProduct 0 D z‖
        < ‖f 0‖ * ((1 / ((n : ℝ) + 1)) / ‖f 0‖) :=
          mul_lt_mul_of_pos_left hdz (norm_pos_iff.mpr hf0)
      _ = 1 / ((n : ℝ) + 1) := mul_div_cancel₀ _ (norm_pos_iff.mpr hf0).ne'
  choose s hs using hprod_fin
  have hf0_eq : ((f 0).re : ℂ) = f 0 := Complex.ext rfl h0_im.symm
  have hu_real : ∀ u : Function.support D,
      ((u : ℂ).re : ℂ) = (u : ℂ) ∧ (u : ℂ).re < 0 := fun u ↦ by
    obtain ⟨_, hu_zero⟩ := (Complex.mem_support_nonzeroZeroDivisor_iff hf hne).mp u.2
    obtain ⟨him, hre⟩ := hzeros (u : ℂ) hu_zero
    exact ⟨Complex.ext rfl him.symm, hre⟩
  let Q : ℕ → ℝ[X] := fun n ↦
    Polynomial.C (f 0).re *
      ∏ u ∈ s n, (1 - Polynomial.C (((u : ℂ).re)⁻¹) * Polynomial.X) ^ D u
  have hQ_eval : ∀ (n : ℕ) (z : ℂ),
      Polynomial.aeval z (Q n) =
        f 0 * ∏ u ∈ s n, Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u := by
    intro n z
    dsimp [Q]
    simp only [map_mul, map_prod, map_pow, map_sub, map_one, aeval_C, aeval_X,
      Complex.weierstrassFactor_zero_left]
    change ((f 0).re : ℂ) * ∏ x ∈ s n, (1 - ((((x : ℂ).re)⁻¹ : ℝ) : ℂ) * z) ^ D x = _
    rw [hf0_eq]
    congr 1
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    congr 1
    rw [Complex.ofReal_inv, (hu_real u).1]
    ring
  rw [laguerrePolyaPlus_iff_compact]
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro n hQn
    have h0 := congrArg (Polynomial.eval 0) hQn
    simp only [Q, eval_mul, eval_C, eval_prod, eval_pow, eval_sub, eval_one, eval_X, mul_zero,
      sub_zero, one_pow, Finset.prod_const_one, mul_one, eval_zero] at h0
    exact h0_re.ne' h0
  · intro n z hz
    rw [hQ_eval, mul_eq_zero, or_iff_right hf0, Finset.prod_eq_zero_iff] at hz
    obtain ⟨u, _, hu0⟩ := hz
    rw [pow_eq_zero_iff', Complex.weierstrassFactor_zero_left,
      sub_eq_zero] at hu0
    obtain ⟨hu_ne, hu_re⟩ := hu_real u
    have hzu : z = (u : ℂ) := by
      have hu0' : (u : ℂ) ≠ 0 := hD.ne_zero_of_mem_support u.2
      exact (div_eq_one_iff_eq hu0').mp hu0.1.symm
    rw [hzu, ← hu_ne, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, hu_re.le⟩
  · intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let N : ℕ := Nat.ceil (max R 0)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨max N M, fun n hn z hz ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left N M).trans hn
    have hnM : M ≤ n := (le_max_right N M).trans hn
    have hzR : z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 1) := by
      have h1 := hR hz
      rw [Metric.mem_closedBall] at h1 ⊢
      have hRN : R ≤ (n : ℝ) + 1 := by
        have h' : R ≤ (N : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
        have h'' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
        linarith
      exact h1.trans hRN
    have hbound := hs n z hzR
    rw [← hQ_eval n z] at hbound
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖Polynomial.aeval z (Q n) - f z‖ < 1 / ((n : ℝ) + 1) := hbound
      _ ≤ 1 / ((M : ℝ) + 1) := by gcongr
      _ < ε := hM

/-- Any nonzero function in `LaguerrePolyaPlus` has no zeros in `{z : ℂ | 0 < z.re}` (in
particular, no strictly positive real zeros) (`Lommel.tex:521`). -/
theorem no_zero_re_pos_of_laguerrePolyaPlus {f : ℂ → ℂ} (hf_lp : LaguerrePolyaPlus f)
    (hne : ∃ z₀ : ℂ, 0 < z₀.re ∧ f z₀ ≠ 0) {w : ℂ} (hw : 0 < w.re) : f w ≠ 0 := by
  rw [laguerrePolyaPlus_iff_compact] at hf_lp
  obtain ⟨P, _, hP_roots, hconv⟩ := hf_lp
  let Ω : Set ℂ := {z : ℂ | 0 < z.re}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected Ω := (convex_halfSpace_re_gt 0).isPreconnected
  have hF : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun z : ℂ ↦ Polynomial.aeval z (P n)) Ω :=
    Eventually.of_forall fun n ↦ (P n).differentiableOn_aeval
  have hloc : TendstoLocallyUniformly (fun n (z : ℂ) ↦ Polynomial.aeval z (P n)) f atTop :=
    tendstoLocallyUniformly_iff_forall_isCompact.mpr hconv
  have hne_F : ∃ᶠ n : ℕ in atTop, ∀ z ∈ Ω, Polynomial.aeval z (P n) ≠ 0 :=
    Eventually.frequently (Eventually.of_forall fun n z hz h0 ↦ by
      have := (hP_roots n z h0).2
      exact absurd hz (not_lt_of_ge this))
  rcases TauCeti.hurwitz hΩ hconn hF (hloc.tendstoLocallyUniformlyOn (s := Ω)) hne_F with h | h0
  · exact h w hw
  · obtain ⟨z₀, hz₀_re, hz₀_ne⟩ := hne
    exact absurd (h0 z₀ hz₀_re) hz₀_ne

private lemma real_poly_factors_of_roots_real :
    ∀ (n : ℕ) (Q : ℂ[X]), Q.natDegree = n → Q ≠ 0 → (∀ z : ℂ, Q.eval z = 0 → z.im = 0) →
      ∃ (c : ℂ) (rs : List ℝ),
        c ≠ 0 ∧ ∀ z : ℂ, Q.eval z = c * (rs.map (fun (r : ℝ) ↦ z - (r : ℂ))).prod
  | 0, Q, hdeg, hQ, _ => by
    refine ⟨Q.eval 0, [], fun h0 ↦ hQ ?_, fun z ↦ ?_⟩
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at h0 ⊢
      simpa using h0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      simp
  | n + 1, Q, hdeg, hQ, hroots => by
    have hdeg_pos : 0 < Q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root Q (ne_of_gt hdeg_pos)
    have hw_eq : ((w.re : ℝ) : ℂ) = w := Complex.ext rfl (hroots w hw).symm
    obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr hw
    have hR_ne : R ≠ 0 := fun hR0 ↦ hQ (by simp [hQR, hR0])
    have hdeg_sum := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w) hR_ne
    rw [← hQR, hdeg, Polynomial.natDegree_X_sub_C] at hdeg_sum
    have hR_deg : R.natDegree = n := by omega
    have hR_roots : ∀ z : ℂ, R.eval z = 0 → z.im = 0 := fun z hz ↦
      hroots z (by simp [hQR, hz])
    obtain ⟨c, rs, hc, hR_eq⟩ := real_poly_factors_of_roots_real n R hR_deg hR_ne hR_roots
    refine ⟨c, w.re :: rs, hc, fun z ↦ ?_⟩
    rw [hQR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hR_eq z, List.map_cons, List.prod_cons, hw_eq]
    ring

private def laguerreDisc (Q : ℝ[X]) : ℝ :=
  (Q.derivative.eval 0) ^ 2 - Q.eval 0 * Q.derivative.derivative.eval 0

private lemma laguerreDisc_mul (Q₁ Q₂ : ℝ[X]) :
    laguerreDisc (Q₁ * Q₂) =
      (Q₂.eval 0) ^ 2 * laguerreDisc Q₁ + (Q₁.eval 0) ^ 2 * laguerreDisc Q₂ := by
  dsimp [laguerreDisc]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.eval_add,
    Polynomial.eval_mul]
  ring

private lemma laguerreDisc_listProd (rs : List ℝ) :
    0 ≤ laguerreDisc (rs.map (fun r : ℝ ↦ X - C r)).prod := by
  induction rs with
  | nil => simp [laguerreDisc]
  | cons r tl ih =>
    rw [List.map_cons, List.prod_cons, laguerreDisc_mul]
    have hlin : laguerreDisc (X - C r) = 1 := by simp [laguerreDisc]
    rw [hlin]
    positivity

private lemma laguerreDisc_nonneg_of_roots_real {P : ℝ[X]} (hP : P ≠ 0)
    (hroots : ∀ z : ℂ, Polynomial.aeval z P = 0 → z.im = 0) :
    0 ≤ laguerreDisc P := by
  let Pℂ : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hPℂ : Pℂ ≠ 0 := by
    intro h0
    exact hP (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (by simpa [Pℂ] using h0))
  have hroots' : ∀ z : ℂ, Pℂ.eval z = 0 → z.im = 0 := fun z hz ↦ by
    apply hroots z
    rwa [← Polynomial.eval_map_algebraMap]
  obtain ⟨c, rs, _, hfac⟩ := real_poly_factors_of_roots_real Pℂ.natDegree Pℂ rfl hPℂ hroots'
  let M : ℝ[X] := (rs.map (fun r : ℝ ↦ X - C r)).prod
  have hM_monic : M.Monic := by
    dsimp [M]
    clear hfac
    induction rs with
    | nil => simp
    | cons r tl ih =>
      rw [List.map_cons, List.prod_cons]
      exact (Polynomial.monic_X_sub_C r).mul ih
  have hM_eval : ∀ z : ℂ, (M.map (algebraMap ℝ ℂ)).eval z =
      (rs.map (fun (r : ℝ) ↦ z - (r : ℂ))).prod := fun z ↦ by
    dsimp [M]
    clear hM_monic hfac
    induction rs with
    | nil => simp
    | cons r tl ih =>
      rw [List.map_cons, List.prod_cons, Polynomial.map_mul, Polynomial.eval_mul,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, List.map_cons, List.prod_cons, ih]
      rfl
  have hPeval : Pℂ = Polynomial.C c * M.map (algebraMap ℝ ℂ) := Polynomial.funext fun z ↦ by
    rw [hfac z, Polynomial.eval_mul, Polynomial.eval_C, hM_eval z]
  have hc_eq : c = algebraMap ℝ ℂ P.leadingCoeff := by
    have h1 : Pℂ.leadingCoeff = algebraMap ℝ ℂ P.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective P
    have h2 : (Polynomial.C c * M.map (algebraMap ℝ ℂ)).leadingCoeff = c := by
      have hMc : (M.map (algebraMap ℝ ℂ)).Monic := hM_monic.map (algebraMap ℝ ℂ)
      rw [Polynomial.leadingCoeff_mul_monic hMc, Polynomial.leadingCoeff_C]
    rw [← h1, hPeval, h2]
  have hP_eq : P = Polynomial.C P.leadingCoeff * M := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    change Pℂ = (Polynomial.C P.leadingCoeff * M).map (algebraMap ℝ ℂ)
    rw [hPeval, hc_eq, Polynomial.map_mul, Polynomial.map_C]
  rw [hP_eq, laguerreDisc_mul]
  have hC : laguerreDisc (Polynomial.C P.leadingCoeff) = 0 := by simp [laguerreDisc]
  have hM : 0 ≤ laguerreDisc M := laguerreDisc_listProd rs
  rw [hC]
  positivity

/-- **Laguerre's inequality at `0`** for `f ∈ LaguerrePolyaPlus`:
`(deriv f 0).re ^ 2 ≥ (f 0).re * (deriv (deriv f) 0).re` (`Lommel.tex:535`). -/
theorem laguerre_inequality_of_laguerrePolyaPlus {f : ℂ → ℂ} (hf_lp : LaguerrePolyaPlus f) :
    (deriv f 0).re ^ 2 ≥ (f 0).re * (deriv (deriv f) 0).re := by
  rw [laguerrePolyaPlus_iff_compact] at hf_lp
  obtain ⟨P, hP_ne, hP_roots, hconv⟩ := hf_lp
  let F : ℕ → ℂ → ℂ := fun n z ↦ Polynomial.aeval z (P n)
  have hconv₀ : TendstoLocallyUniformlyOn F f atTop Set.univ :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mpr hconv).tendstoLocallyUniformlyOn
  have hF_diff : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (F n) Set.univ :=
    Eventually.of_forall fun n ↦ (P n).differentiableOn_aeval
  have hconv₁ : TendstoLocallyUniformlyOn (deriv ∘ F) (deriv f) atTop Set.univ :=
    hconv₀.deriv hF_diff isOpen_univ
  have hF₁_eq : ∀ n : ℕ, deriv (F n) = fun z : ℂ ↦ Polynomial.aeval z (P n).derivative :=
    fun n ↦ funext fun z ↦ (P n).deriv_aeval
  have hF₁_diff : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ ((deriv ∘ F) n) Set.univ :=
    Eventually.of_forall fun n ↦ by
      simpa only [Function.comp_def, hF₁_eq n] using (P n).derivative.differentiableOn_aeval
  have hconv₂ :
      TendstoLocallyUniformlyOn (deriv ∘ (deriv ∘ F)) (deriv (deriv f)) atTop Set.univ :=
    hconv₁.deriv hF₁_diff isOpen_univ
  have h₀ := Complex.continuous_re.continuousAt.tendsto.comp (hconv₀.tendsto_at (Set.mem_univ 0))
  have h₁ := Complex.continuous_re.continuousAt.tendsto.comp (hconv₁.tendsto_at (Set.mem_univ 0))
  have h₂ := Complex.continuous_re.continuousAt.tendsto.comp (hconv₂.tendsto_at (Set.mem_univ 0))
  have hlim : Tendsto
      (fun n : ℕ ↦ (deriv (F n) 0).re ^ 2 - (F n 0).re * (deriv (deriv (F n)) 0).re)
      atTop (𝓝 ((deriv f 0).re ^ 2 - (f 0).re * (deriv (deriv f) 0).re)) :=
    (h₁.pow 2).sub (h₀.mul h₂)
  have hnonneg : ∀ n : ℕ,
      0 ≤ (deriv (F n) 0).re ^ 2 - (F n 0).re * (deriv (deriv (F n)) 0).re := by
    intro n
    have hev0 : ∀ (Q : ℝ[X]), (Polynomial.aeval (0 : ℂ) Q).re = Q.eval 0 := fun Q ↦ by
      rw [Polynomial.aeval_def, Polynomial.eval, Polynomial.eval₂_at_zero]
      simp
    have h0' : (F n 0).re = (P n).eval 0 := hev0 (P n)
    have h1' : (deriv (F n) 0).re = (P n).derivative.eval 0 := by
      rw [hF₁_eq n]; exact hev0 (P n).derivative
    have h2' : (deriv (deriv (F n)) 0).re = (P n).derivative.derivative.eval 0 := by
      rw [hF₁_eq n]
      have hd2 : deriv (fun z : ℂ ↦ Polynomial.aeval z (P n).derivative) 0 =
          Polynomial.aeval (0 : ℂ) (P n).derivative.derivative :=
        (P n).derivative.deriv_aeval
      rw [hd2]
      exact hev0 (P n).derivative.derivative
    rw [h0', h1', h2']
    exact laguerreDisc_nonneg_of_roots_real (hP_ne n) (fun z hz ↦ (hP_roots n z hz).1)
  have hge := ge_of_tendsto hlim (Eventually.of_forall hnonneg)
  linarith

/-! ### 2. Locally Uniform Parameter Continuity on `(0, ∞)²` and Hurwitz Closure -/

private lemma real_ascPochhammer_pos_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma real_ascPochhammer_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    (ascPochhammer ℝ n).eval x ≤ (ascPochhammer ℝ n).eval y := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hx_nn : 0 ≤ (ascPochhammer ℝ k).eval x := by
      clear hxy ih
      induction k with
      | zero => simp
      | succ m ihm => rw [ascPochhammer_succ_eval]; exact mul_nonneg ihm (by positivity)
    exact mul_le_mul ih (by linarith) (by positivity) (hx_nn.trans ih)

private lemma real_pos_add_nat_ne_zero {x : ℝ} (hx : 0 < x) (n : ℕ) : (x : ℂ) + n ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Uniform convergence on `closedBall 0 R` of `Complex.hypergeometric1F2 1 b₁ b₂` as
`(b₁, b₂) → (b₁₀, b₂₀)` in `(0, ∞)²`. -/
theorem tendstoUniformlyOn_hypergeometric1F2_closedBall {b₁₀ b₂₀ : ℝ}
    (hb₁₀ : 0 < b₁₀) (hb₂₀ : 0 < b₂₀) (R : ℝ) :
    TendstoUniformlyOn
      (fun (p : ℝ × ℝ) (z : ℂ) ↦ Complex.hypergeometric1F2 1 (p.1 : ℂ) (p.2 : ℂ) z)
      (Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ))
      (𝓝 (b₁₀, b₂₀)) (Metric.closedBall (0 : ℂ) R) := by
  let R' : ℝ := max R 0
  let p_lo : ℝ × ℝ := (b₁₀ / 2, b₂₀ / 2)
  let p₀ : ℝ × ℝ := (b₁₀, b₂₀)
  let coeff : ℝ × ℝ → ℕ → ℂ := fun p n ↦
    (ascPochhammer ℂ n).eval 1 /
      ((ascPochhammer ℂ n).eval (p.1 : ℂ) * (ascPochhammer ℂ n).eval (p.2 : ℂ) * (n ! : ℂ))
  let term : ℝ × ℝ → ℂ → ℕ → ℂ := fun p z n ↦ coeff p n * z ^ n
  let M : ℕ → ℝ := fun n ↦ ‖term p_lo (R' : ℂ) n‖
  have hsum_lo : HasSum (term p_lo (R' : ℂ))
      (Complex.hypergeometric1F2 1 (p_lo.1 : ℂ) (p_lo.2 : ℂ) (R' : ℂ)) :=
    Complex.hasSum_hypergeometric1F2 1 (real_pos_add_nat_ne_zero (half_pos hb₁₀))
      (real_pos_add_nat_ne_zero (half_pos hb₂₀)) (R' : ℂ)
  have hM_sum : Summable M := hsum_lo.summable.norm
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | b₁₀ / 2 < p.1 ∧ b₂₀ / 2 < p.2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)
  have hp₀_U : p₀ ∈ U := ⟨by linarith, by linarith⟩
  have hterm_hasSum : ∀ p ∈ U, ∀ z : ℂ,
      HasSum (term p z) (Complex.hypergeometric1F2 1 (p.1 : ℂ) (p.2 : ℂ) z) := fun p hp z ↦
    Complex.hasSum_hypergeometric1F2 1 (real_pos_add_nat_ne_zero (by linarith [hp.1]))
      (real_pos_add_nat_ne_zero (by linarith [hp.2])) z
  have hterm_le : ∀ p ∈ U, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ∀ n : ℕ, ‖term p z n‖ ≤ M n := by
    intro p hp z hz n
    have hzR : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp hz).trans (le_max_left R 0)
    have hp1_pos : 0 < (ascPochhammer ℝ n).eval p.1 :=
      real_ascPochhammer_pos_of_pos (by linarith [hp.1]) n
    have hp2_pos : 0 < (ascPochhammer ℝ n).eval p.2 :=
      real_ascPochhammer_pos_of_pos (by linarith [hp.2]) n
    have hlo1_pos : 0 < (ascPochhammer ℝ n).eval (b₁₀ / 2) :=
      real_ascPochhammer_pos_of_pos (half_pos hb₁₀) n
    have hlo2_pos : 0 < (ascPochhammer ℝ n).eval (b₂₀ / 2) :=
      real_ascPochhammer_pos_of_pos (half_pos hb₂₀) n
    have hmo1 : (ascPochhammer ℝ n).eval (b₁₀ / 2) ≤ (ascPochhammer ℝ n).eval p.1 :=
      real_ascPochhammer_mono (by positivity) hp.1.le n
    have hmo2 : (ascPochhammer ℝ n).eval (b₂₀ / 2) ≤ (ascPochhammer ℝ n).eval p.2 :=
      real_ascPochhammer_mono (by positivity) hp.2.le n
    have hnorm_of : ∀ (a : ℝ) (ha : 0 < a), ‖(ascPochhammer ℂ n).eval (a : ℂ)‖ =
        (ascPochhammer ℝ n).eval a := fun a ha ↦ by
      rw [← ofReal_ascPochhammer_eval_lp a n, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (real_ascPochhammer_pos_of_pos ha n)]
    dsimp [M, term, coeff, p_lo]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast,
      ascPochhammer_eval_one_lp ℂ n, hnorm_of p.1 (by linarith [hp.1]),
      hnorm_of p.2 (by linarith [hp.2]), hnorm_of (b₁₀ / 2) (half_pos hb₁₀),
      hnorm_of (b₂₀ / 2) (half_pos hb₂₀), Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ R' from le_max_right R 0)]
    have hden_le : (ascPochhammer ℝ n).eval (b₁₀ / 2) * (ascPochhammer ℝ n).eval (b₂₀ / 2) *
          (n ! : ℝ) ≤
        (ascPochhammer ℝ n).eval p.1 * (ascPochhammer ℝ n).eval p.2 * (n ! : ℝ) := by
      have hm := mul_le_mul hmo1 hmo2 hlo2_pos.le hp1_pos.le
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    have hden_lo : 0 < (ascPochhammer ℝ n).eval (b₁₀ / 2) *
        (ascPochhammer ℝ n).eval (b₂₀ / 2) * (n ! : ℝ) := by positivity
    gcongr
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, M (N + k)) atTop (𝓝 0) := by
    have hsub : ∀ N : ℕ, ∑' k : ℕ, M (N + k) = (∑' n : ℕ, M n) - ∑ n ∈ Finset.range N, M n := by
      intro N
      have h := hM_sum.sum_add_tsum_nat_add N
      have h' : (fun k : ℕ ↦ M (N + k)) = (fun k : ℕ ↦ M (k + N)) := funext fun k ↦ by rw [add_comm]
      rw [h']
      linarith
    simp_rw [hsub]
    have hlim := tendsto_const_nhds (x := ∑' n : ℕ, M n).sub hM_sum.hasSum.tendsto_sum_nat
    simpa only [sub_self] using hlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  have htailN : ∑' k : ℕ, M (N + k) < ε / 3 := hN N le_rfl
  have hterm_cont : ∀ n : ℕ,
      ContinuousAt (fun p : ℝ × ℝ ↦ ‖coeff p n - coeff p₀ n‖ * R' ^ n) p₀ := by
    intro n
    refine ContinuousAt.mul (ContinuousAt.norm ((ContinuousAt.sub ?_ continuousAt_const)))
      continuousAt_const
    refine ContinuousAt.div continuousAt_const ?_ ?_
    · refine ((ContinuousAt.mul ?_ ?_).mul continuousAt_const)
      · exact ((ascPochhammer ℂ n).continuous_aeval.comp
          Complex.continuous_ofReal).continuousAt.comp continuousAt_fst
      · exact ((ascPochhammer ℂ n).continuous_aeval.comp
          Complex.continuous_ofReal).continuousAt.comp continuousAt_snd
    · exact mul_ne_zero (mul_ne_zero
        (ascPochhammer_eval_ne_zero_lp (real_pos_add_nat_ne_zero hb₁₀) n)
        (ascPochhammer_eval_ne_zero_lp (real_pos_add_nat_ne_zero hb₂₀) n))
        (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  have hcoeff_cont : ContinuousAt
      (fun p : ℝ × ℝ ↦ ∑ n ∈ Finset.range N, ‖coeff p n - coeff p₀ n‖ * R' ^ n) p₀ :=
    Nat.rec (by simpa using continuousAt_const)
      (fun m ih ↦ by simpa only [Finset.sum_range_succ] using ih.fun_add (hterm_cont m)) N
  have hcoeff_zero : (fun p : ℝ × ℝ ↦ ∑ n ∈ Finset.range N, ‖coeff p n - coeff p₀ n‖ * R' ^ n) p₀ =
      0 := by simp
  have hhead_ev : ∀ᶠ p in 𝓝 p₀,
      ∑ n ∈ Finset.range N, ‖coeff p n - coeff p₀ n‖ * R' ^ n < ε / 3 := by
    have hlt : (fun p : ℝ × ℝ ↦ ∑ n ∈ Finset.range N, ‖coeff p n - coeff p₀ n‖ * R' ^ n) p₀ <
        ε / 3 := by
      rw [hcoeff_zero]
      positivity
    exact hcoeff_cont.tendsto.eventually (gt_mem_nhds hlt)
  filter_upwards [hU_open.mem_nhds hp₀_U, hhead_ev] with p hpU hphead z hz
  have htail_bound : ∀ q ∈ U,
      ‖Complex.hypergeometric1F2 1 (q.1 : ℂ) (q.2 : ℂ) z - ∑ n ∈ Finset.range N, term q z n‖ ≤
        ∑' k : ℕ, M (N + k) := by
    intro q hq
    have hsq := hterm_hasSum q hq z
    have hadd := hsq.summable.sum_add_tsum_nat_add N
    rw [hsq.tsum_eq] at hadd
    have hswap : (fun k : ℕ ↦ term q z (N + k)) = (fun k : ℕ ↦ term q z (k + N)) :=
      funext fun k ↦ by rw [add_comm]
    have hdiff : Complex.hypergeometric1F2 1 (q.1 : ℂ) (q.2 : ℂ) z -
        ∑ n ∈ Finset.range N, term q z n = ∑' k : ℕ, term q z (N + k) := by
      rw [hswap]; exact (eq_sub_of_add_eq' hadd).symm
    rw [hdiff]
    have hs_tail : Summable (fun k : ℕ ↦ term q z (N + k)) :=
      hsq.summable.comp_injective (fun a b hab ↦ by omega)
    have hM_tail : Summable (fun k : ℕ ↦ M (N + k)) :=
      hM_sum.comp_injective (fun a b hab ↦ by omega)
    exact (norm_tsum_le_tsum_norm hs_tail.norm).trans
      (hs_tail.norm.tsum_le_tsum (fun k ↦ hterm_le q hq z hz (N + k)) hM_tail)
  have hp_tail := htail_bound p hpU
  have hp₀_tail := htail_bound p₀ hp₀_U
  have hhead_norm : ‖∑ n ∈ Finset.range N, term p z n - ∑ n ∈ Finset.range N, term p₀ z n‖ <
      ε / 3 := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ n ∈ Finset.range N, (term p z n - term p₀ z n)‖
        ≤ ∑ n ∈ Finset.range N, ‖term p z n - term p₀ z n‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, ‖coeff p n - coeff p₀ n‖ * ‖z‖ ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [term]
          rw [← sub_mul, norm_mul, norm_pow]
      _ ≤ ∑ n ∈ Finset.range N, ‖coeff p n - coeff p₀ n‖ * R' ^ n := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hzR : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp hz).trans (le_max_left R 0)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR n) (norm_nonneg _)
      _ < ε / 3 := hphead
  rw [dist_eq_norm, norm_sub_rev]
  have htri : ‖Complex.hypergeometric1F2 1 (p.1 : ℂ) (p.2 : ℂ) z -
        Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ) z‖ ≤
      ‖Complex.hypergeometric1F2 1 (p.1 : ℂ) (p.2 : ℂ) z - ∑ n ∈ Finset.range N, term p z n‖ +
        ‖∑ n ∈ Finset.range N, term p z n - ∑ n ∈ Finset.range N, term p₀ z n‖ +
        ‖∑ n ∈ Finset.range N, term p₀ z n -
          Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ) z‖ := by
    calc ‖Complex.hypergeometric1F2 1 (p.1 : ℂ) (p.2 : ℂ) z -
            Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ) z‖
        ≤ ‖Complex.hypergeometric1F2 1 (p.1 : ℂ) (p.2 : ℂ) z - ∑ n ∈ Finset.range N, term p₀ z n‖ +
            ‖∑ n ∈ Finset.range N, term p₀ z n -
              Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ) z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (‖Complex.hypergeometric1F2 1 (p.1 : ℂ) (p.2 : ℂ) z - ∑ n ∈ Finset.range N, term p z n‖ +
            ‖∑ n ∈ Finset.range N, term p z n - ∑ n ∈ Finset.range N, term p₀ z n‖) +
            ‖∑ n ∈ Finset.range N, term p₀ z n -
              Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ) z‖ := by
          gcongr
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  calc ‖Complex.hypergeometric1F2 1 (p.1 : ℂ) (p.2 : ℂ) z -
          Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ) z‖
      ≤ ‖Complex.hypergeometric1F2 1 (p.1 : ℂ) (p.2 : ℂ) z - ∑ n ∈ Finset.range N, term p z n‖ +
          ‖∑ n ∈ Finset.range N, term p z n - ∑ n ∈ Finset.range N, term p₀ z n‖ +
          ‖∑ n ∈ Finset.range N, term p₀ z n - Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ) z‖ :=
        htri
    _ ≤ (∑' k : ℕ, M (N + k)) + ‖∑ n ∈ Finset.range N, term p z n -
          ∑ n ∈ Finset.range N, term p₀ z n‖ + (∑' k : ℕ, M (N + k)) := by
        gcongr
        rw [norm_sub_rev]
        exact hp₀_tail
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Locally uniform convergence on `ℂ` of `Complex.hypergeometric1F2 1 b₁ b₂` as
`(b₁, b₂) → (b₁₀, b₂₀)` in `(0, ∞)²`. -/
theorem tendstoLocallyUniformly_hypergeometric1F2 {b₁₀ b₂₀ : ℝ}
    (hb₁₀ : 0 < b₁₀) (hb₂₀ : 0 < b₂₀) :
    TendstoLocallyUniformly
      (fun (p : ℝ × ℝ) (z : ℂ) ↦ Complex.hypergeometric1F2 1 (p.1 : ℂ) (p.2 : ℂ) z)
      (Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ))
      (𝓝 (b₁₀, b₂₀)) := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (tendstoUniformlyOn_hypergeometric1F2_closedBall hb₁₀ hb₂₀ R).mono hR

/-- Hurwitz closure for `Complex.hypergeometric1F2 1 b₁₀ b₂₀` (`0 < b₁₀, 0 < b₂₀`): if
`(b₁_k, b₂_k) → (b₁₀, b₂₀)` with each `Complex.hypergeometric1F2 1 (b₁_k) (b₂_k)` having only
real zeros, then `Complex.hypergeometric1F2 1 b₁₀ b₂₀` has only negative real zeros and belongs
to `LaguerrePolyaPlus` (`Lommel.tex:535`). -/
theorem hypergeometric1F2_lp_of_tendsto {b₁₀ b₂₀ : ℝ} (hb₁₀ : 0 < b₁₀) (hb₂₀ : 0 < b₂₀)
    {b₁ b₂ : ℕ → ℝ} (hb₁_pos : ∀ k, 0 < b₁ k) (hb₂_pos : ∀ k, 0 < b₂ k)
    (htend₁ : Tendsto b₁ atTop (𝓝 b₁₀)) (htend₂ : Tendsto b₂ atTop (𝓝 b₂₀))
    (hzeros : ∀ k (w : ℂ),
      Complex.hypergeometric1F2 1 (b₁ k : ℂ) (b₂ k : ℂ) w = 0 → w.im = 0) :
    (∀ w : ℂ, Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ) w = 0 →
      w.im = 0 ∧ w.re < 0) ∧
    LaguerrePolyaPlus (Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ)) := by
  let F : ℕ → ℂ → ℂ := fun k z ↦ Complex.hypergeometric1F2 1 (b₁ k : ℂ) (b₂ k : ℂ) z
  let f : ℂ → ℂ := Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ)
  have hf_an : AnalyticOnNhd ℂ f Set.univ :=
    Complex.analyticOnNhd_hypergeometric1F2 1 (real_pos_add_nat_ne_zero hb₁₀)
      (real_pos_add_nat_ne_zero hb₂₀)
  have hf_diff : Differentiable ℂ f := analyticOnNhd_univ_iff_differentiable.mp hf_an
  have hloc : TendstoLocallyUniformly F f atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    have ht := tendstoLocallyUniformly_iff_forall_isCompact.mp
      (tendstoLocallyUniformly_hypergeometric1F2 hb₁₀ hb₂₀) K hK
    change ∀ u ∈ uniformity ℂ, ∀ᶠ k : ℕ in atTop, ∀ x ∈ K,
      (Complex.hypergeometric1F2 1 (b₁₀ : ℂ) (b₂₀ : ℂ) x,
        Complex.hypergeometric1F2 1 (b₁ k : ℂ) (b₂ k : ℂ) x) ∈ u
    intro u hu
    have ht' := ht u hu
    rw [nhds_prod_eq] at ht'
    exact (htend₁.prodMk htend₂).eventually ht'
  have hF_diff : ∀ k : ℕ, Differentiable ℂ (F k) := fun k ↦
    analyticOnNhd_univ_iff_differentiable.mp (Complex.analyticOnNhd_hypergeometric1F2 1
      (real_pos_add_nat_ne_zero (hb₁_pos k)) (real_pos_add_nat_ne_zero (hb₂_pos k)))
  have hnot_zero : ∀ s : ℝ, s ≠ 0 → ∃ n : ℕ, f (((s / (n + 1 : ℝ) : ℝ) : ℂ) * I) ≠ 0 := by
    intro s _
    have htend0 : Tendsto (fun n : ℕ ↦ ((s / (n + 1 : ℝ) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
      have hre : Tendsto (fun n : ℕ ↦ s / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).mul_const I
    have hflim : Tendsto (fun n : ℕ ↦ f (((s / (n + 1 : ℝ) : ℝ) : ℂ) * I)) atTop (𝓝 1) := by
      have h0 : f 0 = 1 := by simp [f]
      have hc := hf_diff.continuous.continuousAt.tendsto.comp htend0
      rw [h0] at hc
      exact hc
    exact (hflim.eventually (isOpen_ne.mem_nhds one_ne_zero)).exists
  have hhalf_ne : ∀ (s : ℝ) (hs : s ≠ 0) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
      (hm : ∀ n : ℕ, ((s / (n + 1 : ℝ) : ℝ) : ℂ) * I ∈ Ω)
      (havoid : ∀ k (w : ℂ), w ∈ Ω → F k w ≠ 0), ∀ w ∈ Ω, f w ≠ 0 := by
    intro s hs Ω hΩ hconn hm havoid
    have hF' : ∀ᶠ k : ℕ in atTop, DifferentiableOn ℂ (F k) Ω :=
      Eventually.of_forall fun k ↦ (hF_diff k).differentiableOn
    have hne' : ∃ᶠ k : ℕ in atTop, ∀ w ∈ Ω, F k w ≠ 0 :=
      Eventually.frequently (Eventually.of_forall havoid)
    rcases TauCeti.hurwitz hΩ hconn hF' (hloc.tendstoLocallyUniformlyOn (s := Ω)) hne' with h | h0
    · exact h
    · obtain ⟨n, hn⟩ := hnot_zero s hs
      exact absurd (h0 _ (hm n)) hn
  have hpos_im : ∀ w : ℂ, 0 < w.im → f w ≠ 0 :=
    hhalf_ne 1 one_ne_zero (isOpen_lt continuous_const Complex.continuous_im)
      (convex_halfSpace_im_gt 0).isPreconnected
      (fun n ↦ by simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]; positivity)
      (fun k w hw h0 ↦ absurd (hzeros k w h0) (ne_of_gt hw))
  have hneg_im : ∀ w : ℂ, w.im < 0 → f w ≠ 0 :=
    hhalf_ne (-1) (by norm_num) (isOpen_lt Complex.continuous_im continuous_const)
      (convex_halfSpace_im_lt 0).isPreconnected
      (fun n ↦ by
        simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact div_neg_of_neg_of_pos (by norm_num) hpos)
      (fun k w hw h0 ↦ absurd (hzeros k w h0) (ne_of_lt hw))
  have hzeros_all : ∀ w : ℂ, f w = 0 → w.im = 0 ∧ w.re < 0 := by
    intro w hw
    have him : w.im = 0 := by
      rcases lt_trichotomy w.im 0 with hlt | heq | hgt
      · exact absurd hw (hneg_im w hlt)
      · exact heq
      · exact absurd hw (hpos_im w hgt)
    refine ⟨him, ?_⟩
    by_contra hre_nn
    push Not at hre_nn
    have hweq : w = (w.re : ℂ) := Complex.ext rfl him
    have hpos_real := Real.hypergeometric1F2_pos_of_nonneg (a := 1) (b₁ := b₁₀) (b₂ := b₂₀)
      zero_le_one hb₁₀ hb₂₀ hre_nn
    have hfeq : f w = (Real.hypergeometric1F2 1 b₁₀ b₂₀ w.re : ℂ) := by
      dsimp [f]
      rw [hweq]
      simpa using Real.complex_hypergeometric1F2_ofReal 1 b₁₀ b₂₀ w.re
    rw [hfeq, Complex.ofReal_eq_zero] at hw
    linarith
  have ho : TauCeti.OrderLE f (1 / 2) :=
    orderLE_hypergeometric1F2 (real_pos_add_nat_ne_zero hb₁₀) (real_pos_add_nat_ne_zero hb₂₀)
  refine ⟨hzeros_all, laguerrePolyaPlus_of_orderLE_lt_one (by norm_num) (by norm_num) hf_diff ?_ ?_
    ho hzeros_all⟩
  · simp
  · simp

/-! ### 3. Closed Trigonometric Cases `sin` and `cos` -/

private lemma ascPochhammer_three_halves_mul (n : ℕ) :
    (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (3 / 2 : ℝ) * (n ! : ℝ) = ((2 * n + 1)! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have halg : (4 : ℝ) ^ k * 4 * ((ascPochhammer ℝ k).eval (3 / 2) * (3 / 2 + k)) *
        ((k + 1) * (k ! : ℝ)) =
        (2 * k + 3) * (2 * k + 2) *
          ((4 : ℝ) ^ k * (ascPochhammer ℝ k).eval (3 / 2) * (k ! : ℝ)) := by
      ring
    rw [halg, ih]
    have hfac : (2 * (k + 1) + 1)! = (2 * k + 3) * (2 * k + 2) * (2 * k + 1)! := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
      ring
    rw [hfac]
    push_cast
    ring

private lemma ascPochhammer_half_mul (n : ℕ) :
    (4 : ℝ) ^ n * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have halg : (4 : ℝ) ^ k * 4 * ((ascPochhammer ℝ k).eval (1 / 2) * (1 / 2 + k)) *
        ((k + 1) * (k ! : ℝ)) =
        (2 * k + 2) * (2 * k + 1) *
          ((4 : ℝ) ^ k * (ascPochhammer ℝ k).eval (1 / 2) * (k ! : ℝ)) := by
      ring
    rw [halg, ih]
    have hfac : (2 * (k + 1))! = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hfac]
    push_cast
    ring

/-- Closed form `w * ₁F₂(1; 1, 3/2; -w^2 / 4) = sin w` (`Lommel.tex:518`). -/
theorem mul_hypergeometric1F2_one_three_halves_eq_sin (w : ℂ) :
    w * Complex.hypergeometric1F2 1 1 (3 / 2 : ℂ) (-(w ^ 2) / 4) = Complex.sin w := by
  have hb1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := real_pos_add_nat_ne_zero zero_lt_one
  have hb2 : ∀ n : ℕ, (3 / 2 : ℂ) + n ≠ 0 := by
    simpa using real_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 3 / 2)
  have hsum := (Complex.hasSum_hypergeometric1F2 1 hb1 hb2 (-(w ^ 2) / 4)).mul_left w
  have hsin := Complex.hasSum_sin w
  refine hsum.unique (hsin.congr_fun fun n ↦ ?_)
  have h1 : (ascPochhammer ℂ n).eval 1 = (n ! : ℂ) := ascPochhammer_eval_one_lp ℂ n
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h32 : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by push_cast; rfl
  have hpoc : (4 : ℂ) ^ n * (ascPochhammer ℂ n).eval (3 / 2 : ℂ) * (n ! : ℂ) =
      ((2 * n + 1)! : ℂ) := by
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) (ascPochhammer_three_halves_mul n)
    push_cast at hc
    rwa [ofReal_ascPochhammer_eval_lp (3 / 2 : ℝ) n, h32] at hc
  have hpoc_ne : (ascPochhammer ℂ n).eval (3 / 2 : ℂ) ≠ 0 := ascPochhammer_eval_ne_zero_lp hb2 n
  have h4_ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hfac_ne : ((2 * n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [h1, div_pow, show -(w ^ 2) = (-1 : ℂ) * w ^ 2 by ring, mul_pow, ← pow_mul, ← hpoc]
  field_simp [hn_ne, hpoc_ne, h4_ne, hfac_ne]
  ring

/-- Exact zeros of `₁F₂(1; 1, 3/2; z)`: all zeros are real `< 0`, simple, and equal
`-(k * π)^2 / 4` for `k ≥ 1`. -/
theorem hypergeometric1F2_one_three_halves_zeros :
    (∀ w : ℂ, Complex.hypergeometric1F2 1 1 (3 / 2 : ℂ) w = 0 →
      w.im = 0 ∧ w.re < 0 ∧ deriv (Complex.hypergeometric1F2 1 1 (3 / 2 : ℂ)) w ≠ 0) ∧
    (∀ M : ℝ, ∃ x : ℝ, x < M ∧ x < 0 ∧
      Complex.hypergeometric1F2 1 1 (3 / 2 : ℂ) (x : ℂ) = 0) := by
  let F : ℂ → ℂ := Complex.hypergeometric1F2 1 1 (3 / 2 : ℂ)
  have hb1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := real_pos_add_nat_ne_zero zero_lt_one
  have hb2 : ∀ n : ℕ, (3 / 2 : ℂ) + n ≠ 0 := by
    simpa using real_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 3 / 2)
  have hF_diff : Differentiable ℂ F :=
    analyticOnNhd_univ_iff_differentiable.mp (Complex.analyticOnNhd_hypergeometric1F2 1 hb1 hb2)
  refine ⟨fun w hw ↦ ?_, fun M ↦ ?_⟩
  · have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.hypergeometric1F2_zero_right] at hw
      exact one_ne_zero hw
    obtain ⟨u, hu⟩ := (IsAlgClosed.isSquare (-4 * w)).exists_sq
    have hu_sq : u ^ 2 = -4 * w := hu.symm
    have hu_w : -(u ^ 2) / 4 = w := by rw [hu_sq]; ring
    have hu_ne : u ≠ 0 := fun hu0 ↦ by
      rw [hu0, zero_pow two_ne_zero, neg_zero, zero_div] at hu_w
      exact hw_ne hu_w.symm
    have hsin_u : Complex.sin u = 0 := by
      rw [← mul_hypergeometric1F2_one_three_halves_eq_sin u, hu_w, hw, mul_zero]
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin_u
    have hk_ne : k ≠ 0 := fun hk0 ↦ by
      rw [hk0, Int.cast_zero, zero_mul] at hk
      exact hu_ne hk
    have hu_real : u = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by
      rw [hk]; push_cast; rfl
    have hw_eq : w = ((-(((k : ℝ) * Real.pi) ^ 2 / 4) : ℝ) : ℂ) := by
      rw [← hu_w, hu_real]; push_cast; ring
    have hw_im : w.im = 0 := by rw [hw_eq, Complex.ofReal_im]
    have hw_re : w.re < 0 := by
      rw [hw_eq, Complex.ofReal_re]
      have hk_r : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk_ne
      have hk_sq : 0 < ((k : ℝ) * Real.pi) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hk_r Real.pi_pos.ne')
      linarith
    have hH_deriv : HasDerivAt (fun t : ℂ ↦ t * F (-(t ^ 2) / 4))
        (F w + u * (deriv F w * (-u / 2))) u := by
      have harg : HasDerivAt (fun t : ℂ ↦ -(t ^ 2) / 4) (-u / 2) u := by
        have h := ((hasDerivAt_pow 2 u).neg).div_const (4 : ℂ)
        refine h.congr_deriv ?_
        ring
      have hcomp := (hF_diff (-(u ^ 2) / 4)).hasDerivAt.comp u harg
      rw [hu_w] at hcomp
      refine ((hasDerivAt_id u).mul hcomp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        |>.congr_deriv ?_
      simp [hu_w]
    have hH_eq : (fun t : ℂ ↦ t * F (-(t ^ 2) / 4)) = Complex.sin :=
      funext mul_hypergeometric1F2_one_three_halves_eq_sin
    rw [hH_eq] at hH_deriv
    have hcos_eq : F w + u * (deriv F w * (-u / 2)) = Complex.cos u :=
      hH_deriv.unique (Complex.hasDerivAt_sin u)
    have hFw : F w = 0 := hw
    rw [hFw, zero_add] at hcos_eq
    have hcos_ne : Complex.cos u ≠ 0 := fun hc0 ↦ by
      have hid := Complex.sin_sq_add_cos_sq u
      rw [hsin_u, hc0] at hid
      norm_num at hid
    have hd_ne : deriv F w ≠ 0 := fun hd0 ↦ by
      rw [hd0, zero_mul, mul_zero] at hcos_eq
      exact hcos_ne hcos_eq.symm
    exact ⟨hw_im, hw_re, hd_ne⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt (Real.sqrt (max (-4 * M) 1) / Real.pi)
    have hk_pos : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
    let x : ℝ := -(((k : ℝ) * Real.pi) ^ 2 / 4)
    have hk_pi : Real.sqrt (max (-4 * M) 1) < (k : ℝ) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp hk
    have hsq_gt : max (-4 * M) 1 < ((k : ℝ) * Real.pi) ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (max (-4 * M) 1) := Real.sqrt_nonneg _
      nlinarith [Real.sq_sqrt (show 0 ≤ max (-4 * M) 1 by positivity)]
    have hx_lt_M : x < M := by
      dsimp [x]
      linarith [le_max_left (-4 * M) 1]
    have hx_neg : x < 0 := by
      dsimp [x]
      have : 0 < ((k : ℝ) * Real.pi) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hk_pos.ne' Real.pi_pos.ne')
      linarith
    refine ⟨x, hx_lt_M, hx_neg, ?_⟩
    have hsin0 : Complex.sin (((k : ℝ) * Real.pi : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sin, show (k : ℝ) * Real.pi = ((k : ℤ) : ℝ) * Real.pi by simp,
        Real.sin_int_mul_pi, Complex.ofReal_zero]
    have hmul := mul_hypergeometric1F2_one_three_halves_eq_sin (((k : ℝ) * Real.pi : ℝ) : ℂ)
    rw [hsin0] at hmul
    have harg : -((((k : ℝ) * Real.pi : ℝ) : ℂ) ^ 2) / 4 = (x : ℂ) := by
      dsimp [x]; push_cast; ring
    rw [harg] at hmul
    have hne0 : (((k : ℝ) * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hk_pos.ne' Real.pi_pos.ne')
    exact (mul_eq_zero.mp hmul).resolve_left hne0

/-- Closed form `₁F₂(1; 1/2, 1; -w^2 / 4) = cos w` (`Lommel.tex:518`). -/
theorem hypergeometric1F2_half_one_eq_cos (w : ℂ) :
    Complex.hypergeometric1F2 1 (1 / 2 : ℂ) 1 (-(w ^ 2) / 4) = Complex.cos w := by
  have hb1 : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 := by
    simpa using real_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
  have hb2 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := real_pos_add_nat_ne_zero zero_lt_one
  have hsum := Complex.hasSum_hypergeometric1F2 1 hb1 hb2 (-(w ^ 2) / 4)
  have hcos := Complex.hasSum_cos w
  refine hsum.unique (hcos.congr_fun fun n ↦ ?_)
  have h1 : (ascPochhammer ℂ n).eval 1 = (n ! : ℂ) := ascPochhammer_eval_one_lp ℂ n
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  have hpoc : (4 : ℂ) ^ n * (ascPochhammer ℂ n).eval (1 / 2 : ℂ) * (n ! : ℂ) = ((2 * n)! : ℂ) := by
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) (ascPochhammer_half_mul n)
    push_cast at hc
    rwa [ofReal_ascPochhammer_eval_lp (1 / 2 : ℝ) n, h12] at hc
  have hpoc_ne : (ascPochhammer ℂ n).eval (1 / 2 : ℂ) ≠ 0 := ascPochhammer_eval_ne_zero_lp hb1 n
  have h4_ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hfac_ne : ((2 * n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [h1, div_pow, show -(w ^ 2) = (-1 : ℂ) * w ^ 2 by ring, mul_pow, ← pow_mul, ← hpoc]
  field_simp [hn_ne, hpoc_ne, h4_ne, hfac_ne]

/-- Exact zeros of `₁F₂(1; 1/2, 1; z)`: all zeros are real `< 0`, simple, and equal
`-((2 * k + 1) * π)^2 / 16` for `k : ℕ`. -/
theorem hypergeometric1F2_half_one_zeros :
    (∀ w : ℂ, Complex.hypergeometric1F2 1 (1 / 2 : ℂ) 1 w = 0 →
      w.im = 0 ∧ w.re < 0 ∧ deriv (Complex.hypergeometric1F2 1 (1 / 2 : ℂ) 1) w ≠ 0) ∧
    (∀ M : ℝ, ∃ x : ℝ, x < M ∧ x < 0 ∧
      Complex.hypergeometric1F2 1 (1 / 2 : ℂ) 1 (x : ℂ) = 0) := by
  let G : ℂ → ℂ := Complex.hypergeometric1F2 1 (1 / 2 : ℂ) 1
  have hb1 : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 := by
    simpa using real_pos_add_nat_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
  have hb2 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := real_pos_add_nat_ne_zero zero_lt_one
  have hG_diff : Differentiable ℂ G :=
    analyticOnNhd_univ_iff_differentiable.mp (Complex.analyticOnNhd_hypergeometric1F2 1 hb1 hb2)
  refine ⟨fun w hw ↦ ?_, fun M ↦ ?_⟩
  · have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.hypergeometric1F2_zero_right] at hw
      exact one_ne_zero hw
    obtain ⟨u, hu⟩ := (IsAlgClosed.isSquare (-4 * w)).exists_sq
    have hu_sq : u ^ 2 = -4 * w := hu.symm
    have hu_w : -(u ^ 2) / 4 = w := by rw [hu_sq]; ring
    have hcos_u : Complex.cos u = 0 := by
      rw [← hypergeometric1F2_half_one_eq_cos u, hu_w, hw]
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos_u
    have hu_real : u = ((((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ)) : ℂ) := by
      rw [hk]; push_cast; rfl
    have hk_ne : (2 * (k : ℝ) + 1) ≠ 0 := by
      intro h0
      have : (k : ℝ) = -1 / 2 := by linarith
      have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h0
      omega
    have hw_eq : w = ((-(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 / 4) : ℝ) : ℂ) := by
      rw [← hu_w, hu_real]; push_cast; ring
    have hw_im : w.im = 0 := by rw [hw_eq, Complex.ofReal_im]
    have hw_re : w.re < 0 := by
      rw [hw_eq, Complex.ofReal_re]
      have hsq : 0 < ((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 :=
        sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero hk_ne Real.pi_pos.ne') two_ne_zero)
      linarith
    have hH_deriv : HasDerivAt (fun t : ℂ ↦ G (-(t ^ 2) / 4)) (deriv G w * (-u / 2)) u := by
      have harg : HasDerivAt (fun t : ℂ ↦ -(t ^ 2) / 4) (-u / 2) u := by
        have h := ((hasDerivAt_pow 2 u).neg).div_const (4 : ℂ)
        refine h.congr_deriv ?_
        ring
      have hcomp := (hG_diff (-(u ^ 2) / 4)).hasDerivAt.comp u harg
      simpa only [Function.comp_def, hu_w] using hcomp
    have hH_eq : (fun t : ℂ ↦ G (-(t ^ 2) / 4)) = Complex.cos :=
      funext hypergeometric1F2_half_one_eq_cos
    rw [hH_eq] at hH_deriv
    have hsin_eq : deriv G w * (-u / 2) = -Complex.sin u :=
      hH_deriv.unique (Complex.hasDerivAt_cos u)
    have hsin_ne : Complex.sin u ≠ 0 := fun hs0 ↦ by
      have hid := Complex.sin_sq_add_cos_sq u
      rw [hs0, hcos_u] at hid
      norm_num at hid
    have hd_ne : deriv G w ≠ 0 := fun hd0 ↦ by
      rw [hd0, zero_mul] at hsin_eq
      exact hsin_ne (neg_eq_zero.mp hsin_eq.symm)
    exact ⟨hw_im, hw_re, hd_ne⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt (Real.sqrt (max (-4 * M) 1) / Real.pi)
    let x : ℝ := -(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 / 4)
    have hk_pi : Real.sqrt (max (-4 * M) 1) < (k : ℝ) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp hk
    have h2k_pi : Real.sqrt (max (-4 * M) 1) < (2 * (k : ℝ) + 1) * Real.pi / 2 := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : Real.pi / 2 ≤ (2 * (k : ℝ) + 1) * Real.pi / 2 := by
        nlinarith [Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hsq_gt : max (-4 * M) 1 < ((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (max (-4 * M) 1) := Real.sqrt_nonneg _
      nlinarith [Real.sq_sqrt (show 0 ≤ max (-4 * M) 1 by positivity)]
    have hx_lt_M : x < M := by
      dsimp [x]
      linarith [le_max_left (-4 * M) 1]
    have hx_neg : x < 0 := by
      dsimp [x]
      have hpos_r : 0 < (2 * (k : ℝ) + 1) * Real.pi / 2 := by positivity
      have : 0 < ((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 := sq_pos_of_pos hpos_r
      linarith
    refine ⟨x, hx_lt_M, hx_neg, ?_⟩
    have hcos0 : Complex.cos ((((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ)) : ℂ) = 0 := by
      rw [← Complex.ofReal_cos, show (2 * (k : ℝ) + 1) * Real.pi / 2 =
          (k : ℝ) * Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
        show (k : ℝ) * Real.pi = ((k : ℤ) : ℝ) * Real.pi by simp, Real.sin_int_mul_pi, neg_zero,
        Complex.ofReal_zero]
    have harg : -(((((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) ^ 2)) / 4 = (x : ℂ) := by
      dsimp [x]; push_cast; ring
    have hc := hypergeometric1F2_half_one_eq_cos ((((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ)) : ℂ)
    rw [harg, hcos0] at hc
    exact hc

/-! ### 4. `b₁`-Shift Differential Identity, Hurwitz Realness, and Rolle Step -/

/-- Exact contiguous differential identity for `₁F₂(1; b₁, b₂; z)`:
`b₁ * ₁F₂(1; b₁, b₂; z) = b₁ * ₁F₂(1; b₁ + 1, b₂; z) + z * deriv (₁F₂(1; b₁ + 1, b₂)) z`. -/
theorem hypergeometric1F2_b1_shift {b₁ b₂ : ℂ} (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0)
    (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (z : ℂ) :
    b₁ * Complex.hypergeometric1F2 1 b₁ b₂ z =
      b₁ * Complex.hypergeometric1F2 1 (b₁ + 1) b₂ z +
        z * deriv (Complex.hypergeometric1F2 1 (b₁ + 1) b₂) z := by
  have hb₁' : ∀ n : ℕ, (b₁ + 1) + n ≠ 0 := fun n h ↦ by
    apply hb₁ (n + 1)
    push_cast
    linear_combination h
  have hb₁'' : ∀ n : ℕ, (b₁ + 2) + n ≠ 0 := fun n h ↦ by
    apply hb₁ (n + 2)
    push_cast
    linear_combination h
  have hb₂' : ∀ n : ℕ, (b₂ + 1) + n ≠ 0 := fun n h ↦ by
    apply hb₂ (n + 1)
    push_cast
    linear_combination h
  have hderiv : deriv (Complex.hypergeometric1F2 1 (b₁ + 1) b₂) z =
      1 / ((b₁ + 1) * b₂) * Complex.hypergeometric1F2 2 (b₁ + 2) (b₂ + 1) z := by
    simpa only [show (1 : ℂ) + 1 = 2 by norm_num, show b₁ + 1 + 1 = b₁ + 2 by ring] using
      Complex.deriv_hypergeometric1F2 1 hb₁' hb₂ z
  rw [hderiv]
  have hL := (Complex.hasSum_hypergeometric1F2 1 hb₁ hb₂ z).mul_left b₁
  have hR1 := (Complex.hasSum_hypergeometric1F2 1 hb₁' hb₂ z).mul_left b₁
  have hR2 := (Complex.hasSum_hypergeometric1F2 2 hb₁'' hb₂' z).mul_left (z * (1 / ((b₁ + 1) * b₂)))
  have hL_split := (hasSum_nat_add_iff' 1).mpr hL
  have hR1_split := (hasSum_nat_add_iff' 1).mpr hR1
  simp only [Finset.sum_range_one, ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one,
    pow_zero, mul_one, div_one] at hL_split hR1_split
  have hR2' : HasSum (fun n : ℕ ↦
      b₁ * ((ascPochhammer ℂ (n + 1)).eval 1 /
          ((ascPochhammer ℂ (n + 1)).eval b₁ * (ascPochhammer ℂ (n + 1)).eval b₂ * ((n + 1)! : ℂ)) *
          z ^ (n + 1)) -
        b₁ * ((ascPochhammer ℂ (n + 1)).eval 1 /
          ((ascPochhammer ℂ (n + 1)).eval (b₁ + 1) * (ascPochhammer ℂ (n + 1)).eval b₂ *
            ((n + 1)! : ℂ)) * z ^ (n + 1)))
      (z * (1 / ((b₁ + 1) * b₂)) * Complex.hypergeometric1F2 2 (b₁ + 2) (b₂ + 1) z) := by
    refine hR2.congr_fun fun n ↦ ?_
    have ha2 : (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1)! : ℂ) := by
      have := ascPochhammer_succ_left_eval_lp 1 n
      rw [show (1 : ℂ) + 1 = 2 by norm_num, ascPochhammer_eval_one_lp ℂ (n + 1), one_mul] at this
      exact this.symm
    have ha1 : (ascPochhammer ℂ (n + 1)).eval (1 : ℂ) = ((n + 1)! : ℂ) :=
      ascPochhammer_eval_one_lp ℂ (n + 1)
    have hpb1_succ : (ascPochhammer ℂ (n + 1)).eval b₁ =
        b₁ * (ascPochhammer ℂ n).eval (b₁ + 1) := ascPochhammer_succ_left_eval_lp b₁ n
    have hpb1'_succ : (ascPochhammer ℂ (n + 1)).eval (b₁ + 1) =
        (b₁ + 1) * (ascPochhammer ℂ n).eval (b₁ + 2) := by
      simpa only [show b₁ + 1 + 1 = b₁ + 2 by ring] using
        ascPochhammer_succ_left_eval_lp (b₁ + 1) n
    have hpb1_add : (ascPochhammer ℂ (n + 1)).eval (b₁ + 1) =
        (ascPochhammer ℂ n).eval (b₁ + 1) * (b₁ + 1 + n) :=
      ascPochhammer_succ_eval n (b₁ + 1)
    have hpb2_succ : (ascPochhammer ℂ (n + 1)).eval b₂ =
        b₂ * (ascPochhammer ℂ n).eval (b₂ + 1) := ascPochhammer_succ_left_eval_lp b₂ n
    have hb1_0 : b₁ ≠ 0 := by simpa using hb₁ 0
    have hb1_1 : b₁ + 1 ≠ 0 := by simpa using hb₁' 0
    have hb2_0 : b₂ ≠ 0 := by simpa using hb₂ 0
    have hfac_n : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hfac_n1 : ((n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp1 : (ascPochhammer ℂ n).eval (b₁ + 1) ≠ 0 := ascPochhammer_eval_ne_zero_lp hb₁' n
    have hp1' : (ascPochhammer ℂ n).eval (b₁ + 2) ≠ 0 := ascPochhammer_eval_ne_zero_lp hb₁'' n
    have hp2' : (ascPochhammer ℂ n).eval (b₂ + 1) ≠ 0 := ascPochhammer_eval_ne_zero_lp hb₂' n
    have hb1_1n : b₁ + 1 + (n : ℂ) ≠ 0 := hb₁' n
    have hident : (b₁ + 1) * (ascPochhammer ℂ n).eval (b₁ + 2) =
        (ascPochhammer ℂ n).eval (b₁ + 1) * (b₁ + 1 + n) := by
      rw [← hpb1'_succ, hpb1_add]
    rw [ha2, ha1, hpb2_succ, hpb1_succ, hpb1'_succ, hident, pow_succ', Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    field_simp [hb1_0, hb1_1, hb2_0, hfac_n, hfac_n1, hp1, hp1', hp2', hb1_1n]
    linear_combination (z * z ^ n * ((n : ℂ) + 1)) * hident
  have hcomb := hR1_split.add hR2'
  have hsum_eq :
      (fun n : ℕ ↦
        b₁ * ((ascPochhammer ℂ (n + 1)).eval 1 /
          ((ascPochhammer ℂ (n + 1)).eval (b₁ + 1) * (ascPochhammer ℂ (n + 1)).eval b₂ *
            ((n + 1)! : ℂ)) * z ^ (n + 1)) +
        (b₁ * ((ascPochhammer ℂ (n + 1)).eval 1 /
          ((ascPochhammer ℂ (n + 1)).eval b₁ * (ascPochhammer ℂ (n + 1)).eval b₂ * ((n + 1)! : ℂ)) *
          z ^ (n + 1)) -
        b₁ * ((ascPochhammer ℂ (n + 1)).eval 1 /
          ((ascPochhammer ℂ (n + 1)).eval (b₁ + 1) * (ascPochhammer ℂ (n + 1)).eval b₂ *
            ((n + 1)! : ℂ)) * z ^ (n + 1)))) =
      (fun n : ℕ ↦
        b₁ * ((ascPochhammer ℂ (n + 1)).eval 1 /
          ((ascPochhammer ℂ (n + 1)).eval b₁ * (ascPochhammer ℂ (n + 1)).eval b₂ * ((n + 1)! : ℂ)) *
          z ^ (n + 1))) := by
    ext n; ring
  rw [hsum_eq] at hcomb
  have heq := hL_split.unique hcomb
  linear_combination heq

/-- Real `b₁`-shift differential identity on `ℝ`. -/
theorem real_hypergeometric1F2_b1_shift {b₁ b₂ : ℝ} (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0)
    (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) (x : ℝ) :
    b₁ * Real.hypergeometric1F2 1 b₁ b₂ x =
      b₁ * Real.hypergeometric1F2 1 (b₁ + 1) b₂ x +
        x * deriv (Real.hypergeometric1F2 1 (b₁ + 1) b₂) x := by
  have hb₁c : ∀ n : ℕ, (b₁ : ℂ) + n ≠ 0 := fun n h ↦
    hb₁ n (by simpa using congrArg Complex.re h)
  have hb₁c' : ∀ n : ℕ, ((b₁ + 1 : ℝ) : ℂ) + n ≠ 0 := fun n h ↦ by
    apply hb₁ (n + 1)
    have hre := congrArg Complex.re h
    simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
    push_cast; linarith
  have hb₂c : ∀ n : ℕ, (b₂ : ℂ) + n ≠ 0 := fun n h ↦
    hb₂ n (by simpa using congrArg Complex.re h)
  have hb₁r' : ∀ n : ℕ, (b₁ + 1) + n ≠ 0 := fun n h ↦ by
    apply hb₁ (n + 1); push_cast; linarith
  have hc := congrArg Complex.re (hypergeometric1F2_b1_shift hb₁c hb₂c (x : ℂ))
  have hd_eq : (deriv (Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ)) (x : ℂ)).re =
      deriv (Real.hypergeometric1F2 1 (b₁ + 1) b₂) x := by
    rw [show ((b₁ : ℂ) + 1) = ((b₁ + 1 : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.deriv_hypergeometric1F2 1 hb₁c' hb₂c (x : ℂ),
      Real.deriv_hypergeometric1F2 1 hb₁r' hb₂ x]
    have h1 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    have h2 : (((b₁ + 1 : ℝ) : ℂ) + 1) = ((b₁ + 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : ((b₂ : ℂ) + 1) = ((b₂ + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [show (1 : ℂ) + 1 = 2 by norm_num, h1, h2, h3,
      Real.complex_hypergeometric1F2_ofReal 2 (b₁ + 2) (b₂ + 1) x]
    have h4 : (1 : ℂ) / (((b₁ + 1 : ℝ) : ℂ) * (b₂ : ℂ)) *
          ((Real.hypergeometric1F2 2 (b₁ + 2) (b₂ + 1) x : ℝ) : ℂ) =
        (((1 : ℝ) / ((b₁ + 1) * b₂) * Real.hypergeometric1F2 2 (b₁ + 2) (b₂ + 1) x : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h4, Complex.ofReal_re]
    ring_nf
  have hL : (Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) (x : ℂ)) =
      (Real.hypergeometric1F2 1 b₁ b₂ x : ℂ) :=
    Real.complex_hypergeometric1F2_ofReal 1 b₁ b₂ x
  have hR : (Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ) (x : ℂ)) =
      (Real.hypergeometric1F2 1 (b₁ + 1) b₂ x : ℂ) := by
    rw [show ((b₁ : ℂ) + 1) = ((b₁ + 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Real.complex_hypergeometric1F2_ofReal 1 (b₁ + 1) b₂ x
  rw [hL, hR] at hc
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, sub_zero] at hc
  rw [hd_eq] at hc
  exact hc

/-- If `b₁, b₂ : ℝ` (`b₁ ≠ 0`, `b₁, b₂ ∉ -ℕ`) and `₁F₂(1; b₁ + 1, b₂)` has at least one zero
and all its zeros are strictly negative real, then every complex zero of `₁F₂(1; b₁, b₂)` is
real (`Lommel.tex:518-520`). -/
theorem hypergeometric1F2_zeros_real_shift_down {b₁ b₂ : ℝ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0)
    (hex : ∃ w₀ : ℂ, Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ) w₀ = 0)
    (hzeros : ∀ w : ℂ, Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ) w = 0 →
      w.im = 0 ∧ w.re < 0) :
    ∀ w : ℂ, Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ) w = 0 → w.im = 0 := by
  have hb₁c : ∀ n : ℕ, (b₁ : ℂ) + n ≠ 0 := fun n h ↦
    hb₁ n (by simpa using congrArg Complex.re h)
  have hb₁c' : ∀ n : ℕ, ((b₁ : ℂ) + 1) + n ≠ 0 := fun n h ↦ by
    apply hb₁ (n + 1)
    have hre := congrArg Complex.re h
    simp only [add_re, ofReal_re, Complex.one_re, natCast_re, zero_re] at hre
    push_cast; linarith
  have hb₂c : ∀ n : ℕ, (b₂ : ℂ) + n ≠ 0 := fun n h ↦
    hb₂ n (by simpa using congrArg Complex.re h)
  let f : ℂ → ℂ := Complex.hypergeometric1F2 1 (b₁ : ℂ) (b₂ : ℂ)
  let g : ℂ → ℂ := Complex.hypergeometric1F2 1 ((b₁ : ℂ) + 1) (b₂ : ℂ)
  have hg_diff : Differentiable ℂ g :=
    analyticOnNhd_univ_iff_differentiable.mp (Complex.analyticOnNhd_hypergeometric1F2 1 hb₁c' hb₂c)
  have hg0 : g 0 ≠ 0 := by
    simp [g]
  have hg_ne : g ≠ 0 := fun h ↦ hg0 (by simp [h])
  have hg_ord : TauCeti.OrderLE g (1 / 2) := orderLE_hypergeometric1F2 hb₁c' hb₂c
  have hfac := eq_zero_mul_divisorCanonicalProduct_of_orderLE_lt_one
    (by norm_num) (by norm_num) hg_diff hg0 hg_ord
  let D : ℂ → ℕ := Complex.nonzeroZeroDivisor g
  have hD : Complex.IsCanonicalDivisor D := Complex.isCanonicalDivisor_nonzeroZeroDivisor g
  have hsum :
      Summable (fun u : Function.support D ↦ (D u : ℝ) * ‖(u : ℂ)‖ ^ (-(↑(0 : ℕ) + 1 : ℝ))) := by
    have hs := Complex.summable_nonzeroZeroDivisor_mul_norm_rpow hg_diff hg_ne hg_ord
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [D] using hs
  have hg_eq_prod : ∀ z : ℂ, g z = Complex.divisorCanonicalProduct 0 D z := fun z ↦ by
    have hz := hfac z
    simpa [g] using hz
  have hloc : TendstoLocallyUniformlyOn
      (fun (s : Finset (Function.support D)) (z : ℂ) ↦
        ∏ u ∈ s, Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u)
      g atTop Set.univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hK_sub : K ⊆ Metric.ball (0 : ℂ) (max R 0 + 1) := fun z hz ↦ by
      have h1 := hR hz
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      rw [Metric.mem_ball, dist_zero_right]
      linarith [le_max_left R 0]
    have hp :=
      @Complex.hasProdLocallyUniformlyOn_divisorCanonicalProduct 0 D hD hsum (max R 0 + 1)
    have hu := hasProdUniformlyOn_iff_tendstoUniformlyOn.mp
      ((hp.mono hK_sub).hasProdUniformlyOn_of_isCompact hK)
    simpa only [← funext hg_eq_prod] using hu
  have hpos_case : ∀ w : ℂ, 0 < w.im → f w ≠ 0 := by
    intro w hw_im hfw
    have hgw : g w ≠ 0 := fun hg0' ↦ (ne_of_gt hw_im) (hzeros w hg0').1
    have hshift := hypergeometric1F2_b1_shift hb₁c hb₂c w
    change (b₁ : ℂ) * f w = (b₁ : ℂ) * g w + w * deriv g w at hshift
    rw [hfw, mul_zero] at hshift
    have hlog_eq : (b₁ : ℂ) + w * logDeriv g w = 0 := by
      have h1 : ((b₁ : ℂ) + w * logDeriv g w) * g w = (b₁ : ℂ) * g w + w * deriv g w := by
        rw [logDeriv_apply]
        field_simp [hgw]
      rw [← hshift, mul_eq_zero] at h1
      exact h1.resolve_right hgw
    have him_eq : (w * logDeriv g w).im = 0 := by
      have hc := congrArg Complex.im hlog_eq
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] at hc
      exact hc
    have hF_diff : ∀ s : Finset (Function.support D),
        Differentiable ℂ (fun z : ℂ ↦
          ∏ u ∈ s, Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u) := by
      intro s
      simp_rw [Complex.weierstrassFactor_zero_left]
      exact Differentiable.fun_finsetProd fun u _ ↦
        ((differentiable_const (1 : ℂ)).sub (differentiable_id.div_const (u : ℂ))).pow (D u)
    have htend_ld : Tendsto
        (fun s : Finset (Function.support D) ↦
          w * logDeriv (fun z : ℂ ↦
            ∏ u ∈ s, Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u) w)
        atTop (𝓝 (w * logDeriv g w)) :=
      (Complex.logDeriv_tendsto isOpen_univ (Set.mem_univ w) hloc
        (Eventually.of_forall fun s ↦ (hF_diff s).differentiableOn) hgw).const_mul w
    have htend_im : Tendsto
        (fun s : Finset (Function.support D) ↦
          (w * logDeriv (fun z : ℂ ↦
            ∏ u ∈ s, Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u) w).im)
        atTop (𝓝 (w * logDeriv g w).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp htend_ld
    obtain ⟨w₀, hw₀⟩ := hex
    have hw₀_supp : w₀ ∈ Function.support D :=
      (Complex.mem_support_nonzeroZeroDivisor_iff hg_diff hg_ne).mpr
        ⟨fun h0 ↦ hg0 (h0 ▸ hw₀), hw₀⟩
    let u₀ : Function.support D := ⟨w₀, hw₀_supp⟩
    have hu_prop : ∀ u : Function.support D,
        (u : ℂ) ≠ 0 ∧ (u : ℂ).im = 0 ∧ (u : ℂ).re < 0 ∧ 0 < D u := fun u ↦ by
      obtain ⟨hne, hz⟩ := (Complex.mem_support_nonzeroZeroDivisor_iff hg_diff hg_ne).mp u.2
      obtain ⟨him, hre⟩ := hzeros (u : ℂ) hz
      have hpos : 0 < D u := Nat.pos_of_ne_zero (Function.mem_support.mp u.2)
      exact ⟨hne, him, hre, hpos⟩
    have hterm_im : ∀ u : Function.support D, 0 < (w / (w - (u : ℂ))).im := fun u ↦ by
      obtain ⟨_, hu_im, hu_re, _⟩ := hu_prop u
      have hwu_ne : w - (u : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0
        simp [hu_im] at this
        linarith
      have hnsq : 0 < Complex.normSq (w - (u : ℂ)) := Complex.normSq_pos.mpr hwu_ne
      rw [Complex.div_im, Complex.sub_im, Complex.sub_re, hu_im, sub_zero, ← sub_div]
      have hnum : 0 < w.im * (w.re - (u : ℂ).re) - w.re * w.im := by
        have : w.im * (w.re - (u : ℂ).re) - w.re * w.im = -((u : ℂ).re * w.im) := by ring
        rw [this]
        exact neg_pos.mpr (mul_neg_of_neg_of_pos hu_re hw_im)
      exact div_pos hnum hnsq
    have hs_im : ∀ s : Finset (Function.support D),
        (w * logDeriv (fun z : ℂ ↦
            ∏ u ∈ s, Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u) w).im =
          ∑ u ∈ s, (D u : ℝ) * (w / (w - (u : ℂ))).im := by
      intro s
      have hfac_ne :
          ∀ u ∈ s, Complex.weierstrassFactor 0 (w / (u : ℂ)) ^ D u ≠ 0 := by
        intro u _
        apply pow_ne_zero
        rw [Complex.weierstrassFactor_zero_left]
        intro h0
        have : w / (u : ℂ) = 1 := (sub_eq_zero.mp h0).symm
        have hwu : w = (u : ℂ) := (div_eq_one_iff_eq (hu_prop u).1).mp this
        rw [hwu, (hu_prop u).2.1] at hw_im
        exact lt_irrefl 0 hw_im
      have hfac_diff : ∀ u ∈ s,
          DifferentiableAt ℂ
            (fun z : ℂ ↦ Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u) w := by
        intro u _
        simp_rw [Complex.weierstrassFactor_zero_left]
        exact (((differentiable_const (1 : ℂ)).sub
          (differentiable_id.div_const (u : ℂ))).pow (D u)).differentiableAt
      rw [logDeriv_fun_prod hfac_ne hfac_diff, Finset.mul_sum]
      have hsum_im : ∀ (t : Finset (Function.support D)) (g' : Function.support D → ℂ),
          (∑ u ∈ t, g' u).im = ∑ u ∈ t, (g' u).im := fun t g' ↦ by
        induction t using Finset.cons_induction with
        | empty => simp
        | cons a s ha _ => simp
      rw [hsum_im]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hlin_diff : DifferentiableAt ℂ
          (fun z : ℂ ↦ Complex.weierstrassFactor 0 (z / (u : ℂ))) w := by
        simp_rw [Complex.weierstrassFactor_zero_left]
        exact ((differentiable_const (1 : ℂ)).sub
          (differentiable_id.div_const (u : ℂ))).differentiableAt
      rw [logDeriv_fun_pow hlin_diff (D u)]
      have hlin_ld :
          logDeriv (fun z : ℂ ↦ Complex.weierstrassFactor 0 (z / (u : ℂ))) w =
          1 / (w - (u : ℂ)) := by
        have hd : HasDerivAt (fun z : ℂ ↦ 1 - z / (u : ℂ)) (-(1 / (u : ℂ))) w := by
          simpa using ((hasDerivAt_id w).div_const (u : ℂ)).const_sub (1 : ℂ)
        rw [logDeriv_apply]
        simp_rw [Complex.weierstrassFactor_zero_left]
        rw [hd.deriv]
        have hu1 := (hu_prop u).1
        have hwu : w - (u : ℂ) ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.im h0
          simp [(hu_prop u).2.1] at this
          linarith
        have huw : (u : ℂ) - w ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hwu).symm
        field_simp [hu1, huw]
        ring
      have hmul : w * ((D u : ℂ) * logDeriv (fun z : ℂ ↦
          Complex.weierstrassFactor 0 (z / (u : ℂ))) w) =
          ((D u : ℝ) : ℂ) * (w / (w - (u : ℂ))) := by
        rw [hlin_ld]
        push_cast
        ring
      rw [hmul, Complex.im_ofReal_mul]
    have hlb : 0 < (D u₀ : ℝ) * (w / (w - (u₀ : ℂ))).im :=
      mul_pos (Nat.cast_pos.mpr (hu_prop u₀).2.2.2) (hterm_im u₀)
    have hev : ∀ᶠ s : Finset (Function.support D) in atTop,
        (D u₀ : ℝ) * (w / (w - (u₀ : ℂ))).im ≤
          (w * logDeriv (fun z : ℂ ↦
            ∏ u ∈ s, Complex.weierstrassFactor 0 (z / (u : ℂ)) ^ D u) w).im := by
      filter_upwards [Filter.eventually_ge_atTop ({u₀} : Finset (Function.support D))] with s hs
      rw [hs_im s]
      exact Finset.single_le_sum
        (f := fun u : Function.support D ↦ (D u : ℝ) * (w / (w - (u : ℂ))).im)
        (fun u _ ↦ mul_nonneg (Nat.cast_nonneg _) (hterm_im u).le)
        (hs (Finset.mem_singleton_self u₀))
    have hge := ge_of_tendsto htend_im hev
    linarith
  intro w hfw
  rcases lt_trichotomy w.im 0 with hlt | heq | hgt
  · have hconj : f (starRingEnd ℂ w) = 0 := by
      have hc := @hypergeometric1F2_conj 1 b₁ b₂ hb₁ hb₂ w
      simpa [f, hfw] using hc
    have him : 0 < (starRingEnd ℂ w).im := by simpa using hlt
    exact absurd hconj (hpos_case (starRingEnd ℂ w) him)
  · exact heq
  · exact absurd hfw (hpos_case w hgt)

/-- Rolle step: if `b₁, b₂ : ℝ` (`b₁ ≠ 0`, `b₁, b₂ ∉ -ℕ`) and `Real.hypergeometric1F2 1 (b₁ + 1) b₂`
has unbounded-below negative zeros, then `Real.hypergeometric1F2 1 b₁ b₂` also has
unbounded-below negative zeros (`Lommel.tex:519-520`). -/
theorem exists_neg_zeros_hypergeometric1F2_shift_down {b₁ b₂ : ℝ} (hb₁_ne : b₁ ≠ 0)
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0)
    (hunb : ∀ M : ℝ, ∃ x : ℝ, x < M ∧ x < 0 ∧ Real.hypergeometric1F2 1 (b₁ + 1) b₂ x = 0) :
    ∀ M : ℝ, ∃ x : ℝ, x < M ∧ x < 0 ∧ Real.hypergeometric1F2 1 b₁ b₂ x = 0 := by
  have hb₁' : ∀ n : ℕ, (b₁ + 1) + n ≠ 0 := fun n h ↦ by
    apply hb₁ (n + 1); push_cast; linarith
  let G : ℝ → ℝ := Real.hypergeometric1F2 1 (b₁ + 1) b₂
  let H : ℝ → ℝ := fun x ↦ (-x) ^ b₁ * G x
  have hG_diff : Differentiable ℝ G := (Real.contDiff_hypergeometric1F2 1 hb₁' hb₂).differentiable
    (by simp)
  have hH_deriv : ∀ x : ℝ, x < 0 →
      HasDerivAt H (-((-x) ^ (b₁ - 1)) * (b₁ * Real.hypergeometric1F2 1 b₁ b₂ x)) x := by
    intro x hx
    have hpow : HasDerivAt (fun t : ℝ ↦ (-t) ^ b₁) (b₁ * (-x) ^ (b₁ - 1) * (-1)) x := by
      have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
      exact (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hx).ne')).comp x hneg
    have hmul := hpow.mul (hG_diff x).hasDerivAt
    refine hmul.congr_deriv ?_
    have hshift := real_hypergeometric1F2_b1_shift hb₁ hb₂ x
    have hrpow : (-x) ^ b₁ = -x * (-x) ^ (b₁ - 1) := by
      have hpos : 0 < -x := neg_pos.mpr hx
      calc (-x) ^ b₁ = (-x) ^ (1 + (b₁ - 1)) := by ring_nf
        _ = (-x) ^ (1 : ℝ) * (-x) ^ (b₁ - 1) := Real.rpow_add hpos 1 (b₁ - 1)
        _ = -x * (-x) ^ (b₁ - 1) := by rw [Real.rpow_one]
    rw [hrpow]
    change b₁ * (-x) ^ (b₁ - 1) * -1 * G x + -x * (-x) ^ (b₁ - 1) * deriv G x =
      -((-x) ^ (b₁ - 1)) * (b₁ * Real.hypergeometric1F2 1 b₁ b₂ x)
    rw [hshift]
    dsimp [G]
    ring
  intro M
  obtain ⟨x₂, hx₂_M, hx₂_neg, hx₂_zero⟩ := hunb (min M 0)
  obtain ⟨x₁, hx₁_lt, _, hx₁_zero⟩ := hunb x₂
  have hH_cont : ContinuousOn H (Set.Icc x₁ x₂) := by
    intro t ht
    have ht_neg : t < 0 := ht.2.trans_lt hx₂_neg
    exact (hH_deriv t ht_neg).continuousAt.continuousWithinAt
  have hH_eq : H x₁ = H x₂ := by
    dsimp [H, G]
    rw [hx₁_zero, hx₂_zero, mul_zero, mul_zero]
  obtain ⟨c, hc_mem, hcd⟩ := exists_deriv_eq_zero hx₁_lt hH_cont hH_eq
  have hc_neg : c < 0 := hc_mem.2.trans hx₂_neg
  have hc_M : c < M := hc_mem.2.trans (hx₂_M.trans_le (min_le_left M 0))
  have hcd_eq := (hH_deriv c hc_neg).deriv
  rw [hcd] at hcd_eq
  have hpow_ne : -((-c) ^ (b₁ - 1)) ≠ 0 :=
    neg_ne_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hc_neg) _).ne'
  have hzero : Real.hypergeometric1F2 1 b₁ b₂ c = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hcd_eq.symm).resolve_left hpow_ne)).resolve_left hb₁_ne
  exact ⟨c, hc_M, hc_neg, hzero⟩

end Papers.arxiv_2312_00426

end
