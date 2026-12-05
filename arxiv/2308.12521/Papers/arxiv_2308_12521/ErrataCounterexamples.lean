module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yayun Wu, "The generalized Bernoulli
   numbers and its relation with the Riemann zeta function at odd-integer arguments",
   arXiv:2308.12521, https://arxiv.org/abs/2308.12521. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Harmonic.OddHarmonic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2308_12521.HyperbolicSymmetry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Counterexamples to Three Mathematical Errata in `arXiv:2308.12521`

This module formalizes rigorous counterexamples on canonical `Mathlib` and paper carriers
disproving three erroneous claims in the source preprint:

1. **Top-edge pointwise bound (Lemma 2.1, Lemma 3.1):**
   Along the horizontal top edge $\Gamma_3^{(n)}$ ($z = x + i R_n$, $R_n = 2 n \pi$,
   $x \in [-R_n, R_n]$), the periodicity $\exp(x + 2 n \pi i) = e^x$ prevents exponential decay
   in $R_n$. We prove that no bound $O(1 / (R_n e^{R_n}))$ can hold, both concretely for
   $m = 3$ at $x = 1$ and for every odd $m \ge 3$ at a point $x_0 \in [1, m + 1]$ extracted via
   polynomial root counting on `logisticPoly m`.
2. **Ungrouped partial-fraction integrals (Eq. (5), display above Eq. (23), Eq. (23),
   Eq. (25), Theorem 4.1(1)--(2)):**
   Each individual summand $u \mapsto (u (e^u + 1)^l)^{-1}$ ($l \ge 1$) fails `Integrable` on
   $\mathbb{R}$, so the ungrouped Bochner integral sums on $\mathbb{R}$ vanish and cannot equal
   $\zeta(m)$ for $m \in \{3, 5, 7\}$. On $(0, \infty)$, the $p = l - 1$ summands fail
   `IntegrableOn` in Eq. (23) and the hyperbolic display below it, and for $m = 3$ the ungrouped
   Bochner double sum in Eq. (23) is strictly smaller than $\mathrm{Re}\,\zeta(3)$.
3. **Non-implication in Theorem 5.2(1):**
   Taking $J_k = 1 / k$ ($k \ge 1$) and $z_n = \sum_{j=2}^{n+1} \tau_j^{(2n+1)} J_{j-1}$ yields
   sequences satisfying $\tau_{n+1}^{(2n+1)} \neq 0$, $J_k > 0$, $J_k \to 0$, the exact
   triangular system of Eq. (29), and rational linear forms $\sum_{k=1}^n \theta_k z_k = J_n$
   for every $n \ge 1$, while $\dim_{\mathbb{Q}} \mathrm{span}_{\mathbb{Q}}\{z_n : n \ge 1\} = 1$.

## Source correspondence

Disproves the ungrouped/erroneous versions of claims in
`Generalized_Bernoulli_numbers_and__Riemann_zeta_function.tex`
(`arXiv:2308.12521`):

- Lemma 2.1 top-edge bound (L109) and Lemma 3.1 top-edge bound (L146):
  `erratum_topEdge_bound_false_three_at_one`, `erratum_topEdge_bound_false_three`,
  `exists_mem_Icc_logisticPoly_ne_zero`, `erratum_topEdge_bound_false_odd`;
- Eq. (5) (L130), Eq. above (23) (L296), Eq. (23) (L301), Theorem 4.1(1)--(2) (L328, L334),
  and hyperbolic display (L343):
  `not_integrable_inv_mul_exp_add_one_pow`, `erratum_eq_five_bochner_ne_zeta_three`,
  `erratum_thm_4_1_one_bochner_ne_zeta_five`, `erratum_thm_4_1_two_bochner_ne_zeta_seven`,
  `not_integrableOn_Ioi_eq23_top_term`, `not_integrableOn_Ioi_eq25_top_term`,
  `erratum_eq_23_bochner_three_lt_zeta_three`, `erratum_eq_23_bochner_three_ne_zeta_three`;
- Theorem 5.2(1) (L408--411):
  `counterexampleJ`, `counterexampleZSeq`, `theorem_5_2_one_counterexample`.

## Formalization Notes

Formalizes all three source mathematical errata documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_12521

open Filter MeasureTheory Set
open scoped Topology

/-! ### Erratum 1: Failure of the top-edge bound $O(1 / (R_n e^{R_n}))$ -/

private lemma exp_add_two_pi_mul_I (x : ℝ) (n : ℕ) :
    Complex.exp ((x : ℂ) + ((2 * (n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) =
      (Real.exp x : ℂ) := by
  rw [show (x : ℂ) + ((2 * (n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
      (x : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.ofReal_exp]

private lemma not_le_div_mul_exp (c x₀ : ℝ) (hc : 0 < c) (hx₀ : 0 ≤ x₀) (m : ℕ) (hm : 1 ≤ m) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, m ≤ n →
      let R : ℝ := 2 * (n : ℝ) * Real.pi
      x₀ ≤ R ∧ c / (x₀ + R) ≤ C / (R * Real.exp R) := by
  rintro ⟨C, hC⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hC_bound : ∀ n : ℕ, m ≤ n → c * Real.exp (2 * (n : ℝ) * Real.pi) ≤ 2 * C := by
    intro n hn
    obtain ⟨hxR, hbound⟩ := hC n hn
    set R : ℝ := 2 * (n : ℝ) * Real.pi
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hm hn
    have hR : 0 < R := by positivity
    have hxR_pos : 0 < x₀ + R := by linarith
    have hexp_pos : 0 < Real.exp R := Real.exp_pos R
    have hmul : c * (R * Real.exp R) ≤ C * (x₀ + R) := by
      have h1 := mul_le_mul_of_nonneg_right hbound (mul_pos hxR_pos (mul_pos hR hexp_pos)).le
      calc c * (R * Real.exp R)
          = (c / (x₀ + R)) * ((x₀ + R) * (R * Real.exp R)) := by field_simp [hxR_pos.ne']
        _ ≤ (C / (R * Real.exp R)) * ((x₀ + R) * (R * Real.exp R)) := h1
        _ = C * (x₀ + R) := by field_simp [(mul_pos hR hexp_pos).ne']
    have hC_nonneg : 0 ≤ C := by
      have hpos := (mul_pos hc (mul_pos hR hexp_pos)).trans_le hmul
      exact ((mul_pos_iff_of_pos_right hxR_pos).mp hpos).le
    exact le_of_mul_le_mul_right (calc c * Real.exp R * R = c * (R * Real.exp R) := by ring
      _ ≤ C * (x₀ + R) := hmul
      _ ≤ C * (2 * R) := mul_le_mul_of_nonneg_left (by linarith) hC_nonneg
      _ = 2 * C * R := by ring) hR
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / c)
  let n : ℕ := max m N
  have h1 := hC_bound n (le_max_left m N)
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right m N
  have h2 := Real.add_one_le_exp (2 * (n : ℝ) * Real.pi)
  have h3 : (N : ℝ) < 2 * (n : ℝ) * Real.pi + 1 := by
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
  have h4 : 2 * C < c * Real.exp (2 * (n : ℝ) * Real.pi) := by
    have hCN : 2 * C < c * (N : ℝ) := (div_lt_iff₀' hc).mp hN
    exact (hCN.trans (mul_lt_mul_of_pos_left h3 hc)).trans_le (mul_le_mul_of_nonneg_left h2 hc.le)
  linarith

/-- Concrete failure of the top-edge bound $O(1 / (R_n e^{R_n}))$ in Lemma 2.1 for $m = 3$ at
$x = 1$: no constant $C$ bounds $\|(e^{z_n}(e^{z_n} - 1)) / ((e^{z_n} + 1)^3 z_n)\|$ by
$C / (R_n e^{R_n})$ at $z_n = 1 + 2 n \pi i$. -/
theorem erratum_topEdge_bound_false_three_at_one :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      let R : ℝ := 2 * (n : ℝ) * Real.pi
      let z : ℂ := (1 : ℂ) + (R : ℂ) * Complex.I
      ‖Complex.exp z * (Complex.exp z - 1) / ((Complex.exp z + 1) ^ 3 * z)‖ ≤
        C / (R * Real.exp R) := by
  rintro ⟨C, hC⟩
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  let c : ℝ := Real.exp 1 * (Real.exp 1 - 1) / (Real.exp 1 + 1) ^ 3
  have hc : 0 < c := by positivity
  refine not_le_div_mul_exp c 1 hc zero_le_one 1 le_rfl ⟨C, fun n hn ↦ ?_⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨by nlinarith, ?_⟩
  set R : ℝ := 2 * (n : ℝ) * Real.pi
  set z : ℂ := (1 : ℂ) + (R : ℂ) * Complex.I
  have hexp : Complex.exp z = (Real.exp 1 : ℂ) := by simpa [z, R] using exp_add_two_pi_mul_I 1 n
  have hz_ne : z ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [z] at this
  have hnum_eq :
      Complex.exp z * (Complex.exp z - 1) / ((Complex.exp z + 1) ^ 3 * z) = (c : ℂ) / z := by
    have hdenC : ((Real.exp 1 : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (by positivity : (Real.exp 1 + 1 : ℝ) ≠ 0)
    rw [hexp]; push_cast [c]; field_simp [hdenC, hz_ne]
  have hnorm_z : ‖z‖ ≤ 1 + R := (norm_add_le _ _).trans_eq (by
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_nonneg (by positivity)])
  have hlow : c / (1 + R) ≤ ‖(c : ℂ) / z‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    exact div_le_div_of_nonneg_left hc.le (norm_pos_iff.mpr hz_ne) hnorm_z
  have hC' := hC n hn
  dsimp only at hC'; rw [hnum_eq] at hC'
  exact hlow.trans hC'

/-- Failure of the top-edge bound $O(1 / (R_n e^{R_n}))$ along $\Gamma_3^{(n)}$ in Lemma 2.1
for $m = 3$. -/
theorem erratum_topEdge_bound_false_three :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      let R : ℝ := 2 * (n : ℝ) * Real.pi
      ∀ x ∈ Set.Icc (-R) R,
        let z : ℂ := (x : ℂ) + (R : ℂ) * Complex.I
        ‖Complex.exp z * (Complex.exp z - 1) / ((Complex.exp z + 1) ^ 3 * z)‖ ≤
          C / (R * Real.exp R) := by
  rintro ⟨C, hC⟩
  refine erratum_topEdge_bound_false_three_at_one ⟨C, fun n hn ↦ ?_⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa using hC n hn 1 ⟨by nlinarith, by nlinarith⟩

/-- The partial-fraction integrand for $m = 3$ equals the Lemma 2.1 integrand away from the
poles. -/
theorem sum_wStd_three_eq_lemma_two_one {z : ℂ} (hz : z ≠ 0) (hexp : Complex.exp z + 1 ≠ 0) :
    (∑ l ∈ Finset.Icc 1 3, (wStd 3 l : ℂ) / (z * (Complex.exp z + 1) ^ l)) =
      Complex.exp z * (Complex.exp z - 1) / ((Complex.exp z + 1) ^ 3 * z) := by
  have hw := wStd_three_eq
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hw.1, hw.2.1, hw.2.2]
  push_cast; field_simp [hz, hexp]; ring

private lemma logisticPoly_odd_ne_zero (n : ℕ) : logisticPoly (2 * n + 1) ≠ 0 := by
  intro h0
  have h := congrArg (fun p : Polynomial ℚ ↦ p.coeff (2 * n + 1)) (sum_wStd_mul_X_pow_odd n)
  rw [h0, mul_zero, Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at h
  have hterm :
      ∑ l ∈ Finset.Icc 1 (2 * n + 1),
          (Polynomial.C (wStd (2 * n + 1) l) * Polynomial.X ^ l).coeff (2 * n + 1) =
        wStd (2 * n + 1) (2 * n + 1) := by
    rw [Finset.sum_eq_single (2 * n + 1)]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro l _ hne
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  rw [hterm, wStd_self (2 * n + 1) (by omega)] at h
  exact stdFactor_ne_zero (2 * n + 1) (neg_eq_zero.mp h)

private lemma logisticPoly_natDegree_le (m : ℕ) : (logisticPoly m).natDegree ≤ m := by
  rw [logisticPoly_def]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_Icc.mp hl).2

/-- For every odd $m \ge 3$, polynomial root counting on `logisticPoly m` produces a point
$x_0 \in [1, m + 1]$ at which the partial-fraction kernel numerator is nonzero. -/
theorem exists_mem_Icc_logisticPoly_ne_zero (m : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    ∃ x₀ ∈ Set.Icc (1 : ℝ) ((m : ℝ) + 1),
      (∑ l ∈ Finset.Icc 1 m, (wStd m l : ℝ) * ((Real.exp x₀ + 1)⁻¹) ^ l) ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 1 := ⟨m / 2, by omega⟩
  set Q : Polynomial ℚ := logisticPoly (2 * n + 1)
  set P : Polynomial ℝ := Q.map (algebraMap ℚ ℝ)
  have hP_ne : P ≠ 0 := Polynomial.map_ne_zero (logisticPoly_odd_ne_zero n)
  have hroots_card : P.roots.toFinset.card ≤ 2 * n + 1 :=
    (Multiset.toFinset_card_le P.roots).trans
      ((Polynomial.card_roots_map_le_natDegree Q).trans (logisticPoly_natDegree_le (2 * n + 1)))
  let g : ℕ → ℝ := fun k ↦ (Real.exp (k : ℝ) + 1)⁻¹
  have hg_inj : Function.Injective g := fun _ _ hk ↦
    Nat.cast_injective (Real.exp_injective (add_right_cancel (inv_injective hk)))
  let S : Finset ℝ := (Finset.Icc 1 (2 * n + 2)).image g
  have hS_card : S.card = 2 * n + 2 := by
    rw [Finset.card_image_of_injective _ hg_inj, Nat.card_Icc]; omega
  have hnot : ¬ S ⊆ P.roots.toFinset := fun hsub ↦ by have := Finset.card_le_card hsub; omega
  obtain ⟨y, hyS, hy_nmem⟩ := Finset.not_subset.mp hnot
  obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp hyS
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hk2 : k ≤ 2 * n + 2 := (Finset.mem_Icc.mp hk_mem).2
  have hP_eval : P.eval (g k) ≠ 0 := fun hev ↦
    hy_nmem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hev))
  have hev := congrArg (Polynomial.evalRingHom (g k))
    (congrArg (Polynomial.map (algebraMap ℚ ℝ)) (sum_wStd_mul_X_pow_odd n))
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_one, Polynomial.map_X, map_sum, map_mul, map_pow,
    map_neg, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
    eq_ratCast] at hev
  have hsum_ne :
      (∑ l ∈ Finset.Icc 1 (2 * n + 1), (wStd (2 * n + 1) l : ℝ) * (g k) ^ l) ≠ 0 := by
    rw [hev]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hP_eval
  exact ⟨(k : ℝ), ⟨by exact_mod_cast hk1, by exact_mod_cast (by omega : k ≤ (2 * n + 1) + 1)⟩,
    hsum_ne⟩

/-- Failure of the top-edge bound $O(1 / (R_n e^{R_n}))$ on $\Gamma_3^{(n)}$ in Lemma 3.1 for
every odd $m \ge 3$. -/
theorem erratum_topEdge_bound_false_odd (m : ℕ) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      let R : ℝ := 2 * (n : ℝ) * Real.pi
      ∀ x ∈ Set.Icc (-R) R,
        let z : ℂ := (x : ℂ) + (R : ℂ) * Complex.I
        ‖∑ l ∈ Finset.Icc 1 m, (wStd m l : ℂ) / (z * (Complex.exp z + 1) ^ l)‖ ≤
          C / (R * Real.exp R) := by
  rintro ⟨C, hC⟩
  obtain ⟨x₀, hx₀, hc₀_ne⟩ := exists_mem_Icc_logisticPoly_ne_zero m hm hodd
  set c₀ : ℝ := ∑ l ∈ Finset.Icc 1 m, (wStd m l : ℝ) * ((Real.exp x₀ + 1)⁻¹) ^ l
  have hc_pos : 0 < |c₀| := abs_pos.mpr hc₀_ne
  refine not_le_div_mul_exp |c₀| x₀ hc_pos (le_trans zero_le_one hx₀.1) m (by omega)
    ⟨C, fun n hn ↦ ?_⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hm_real : (m : ℝ) + 1 ≤ 2 * (n : ℝ) * Real.pi := by
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hxR : x₀ ≤ 2 * (n : ℝ) * Real.pi := hx₀.2.trans hm_real
  refine ⟨hxR, ?_⟩
  set R : ℝ := 2 * (n : ℝ) * Real.pi
  set z : ℂ := (x₀ : ℂ) + (R : ℂ) * Complex.I
  have hexp : Complex.exp z = (Real.exp x₀ : ℂ) := by
    simpa [z, R] using exp_add_two_pi_mul_I x₀ n
  have hz_ne : z ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at this
    linarith [hx₀.1]
  have hsum_eq :
      (∑ l ∈ Finset.Icc 1 m, (wStd m l : ℂ) / (z * (Complex.exp z + 1) ^ l)) =
        (c₀ : ℂ) / z := by
    rw [hexp, Finset.sum_congr rfl fun l _ ↦ show
        (wStd m l : ℂ) / (z * ((Real.exp x₀ : ℂ) + 1) ^ l) =
          (wStd m l : ℂ) * (((Real.exp x₀ : ℂ) + 1)⁻¹) ^ l / z by
        rw [div_eq_mul_inv, mul_inv, inv_pow, mul_comm z⁻¹ _, ← mul_assoc, div_eq_mul_inv],
      ← Finset.sum_div]
    congr 1; push_cast [c₀]; rfl
  have hnorm_z : ‖z‖ ≤ x₀ + R := (norm_add_le _ _).trans_eq (by
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_of_nonneg (le_trans zero_le_one hx₀.1),
      abs_of_nonneg (by positivity)])
  have hlow : |c₀| / (x₀ + R) ≤ ‖(c₀ : ℂ) / z‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left hc_pos.le (norm_pos_iff.mpr hz_ne) hnorm_z
  have hC' := hC n (by omega) x₀ ⟨by linarith [hx₀.1], hxR⟩
  dsimp only at hC'; rw [hsum_eq] at hC'
  exact hlow.trans hC'

/-! ### Erratum 2: Non-integrability and failure of ungrouped Bochner sums -/

/-- Every individual partial-fraction summand $u \mapsto (u (e^u + 1)^l)^{-1}$ ($l \ge 1$)
fails Bochner integrability on $\mathbb{R}$. -/
theorem not_integrable_inv_mul_exp_add_one_pow (l : ℕ) (hl : 1 ≤ l) :
    ¬ Integrable (fun u : ℝ ↦ (u * (Real.exp u + 1) ^ l)⁻¹) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  intro hint
  let M : ℝ := (Real.exp 1 + 1) ^ (k + 1)
  have hM_pos : 0 < M := by positivity
  have hmono : IntegrableOn (fun u : ℝ ↦ M⁻¹ * u⁻¹) (Set.Ioc 0 1) := by
    refine MeasureTheory.Integrable.mono hint.integrableOn ?_ ?_
    · exact (continuousOn_const.mul (continuousOn_inv₀.mono fun u (hu : u ∈ Set.Ioc 0 1) h0 ↦
        (ne_of_gt hu.1) h0)).aestronglyMeasurable measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
      have hu_pos : 0 < u := hu.1
      have hexp_le : Real.exp u + 1 ≤ Real.exp 1 + 1 := by linarith [Real.exp_le_exp.mpr hu.2]
      have hden_pos : 0 < u * (Real.exp u + 1) ^ (k + 1) := by positivity
      have hden_le : u * (Real.exp u + 1) ^ (k + 1) ≤ u * M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hexp_le (k + 1)) hu_pos.le
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hden_pos), ← mul_inv, mul_comm M u]
      exact inv_anti₀ hden_pos hden_le
  have hinv_Ioc : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioc 0 1) :=
    MeasureTheory.IntegrableOn.congr_fun (hmono.const_mul M)
      (fun u _ ↦ by rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]) measurableSet_Ioc
  have hinv_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_Ioc
  rcases (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1)).mp hinv_int with h01 | hnot
  · norm_num at h01
  · exact hnot Set.left_mem_uIcc

/-- Scaled real-line non-integrability for any nonzero scalar $c \neq 0$ and $l \ge 1$. -/
theorem not_integrable_const_div_exp_add_one_pow_mul {c : ℝ} (hc : c ≠ 0) (l : ℕ)
    (hl : 1 ≤ l) :
    ¬ Integrable (fun u : ℝ ↦ c / ((Real.exp u + 1) ^ l * u)) := by
  intro hint
  refine not_integrable_inv_mul_exp_add_one_pow l hl
    ((hint.const_mul c⁻¹).congr (Filter.Eventually.of_forall fun u ↦ ?_))
  dsimp only
  rw [div_eq_mul_inv, mul_comm ((Real.exp u + 1) ^ l) u, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Every ungrouped real-line Bochner integral sum of the form
$\sum_{l=1}^m \int_{-\infty}^\infty \frac{w^{\mathrm{std}}_l}{u (e^u + 1)^l} \, du$
evaluates to $0$. -/
theorem erratum_ungrouped_real_integral_sum_eq_zero (m : ℕ) :
    ∑ l ∈ Finset.Icc 1 m, ∫ u : ℝ, (wStd m l : ℝ) / (u * (Real.exp u + 1) ^ l) = 0 := by
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  by_cases hw : (wStd m l : ℝ) = 0
  · simp [hw]
  · refine integral_undef fun h ↦
      not_integrable_const_div_exp_add_one_pow_mul hw l (Finset.mem_Icc.mp hl).1
        (h.congr (Filter.Eventually.of_forall fun u ↦ by dsimp only; rw [mul_comm u]))

/-- Disproof of the literal ungrouped Bochner-integral reading of Eq. (5) for $\zeta(3)$
(source L130). -/
theorem erratum_eq_five_bochner_ne_zeta_three :
    (2 * Real.pi ^ 2 / 7) *
      ∑ l ∈ Finset.Icc 1 3, ∫ u : ℝ, (wStd 3 l : ℝ) / (u * (Real.exp u + 1) ^ l) ≠
        (riemannZeta 3).re := by
  rw [erratum_ungrouped_real_integral_sum_eq_zero 3, mul_zero]
  exact (Harmonic.riemannZeta_nat_re_pos (by decide : 2 ≤ 3)).ne

/-- Disproof of the literal ungrouped Bochner-integral reading of the intermediate display
above Eq. (23) (source L296) for every $m \ge 2$. -/
theorem erratum_display_296_bochner_ne_zeta (m : ℕ) (hm : 2 ≤ m) :
    ∑ l ∈ Finset.Icc 1 m, ∫ u : ℝ, (wStd m l : ℝ) / (u * (Real.exp u + 1) ^ l) ≠
      2 * ((m - 1).factorial : ℝ) * (1 - 1 / (2 : ℝ) ^ m) *
        (riemannZeta (m : ℂ)).re / Real.pi ^ (m - 1) := by
  rw [erratum_ungrouped_real_integral_sum_eq_zero m]
  have hzeta := Harmonic.riemannZeta_nat_re_pos hm
  have h2m : (1 : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.one_lt_two_pow (by omega)
  have hsub : 0 < 1 - 1 / (2 : ℝ) ^ m := sub_pos.mpr ((div_lt_one (by positivity)).mpr h2m)
  have hpi := Real.pi_pos
  have hfac : (0 : ℝ) < ((m - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m - 1)
  exact (by positivity :
    0 < 2 * ((m - 1).factorial : ℝ) * (1 - 1 / (2 : ℝ) ^ m) *
      (riemannZeta (m : ℂ)).re / Real.pi ^ (m - 1)).ne

private lemma erratum_thm_4_1_bochner_ne_zeta (m : ℕ) (hm : 2 ≤ m) (c : ℝ) :
    c * ∑ l ∈ Finset.Icc 1 m, ∫ u : ℝ, (wStd m l : ℝ) / ((Real.exp u + 1) ^ l * u) ≠
      (riemannZeta (m : ℂ)).re := by
  have hsum :
      ∑ l ∈ Finset.Icc 1 m, ∫ u : ℝ, (wStd m l : ℝ) / ((Real.exp u + 1) ^ l * u) = 0 :=
    (Finset.sum_congr rfl fun l _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      rw [mul_comm ((Real.exp u + 1) ^ l)])).trans (erratum_ungrouped_real_integral_sum_eq_zero m)
  rw [hsum, mul_zero]
  exact (Harmonic.riemannZeta_nat_re_pos hm).ne

/-- Disproof of the literal ungrouped Bochner-integral reading of Theorem 4.1(1) for $\zeta(5)$
(source L328). -/
theorem erratum_thm_4_1_one_bochner_ne_zeta_five :
    ((2 * Real.pi) ^ 4 / ((2 ^ 5 - 1) * (Nat.factorial 4 : ℝ))) *
      ∑ l ∈ Finset.Icc 1 5, ∫ u : ℝ, (wStd 5 l : ℝ) / ((Real.exp u + 1) ^ l * u) ≠
        (riemannZeta 5).re :=
  erratum_thm_4_1_bochner_ne_zeta 5 (by decide) _

/-- Disproof of the literal ungrouped Bochner-integral reading of Theorem 4.1(2) for $\zeta(7)$
(source L334). -/
theorem erratum_thm_4_1_two_bochner_ne_zeta_seven :
    ((2 * Real.pi) ^ 6 / ((2 ^ 7 - 1) * (Nat.factorial 6 : ℝ))) *
      ∑ l ∈ Finset.Icc 1 7, ∫ u : ℝ, (wStd 7 l : ℝ) / ((Real.exp u + 1) ^ l * u) ≠
        (riemannZeta 7).re :=
  erratum_thm_4_1_bochner_ne_zeta 7 (by decide) _

private lemma not_integrableOn_Ioi_of_inv_le {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hbound : ∀ u : ℝ, 1 < u → c * u⁻¹ ≤ |f u|) :
    ¬ IntegrableOn f (Set.Ioi (0 : ℝ)) := by
  intro hint
  have hint1 := hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hmono : IntegrableOn (fun u : ℝ ↦ c * u⁻¹) (Set.Ioi (1 : ℝ)) := by
    refine MeasureTheory.Integrable.mono hint1 ?_ ?_
    · exact (continuousOn_const.mul (continuousOn_inv₀.mono fun u hu h0 ↦
        (zero_lt_one.trans (Set.mem_Ioi.mp hu)).ne' h0)).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hc (inv_pos.mpr (zero_lt_one.trans hu))),
        Real.norm_eq_abs]
      exact hbound u hu
  have hinv_Ioi : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioi (1 : ℝ)) :=
    MeasureTheory.IntegrableOn.congr_fun (hmono.const_mul c⁻¹)
      (fun u _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]) measurableSet_Ioi
  have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    hinv_Ioi.congr_fun (fun u _ ↦ (Real.rpow_neg_one u).symm) measurableSet_Ioi
  have hiff := (integrableOn_Ioi_rpow_iff (s := (-1 : ℝ)) (t := (1 : ℝ)) zero_lt_one).mp hrpow
  norm_num at hiff

/-- In Eq. (23) on $(0, \infty)$ (source L301), every top $p = l - 1$ summand ($l \ge 1$) fails
`IntegrableOn` on `Set.Ioi 0`. -/
theorem not_integrableOn_Ioi_eq23_top_term (l : ℕ) (hl : 1 ≤ l) :
    ¬ IntegrableOn
      (fun u : ℝ ↦
        (1 - Real.exp u) * Real.exp (u * ((l - 1 : ℕ) : ℝ)) / (u * (Real.exp u + 1) ^ l))
      (Set.Ioi (0 : ℝ)) := by
  refine not_integrableOn_Ioi_of_inv_le (c := ((2 : ℝ) ^ (l + 1))⁻¹) (by positivity)
    fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hexp2 : 2 ≤ Real.exp u :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : 2 ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr hu.le)
  have hnum_sub : Real.exp u / 2 ≤ |1 - Real.exp u| := by
    rw [abs_of_nonpos (by linarith), neg_sub]; linarith
  have hexp_mul : Real.exp (u * ((l - 1 : ℕ) : ℝ)) = (Real.exp u) ^ (l - 1) := by
    rw [mul_comm, Real.exp_nat_mul]
  have hpow_l : Real.exp u * (Real.exp u) ^ (l - 1) = (Real.exp u) ^ l := by
    conv_rhs => rw [← Nat.sub_add_cancel hl, pow_succ']
  have hden_le : (Real.exp u + 1) ^ l ≤ 2 ^ l * (Real.exp u) ^ l :=
    (pow_le_pow_left₀ (by positivity) (by linarith) l).trans_eq (mul_pow _ _ _)
  have hexp_pow_pos : 0 < (Real.exp u) ^ l := by positivity
  rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (mul_pos hu0 (by positivity)), hexp_mul,
    show ((2 : ℝ) ^ (l + 1))⁻¹ * u⁻¹ =
        (Real.exp u / 2) * (Real.exp u) ^ (l - 1) / (u * (2 ^ l * (Real.exp u) ^ l)) by
      rw [div_mul_eq_mul_div, hpow_l, pow_succ]; field_simp [hexp_pow_pos.ne', hu0.ne']]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum_sub (by positivity))
    (by positivity) (mul_le_mul_of_nonneg_left hden_le hu0.le)

/-- In the hyperbolic partial-fraction display of Section 5 (source L343), every top
$p = l - 1$ summand ($l \ge 1$) fails `IntegrableOn` on `Set.Ioi 0`. -/
theorem not_integrableOn_Ioi_eq25_top_term (l : ℕ) (hl : 1 ≤ l) :
    ¬ IntegrableOn
      (fun u : ℝ ↦
        Real.exp (((l - 1 : ℕ) : ℝ) * u) * (Real.exp u - Real.exp (-u)) /
          (u * (Real.exp u + Real.exp (-u)) ^ l))
      (Set.Ioi (0 : ℝ)) := by
  refine not_integrableOn_Ioi_of_inv_le (c := ((2 : ℝ) ^ (l + 1))⁻¹) (by positivity)
    fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hexp2 : 2 ≤ Real.exp u :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : 2 ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr hu.le)
  have hexp_neg : Real.exp (-u) ≤ 1 :=
    (Real.exp_neg u).symm ▸ inv_le_one_of_one_le₀ (by linarith)
  have hexp_neg_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hnum_sub : Real.exp u / 2 ≤ Real.exp u - Real.exp (-u) := by linarith
  have hexp_mul : Real.exp (((l - 1 : ℕ) : ℝ) * u) = (Real.exp u) ^ (l - 1) :=
    Real.exp_nat_mul u _
  have hpow_l : (Real.exp u) ^ (l - 1) * Real.exp u = (Real.exp u) ^ l := by
    conv_rhs => rw [← Nat.sub_add_cancel hl, pow_succ]
  have hden_le : (Real.exp u + Real.exp (-u)) ^ l ≤ 2 ^ l * (Real.exp u) ^ l :=
    (pow_le_pow_left₀ (by positivity) (by linarith) l).trans_eq (mul_pow _ _ _)
  have hexp_pow_pos : 0 < (Real.exp u) ^ l := pow_pos (Real.exp_pos u) l
  have hden_pos : 0 < u * (Real.exp u + Real.exp (-u)) ^ l :=
    mul_pos hu0 (pow_pos (add_pos (Real.exp_pos u) hexp_neg_pos) l)
  rw [abs_of_pos (div_pos (mul_pos (Real.exp_pos _) (by linarith)) hden_pos), hexp_mul,
    show ((2 : ℝ) ^ (l + 1))⁻¹ * u⁻¹ =
        (Real.exp u) ^ (l - 1) * (Real.exp u / 2) / (u * (2 ^ l * (Real.exp u) ^ l)) by
      rw [mul_div_assoc', hpow_l, pow_succ]; field_simp [hexp_pow_pos.ne', hu0.ne']]
  exact div_le_div₀
    (mul_nonneg (pow_pos (Real.exp_pos u) (l - 1)).le (by linarith))
    (mul_le_mul_of_nonneg_left hnum_sub (pow_pos (Real.exp_pos u) (l - 1)).le)
    hden_pos (mul_le_mul_of_nonneg_left hden_le hu0.le)

private lemma two_mul_exp_sub_one_le (u : ℝ) (hu : 0 ≤ u) :
    2 * (Real.exp u - 1) ≤ u * (Real.exp u + 1) := by
  let h : ℝ → ℝ := fun t ↦ t * (Real.exp t + 1) - 2 * (Real.exp t - 1)
  have hderiv : ∀ t : ℝ, HasDerivAt h (Real.exp t * (t - 1 + Real.exp (-t))) t := fun t ↦ by
    refine (((hasDerivAt_id t).mul ((Real.hasDerivAt_exp t).add_const 1)).sub
      (by simpa using ((Real.hasDerivAt_exp t).sub_const 1).const_mul 2)).congr_deriv ?_
    have hmul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [id_eq]
    linarith [show Real.exp t * (t - 1 + Real.exp (-t)) =
      Real.exp t * (t - 1) + Real.exp t * Real.exp (-t) by ring]
  have hge := monotone_of_hasDerivAt_nonneg hderiv (fun t ↦
    mul_nonneg (Real.exp_pos t).le (by linarith [Real.add_one_le_exp (-t)])) hu
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at hge; dsimp [h] at hge; linarith

private lemma exp_sub_one_div_le (u : ℝ) (hu : 0 < u) :
    (Real.exp u - 1) / (u * (Real.exp u + 1) ^ 2) ≤ (2 * (Real.exp u + 1))⁻¹ := by
  have hbound := two_mul_exp_sub_one_le u hu.le
  have hden_pos : 0 < u * (Real.exp u + 1) ^ 2 := by positivity
  have hexp_pos : 0 < Real.exp u + 1 := by positivity
  calc (Real.exp u - 1) / (u * (Real.exp u + 1) ^ 2)
      ≤ (u * (Real.exp u + 1) / 2) / (u * (Real.exp u + 1) ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
    _ = (2 * (Real.exp u + 1))⁻¹ := by field_simp [hu.ne', hexp_pos.ne']

private lemma hasDerivAt_half_log_one_add_exp_neg (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + Real.exp (-t)))
      ((2 * (Real.exp u + 1))⁻¹) u := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa using ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg).const_add 1
  refine ((hd1.log (by positivity)).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
  have hmul : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [(by positivity : Real.exp u + 1 ≠ 0)]; linarith [hmul]

private lemma tendsto_half_log_one_add_exp_neg :
    Tendsto (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + Real.exp (-t))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ 1 + Real.exp (-u)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at h2
  simpa using h2.const_mul (-(1 / 2 : ℝ))

private lemma integrableOn_Ioi_half_inv_exp_add_one :
    IntegrableOn (fun u : ℝ ↦ (2 * (Real.exp u + 1))⁻¹) (Set.Ioi (0 : ℝ)) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (fun u _ ↦ hasDerivAt_half_log_one_add_exp_neg u)
    (fun _ _ ↦ by positivity) tendsto_half_log_one_add_exp_neg

private lemma integral_Ioi_half_inv_exp_add_one :
    ∫ u in Set.Ioi (0 : ℝ), (2 * (Real.exp u + 1))⁻¹ = (1 / 2 : ℝ) * Real.log 2 := by
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ)) (l := 0)
    (fun u _ ↦ hasDerivAt_half_log_one_add_exp_neg u)
    (fun _ _ ↦ by positivity) tendsto_half_log_one_add_exp_neg
  rw [hint, zero_sub]
  simp only [neg_zero, Real.exp_zero, neg_mul, neg_neg, one_div]; norm_num

private lemma integrableOn_Ioi_exp_sub_one_div :
    IntegrableOn (fun u : ℝ ↦ (Real.exp u - 1) / (u * (Real.exp u + 1) ^ 2))
      (Set.Ioi (0 : ℝ)) := by
  refine MeasureTheory.Integrable.mono integrableOn_Ioi_half_inv_exp_add_one ?_ ?_
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ by
      have : 0 < u := Set.mem_Ioi.mp hu; positivity).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    have hu0 : 0 < u := hu
    have hexp1 : 1 ≤ Real.exp u := Real.one_le_exp hu0.le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact exp_sub_one_div_le u hu0

private lemma integrableOn_Ioi_exp_sub_one_div_cube (p : ℕ) (hp : p ≤ 1) :
    IntegrableOn
      (fun u : ℝ ↦ (2 : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) /
        (u * (Real.exp u + 1) ^ 3))
      (Set.Ioi (0 : ℝ)) := by
  refine MeasureTheory.Integrable.mono (integrableOn_Ioi_exp_sub_one_div.const_mul 2) ?_ ?_
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ by
      have : 0 < u := Set.mem_Ioi.mp hu; positivity).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    have hu0 : 0 < u := hu
    have hexp1 : 1 ≤ Real.exp u := Real.one_le_exp hu0.le
    have hexp0 : Real.exp u + 1 ≠ 0 := by positivity
    have hpow_le : Real.exp (u * (p : ℝ)) ≤ Real.exp u := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with rfl | rfl
      · simpa using hexp1
      · simp
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_nonpos (by linarith), neg_sub,
      abs_of_pos (Real.exp_pos _), abs_of_pos (mul_pos hu0 (by positivity)),
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (div_nonneg (by linarith) (by positivity))),
      show (2 : ℝ) * (Real.exp u - 1) * Real.exp (u * (p : ℝ)) / (u * (Real.exp u + 1) ^ 3) =
          2 * ((Real.exp u - 1) / (u * (Real.exp u + 1) ^ 2)) *
            (Real.exp (u * (p : ℝ)) / (Real.exp u + 1)) by field_simp [hu0.ne', hexp0]]
    exact mul_le_of_le_one_right
      (mul_nonneg (by positivity) (div_nonneg (by linarith) (by positivity)))
      ((div_le_one (by positivity)).mpr (by linarith))

/-- For $m = 3$, the ungrouped Bochner double sum in Eq. (23) on $(0, \infty)$ is strictly
less than $\mathrm{Re}\,\zeta(3)$. -/
theorem erratum_eq_23_bochner_three_lt_zeta_three :
    ((2 * Real.pi) ^ 2 / ((2 ^ 3 - 1) * (Nat.factorial 2 : ℝ))) *
      ∑ l ∈ Finset.Icc 1 3, ∑ p ∈ Finset.range l,
        ∫ u in Set.Ioi (0 : ℝ),
          (wStd 3 l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) /
            (u * (Real.exp u + 1) ^ l) <
      (riemannZeta 3).re := by
  have hw := wStd_three_eq
  have htop_zero : ∀ l ∈ Finset.Icc 1 3,
      ∫ u in Set.Ioi (0 : ℝ),
        (wStd 3 l : ℝ) * (1 - Real.exp u) * Real.exp (u * ((l - 1 : ℕ) : ℝ)) /
          (u * (Real.exp u + 1) ^ l) = 0 := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hl3 : l ≤ 3 := (Finset.mem_Icc.mp hl).2
    have hwl : (wStd 3 l : ℝ) ≠ 0 := by
      interval_cases l <;> [rw [hw.1]; rw [hw.2.1]; rw [hw.2.2]] <;> norm_num
    refine integral_undef fun h ↦ not_integrableOn_Ioi_eq23_top_term l hl1 ?_
    refine (h.const_mul (wStd 3 l : ℝ)⁻¹).congr (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [show (wStd 3 l : ℝ) * (1 - Real.exp u) * Real.exp (u * ((l - 1 : ℕ) : ℝ)) /
          (u * (Real.exp u + 1) ^ l) = (wStd 3 l : ℝ) * ((1 - Real.exp u) *
          Real.exp (u * ((l - 1 : ℕ) : ℝ)) / (u * (Real.exp u + 1) ^ l)) by ring,
      ← mul_assoc, inv_mul_cancel₀ hwl, one_mul]
  let f20 : ℝ → ℝ := fun u ↦
    (wStd 3 2 : ℝ) * (1 - Real.exp u) * Real.exp (u * ((0 : ℕ) : ℝ)) /
      (u * (Real.exp u + 1) ^ 2)
  let f30 : ℝ → ℝ := fun u ↦
    (wStd 3 3 : ℝ) * (1 - Real.exp u) * Real.exp (u * ((0 : ℕ) : ℝ)) /
      (u * (Real.exp u + 1) ^ 3)
  let f31 : ℝ → ℝ := fun u ↦
    (wStd 3 3 : ℝ) * (1 - Real.exp u) * Real.exp (u * ((1 : ℕ) : ℝ)) /
      (u * (Real.exp u + 1) ^ 3)
  have hf20_int : IntegrableOn f20 (Set.Ioi (0 : ℝ)) :=
    MeasureTheory.IntegrableOn.congr_fun (integrableOn_Ioi_exp_sub_one_div.const_mul 3)
      (fun u _ ↦ by
        simp only [f20, hw.2.1, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]; ring)
      measurableSet_Ioi
  have hf30_int : IntegrableOn f30 (Set.Ioi (0 : ℝ)) := by
    simpa only [f30, hw.2.2, Rat.cast_ofNat] using
      integrableOn_Ioi_exp_sub_one_div_cube 0 (by decide)
  have hf31_int : IntegrableOn f31 (Set.Ioi (0 : ℝ)) := by
    simpa only [f31, hw.2.2, Rat.cast_ofNat] using
      integrableOn_Ioi_exp_sub_one_div_cube 1 (by decide)
  have hsum_eq :
      ∑ l ∈ Finset.Icc 1 3, ∑ p ∈ Finset.range l,
          ∫ u in Set.Ioi (0 : ℝ),
            (wStd 3 l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) /
              (u * (Real.exp u + 1) ^ l) =
        ∫ u in Set.Ioi (0 : ℝ), (Real.exp u - 1) / (u * (Real.exp u + 1) ^ 2) := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [htop_zero 1 (by decide), htop_zero 2 (by decide), htop_zero 3 (by decide),
      zero_add, add_zero, add_zero]
    have h3031 : (∫ u in Set.Ioi (0 : ℝ), f30 u) + ∫ u in Set.Ioi (0 : ℝ), f31 u =
        ∫ u in Set.Ioi (0 : ℝ), (f30 u + f31 u) :=
      (MeasureTheory.integral_add hf30_int hf31_int).symm
    have hall : (∫ u in Set.Ioi (0 : ℝ), f20 u) + ∫ u in Set.Ioi (0 : ℝ), (f30 u + f31 u) =
        ∫ u in Set.Ioi (0 : ℝ), (f20 u + (f30 u + f31 u)) :=
      (MeasureTheory.integral_add hf20_int (hf30_int.add hf31_int)).symm
    change (∫ u in Set.Ioi (0 : ℝ), f20 u) +
        ((∫ u in Set.Ioi (0 : ℝ), f30 u) + ∫ u in Set.Ioi (0 : ℝ), f31 u) = _
    rw [h3031, hall]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := hu
    have hexp_pos : Real.exp u + 1 ≠ 0 := by positivity
    simp only [f20, f30, f31, hw.2.1, hw.2.2, Nat.cast_zero, Nat.cast_one,
      mul_zero, mul_one, Real.exp_zero]
    field_simp [hu0.ne', hexp_pos]; ring
  have hint_le :
      ∫ u in Set.Ioi (0 : ℝ), (Real.exp u - 1) / (u * (Real.exp u + 1) ^ 2) ≤
        (1 / 2 : ℝ) * Real.log 2 := by
    rw [← integral_Ioi_half_inv_exp_add_one]
    exact MeasureTheory.setIntegral_mono_on integrableOn_Ioi_exp_sub_one_div
      integrableOn_Ioi_half_inv_exp_add_one measurableSet_Ioi fun u hu ↦
      exp_sub_one_div_le u hu
  have hpre_pos : 0 < (2 * Real.pi) ^ 2 / ((2 ^ 3 - 1) * (Nat.factorial 2 : ℝ)) := by
    have := Real.pi_pos; positivity
  have hlhs_lt_one :
      ((2 * Real.pi) ^ 2 / ((2 ^ 3 - 1) * (Nat.factorial 2 : ℝ))) *
        ∑ l ∈ Finset.Icc 1 3, ∑ p ∈ Finset.range l,
          ∫ u in Set.Ioi (0 : ℝ),
            (wStd 3 l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) /
              (u * (Real.exp u + 1) ^ l) < 1 := by
    rw [hsum_eq]
    have hstep := mul_le_mul_of_nonneg_left hint_le hpre_pos.le
    rw [show ((2 * Real.pi) ^ 2 / ((2 ^ 3 - 1) * (Nat.factorial 2 : ℝ))) *
        ((1 / 2 : ℝ) * Real.log 2) = Real.pi ^ 2 * Real.log 2 / 7 by
      norm_num [Nat.factorial]; ring] at hstep
    exact hstep.trans_lt ((div_lt_one (by norm_num)).mpr
      (by nlinarith [Real.pi_lt_d2, Real.pi_pos, Real.log_two_lt_d9, Real.log_pos one_lt_two]))
  have hzeta_gt_one : (1 : ℝ) < (riemannZeta 3).re := by
    have h3 := (Harmonic.tsum_one_div_nat_add_one_pow (n := 3) (by decide)).symm
    norm_num at h3; rw [h3]
    have htwo := (Harmonic.summable_one_div_nat_add_one_pow (by decide : 2 ≤ 3)).sum_le_tsum
      (Finset.range 2) fun _ _ ↦ by positivity
    norm_num [Finset.sum_range_succ] at htwo; linarith
  exact hlhs_lt_one.trans hzeta_gt_one

/-- Disproof of the literal ungrouped Bochner-integral identity of Eq. (23) at $m = 3$
(source L301). -/
theorem erratum_eq_23_bochner_three_ne_zeta_three :
    ((2 * Real.pi) ^ 2 / ((2 ^ 3 - 1) * (Nat.factorial 2 : ℝ))) *
      ∑ l ∈ Finset.Icc 1 3, ∑ p ∈ Finset.range l,
        ∫ u in Set.Ioi (0 : ℝ),
          (wStd 3 l : ℝ) * (1 - Real.exp u) * Real.exp (u * (p : ℝ)) /
            (u * (Real.exp u + 1) ^ l) ≠
      (riemannZeta 3).re :=
  erratum_eq_23_bochner_three_lt_zeta_three.ne

/-! ### Erratum 3: Counterexample to the Theorem 5.2(1) deduction (`J_k = 1 / k`) -/

/-- The concrete positive null sequence $J_k = 1 / k$ ($k \ge 1$, extended by $0$ at $0$). -/
noncomputable def counterexampleJ (k : ℕ) : ℝ := 1 / (k : ℝ)

/-- Definitional formula for `counterexampleJ`. -/
theorem counterexampleJ_def (k : ℕ) : counterexampleJ k = 1 / (k : ℝ) := by rfl

/-- The auxiliary rational sequence $z_n^{\mathrm{rat}} \in \mathbb{Q}$ built from `tauCoeff`
via the triangular system of Eq. (29) applied to $J_k = 1 / k$. -/
noncomputable def counterexampleZSeqRat (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 2 (n + 1), tauCoeff (2 * n + 1) j * (1 / ((j - 1 : ℕ) : ℚ))

/-- Definitional formula for `counterexampleZSeqRat`. -/
theorem counterexampleZSeqRat_def (n : ℕ) :
    counterexampleZSeqRat n =
      ∑ j ∈ Finset.Icc 2 (n + 1), tauCoeff (2 * n + 1) j * (1 / ((j - 1 : ℕ) : ℚ)) := by
  rfl

/-- The real sequence $z_n = \sum_{j=2}^{n+1} \tau_j^{(2n+1)} J_{j-1}$ matching Eq. (29). -/
noncomputable def counterexampleZSeq (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 (n + 1), (tauCoeff (2 * n + 1) j : ℝ) * counterexampleJ (j - 1)

/-- Definitional formula for `counterexampleZSeq`. -/
theorem counterexampleZSeq_def (n : ℕ) :
    counterexampleZSeq n =
      ∑ j ∈ Finset.Icc 2 (n + 1), (tauCoeff (2 * n + 1) j : ℝ) * counterexampleJ (j - 1) := by
  rfl

/-- Positivity $0 < J_k$ for all $k \ge 1$. -/
theorem counterexampleJ_pos {k : ℕ} (hk : 1 ≤ k) : 0 < counterexampleJ k := by
  rw [counterexampleJ_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  positivity

/-- Convergence $\lim_{k \to \infty} J_k = 0$. -/
theorem tendsto_counterexampleJ_zero : Tendsto counterexampleJ atTop (𝓝 0) := by
  have heq : counterexampleJ = fun k : ℕ ↦ (k : ℝ)⁻¹ :=
    funext fun k ↦ by rw [counterexampleJ_def, one_div]
  rw [heq]
  exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop

/-- Rationality `counterexampleZSeq n = (counterexampleZSeqRat n : ℝ)`. -/
theorem counterexampleZSeq_eq_ratCast (n : ℕ) :
    counterexampleZSeq n = (counterexampleZSeqRat n : ℝ) := by
  rw [counterexampleZSeq_def, counterexampleZSeqRat_def, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [counterexampleJ_def]; push_cast; rfl

private lemma counterexampleZSeq_linearForm_nat :
    ∀ n : ℕ, 1 ≤ n →
      ∃ θ : ℕ → ℚ,
        (∑ k ∈ Finset.Icc 1 n, (θ k : ℝ) * counterexampleZSeq k) = counterexampleJ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hcoeff_ne : tauCoeff (2 * n + 1) (n + 1) ≠ 0 := tauCoeff_top_odd_ne_zero n hn
    have hsub : ∀ j ∈ Finset.Icc 2 n,
        ∃ φ : ℕ → ℚ,
          (∑ k ∈ Finset.Icc 1 (j - 1), (φ k : ℝ) * counterexampleZSeq k) =
            counterexampleJ (j - 1) := fun j hj ↦
      ih (j - 1) (by have := (Finset.mem_Icc.mp hj).2; omega)
        (by have := (Finset.mem_Icc.mp hj).1; omega)
    classical
    let φ : ℕ → ℕ → ℚ := fun j ↦
      if hj : j ∈ Finset.Icc 2 n then Classical.choose (hsub j hj) else fun _ ↦ 0
    have hφ : ∀ j ∈ Finset.Icc 2 n,
        (∑ k ∈ Finset.Icc 1 (j - 1), (φ j k : ℝ) * counterexampleZSeq k) =
          counterexampleJ (j - 1) := fun j hj ↦ by
      simp only [φ, hj, dite_true]; exact Classical.choose_spec (hsub j hj)
    let τinv : ℚ := (tauCoeff (2 * n + 1) (n + 1))⁻¹
    let θ : ℕ → ℚ := fun k ↦
      (if k = n then τinv else 0) -
        ∑ j ∈ Finset.Icc 2 n, if k ≤ j - 1 then τinv * tauCoeff (2 * n + 1) j * φ j k else 0
    refine ⟨θ, ?_⟩
    have htop : counterexampleZSeq n =
        (∑ j ∈ Finset.Icc 2 n, (tauCoeff (2 * n + 1) j : ℝ) * counterexampleJ (j - 1)) +
          (tauCoeff (2 * n + 1) (n + 1) : ℝ) * counterexampleJ n := by
      rw [counterexampleZSeq_def, Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1),
        Nat.add_sub_cancel]
    have hJ_solve : counterexampleJ n = (τinv : ℝ) * counterexampleZSeq n -
        ∑ j ∈ Finset.Icc 2 n, (τinv * tauCoeff (2 * n + 1) j : ℝ) * counterexampleJ (j - 1) := by
      have hτR : (tauCoeff (2 * n + 1) (n + 1) : ℝ) ≠ 0 := by exact_mod_cast hcoeff_ne
      rw [htop, Rat.cast_inv, mul_add, inv_mul_cancel_left₀ hτR, Finset.mul_sum,
        Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm, add_sub_cancel_left]
    have hdiag :
        ∑ k ∈ Finset.Icc 1 n, (if k = n then (τinv : ℝ) else 0) * counterexampleZSeq k =
          (τinv : ℝ) * counterexampleZSeq n := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [hkn]
      · intro hmem; exact False.elim (hmem (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
    have hswap :
        ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 2 n,
            (if k ≤ j - 1 then ((τinv * tauCoeff (2 * n + 1) j * φ j k : ℚ) : ℝ) else 0) *
              counterexampleZSeq k =
          ∑ j ∈ Finset.Icc 2 n,
            (τinv * tauCoeff (2 * n + 1) j : ℝ) * counterexampleJ (j - 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hsub_icc : Finset.Icc 1 (j - 1) ⊆ Finset.Icc 1 n :=
        Finset.Icc_subset_Icc_right (by omega)
      have hfilt :
          ∑ k ∈ Finset.Icc 1 n,
              (if k ≤ j - 1 then ((τinv * tauCoeff (2 * n + 1) j * φ j k : ℚ) : ℝ) else 0) *
                counterexampleZSeq k =
            ∑ k ∈ Finset.Icc 1 (j - 1),
              ((τinv * tauCoeff (2 * n + 1) j : ℚ) : ℝ) *
                ((φ j k : ℝ) * counterexampleZSeq k) := by
        rw [← Finset.sum_subset hsub_icc]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hle : k ≤ j - 1 := (Finset.mem_Icc.mp hk).2
          simp only [hle, ite_true]; push_cast; ring
        · intro k hk hknmem
          have hnot : ¬ k ≤ j - 1 := fun hle ↦
            hknmem (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hle⟩)
          simp only [hnot, ite_false, zero_mul]
      rw [hfilt, ← Finset.mul_sum, hφ j hj]; push_cast; rfl
    have hsplit :
        ∑ k ∈ Finset.Icc 1 n, (θ k : ℝ) * counterexampleZSeq k =
          (∑ k ∈ Finset.Icc 1 n, (if k = n then (τinv : ℝ) else 0) * counterexampleZSeq k) -
            ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 2 n,
              (if k ≤ j - 1 then ((τinv * tauCoeff (2 * n + 1) j * φ j k : ℚ) : ℝ) else 0) *
                counterexampleZSeq k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [θ]; push_cast; rw [sub_mul, Finset.sum_mul]
      congr 1
      · split_ifs <;> simp
      · refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hsplit, hdiag, hswap, ← hJ_solve]

/-- Exact Theorem 5.1 rational linear forms for `counterexampleZSeq` and `counterexampleJ`. -/
theorem counterexampleZSeq_linearForm (n : ℕ) (hn : 1 ≤ n) :
    ∃ θ : Fin n → ℚ, (∑ k : Fin n, (θ k : ℝ) * counterexampleZSeq (k.1 + 1)) =
      counterexampleJ n := by
  obtain ⟨θ, hθ⟩ := counterexampleZSeq_linearForm_nat n hn
  refine ⟨fun k ↦ θ (k.1 + 1), ?_⟩
  rw [Fin.sum_univ_eq_sum_range (n := n) (fun k ↦ (θ (k + 1) : ℝ) * counterexampleZSeq (k + 1))]
  refine (Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).trans hθ
  · rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- The $\mathbb{Q}$-vector space spanned by `{counterexampleZSeq (n + 1) | n : ℕ}` has
dimension $1$. -/
theorem finrank_span_counterexampleZSeq_eq_one :
    Module.finrank ℚ
      (Submodule.span ℚ (Set.range (fun n : ℕ ↦ counterexampleZSeq (n + 1)))) = 1 := by
  let S : Submodule ℚ ℝ :=
    Submodule.span ℚ (Set.range (fun n : ℕ ↦ counterexampleZSeq (n + 1)))
  have hz1 : counterexampleZSeq 1 = (1 / 7 : ℝ) := by
    rw [counterexampleZSeq_def, show 1 + 1 = 2 by rfl, Finset.Icc_self,
      Finset.sum_singleton, Nat.mul_one, show 2 + 1 = 3 by rfl,
      show 2 - 1 = 1 by rfl, counterexampleJ_def, Nat.cast_one, div_one, mul_one,
      tauCoeff_top_odd 1 le_rfl]
    norm_num
  have hS_eq : S = Submodule.span ℚ {(1 : ℝ)} := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, counterexampleZSeq_eq_ratCast (n + 1),
        show (counterexampleZSeqRat (n + 1) : ℝ) = counterexampleZSeqRat (n + 1) • (1 : ℝ) by
          simp [Rat.smul_def]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        show (1 : ℝ) = (7 : ℚ) • counterexampleZSeq 1 by rw [hz1, Rat.smul_def]; norm_num]
      exact S.smul_mem 7 (Submodule.subset_span ⟨0, rfl⟩)
  change Module.finrank ℚ S = 1
  rw [hS_eq]
  exact finrank_span_singleton (one_ne_zero : (1 : ℝ) ≠ 0)

/-- Full counterexample disproving the deduction in Theorem 5.2(1): explicit real sequences
`zSeq` and `J` satisfy nonvanishing of $\tau_{n+1}^{(2n+1)}$, $J_k > 0$, $J_k \to 0$, the exact
triangular Eq. (29) system, and the exact Theorem 5.1 rational linear forms, yet the
$\mathbb{Q}$-span of `{zSeq (n + 1) | n : ℕ}` has finite dimension $1 \neq \infty$. -/
theorem theorem_5_2_one_counterexample :
    ∃ (zSeq J : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ n → tauCoeff (2 * n + 1) (n + 1) ≠ 0) ∧
      (∀ k : ℕ, 1 ≤ k → 0 < J k) ∧
      Tendsto J atTop (𝓝 0) ∧
      (∀ n : ℕ, 1 ≤ n →
        zSeq n = ∑ j ∈ Finset.Icc 2 (n + 1), (tauCoeff (2 * n + 1) j : ℝ) * J (j - 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ θ : Fin n → ℚ, (∑ k : Fin n, (θ k : ℝ) * zSeq (k.1 + 1)) = J n) ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range (fun n : ℕ ↦ zSeq (n + 1)))) = 1 :=
  ⟨counterexampleZSeq, counterexampleJ,
    fun n hn ↦ tauCoeff_top_odd_ne_zero n hn,
    fun _ hk ↦ counterexampleJ_pos hk,
    tendsto_counterexampleJ_zero,
    fun n _ ↦ counterexampleZSeq_def n,
    fun n hn ↦ counterexampleZSeq_linearForm n hn,
    finrank_span_counterexampleZSeq_eq_one⟩

end Papers.arxiv_2308_12521
