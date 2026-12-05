module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nguyen, "A note on $\theta_2$",
   arXiv:2303.08093v1, https://arxiv.org/abs/2303.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LFunctions.ApproxFunctionalEq
public import Papers.arxiv_2303_08093.Defs
public import Papers.arxiv_2303_08093.TheoremOne

import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2303_08093.PropOnLHRepaired
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Section 6, Theorem 2, Selberg Sieve Arithmetic, and Joint Non-Vacuity (`arXiv:2303.08093`)

Formalizes Section 6 (`main.tex:1903-1980`), Theorem 2 (`thm:beatsSelberg`, `eq:tau2b`,
`eq:4over5`), the Selberg $\Lambda^2$-sieve exponent arithmetic of Sections 1.1 and 2.1
(`eq:selberg`, `eq:lambda`, `eq:14`, `eq:1237`, `eq:selbergb`, `eq:foursets`), and joint
non-vacuity witnesses for Theorems 1 and 2 of David Nguyen, *A note on $\theta_2$*
(`arXiv:2303.08093v1`).

## Proof outline

1. **Dual-integral splitting and short-range contour shift (`eq:204`)**: We split
   `kloostermanDualIntegral r W (1 + η) X p a 0 p` at $N_1 < p$ into a short piece
   $0 < n \le N_1$ and a long piece $N_1 < n < p$. On the short piece, we shift the contour
   left from $\mathrm{Re}(s) = 1 + \eta$ to $\mathrm{Re}(s) = \eta$ using
   `kloostermanDualIntegral_eq_of_contour_shift`, apply `exists_norm_dualKernel_le` ($\ell = 2$),
   Weil's bound `Int.norm_kloostermanSum_prime_le_of_not_dvd`, and the divisor bound
   `TauCeti.exists_pos_card_divisors_le_rpow` with exponent $\eta$ to obtain the bound
   $O((X / p^2)^{1 - \eta} p^{1/2} N_1)$.
2. **Long-range estimate on `conjectureLHPrime` (`eq:645d`)**: On the long piece $N_1 < n < p$,
   we apply `exists_norm_dualKernel_le` with $\ell = 4$ and `prop_onLH_repaired` (which supplies
   the factor $p^{1/2 + \eta} N_1^{-1/2} (1 + |t|)^2$), yielding an integrable $(1 + |t|)^{-2}$
   tail and the bound $O((X / p^2)^{-\eta} p^{1/2 + \eta} N_1^{-1/2})$.
3. **Parameter optimization and Theorem 2 (`thm:beatsSelberg`, `eq:tau2b`, `eq:4over5`)**:
   Choosing $N_1 = \lfloor p^{1/2 - 2\eta} \rfloor$ with $0 < \eta \le \min(\varepsilon / 4, 1/40)$
   balances the short and long pieces at $O(X^{1 - \eta} / p)$ uniformly for
   $p \le X^{4/5 - \varepsilon}$. Combining `c2w_eq_kloostermanDualIntegral_add`,
   `norm_c2w_sub_kloosterman_le`, `l2w_eq_kloostermanDualIntegral`,
   `delta2w_sub_c2w_add_l2w_bound`, and `smoothedDivisorSumAP_eq_coprime_add_delta2w` proves
   Theorem 2 and `ArithmeticFunction.HasSmoothDivisorLevel (4 / 5) Nat.Prime`.
4. **Selberg sieve arithmetic and joint non-vacuity**: We record $\lambda_2(\theta) = 8/\theta + 2$
   at $\theta = 2/3$ and $\theta = 4/5$, classify the integer pairs $(a, b)$ satisfying
   $\frac{4}{3} 2^a + \frac{2}{3} 2^b < 12 + \varepsilon$ (together with the counterexample to the
   swapped phrasing of $S_5$ in `main.tex:571`), and exhibit a joint non-vacuity witness for
   Theorems 1 and 2 via `ArithmeticFunction.exists_isSmoothMellinWeight_ne_zero`.

## Formalization Notes notes

- In `main.tex:531`, the statement of Theorem 2 (`thm:beatsSelberg`) contains a cross-reference
  typo `\ref{conj:levelone}` where `\ref{conj:LH}` is intended, as confirmed by `main.tex:528`,
  `main.tex:1904`, and `main.tex:1979`.
- In `main.tex:571`, the prose description of $S_5$ swaps $n$ and $n + 2$ ("$n + 2$ has at most two
  and $n$ has at most three prime factors"), which includes the eliminated case
  $\nu(n) = 3, \nu(n + 2) = 2$ where $\frac{4}{3} 2^3 + \frac{2}{3} 2^2 = \frac{40}{3} > 12$;
  the intended condition is $\nu(n) \le 2$ and $\nu(n + 2) \le 3$ (alongside the boundary case
  $\nu(n) = 3, \nu(n + 2) = 1$ giving $\frac{4}{3} 2^3 + \frac{2}{3} 2^1 = 12 < 12 + \varepsilon$).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_08093

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ## Section 1: Integrability and Splitting of Kloosterman Dual Integrals -/

private lemma integrable_inv_one_add_abs_sq :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(2 : ℤ))) volume := by
  refine integrable_inv_one_add_sq.mono'
    ((continuous_const.add continuous_abs).zpow₀ _ fun t ↦
      .inl (ne_of_gt (by linarith [abs_nonneg t] : (0 : ℝ) < 1 + |t|))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), zpow_neg, zpow_two, ← sq]
  exact inv_anti₀ (by positivity) (by nlinarith [sq_abs t, abs_nonneg t])

private lemma continuous_kloostermanDirichletSum {p : ℕ} (a : ℤ) (N₁ N₂ : ℕ) :
    Continuous (fun s : ℂ ↦ ∑ n ∈ Finset.Ioo N₁ N₂,
      (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s) := by
  refine (Differentiable.fun_sum (𝕜 := ℂ) fun n hn ↦ ?_).continuous
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le N₁) (Finset.mem_Ioo.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  exact (differentiable_const _).div (differentiable_id.const_cpow (.inl hn0))
    fun _ ↦ Complex.cpow_ne_zero_iff.mpr (.inl hn0)

private lemma integrable_dualKernel_kloostermanSum {r : ℕ} (hr : r ≤ 1)
    {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {σ X : ℝ} (hσ : 0 < σ) (hX : 0 < X) {p : ℕ} (hp : 0 < p) (a : ℤ) (N₁ N₂ : ℕ) :
    Integrable (fun t : ℝ ↦
      let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      dualKernel r W X p s * ∑ n ∈ Finset.Ioo N₁ N₂,
        (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s) volume := by
  obtain ⟨C_K, _, hK⟩ := exists_norm_dualKernel_le hr hW (σ₁ := σ) (σ₂ := σ) hσ 2
  set M : ℝ := ∑ n ∈ Finset.Ioo N₁ N₂,
    (n.divisors.card : ℝ) * ‖Int.kloostermanSum 1 (a * (n : ℤ)) p‖
  have hs_c : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun t : ℝ ↦
      dualKernel r W X p ((σ : ℂ) + (t : ℂ) * I) * ∑ n ∈ Finset.Ioo N₁ N₂,
        (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p /
          (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) :=
    ((differentiableOn_dualKernel hr hW hX hp).continuousOn.comp_continuous hs_c
      fun t ↦ by change 0 < ((σ : ℂ) + (t : ℂ) * I).re; simp [hσ]).mul
      ((continuous_kloostermanDirichletSum a N₁ N₂).comp hs_c)
  refine (integrable_inv_one_add_abs_sq.const_mul
      (C_K * (X / (p : ℝ) ^ 2) ^ (1 - σ) * M)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  have hdk := hK hX hp ((σ : ℂ) + (t : ℂ) * I) (by simp) (by simp)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hdk
  have hS_bd : ‖∑ n ∈ Finset.Ioo N₁ N₂,
      (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p /
        (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n hn ↦ by
      have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le N₁) (Finset.mem_Ioo.mp hn).1
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hn_pos]
      exact div_le_self (by positivity) (Real.one_le_rpow (by exact_mod_cast hn_pos)
        (by simp [hσ.le]))
  rw [norm_mul]
  calc ‖dualKernel r W X p ((σ : ℂ) + (t : ℂ) * I)‖ *
        ‖∑ n ∈ Finset.Ioo N₁ N₂, (n.divisors.card : ℂ) *
          Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ (C_K * (X / (p : ℝ) ^ 2) ^ (1 - σ) / (1 + |t|) ^ 2) * M :=
        mul_le_mul hdk hS_bd (norm_nonneg _) ((norm_nonneg _).trans hdk)
    _ = _ := by rw [div_eq_mul_inv, zpow_neg]; norm_cast; ring

/-- Additive splitting of `kloostermanDualIntegral` at a cutoff $N_1 < N_2$ into the short range
$0 < n \le N_1$ and the long range $N_1 < n < N_2$. -/
theorem kloostermanDualIntegral_split {r : ℕ} (hr : r ≤ 1)
    {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {σ X : ℝ} (hσ : 0 < σ) (hX : 0 < X)
    {p : ℕ} (hp : 0 < p) (a : ℤ) {N₁ N₂ : ℕ} (hN : N₁ < N₂) :
    kloostermanDualIntegral r W σ X p a 0 N₂ =
      kloostermanDualIntegral r W σ X p a 0 (N₁ + 1) +
        kloostermanDualIntegral r W σ X p a N₁ N₂ := by
  have hunion : Finset.Ioo 0 N₂ = Finset.Ioo 0 (N₁ + 1) ∪ Finset.Ioo N₁ N₂ := by
    ext n; simp only [Finset.mem_Ioo, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioo 0 (N₁ + 1)) (Finset.Ioo N₁ N₂) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp only [Finset.mem_Ioo] at h1 h2; omega
  rw [kloostermanDualIntegral_def, kloostermanDualIntegral_def, kloostermanDualIntegral_def,
    ← mul_add, ← MeasureTheory.integral_add
      (integrable_dualKernel_kloostermanSum hr hW hσ hX hp a 0 (N₁ + 1))
      (integrable_dualKernel_kloostermanSum hr hW hσ hX hp a N₁ N₂)]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [hunion, Finset.sum_union hdisj, mul_add]

/-! ## Section 2: Short-Range and Long-Range Kloosterman Dual Integral Bounds -/

/-- Short-range bound obtained by shifting the contour from $\mathrm{Re}(s) = 1 + \eta$ to
$\mathrm{Re}(s) = \eta$ and applying Weil's bound together with the divisor bound
$\tau_2(n) \ll_\eta n^\eta$. -/
theorem norm_kloostermanDualIntegral_short_le {r : ℕ} (hr : r ≤ 1)
    {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ}, p.Prime → ∀ (a : ℤ) {X : ℝ}, 0 < X → ∀ (N₁ : ℕ),
        ‖kloostermanDualIntegral r W (1 + η) X p a 0 (N₁ + 1)‖ ≤
          C * (X / (p : ℝ) ^ 2) ^ (1 - η) * (p : ℝ) ^ (1 / 2 : ℝ) * (N₁ : ℝ) := by
  obtain ⟨C_K, hC_K, hK⟩ := exists_norm_dualKernel_le hr hW (σ₁ := η) (σ₂ := η) hη 2
  obtain ⟨C_d, hC_d, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hη
  set I₂ : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℤ))
  have hI₂_nn : 0 ≤ I₂ := MeasureTheory.integral_nonneg fun _ ↦ by positivity
  refine ⟨(2 * Real.pi)⁻¹ * C_K * (2 * C_d) * (I₂ + 1), by positivity, fun {p} hp a {X} hX N₁ ↦ ?_⟩
  rw [← kloostermanDualIntegral_eq_of_contour_shift hr hW hη (by linarith) hX hp.pos a 0 (N₁ + 1),
    kloostermanDualIntegral_def, norm_mul, norm_inv,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_norm := (integrable_dualKernel_kloostermanSum hr hW hη hX hp.pos a 0 (N₁ + 1)).norm
  have hsum_bd (t : ℝ) :
      ‖∑ n ∈ Finset.Ioo 0 (N₁ + 1), (n.divisors.card : ℂ) *
        Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ ((η : ℂ) + (t : ℂ) * I)‖ ≤
        2 * C_d * (p : ℝ) ^ (1 / 2 : ℝ) * (N₁ : ℝ) := by
    have hterm : ∀ n ∈ Finset.Ioo 0 (N₁ + 1),
        ‖(n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p /
          (n : ℂ) ^ ((η : ℂ) + (t : ℂ) * I)‖ ≤ 2 * C_d * (p : ℝ) ^ (1 / 2 : ℝ) := by
      intro n hn
      have hn_pos : 0 < n := (Finset.mem_Ioo.mp hn).1
      have hn_rpow : (0 : ℝ) < (n : ℝ) ^ η := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn_pos) η
      have hweil : ‖Int.kloostermanSum 1 (a * (n : ℤ)) p‖ ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
        simpa [Real.sqrt_eq_rpow] using Int.norm_kloostermanSum_prime_le_of_not_dvd hp (a := 1)
          (b := a * (n : ℤ)) fun h ↦ hp.not_dvd_one (Int.ofNat_dvd.mp h.1)
      have hdiv_le : (n.divisors.card : ℝ) / (n : ℝ) ^ η ≤ C_d :=
        (div_le_iff₀ hn_rpow).mpr (hdiv n)
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hn_pos,
        show ((η : ℂ) + (t : ℂ) * I).re = η by simp, mul_div_right_comm]
      calc (n.divisors.card : ℝ) / (n : ℝ) ^ η * ‖Int.kloostermanSum 1 (a * (n : ℤ)) p‖
          ≤ C_d * (2 * (p : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
        _ = _ := by ring
    calc ‖∑ n ∈ Finset.Ioo 0 (N₁ + 1), _‖
        ≤ ∑ n ∈ Finset.Ioo 0 (N₁ + 1), ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.Ioo 0 (N₁ + 1), (2 * C_d * (p : ℝ) ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ioo 0 (N₁ + 1)).card : ℝ) * (2 * C_d * (p : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * C_d * (p : ℝ) ^ (1 / 2 : ℝ) * (N₁ : ℝ) := by
          rw [Nat.card_Ioo, show N₁ + 1 - 0 - 1 = N₁ by omega]; ring
  have hint_le : ‖∫ t : ℝ,
      let s : ℂ := (η : ℂ) + (t : ℂ) * I
      dualKernel r W X p s * ∑ n ∈ Finset.Ioo 0 (N₁ + 1),
        (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s‖ ≤
      C_K * (X / (p : ℝ) ^ 2) ^ (1 - η) * (2 * C_d * (p : ℝ) ^ (1 / 2 : ℝ) * (N₁ : ℝ)) * I₂ := by
    calc ‖∫ t : ℝ, _‖ ≤ ∫ t : ℝ, ‖_‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (C_K * (X / (p : ℝ) ^ 2) ^ (1 - η) *
            (2 * C_d * (p : ℝ) ^ (1 / 2 : ℝ) * (N₁ : ℝ))) * (1 + |t|) ^ (-(2 : ℤ)) := by
          refine MeasureTheory.integral_mono hint_norm
            (integrable_inv_one_add_abs_sq.const_mul _) fun t ↦ ?_
          have hdk := hK hX hp.pos ((η : ℂ) + (t : ℂ) * I) (by simp) (by simp)
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            add_zero, add_im, mul_im, zero_add] at hdk
          rw [norm_mul]
          calc ‖dualKernel r W X p ((η : ℂ) + (t : ℂ) * I)‖ *
                ‖∑ n ∈ Finset.Ioo 0 (N₁ + 1), (n.divisors.card : ℂ) *
                  Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ ((η : ℂ) + (t : ℂ) * I)‖
              ≤ (C_K * (X / (p : ℝ) ^ 2) ^ (1 - η) / (1 + |t|) ^ 2) *
                  (2 * C_d * (p : ℝ) ^ (1 / 2 : ℝ) * (N₁ : ℝ)) :=
                mul_le_mul hdk (hsum_bd t) (norm_nonneg _) ((norm_nonneg _).trans hdk)
            _ = _ := by rw [div_eq_mul_inv, zpow_neg]; norm_cast; ring
      _ = _ := MeasureTheory.integral_const_mul _ _
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, _‖
      ≤ (2 * Real.pi)⁻¹ * (C_K * (X / (p : ℝ) ^ 2) ^ (1 - η) *
          (2 * C_d * (p : ℝ) ^ (1 / 2 : ℝ) * (N₁ : ℝ)) * I₂) := by gcongr
    _ = ((2 * Real.pi)⁻¹ * C_K * (2 * C_d) * I₂) *
          (X / (p : ℝ) ^ 2) ^ (1 - η) * (p : ℝ) ^ (1 / 2 : ℝ) * (N₁ : ℝ) := by ring
    _ ≤ _ := by gcongr; linarith

/-- Long-range bound on `kloostermanDualIntegral r W (1 + η) X p a N₁ p` assuming
`conjectureLHPrime`, proved by pairing the quartic vertical decay of `dualKernel` with the
quadratic-in-$|t|$ bound `prop_onLH_repaired`. -/
theorem norm_kloostermanDualIntegral_long_le_onLH (hLH : conjectureLHPrime)
    {r : ℕ} (hr : r ≤ 1) {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 40) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ}, p.Prime → ∀ (a : ℤ), ¬ (p : ℤ) ∣ a →
        ∀ {X : ℝ}, 0 < X → ∀ (N₁ : ℕ), 1 ≤ N₁ → N₁ < p →
          ‖kloostermanDualIntegral r W (1 + η) X p a N₁ p‖ ≤
            C * (X / (p : ℝ) ^ 2) ^ (-η) * (p : ℝ) ^ (1 / 2 + η) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C_K, hC_K, hK⟩ := exists_norm_dualKernel_le hr hW (σ₁ := 1 + η) (σ₂ := 1 + η)
    (by linarith) 4
  obtain ⟨C_P, hC_P, hP⟩ := prop_onLH_repaired hLH hη hη_le
  set I₂ : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℤ))
  have hI₂_nn : 0 ≤ I₂ := MeasureTheory.integral_nonneg fun _ ↦ by positivity
  refine ⟨(2 * Real.pi)⁻¹ * C_K * C_P * (I₂ + 1), by positivity,
    fun {p} hp a ha {X} hX N₁ hN1 hN1p ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [kloostermanDualIntegral_def, norm_mul, norm_inv,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_norm :=
    (integrable_dualKernel_kloostermanSum hr hW (σ := 1 + η) (by linarith) hX hp.pos a N₁ p).norm
  have hint_le : ‖∫ t : ℝ,
      let s : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
      dualKernel r W X p s * ∑ n ∈ Finset.Ioo N₁ p,
        (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p / (n : ℂ) ^ s‖ ≤
      C_K * C_P * (X / (p : ℝ) ^ 2) ^ (-η) * (p : ℝ) ^ (1 / 2 + η) *
        (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) * I₂ := by
    calc ‖∫ t : ℝ, _‖ ≤ ∫ t : ℝ, ‖_‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (C_K * C_P * (X / (p : ℝ) ^ 2) ^ (-η) * (p : ℝ) ^ (1 / 2 + η) *
            (N₁ : ℝ) ^ (-(1 / 2 : ℝ))) * (1 + |t|) ^ (-(2 : ℤ)) := by
          refine MeasureTheory.integral_mono hint_norm
            (integrable_inv_one_add_abs_sq.const_mul _) fun t ↦ ?_
          have hdk := hK hX hp.pos (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) (by simp) (by simp)
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            add_zero, add_im, mul_im, zero_add, show 1 - (1 + η) = -η by ring] at hdk
          have hPt := hP p a ha t N₁ p hN1 hN1p le_rfl
          dsimp only [] at hPt
          have h1t_pos : (0 : ℝ) < 1 + |t| := by positivity
          rw [norm_mul]
          calc ‖dualKernel r W X p (((1 + η : ℝ) : ℂ) + (t : ℂ) * I)‖ *
                ‖∑ n ∈ Finset.Ioo N₁ p, (n.divisors.card : ℂ) *
                  Int.kloostermanSum 1 (a * (n : ℤ)) p /
                    (n : ℂ) ^ (((1 + η : ℝ) : ℂ) + (t : ℂ) * I)‖
              ≤ (C_K * (X / (p : ℝ) ^ 2) ^ (-η) / (1 + |t|) ^ 4) *
                  (C_P * (p : ℝ) ^ (1 / 2 + η) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + |t|) ^ 2) :=
                mul_le_mul hdk hPt (norm_nonneg _) ((norm_nonneg _).trans hdk)
            _ = _ := by
                rw [zpow_neg, show ((1 + |t|) ^ (2 : ℤ))⁻¹ = ((1 + |t|) ^ 2)⁻¹ by norm_cast]
                field_simp [h1t_pos.ne']
      _ = _ := MeasureTheory.integral_const_mul _ _
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, _‖
      ≤ (2 * Real.pi)⁻¹ * (C_K * C_P * (X / (p : ℝ) ^ 2) ^ (-η) *
          (p : ℝ) ^ (1 / 2 + η) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) * I₂) := by gcongr
    _ = ((2 * Real.pi)⁻¹ * C_K * C_P * I₂) * (X / (p : ℝ) ^ 2) ^ (-η) *
          (p : ℝ) ^ (1 / 2 + η) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ _ := by gcongr; linarith

/-! ## Section 3: Conditional Bounds on $C_{2,w}$, $L_{2,w}$, and Theorem 2 -/

private lemma norm_kloostermanDualIntegral_le_onLH (hLH : conjectureLHPrime)
    {r : ℕ} (hr : r ≤ 1) {W : ℝ → ℂ} (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη_ε : η ≤ ε / 4) (hη_le : η ≤ 1 / 40) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ}, p.Prime → ∀ (a : ℤ), ¬ (p : ℤ) ∣ a →
        ∀ {X : ℝ}, 1 ≤ X → (p : ℝ) ≤ X ^ ((4 / 5 : ℝ) - ε) →
          ‖kloostermanDualIntegral r W (1 + η) X p a 0 p‖ ≤ C * X ^ (1 - η) / (p : ℝ) := by
  obtain ⟨C_s, hC_s, hs⟩ := norm_kloostermanDualIntegral_short_le hr hW hη
  obtain ⟨C_l, hC_l, hl⟩ := norm_kloostermanDualIntegral_long_le_onLH hLH hr hW hη hη_le
  refine ⟨C_s + C_l * Real.sqrt 2, by positivity, fun {p} hp a ha {X} hX hpX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set α : ℝ := 1 / 2 - 2 * η
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt : α < 1 := by dsimp [α]; linarith
  set N₁ : ℕ := ⌊(p : ℝ) ^ α⌋₊
  have hpα_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ α := Real.one_le_rpow hp1.le hα_pos.le
  have hpα_lt : (p : ℝ) ^ α < (p : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hp1 hα_lt
  have hN1_ge1 : 1 ≤ N₁ := Nat.le_floor (by exact_mod_cast hpα_ge1)
  have hN1_le_pα : (N₁ : ℝ) ≤ (p : ℝ) ^ α := Nat.floor_le (by positivity)
  have hN1_lt_p : N₁ < p := by
    exact_mod_cast lt_of_le_of_lt hN1_le_pα hpα_lt
  have hN1_ge_half : (1 / 2 : ℝ) * (p : ℝ) ^ α ≤ (N₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ α)
    have h1 : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN1_ge1
    change (p : ℝ) ^ α < (N₁ : ℝ) + 1 at hlt
    linarith
  have hshort_pow : (X / (p : ℝ) ^ 2) ^ (1 - η) * (p : ℝ) ^ (1 / 2 : ℝ) * (N₁ : ℝ) ≤
      X ^ (1 - η) / (p : ℝ) := by
    calc (X / (p : ℝ) ^ 2) ^ (1 - η) * (p : ℝ) ^ (1 / 2 : ℝ) * (N₁ : ℝ)
        ≤ (X / (p : ℝ) ^ 2) ^ (1 - η) * (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ α := by gcongr
      _ = X ^ (1 - η) / (p : ℝ) := by
          rw [Real.div_rpow hX_pos.le (sq_nonneg _), div_eq_mul_inv,
            ← Real.rpow_neg (sq_nonneg _), ← Real.rpow_natCast (p : ℝ) 2,
            ← Real.rpow_mul hp_pos.le, mul_assoc, mul_assoc, ← Real.rpow_add hp_pos,
            ← Real.rpow_add hp_pos,
            show ((2 : ℕ) : ℝ) * -(1 - η) + ((1 / 2 : ℝ) + α) = -(1 : ℝ) by
              dsimp [α]; ring,
            Real.rpow_neg_one, div_eq_mul_inv]
  have hN1_rpow : (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * (p : ℝ) ^ (-(1 / 4) + η) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hN1_ge_half
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    refine h1.trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp_pos.le,
      show α * -(1 / 2 : ℝ) = -(1 / 4) + η by dsimp [α]; ring,
      one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
      show (2 : ℝ) ^ (2⁻¹ : ℝ) = Real.sqrt 2 by rw [Real.sqrt_eq_rpow, one_div]]
  have hlong_pow : (X / (p : ℝ) ^ 2) ^ (-η) * (p : ℝ) ^ (1 / 2 + η) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt 2 * (X ^ (1 - η) / (p : ℝ)) := by
    calc (X / (p : ℝ) ^ 2) ^ (-η) * (p : ℝ) ^ (1 / 2 + η) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (X / (p : ℝ) ^ 2) ^ (-η) * (p : ℝ) ^ (1 / 2 + η) *
            (Real.sqrt 2 * (p : ℝ) ^ (-(1 / 4) + η)) := by gcongr
      _ = Real.sqrt 2 * ((X / (p : ℝ) ^ 2) ^ (-η) * (p : ℝ) ^ (1 / 2 + η) *
            (p : ℝ) ^ (-(1 / 4) + η)) := by ring
      _ ≤ Real.sqrt 2 * (X ^ (1 - η) / (p : ℝ)) := by
          gcongr
          rw [le_div_iff₀ hp_pos, Real.div_rpow hX_pos.le (sq_nonneg _), div_eq_mul_inv,
            ← Real.rpow_neg (sq_nonneg _), neg_neg, ← Real.rpow_natCast (p : ℝ) 2,
            ← Real.rpow_mul hp_pos.le,
            show X ^ (-η) * (p : ℝ) ^ ((2 : ℕ) * η) * (p : ℝ) ^ (1 / 2 + η) *
                  (p : ℝ) ^ (-(1 / 4) + η) * (p : ℝ) =
                X ^ (-η) * ((p : ℝ) ^ ((2 : ℕ) * η) * (p : ℝ) ^ (1 / 2 + η) *
                  (p : ℝ) ^ (-(1 / 4) + η) * (p : ℝ) ^ (1 : ℝ)) by
              rw [Real.rpow_one]; ring,
            ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos,
            show ((2 : ℕ) : ℝ) * η + (1 / 2 + η) + (-(1 / 4) + η) + 1 = 5 / 4 + 4 * η by
              push_cast; ring]
          calc X ^ (-η) * (p : ℝ) ^ (5 / 4 + 4 * η)
              ≤ X ^ (-η) * (X ^ ((4 / 5 : ℝ) - ε)) ^ (5 / 4 + 4 * η) := by gcongr
            _ = X ^ (-η + ((4 / 5 : ℝ) - ε) * (5 / 4 + 4 * η)) := by
                rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]
            _ ≤ X ^ (1 - η) := Real.rpow_le_rpow_of_exponent_le hX (by nlinarith)
  rw [kloostermanDualIntegral_split hr hW (by linarith) hX_pos hp.pos a hN1_lt_p]
  calc ‖kloostermanDualIntegral r W (1 + η) X p a 0 (N₁ + 1) +
          kloostermanDualIntegral r W (1 + η) X p a N₁ p‖
      ≤ ‖kloostermanDualIntegral r W (1 + η) X p a 0 (N₁ + 1)‖ +
          ‖kloostermanDualIntegral r W (1 + η) X p a N₁ p‖ := norm_add_le _ _
    _ ≤ C_s * (X / (p : ℝ) ^ 2) ^ (1 - η) * (p : ℝ) ^ (1 / 2 : ℝ) * (N₁ : ℝ) +
          C_l * (X / (p : ℝ) ^ 2) ^ (-η) * (p : ℝ) ^ (1 / 2 + η) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) :=
        add_le_add (hs hp a hX_pos N₁) (hl hp a ha hX_pos N₁ hN1_ge1 hN1_lt_p)
    _ ≤ C_s * (X ^ (1 - η) / (p : ℝ)) + C_l * (Real.sqrt 2 * (X ^ (1 - η) / (p : ℝ))) := by
        rw [mul_assoc C_s, mul_assoc C_s, mul_assoc C_l, mul_assoc C_l]
        gcongr
    _ = _ := by ring

private lemma not_dvd_natCast_of_coprime {p a : ℕ} (hp : p.Prime) (ha : Nat.Coprime a p) :
    ¬ (p : ℤ) ∣ (a : ℤ) :=
  fun h ↦ (hp.coprime_iff_not_dvd.mp ha.symm) (Int.ofNat_dvd.mp h)

/-- Conditional estimate $C_{2,w}(X; p, a) \ll p^{-1} X^{1 - \eta}$ on `conjectureLHPrime` for
$p \le X^{4/5 - \varepsilon}$ and $0 < \eta \le \min(\varepsilon / 4, 1 / 40)$. -/
theorem norm_c2w_le_onLH (hLH : conjectureLHPrime) {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη_ε : η ≤ ε / 4) (hη_le : η ≤ 1 / 40) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} (hp : p.Prime) (a : ℕ) {X : ℝ},
        Nat.Coprime a p → 1 ≤ X → (p : ℝ) ≤ X ^ ((4 / 5 : ℝ) - ε) →
        have : NeZero p := ⟨hp.ne_zero⟩
        ‖c2w W η X p (a : ZMod p)‖ ≤ C * X ^ (1 - η) / (p : ℝ) := by
  obtain ⟨C₁, hC₁, hK⟩ := norm_kloostermanDualIntegral_le_onLH hLH (r := 0) (by omega)
    hW hε hη hη_ε hη_le
  obtain ⟨C₂, hC₂, hR⟩ := norm_c2w_sub_kloosterman_le hW hη
  refine ⟨C₁ + C₂, by positivity, fun {p} hp a {X} ha hX hpX ↦ ?_⟩
  dsimp only; have : NeZero p := ⟨hp.ne_zero⟩
  have hX_pos : 0 < X := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ha_ndvd : ¬ (p : ℤ) ∣ (a : ℤ) := not_dvd_natCast_of_coprime hp ha
  have hna_ndvd : ¬ (p : ℤ) ∣ (-(a : ℤ)) := fun h ↦ ha_ndvd (dvd_neg.mp h)
  set K : ℂ := (1 / 2 : ℂ) * (kloostermanDualIntegral 0 W (1 + η) X p (a : ℤ) 0 p +
    kloostermanDualIntegral 0 W (1 + η) X p (-(a : ℤ)) 0 p)
  have hK_bd : ‖K‖ ≤ C₁ * X ^ (1 - η) / (p : ℝ) := by
    rw [show K = _ from rfl, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    linarith [hK hp (a : ℤ) ha_ndvd hX hpX, hK hp (-(a : ℤ)) hna_ndvd hX hpX,
      norm_add_le (kloostermanDualIntegral 0 W (1 + η) X p (a : ℤ) 0 p)
        (kloostermanDualIntegral 0 W (1 + η) X p (-(a : ℤ)) 0 p)]
  have hrem_pow : (p : ℝ)⁻¹ * (X / (p : ℝ) ^ 2) ^ (-η) ≤ X ^ (1 - η) / (p : ℝ) := by
    rw [show X ^ (1 - η) / (p : ℝ) = (p : ℝ)⁻¹ * X ^ (1 - η) by rw [div_eq_mul_inv, mul_comm]]
    gcongr
    rw [Real.div_rpow hX_pos.le (sq_nonneg _), div_eq_mul_inv, ← Real.rpow_neg (sq_nonneg _),
      neg_neg, ← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]
    have hpX45 : (p : ℝ) ≤ X ^ (4 / 5 : ℝ) :=
      hpX.trans (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
    calc X ^ (-η) * (p : ℝ) ^ ((2 : ℕ) * η)
        ≤ X ^ (-η) * (X ^ (4 / 5 : ℝ)) ^ ((2 : ℕ) * η) := by gcongr
      _ = X ^ (-η + (4 / 5 : ℝ) * ((2 : ℕ) * η)) := by
          rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]
      _ ≤ X ^ (1 - η) := Real.rpow_le_rpow_of_exponent_le hX (by push_cast; linarith)
  calc ‖c2w W η X p (a : ZMod p)‖ = ‖K + (c2w W η X p (a : ZMod p) - K)‖ := by congr 1; ring
    _ ≤ ‖K‖ + ‖c2w W η X p (a : ZMod p) - K‖ := norm_add_le _ _
    _ ≤ C₁ * X ^ (1 - η) / (p : ℝ) + C₂ * (p : ℝ)⁻¹ * (X / (p : ℝ) ^ 2) ^ (-η) :=
        add_le_add hK_bd (hR hp a ha hX_pos)
    _ ≤ C₁ * X ^ (1 - η) / (p : ℝ) + C₂ * (X ^ (1 - η) / (p : ℝ)) := by rw [mul_assoc C₂]; gcongr
    _ = _ := by ring

/-- Conditional estimate $L_{2,w}(X; p, a) \ll p^{-1} X^{1 - \eta}$ on `conjectureLHPrime` for
$p \le X^{4/5 - \varepsilon}$ and $0 < \eta \le \min(\varepsilon / 4, 1 / 40)$. -/
theorem norm_l2w_le_onLH (hLH : conjectureLHPrime) {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη_ε : η ≤ ε / 4) (hη_le : η ≤ 1 / 40) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} (hp : p.Prime) (a : ℕ) {X : ℝ},
        Nat.Coprime a p → 1 ≤ X → (p : ℝ) ≤ X ^ ((4 / 5 : ℝ) - ε) →
        have : NeZero p := ⟨hp.ne_zero⟩
        ‖l2w W η X p (a : ZMod p)‖ ≤ C * X ^ (1 - η) / (p : ℝ) := by
  obtain ⟨C₁, hC₁, hK⟩ := norm_kloostermanDualIntegral_le_onLH hLH (r := 1) (by omega)
    hW hε hη hη_ε hη_le
  refine ⟨C₁, hC₁, fun {p} hp a {X} ha hX hpX ↦ ?_⟩
  dsimp only; have : NeZero p := ⟨hp.ne_zero⟩
  have ha_ndvd : ¬ (p : ℤ) ∣ (a : ℤ) := not_dvd_natCast_of_coprime hp ha
  have hna_ndvd : ¬ (p : ℤ) ∣ (-(a : ℤ)) := fun h ↦ ha_ndvd (dvd_neg.mp h)
  rw [l2w_eq_kloostermanDualIntegral hW hη (by linarith) hp ha, norm_mul,
    show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  linarith [hK hp (a : ℤ) ha_ndvd hX hpX, hK hp (-(a : ℤ)) hna_ndvd hX hpX,
    norm_sub_le (kloostermanDualIntegral 1 W (1 + η) X p (a : ℤ) 0 p)
      (kloostermanDualIntegral 1 W (1 + η) X p (-(a : ℤ)) 0 p)]

/-- Conditional smooth-weight level of distribution $4/5$ for $\tau_2$ modulo primes under
`conjectureLHPrime`. Note that the published statement in the source contains a cross-reference
typo referencing Conjecture A where Conjecture 1 (`conjectureLHPrime`) is intended. -/
theorem theorem_two_prime_level_four_fifths (hLH : conjectureLHPrime) {W : ℝ → ℂ}
    (hW : ArithmeticFunction.IsSmoothMellinWeight W) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ}, p.Prime → ∀ (a : ℕ) {X : ℝ},
        Nat.Coprime a p → 1 ≤ X → (p : ℝ) ≤ X ^ ((4 / 5 : ℝ) - ε) →
        ‖smoothedDivisorSumAP W X p a -
            ((p : ℂ) - 1)⁻¹ * smoothedDivisorCoprimeSum W X p‖ ≤
          C * X ^ (1 - δ) / (p : ℝ) := by
  set η : ℝ := min (ε / 4) (1 / 40)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_ε : η ≤ ε / 4 := min_le_left _ _
  have hη_le : η ≤ 1 / 40 := min_le_right _ _
  obtain ⟨C_tail, hC_tail, htail⟩ := delta2w_sub_c2w_add_l2w_bound hW (ε₀ := 1 / 5) (ε := η)
    (A := 1) (by norm_num) hη (by linarith) (by norm_num)
  obtain ⟨C_c, hC_c, hc⟩ := norm_c2w_le_onLH hLH hW hε hη hη_ε hη_le
  obtain ⟨C_l, hC_l, hl⟩ := norm_l2w_le_onLH hLH hW hε hη hη_ε hη_le
  refine ⟨η, hη, C_tail + C_c + C_l, by positivity, fun {p} hp a {X} ha hX hpX ↦ ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hX_pos : 0 < X := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpX5 : (p : ℝ) ≤ X ^ (1 - (1 / 5 : ℝ)) :=
    hpX.trans (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
  rw [smoothedDivisorSumAP_eq_coprime_add_delta2w hW hX_pos hp ha, add_sub_cancel_left]
  have htri : ‖delta2w W X p (a : ZMod p)‖ ≤
      ‖delta2w W X p (a : ZMod p) - (c2w W η X p (a : ZMod p) + l2w W η X p (a : ZMod p))‖ +
        ‖c2w W η X p (a : ZMod p)‖ + ‖l2w W η X p (a : ZMod p)‖ := by
    have h1 := norm_add_le (delta2w W X p (a : ZMod p) -
      (c2w W η X p (a : ZMod p) + l2w W η X p (a : ZMod p)))
      (c2w W η X p (a : ZMod p) + l2w W η X p (a : ZMod p))
    rw [sub_add_cancel] at h1
    linarith [norm_add_le (c2w W η X p (a : ZMod p)) (l2w W η X p (a : ZMod p))]
  have htail_pow : X ^ (-(1 : ℝ)) ≤ X ^ (1 - η) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    calc X ^ (-(1 : ℝ)) * (p : ℝ) ≤ X ^ (-(1 : ℝ)) * X ^ (1 - (1 / 5 : ℝ)) := by gcongr
      _ = X ^ (-(1 : ℝ) + (1 - 1 / 5)) := (Real.rpow_add hX_pos _ _).symm
      _ ≤ X ^ (1 - η) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  calc ‖delta2w W X p (a : ZMod p)‖
      ≤ C_tail * X ^ (-(1 : ℝ)) + C_c * X ^ (1 - η) / (p : ℝ) + C_l * X ^ (1 - η) / (p : ℝ) :=
        htri.trans (add_le_add (add_le_add (htail hp a hX hpX5) (hc hp a ha hX hpX))
          (hl hp a ha hX hpX))
    _ ≤ C_tail * (X ^ (1 - η) / (p : ℝ)) + C_c * X ^ (1 - η) / (p : ℝ) +
          C_l * X ^ (1 - η) / (p : ℝ) := by gcongr
    _ = _ := by ring

/-- Conditional level of distribution $4/5$ modulo primes packaged as
`ArithmeticFunction.HasSmoothDivisorLevel (4 / 5) Nat.Prime`. -/
theorem theorem_two_hasSmoothDivisorLevel (hLH : conjectureLHPrime) :
    ArithmeticFunction.HasSmoothDivisorLevel (4 / 5 : ℝ) Nat.Prime := by
  rw [ArithmeticFunction.hasSmoothDivisorLevel_iff]
  intro W hW ε hε
  obtain ⟨δ, hδ, C, hC, hbd⟩ := theorem_two_prime_level_four_fifths hLH hW hε
  refine ⟨δ, hδ, C, hC, fun q a X hq hX ha hqX ↦ ?_⟩
  have htot_eq : (q.totient : ℂ) = (q : ℂ) - 1 := by
    rw [Nat.totient_prime hq, Nat.cast_sub hq.one_le, Nat.cast_one]
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq.pos)
  have htot_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hmain := hbd hq a ha hX hqX
  rw [smoothedDivisorSumAP_def, smoothedDivisorCoprimeSum_def] at hmain
  rw [htot_eq]
  exact hmain.trans (by rw [mul_div_assoc]; gcongr)

/-! ## Section 4: Selberg $\Lambda^2$-Sieve Exponent Arithmetic -/

/-- Selberg $\Lambda^2$-sieve threshold $\lambda_2(\theta) = 8 / \theta + 2$ governing twin-prime
approximations in terms of the divisor level of distribution $\theta$. -/
noncomputable def selbergLambda2 (θ : ℝ) : ℝ :=
  8 / θ + 2

theorem selbergLambda2_def (θ : ℝ) : selbergLambda2 θ = 8 / θ + 2 := by
  rfl

/-- At the unconditional level $\theta = 2/3$, Selberg's sieve constant equals $14$. -/
theorem selbergLambda2_two_thirds : selbergLambda2 (2 / 3) = 14 := by
  rw [selbergLambda2_def]; norm_num

/-- At the conditional level $\theta = 4/5$, Selberg's sieve constant improves to $12$. -/
theorem selbergLambda2_four_fifths : selbergLambda2 (4 / 5) = 12 := by
  rw [selbergLambda2_def]; norm_num

/-- Exact evaluation of the Selberg sieve form at the two extreme pairs $(2, 3)$ and $(3, 2)$,
both lying below the $\lambda_2(2/3) = 14$ threshold. -/
theorem selberg_sieve_two_thirds_values :
    (4 / 3 : ℝ) * (2 : ℝ) ^ 2 + (2 / 3 : ℝ) * (2 : ℝ) ^ 3 = 32 / 3 ∧
      (4 / 3 : ℝ) * (2 : ℝ) ^ 3 + (2 / 3 : ℝ) * (2 : ℝ) ^ 2 = 40 / 3 ∧
      (32 / 3 : ℝ) < 14 ∧ (40 / 3 : ℝ) < 14 := by
  norm_num

/-- Classification of positive integer prime-factor counts $(a, b)$ satisfying the Selberg
$\Lambda^2$-sieve inequality $\frac{4}{3} 2^a + \frac{2}{3} 2^b < 12 + \varepsilon$ for
$0 < \varepsilon < 4/3$, showing that $(a, b) = (3, 2)$ is eliminated while $(a, b) = (3, 1)$
remains on the boundary $12 < 12 + \varepsilon$. -/
theorem selberg_sieve_classification_four_fifths {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {ε : ℝ} (hε_lt : ε < 4 / 3)
    (hineq : (4 / 3 : ℝ) * (2 : ℝ) ^ a + (2 / 3 : ℝ) * (2 : ℝ) ^ b < 12 + ε) :
    ((a ≤ 2 ∧ b ≤ 3) ∨ (a = 3 ∧ b = 1)) ∧ ¬ (a = 3 ∧ b = 2) := by
  have hnat_lt : 4 * 2 ^ a + 2 * 2 ^ b < 40 := by
    have hreal : ((4 * 2 ^ a + 2 * 2 ^ b : ℕ) : ℝ) < (40 : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  have ha_le : a ≤ 3 := by
    by_contra h
    have h4 : 4 ≤ a := by omega
    have hpow : 16 ≤ 2 ^ a := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h4
    omega
  refine ⟨?_, ?_⟩
  · by_cases ha3 : a = 3
    · right
      refine ⟨ha3, ?_⟩
      subst ha3
      have hb_le : b ≤ 1 := by
        by_contra h
        have h2 : 2 ≤ b := by omega
        have hpow : 4 ≤ 2 ^ b := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h2
        omega
      omega
    · left
      refine ⟨by omega, ?_⟩
      have ha_pow : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      by_contra h
      have h4 : 4 ≤ b := by omega
      have hb_pow : 16 ≤ 2 ^ b := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h4
      omega
  · rintro ⟨rfl, rfl⟩; norm_num at hnat_lt

/-- Strict threshold version: any positive integers $(a, b)$ satisfying
$\frac{4}{3} 2^a + \frac{2}{3} 2^b < 12$ must satisfy $a \le 2$ and $b \le 3$. -/
theorem selberg_sieve_classification_four_fifths_strict {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hineq : (4 / 3 : ℝ) * (2 : ℝ) ^ a + (2 / 3 : ℝ) * (2 : ℝ) ^ b < 12) :
    a ≤ 2 ∧ b ≤ 3 := by
  have hcls := selberg_sieve_classification_four_fifths ha hb (ε := 1) (by norm_num) (by linarith)
  rcases hcls.1 with h | ⟨rfl, rfl⟩
  · exact h
  · norm_num at hineq

/-- Counterexample showing that the swapped pair $(a, b) = (3, 2)$ admitted by the literal prose
wording of $S_5$ violates the $\lambda_2(4/5) = 12$ bound since
$\frac{4}{3} 2^3 + \frac{2}{3} 2^2 = \frac{40}{3} > 12$. -/
theorem selberg_sieve_S5_swap_counterexample :
    (4 / 3 : ℝ) * (2 : ℝ) ^ 3 + (2 / 3 : ℝ) * (2 : ℝ) ^ 2 = 40 / 3 ∧
      (12 : ℝ) < (4 / 3 : ℝ) * (2 : ℝ) ^ 3 + (2 / 3 : ℝ) * (2 : ℝ) ^ 2 := by
  norm_num

/-! ## Section 5: Joint Non-Vacuity Witness for Theorems 1 and 2 -/

/-- Joint non-vacuity witness showing that all hypotheses of Theorems 1 and 2 are simultaneously
satisfied by a nontrivial smooth Mellin weight $W$ with $W(3/2) \neq 0$, a prime modulus $p$, a
coprime residue class $a$, and real parameters $X \ge 1$ and $\varepsilon > 0$ with
$p \le X^{2/3 - \varepsilon}$ and $p \le X^{4/5 - \varepsilon}$. -/
theorem theorem_one_and_two_hypotheses_nonvacuous :
    ∃ (W : ℝ → ℂ) (p a : ℕ) (X ε : ℝ),
      ArithmeticFunction.IsSmoothMellinWeight W ∧ W (3 / 2) ≠ 0 ∧
      p.Prime ∧ Nat.Coprime a p ∧ 1 ≤ X ∧ 0 < ε ∧
      (p : ℝ) ≤ X ^ ((2 / 3 : ℝ) - ε) ∧ (p : ℝ) ≤ X ^ ((4 / 5 : ℝ) - ε) := by
  obtain ⟨W, hW, hW_ne⟩ := ArithmeticFunction.exists_isSmoothMellinWeight_ne_zero
  refine ⟨W, 2, 1, 4, 1 / 6, hW, hW_ne, Nat.prime_two, Nat.coprime_one_left 2, by norm_num,
    by norm_num, ?_, ?_⟩
  · rw [show (2 / 3 : ℝ) - 1 / 6 = 1 / 2 by norm_num, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  · calc ((2 : ℕ) : ℝ) = (4 : ℝ) ^ ((1 / 2 : ℝ)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (4 : ℝ) ^ ((4 / 5 : ℝ) - 1 / 6) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

end Papers.arxiv_2303_08093
