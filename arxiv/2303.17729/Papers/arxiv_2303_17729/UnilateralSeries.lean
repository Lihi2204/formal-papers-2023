module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "Bethe Ansatz and
   Rogers-Ramanujan-type identities", arXiv:2303.17729 (v1), https://arxiv.org/abs/2303.17729.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.RamanujanPsi11
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2303_17729.AuxiliarySeries
public import Papers.arxiv_2303_17729.BaxterEquations
public import Papers.arxiv_2303_17729.SpectralEquivalence
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Bornology.Basic

/-!
# Unilateral $q$-Hypergeometric Series for $H(x/q)$ and $H'(q x)$ and Bilateral $q$-Pochhammer API

Formalizes Eqs. (18) and (19) of Sergey Sergeev's *Bethe Ansatz and Rogers-Ramanujan-type
identities* (`arXiv:2303.17729v1`), solving the Wronskian relations of $H^\#$ with $Q$ and $Q'$
by telescoping unilateral basic hypergeometric series, together with the bilateral shifted
$q$-Pochhammer symbol $(a; q)_n$ ($n \in \mathbb{Z}$) and its shift and ratio identities used in
the bilateral identities of `RogersRamanujanIdentities`.

## Main declarations

* `Papers.arxiv_2303_17729.hasSum_auxH_qPochhammer`,
  `Papers.arxiv_2303_17729.auxH_eq_tsum_qPochhammer`: unilateral $q$-hypergeometric series for
  $H(x / q)$ (Eq. 18).
* `Papers.arxiv_2303_17729.hasSum_auxHPrime_qPochhammer`,
  `Papers.arxiv_2303_17729.auxHPrime_eq_tsum_qPochhammer`: unilateral $q$-hypergeometric series
  for $H'(q x)$ (repaired Eq. 19).
* `Papers.arxiv_2303_17729.qPochhammerInt`: bilateral shifted $q$-Pochhammer symbol $(a; q)_n$
  for $n \in \mathbb{Z}$.
* `Papers.arxiv_2303_17729.qPochhammerInt_div_eq_psi11Ratio`: agreement of bilateral
  $q$-Pochhammer quotients with `QCalculus.psi11Ratio`.
* `Papers.arxiv_2303_17729.qPochhammerInt_add_one_eq_mul_shift`: leftward shift identity
  $(a; q)_{n+1} = (1 - a)(q a; q)_n$ across all $n \in \mathbb{Z}$.

## Source correspondence

* `main.tex` (`arXiv:2303.17729v1`):
  * Eq. (18), lines 209–211: `hasSum_auxH_qPochhammer`, `auxH_eq_tsum_qPochhammer`.
  * Eq. (19), lines 213–215: `hasSum_auxHPrime_qPochhammer`, `auxHPrime_eq_tsum_qPochhammer`
    (in `arXiv:2303.17729v1`, Eq. (19), `main.tex` line 214, the denominator is printed as
    $Q'(q^{n+1} x) Q'(q^n x)$ rather than $Q'(q^{-n} x) Q'(q^{1-n} x)$; see
    `SpectralExamples.printed_eq19_counterexample` and `README.md#formalization-notes`).
  * Lines 217–233 (bilateral Pochhammer conventions): `qPochhammerInt`,
    `qPochhammerInt_div_eq_psi11Ratio`, `qPochhammerInt_add_one_eq_mul_shift`.
-/

public section

namespace Papers.arxiv_2303_17729

open Complex Filter Metric Polynomial Set Topology

/-! ### Analytic and telescoping helpers -/

private lemma summable_mul_pow_of_tendsto {v : ℕ → ℂ} {L c : ℂ}
    (hv : Tendsto v atTop (nhds L)) (hc : ‖c‖ < 1) :
    Summable fun n : ℕ ↦ v n * c ^ n := by
  have hnorm : Tendsto (fun n : ℕ ↦ ‖v n‖) atTop (nhds ‖L‖) := hv.norm
  have hev : ∀ᶠ n : ℕ in atTop, ‖v n * c ^ n‖ ≤ (‖L‖ + 1) * ‖c‖ ^ n := by
    filter_upwards [hnorm.eventually (gt_mem_nhds (by linarith : ‖L‖ < ‖L‖ + 1))] with n hn
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right hn.le (pow_nonneg (norm_nonneg c) n)
  exact Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (norm_nonneg c) hc).mul_left (‖L‖ + 1)) hev

private lemma hasSum_of_telescope {A u : ℕ → ℂ} {D : ℂ} (hD : D ≠ 0)
    (hsum : Summable u) (hstep : ∀ n : ℕ, D * u n = A n - A (n + 1))
    (hlim : Tendsto A atTop (nhds 0)) :
    HasSum u (A 0 / D) := by
  rw [hsum.hasSum_iff_tendsto_nat]
  have hpart : ∀ M : ℕ, D * (∑ n ∈ Finset.range M, u n) = A 0 - A M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih, hstep M]
      ring
  have htend_mul : Tendsto (fun M : ℕ ↦ D * ∑ n ∈ Finset.range M, u n) atTop (nhds (A 0)) := by
    have hsub : Tendsto (fun M : ℕ ↦ A 0 - A M) atTop (nhds (A 0 - 0)) :=
      tendsto_const_nhds.sub hlim
    rw [sub_zero] at hsub
    exact hsub.congr fun M ↦ (hpart M).symm
  refine (htend_mul.div_const D).congr fun M ↦ ?_
  exact mul_div_cancel_left₀ _ hD

/-- For $z \in \mathbb{C}$ with $\lVert z \rVert < 1$, $1 - z \ne 0$. -/
theorem one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h0
  have heq : 1 = z := sub_eq_zero.mp h0
  rw [← heq, norm_one] at hz
  exact lt_irrefl 1 hz

/-- Non-resonance bound: when $\lVert q \rVert < 1$ and $\lVert c q^S \xi^N \rVert < 1$,
$c q^{S+n} \xi^N \ne 1$ for every $n \ge 1$. -/
theorem res_ne_one_of_norm_lt_one {q ξ c : ℂ} {N S : ℕ} (hq1 : ‖q‖ < 1)
    (hc : ‖c * q ^ S * ξ ^ N‖ < 1) :
    ∀ n : ℕ, 1 ≤ n → c * q ^ (S + n) * ξ ^ N ≠ 1 := by
  intro n _ heq
  have hrew : c * q ^ (S + n) * ξ ^ N = (c * q ^ S * ξ ^ N) * q ^ n := by
    rw [pow_add]
    ring
  have hlt : ‖(c * q ^ S * ξ ^ N) * q ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg q) hq1.le)).trans_lt hc
  rw [← hrew, heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma tendsto_div_pow_cobounded' {q y : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hy : y ≠ 0) :
    Tendsto (fun m : ℕ ↦ y / q ^ m) atTop (Bornology.cobounded ℂ) := by
  have hpow : Tendsto (fun m : ℕ ↦ q ^ m * y⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).mul_const y⁻¹
  have hne : ∀ m : ℕ, q ^ m * y⁻¹ ≠ 0 := fun m ↦
    mul_ne_zero (pow_ne_zero m hq0) (inv_ne_zero hy)
  have hnhdsNE : Tendsto (fun m : ℕ ↦ q ^ m * y⁻¹) atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow
      (Filter.Eventually.of_forall hne)
  have hinv := Filter.tendsto_inv₀_nhdsNE_zero.comp hnhdsNE
  refine hinv.congr fun m ↦ ?_
  dsimp only [Function.comp_def]
  have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
  field_simp [hqm, hy]

/-! ### Unilateral $q$-hypergeometric expansions of $H(x/q)$ and $H'(q x)$ (Eqs. 18–19) -/

/-- **Eq. (18)** (`HasSum` form, `main.tex` line 210): telescoping Eq. (15a) (`wronskianHQ_eq`)
along $q^n x \to 0$ yields the convergent unilateral $q$-hypergeometric series for
$H(x / q) / \bigl((1 - \omega q^S \xi^N) Q(x / q) (\xi x; q)_\infty^N\bigr)$. -/
theorem hasSum_auxH_qPochhammer {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hγ₀ : ‖ω * q ^ S * ξ ^ N‖ < 1)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht0 : t.coeff 0 = 1 + ω * q ^ S * ξ ^ N) (hQ0 : Q.eval 0 = 1)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) (hξ : ξ ≠ 0)
    {x : ℂ} (hξx : ∀ n : ℕ, ξ * q ^ n * x ≠ 1)
    (hQx : ∀ n : ℕ, Q.eval (q ^ n * x) ≠ 0) (hQx_div : Q.eval (x / q) ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (ω * q ^ S * ξ ^ N) ^ n / (Q.eval (q ^ ((n : ℤ) - 1) * x) * Q.eval (q ^ n * x)) *
          (TauCeti.qPochhammer (x / ξ) q n / TauCeti.qPochhammer (ξ * x) q n) ^ N)
      (auxH t N S q ξ ω (x / q) /
        ((1 - ω * q ^ S * ξ ^ N) * Q.eval (x / q) *
          (TauCeti.qPochhammerInf (ξ * x) q) ^ N)) := by
  let γ₀ : ℂ := ω * q ^ S * ξ ^ N
  let D : ℂ := (1 - γ₀) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N
  let u : ℕ → ℂ := fun n ↦
    γ₀ ^ n / (Q.eval (q ^ ((n : ℤ) - 1) * x) * Q.eval (q ^ n * x)) *
      (TauCeti.qPochhammer (x / ξ) q n / TauCeti.qPochhammer (ξ * x) q n) ^ N
  let A : ℕ → ℂ := fun n ↦
    γ₀ ^ n * (TauCeti.qPochhammer (x / ξ) q n) ^ N *
      (auxH t N S q ξ ω (q ^ n * x / q) / Q.eval (q ^ n * x / q))
  have hξx' : ∀ k : ℕ, ξ * x * q ^ k ≠ 1 := fun k ↦ by
    have hk := hξx k
    rwa [show ξ * x * q ^ k = ξ * q ^ k * x by ring]
  have hp_inf_ne : TauCeti.qPochhammerInf (ξ * x) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq1 hξx'
  have hD_ne : D ≠ 0 :=
    mul_ne_zero (one_sub_ne_zero_of_norm_lt_one hγ₀) (pow_ne_zero N hp_inf_ne)
  have hq_shift : ∀ n : ℕ, q ^ ((n : ℤ) - 1) * x = q ^ n * x / q := fun n ↦ by
    rw [zpow_sub₀ hq0, zpow_natCast, zpow_one, div_mul_eq_mul_div]
  have hQ_prev_ne : ∀ n : ℕ, Q.eval (q ^ n * x / q) ≠ 0 := by
    intro n
    cases n with
    | zero => simpa using hQx_div
    | succ m =>
      have hdiv : q ^ (m + 1) * x / q = q ^ m * x := by
        rw [pow_succ]
        field_simp [hq0]
      rw [hdiv]
      exact hQx m
  have hq_tend : Tendsto (fun n : ℕ ↦ q ^ n * x) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).mul_const x
  have hq_div_tend : Tendsto (fun n : ℕ ↦ q ^ n * x / q) atTop (nhds 0) := by
    simpa using hq_tend.div_const q
  have hQ_tend1 : Tendsto (fun n : ℕ ↦ Q.eval (q ^ ((n : ℤ) - 1) * x)) atTop (nhds 1) := by
    have ht : Tendsto (fun n : ℕ ↦ Q.eval (q ^ n * x / q)) atTop (nhds 1) := by
      simpa only [Function.comp_def, hQ0] using Q.continuous.continuousAt.tendsto.comp hq_div_tend
    exact ht.congr fun n ↦ by rw [hq_shift]
  have hQ_tend2 : Tendsto (fun n : ℕ ↦ Q.eval (q ^ n * x)) atTop (nhds 1) := by
    simpa only [Function.comp_def, hQ0] using Q.continuous.continuousAt.tendsto.comp hq_tend
  have hp_num_tend : Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (x / ξ) q n) atTop
      (nhds (TauCeti.qPochhammerInf (x / ξ) q)) :=
    TauCeti.tendsto_qPochhammer hq1 (x / ξ)
  have hp_den_tend : Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (ξ * x) q n) atTop
      (nhds (TauCeti.qPochhammerInf (ξ * x) q)) :=
    TauCeti.tendsto_qPochhammer hq1 (ξ * x)
  have hsum : Summable u := by
    let v : ℕ → ℂ := fun n ↦
      (Q.eval (q ^ ((n : ℤ) - 1) * x) * Q.eval (q ^ n * x))⁻¹ *
        (TauCeti.qPochhammer (x / ξ) q n / TauCeti.qPochhammer (ξ * x) q n) ^ N
    have hv_tend : Tendsto v atTop
        (nhds ((1 * 1 : ℂ)⁻¹ *
          (TauCeti.qPochhammerInf (x / ξ) q / TauCeti.qPochhammerInf (ξ * x) q) ^ N)) :=
      ((hQ_tend1.mul hQ_tend2).inv₀ (by norm_num)).mul
        ((hp_num_tend.div hp_den_tend hp_inf_ne).pow N)
    refine (summable_mul_pow_of_tendsto hv_tend hγ₀).congr fun n ↦ ?_
    dsimp only [v, u]
    ring
  have hstep : ∀ n : ℕ, D * u n = A n - A (n + 1) := by
    intro n
    have hw := wronskianHQ_eq hq0 hq1 hres ht0 hQ0 hTQ (q ^ n * x)
    have hp_split := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (ξ * x) n
    have harg : ξ * (q ^ n * x) = ξ * x * q ^ n := by ring
    rw [harg] at hw
    have hp_n_ne : TauCeti.qPochhammer (ξ * x) q n ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hξx' k
    have hQ1_ne : Q.eval (q ^ n * x / q) ≠ 0 := hQ_prev_ne n
    have hQ2_ne : Q.eval (q ^ n * x) ≠ 0 := hQx n
    have hnext_q : q ^ (n + 1) * x / q = q ^ n * x := by
      rw [pow_succ]
      field_simp [hq0]
    have hpoch_next : γ₀ ^ (n + 1) * (TauCeti.qPochhammer (x / ξ) q (n + 1)) ^ N =
        γ₀ ^ n * (TauCeti.qPochhammer (x / ξ) q n) ^ N *
          (ω * q ^ S * (ξ - q ^ n * x) ^ N) := by
      rw [pow_succ', TauCeti.qPochhammer_succ, mul_pow (TauCeti.qPochhammer (x / ξ) q n)]
      have hlin : ξ ^ N * (1 - x / ξ * q ^ n) ^ N = (ξ - q ^ n * x) ^ N := by
        rw [← mul_pow]
        congr 1
        field_simp [hξ]
      dsimp only [γ₀]
      calc ω * q ^ S * ξ ^ N * (ω * q ^ S * ξ ^ N) ^ n *
              ((TauCeti.qPochhammer (x / ξ) q n) ^ N * (1 - x / ξ * q ^ n) ^ N)
          = (ω * q ^ S * ξ ^ N) ^ n * (TauCeti.qPochhammer (x / ξ) q n) ^ N *
              (ω * q ^ S * (ξ ^ N * (1 - x / ξ * q ^ n) ^ N)) := by ring
        _ = (ω * q ^ S * ξ ^ N) ^ n * (TauCeti.qPochhammer (x / ξ) q n) ^ N *
              (ω * q ^ S * (ξ - q ^ n * x) ^ N) := by rw [hlin]
    dsimp only [D, u, A]
    rw [hq_shift n, hnext_q, hpoch_next, hp_split,
      mul_pow (TauCeti.qPochhammer (ξ * x) q n),
      div_pow (TauCeti.qPochhammer (x / ξ) q n)]
    have hpN_ne : (TauCeti.qPochhammer (ξ * x) q n) ^ N ≠ 0 := pow_ne_zero N hp_n_ne
    have hD_simp : ((1 - γ₀) * ((TauCeti.qPochhammer (ξ * x) q n) ^ N *
          (TauCeti.qPochhammerInf (ξ * x * q ^ n) q) ^ N)) *
        (γ₀ ^ n / (Q.eval (q ^ n * x / q) * Q.eval (q ^ n * x)) *
          ((TauCeti.qPochhammer (x / ξ) q n) ^ N /
            (TauCeti.qPochhammer (ξ * x) q n) ^ N)) =
        γ₀ ^ n * (TauCeti.qPochhammer (x / ξ) q n) ^ N *
          (((1 - ω * q ^ S * ξ ^ N) * (TauCeti.qPochhammerInf (ξ * x * q ^ n) q) ^ N) /
            (Q.eval (q ^ n * x / q) * Q.eval (q ^ n * x))) := by
      dsimp only [γ₀]
      calc ((1 - ω * q ^ S * ξ ^ N) * ((TauCeti.qPochhammer (ξ * x) q n) ^ N *
                (TauCeti.qPochhammerInf (ξ * x * q ^ n) q) ^ N)) *
              ((ω * q ^ S * ξ ^ N) ^ n / (Q.eval (q ^ n * x / q) * Q.eval (q ^ n * x)) *
                ((TauCeti.qPochhammer (x / ξ) q n) ^ N /
                  (TauCeti.qPochhammer (ξ * x) q n) ^ N))
          = (ω * q ^ S * ξ ^ N) ^ n *
              ((TauCeti.qPochhammer (ξ * x) q n) ^ N *
                ((TauCeti.qPochhammer (x / ξ) q n) ^ N /
                  (TauCeti.qPochhammer (ξ * x) q n) ^ N)) *
              (((1 - ω * q ^ S * ξ ^ N) * (TauCeti.qPochhammerInf (ξ * x * q ^ n) q) ^ N) /
                (Q.eval (q ^ n * x / q) * Q.eval (q ^ n * x))) := by ring
        _ = (ω * q ^ S * ξ ^ N) ^ n * (TauCeti.qPochhammer (x / ξ) q n) ^ N *
              (((1 - ω * q ^ S * ξ ^ N) * (TauCeti.qPochhammerInf (ξ * x * q ^ n) q) ^ N) /
                (Q.eval (q ^ n * x / q) * Q.eval (q ^ n * x))) := by
              rw [mul_div_cancel₀ _ hpN_ne]
    rw [hD_simp, ← hw, sub_div, mul_div_mul_right _ _ hQ2_ne,
      mul_comm (Q.eval (q ^ n * x / q)) (Q.eval (q ^ n * x)),
      mul_div_mul_right _ _ hQ1_ne]
    ring
  have hlim : Tendsto A atTop (nhds 0) := by
    have hγ_tend : Tendsto (fun n : ℕ ↦ γ₀ ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hγ₀
    have hH_cont : Continuous (auxH t N S q ξ ω) := (differentiable_auxH t N S hq1 hres).continuous
    have hH_tend : Tendsto (fun n : ℕ ↦ auxH t N S q ξ ω (q ^ n * x / q)) atTop (nhds 1) := by
      simpa only [Function.comp_def, auxH_zero] using hH_cont.continuousAt.tendsto.comp hq_div_tend
    have hQ_div_tend : Tendsto (fun n : ℕ ↦ Q.eval (q ^ n * x / q)) atTop (nhds 1) := by
      simpa only [Function.comp_def, hQ0] using Q.continuous.continuousAt.tendsto.comp hq_div_tend
    have hprod := (hγ_tend.mul (hp_num_tend.pow N)).mul (hH_tend.div hQ_div_tend one_ne_zero)
    simpa using hprod
  have hts := hasSum_of_telescope hD_ne hsum hstep hlim
  have hA0 : A 0 / D = auxH t N S q ξ ω (x / q) /
      ((1 - ω * q ^ S * ξ ^ N) * Q.eval (x / q) *
        (TauCeti.qPochhammerInf (ξ * x) q) ^ N) := by
    dsimp only [A, D, γ₀]
    simp only [pow_zero, TauCeti.qPochhammer_zero, one_pow, one_mul, div_div]
    congr 1
    ring
  rwa [hA0] at hts

/-- **Eq. (18)** (`main.tex` line 210): unilateral $q$-hypergeometric representation of $H(x / q)$,
\[
  H(x/q) = (1 - \omega q^S \xi^N) Q(x/q) (\xi x; q)_\infty^N
    \sum_{n=0}^\infty \frac{(\omega q^S \xi^N)^n}{Q(q^{n-1} x) Q(q^n x)}
      \frac{(x/\xi; q)_n^N}{(\xi x; q)_n^N}.
\] -/
theorem auxH_eq_tsum_qPochhammer {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hγ₀ : ‖ω * q ^ S * ξ ^ N‖ < 1)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht0 : t.coeff 0 = 1 + ω * q ^ S * ξ ^ N) (hQ0 : Q.eval 0 = 1)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) (hξ : ξ ≠ 0)
    {x : ℂ} (hξx : ∀ n : ℕ, ξ * q ^ n * x ≠ 1)
    (hQx : ∀ n : ℕ, Q.eval (q ^ n * x) ≠ 0) (hQx_div : Q.eval (x / q) ≠ 0) :
    auxH t N S q ξ ω (x / q) =
      (1 - ω * q ^ S * ξ ^ N) * Q.eval (x / q) *
        (TauCeti.qPochhammerInf (ξ * x) q) ^ N *
        ∑' n : ℕ,
          (ω * q ^ S * ξ ^ N) ^ n / (Q.eval (q ^ ((n : ℤ) - 1) * x) * Q.eval (q ^ n * x)) *
            (TauCeti.qPochhammer (x / ξ) q n / TauCeti.qPochhammer (ξ * x) q n) ^ N := by
  have hs := hasSum_auxH_qPochhammer hq0 hq1 hγ₀ hres ht0 hQ0 hTQ hξ hξx hQx hQx_div
  have hp_inf_ne : TauCeti.qPochhammerInf (ξ * x) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq1 fun k ↦ by
      have hk := hξx k
      rwa [show ξ * x * q ^ k = ξ * q ^ k * x by ring]
  have hden : (1 - ω * q ^ S * ξ ^ N) * Q.eval (x / q) *
      (TauCeti.qPochhammerInf (ξ * x) q) ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (one_sub_ne_zero_of_norm_lt_one hγ₀) hQx_div)
      (pow_ne_zero N hp_inf_ne)
  rw [hs.tsum_eq, mul_div_cancel₀ _ hden]

/-- **Repaired Eq. (19)** (`HasSum` form, `main.tex` line 214): telescoping Eq. (15b)
(`wronskianHPrimeQPrime_eq`) along $q^{1-n} x \to \infty$ yields the convergent unilateral
$q$-hypergeometric series for
$H'(q x) / \bigl(\kappa (1 - \omega^{-1} q^S \xi^N) Q'(q x) (\xi / x; q)_\infty^N\bigr)$
(repairing the `arXiv:2303.17729v1` exponent typo $Q'(q^{n+1} x) Q'(q^n x)$ to
$Q'(q^{-n} x) Q'(q^{1-n} x)$). -/
theorem hasSum_auxHPrime_qPochhammer {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (hγ₀' : ‖ω⁻¹ * q ^ S * ξ ^ N‖ < 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht : IsTransferMatrix N S q ξ ω t) (hQdeg : Q.natDegree ≤ S) (hκ : Q.coeff S ≠ 0)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) {x : ℂ} (hx : x ≠ 0) (hξ : ξ ≠ 0)
    (hξx : ∀ n : ℕ, q ^ n * ξ / x ≠ 1)
    (hQx : ∀ n : ℕ, Q.eval (q ^ (1 - (n : ℤ)) * x) ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (ω⁻¹ * q ^ S * ξ ^ N) ^ n /
          (dualPoly Q S (q ^ (-(n : ℤ)) * x) * dualPoly Q S (q ^ (1 - (n : ℤ)) * x)) *
          (TauCeti.qPochhammer ((ξ * x)⁻¹) q n / TauCeti.qPochhammer (ξ / x) q n) ^ N)
      (auxHPrime t N S q ξ ω (q * x) /
        (Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) * dualPoly Q S (q * x) *
          (TauCeti.qPochhammerInf (ξ / x) q) ^ N)) := by
  let γ₀' : ℂ := ω⁻¹ * q ^ S * ξ ^ N
  let D' : ℂ := Q.coeff S * (1 - γ₀') * (TauCeti.qPochhammerInf (ξ / x) q) ^ N
  let u' : ℕ → ℂ := fun n ↦
    γ₀' ^ n / (dualPoly Q S (q ^ (-(n : ℤ)) * x) * dualPoly Q S (q ^ (1 - (n : ℤ)) * x)) *
      (TauCeti.qPochhammer ((ξ * x)⁻¹) q n / TauCeti.qPochhammer (ξ / x) q n) ^ N
  let B : ℕ → ℂ := fun n ↦
    γ₀' ^ n * (TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N *
      (auxHPrime t N S q ξ ω (q ^ (1 - (n : ℤ)) * x) /
        dualPoly Q S (q ^ (1 - (n : ℤ)) * x))
  have hξx' : ∀ k : ℕ, ξ / x * q ^ k ≠ 1 := fun k ↦ by
    have hk := hξx k
    rwa [show ξ / x * q ^ k = q ^ k * ξ / x by ring]
  have hp_inf_ne : TauCeti.qPochhammerInf (ξ / x) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq1 hξx'
  have hD'_ne : D' ≠ 0 :=
    mul_ne_zero (mul_ne_zero hκ (one_sub_ne_zero_of_norm_lt_one hγ₀')) (pow_ne_zero N hp_inf_ne)
  have hy_eq : ∀ n : ℕ, q ^ (1 - (n : ℤ)) * x = q * x / q ^ n := fun n ↦ by
    rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_one, zpow_neg, zpow_natCast]
    ring
  have hy_ne : ∀ n : ℕ, q ^ (1 - (n : ℤ)) * x ≠ 0 := fun n ↦
    mul_ne_zero (zpow_ne_zero _ hq0) hx
  have hdual_ne : ∀ n : ℕ, dualPoly Q S (q ^ (1 - (n : ℤ)) * x) ≠ 0 := fun n ↦ by
    rw [dualPoly_apply]
    exact div_ne_zero (hQx n) (pow_ne_zero S (hy_ne n))
  have hshift_z : ∀ n : ℕ, q ^ (-(n : ℤ)) * x = q ^ (1 - ((n + 1 : ℕ) : ℤ)) * x := fun n ↦ by
    congr 2
    omega
  have hcob1 : Tendsto (fun n : ℕ ↦ q ^ (1 - (n : ℤ)) * x) atTop (Bornology.cobounded ℂ) :=
    (tendsto_div_pow_cobounded' hq0 hq1 (mul_ne_zero hq0 hx)).congr fun n ↦ (hy_eq n).symm
  have hcob2 : Tendsto (fun n : ℕ ↦ q ^ (-(n : ℤ)) * x) atTop (Bornology.cobounded ℂ) :=
    (tendsto_div_pow_cobounded' hq0 hq1 hx).congr fun n ↦ by
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
  have hQ'_tend1 : Tendsto (fun n : ℕ ↦ dualPoly Q S (q ^ (-(n : ℤ)) * x)) atTop
      (nhds (Q.coeff S)) :=
    (tendsto_dualPoly_cobounded hQdeg).comp hcob2
  have hQ'_tend2 : Tendsto (fun n : ℕ ↦ dualPoly Q S (q ^ (1 - (n : ℤ)) * x)) atTop
      (nhds (Q.coeff S)) :=
    (tendsto_dualPoly_cobounded hQdeg).comp hcob1
  have hp_num_tend : Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer ((ξ * x)⁻¹) q n) atTop
      (nhds (TauCeti.qPochhammerInf ((ξ * x)⁻¹) q)) :=
    TauCeti.tendsto_qPochhammer hq1 ((ξ * x)⁻¹)
  have hp_den_tend : Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (ξ / x) q n) atTop
      (nhds (TauCeti.qPochhammerInf (ξ / x) q)) :=
    TauCeti.tendsto_qPochhammer hq1 (ξ / x)
  have hsum : Summable u' := by
    let v' : ℕ → ℂ := fun n ↦
      (dualPoly Q S (q ^ (-(n : ℤ)) * x) * dualPoly Q S (q ^ (1 - (n : ℤ)) * x))⁻¹ *
        (TauCeti.qPochhammer ((ξ * x)⁻¹) q n / TauCeti.qPochhammer (ξ / x) q n) ^ N
    have hv'_tend : Tendsto v' atTop
        (nhds ((Q.coeff S * Q.coeff S)⁻¹ *
          (TauCeti.qPochhammerInf ((ξ * x)⁻¹) q /
            TauCeti.qPochhammerInf (ξ / x) q) ^ N)) :=
      ((hQ'_tend1.mul hQ'_tend2).inv₀ (mul_ne_zero hκ hκ)).mul
        ((hp_num_tend.div hp_den_tend hp_inf_ne).pow N)
    refine (summable_mul_pow_of_tendsto hv'_tend hγ₀').congr fun n ↦ ?_
    dsimp only [v', u']
    ring
  have hstep : ∀ n : ℕ, D' * u' n = B n - B (n + 1) := by
    intro n
    set y : ℂ := q ^ (1 - (n : ℤ)) * x
    have hw := wronskianHPrimeQPrime_eq hq0 hq1 hω ht hres' hQdeg hTQ (hy_ne n)
    have hy_div_q : y / q = q ^ (-(n : ℤ)) * x := by
      dsimp only [y]
      rw [hy_eq n, zpow_neg, zpow_natCast]
      field_simp [hq0]
    have hqξ_y : q * ξ / y = ξ / x * q ^ n := by
      dsimp only [y]
      rw [hy_eq n]
      field_simp [hq0, hx, pow_ne_zero n hq0]
    rw [hy_div_q, hqξ_y] at hw
    have hp_split := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 (ξ / x) n
    have hp_n_ne : TauCeti.qPochhammer (ξ / x) q n ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hξx' k
    have hQ'1_ne : dualPoly Q S (q ^ (-(n : ℤ)) * x) ≠ 0 := by
      rw [hshift_z n]
      exact hdual_ne (n + 1)
    have hQ'2_ne : dualPoly Q S y ≠ 0 := hdual_ne n
    have hpoch_next : γ₀' ^ (n + 1) * (TauCeti.qPochhammer ((ξ * x)⁻¹) q (n + 1)) ^ N =
        γ₀' ^ n * (TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N *
          (ω⁻¹ * q ^ S * (ξ - q / y) ^ N) := by
      rw [pow_succ', TauCeti.qPochhammer_succ,
        mul_pow (TauCeti.qPochhammer ((ξ * x)⁻¹) q n)]
      have hlin : ξ ^ N * (1 - (ξ * x)⁻¹ * q ^ n) ^ N = (ξ - q / y) ^ N := by
        rw [← mul_pow]
        congr 1
        dsimp only [y]
        rw [hy_eq n]
        field_simp [hq0, hx, hξ, pow_ne_zero n hq0]
      dsimp only [γ₀']
      calc ω⁻¹ * q ^ S * ξ ^ N * (ω⁻¹ * q ^ S * ξ ^ N) ^ n *
              ((TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N * (1 - (ξ * x)⁻¹ * q ^ n) ^ N)
          = (ω⁻¹ * q ^ S * ξ ^ N) ^ n * (TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N *
              (ω⁻¹ * q ^ S * (ξ ^ N * (1 - (ξ * x)⁻¹ * q ^ n) ^ N)) := by ring
        _ = (ω⁻¹ * q ^ S * ξ ^ N) ^ n * (TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N *
              (ω⁻¹ * q ^ S * (ξ - q / y) ^ N) := by rw [hlin]
    dsimp only [D', u', B]
    rw [← hshift_z n, hpoch_next, hp_split,
      mul_pow (TauCeti.qPochhammer (ξ / x) q n),
      div_pow (TauCeti.qPochhammer ((ξ * x)⁻¹) q n)]
    set z1 : ℂ := q ^ (-(n : ℤ)) * x
    change (Q.coeff S * (1 - γ₀') *
          ((TauCeti.qPochhammer (ξ / x) q n) ^ N *
            (TauCeti.qPochhammerInf (ξ / x * q ^ n) q) ^ N)) *
        (γ₀' ^ n / (dualPoly Q S z1 * dualPoly Q S y) *
          ((TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N /
            (TauCeti.qPochhammer (ξ / x) q n) ^ N)) =
      γ₀' ^ n * (TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N *
          (auxHPrime t N S q ξ ω y / dualPoly Q S y) -
        γ₀' ^ n * (TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N *
          (ω⁻¹ * q ^ S * (ξ - q / y) ^ N) *
          (auxHPrime t N S q ξ ω z1 / dualPoly Q S z1)
    have hpN_ne : (TauCeti.qPochhammer (ξ / x) q n) ^ N ≠ 0 := pow_ne_zero N hp_n_ne
    have hD'_simp : (Q.coeff S * (1 - γ₀') *
          ((TauCeti.qPochhammer (ξ / x) q n) ^ N *
            (TauCeti.qPochhammerInf (ξ / x * q ^ n) q) ^ N)) *
        (γ₀' ^ n / (dualPoly Q S z1 * dualPoly Q S y) *
          ((TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N /
            (TauCeti.qPochhammer (ξ / x) q n) ^ N)) =
        γ₀' ^ n * (TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N *
          ((Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
              (TauCeti.qPochhammerInf (ξ / x * q ^ n) q) ^ N) /
            (dualPoly Q S z1 * dualPoly Q S y)) := by
      dsimp only [γ₀']
      calc (Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
              ((TauCeti.qPochhammer (ξ / x) q n) ^ N *
                (TauCeti.qPochhammerInf (ξ / x * q ^ n) q) ^ N)) *
            ((ω⁻¹ * q ^ S * ξ ^ N) ^ n / (dualPoly Q S z1 * dualPoly Q S y) *
              ((TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N /
                (TauCeti.qPochhammer (ξ / x) q n) ^ N))
          = (ω⁻¹ * q ^ S * ξ ^ N) ^ n *
              ((TauCeti.qPochhammer (ξ / x) q n) ^ N *
                ((TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N /
                  (TauCeti.qPochhammer (ξ / x) q n) ^ N)) *
              ((Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
                  (TauCeti.qPochhammerInf (ξ / x * q ^ n) q) ^ N) /
                (dualPoly Q S z1 * dualPoly Q S y)) := by ring
        _ = (ω⁻¹ * q ^ S * ξ ^ N) ^ n * (TauCeti.qPochhammer ((ξ * x)⁻¹) q n) ^ N *
              ((Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
                  (TauCeti.qPochhammerInf (ξ / x * q ^ n) q) ^ N) /
                (dualPoly Q S z1 * dualPoly Q S y)) := by
              rw [mul_div_cancel₀ _ hpN_ne]
    have hw' : Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) *
          (TauCeti.qPochhammerInf (ξ / x * q ^ n) q) ^ N =
        auxHPrime t N S q ξ ω y * dualPoly Q S z1 -
          ω⁻¹ * q ^ S * (ξ - q / y) ^ N * auxHPrime t N S q ξ ω z1 * dualPoly Q S y := hw.symm
    rw [hD'_simp, hw', sub_div, mul_comm (dualPoly Q S z1) (dualPoly Q S y),
      mul_div_mul_right _ _ hQ'1_ne,
      mul_comm (dualPoly Q S y) (dualPoly Q S z1),
      mul_div_mul_right _ _ hQ'2_ne]
    ring
  have hlim : Tendsto B atTop (nhds 0) := by
    have hγ'_tend : Tendsto (fun n : ℕ ↦ γ₀' ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hγ₀'
    have hH'_tend : Tendsto (fun n : ℕ ↦ auxHPrime t N S q ξ ω (q ^ (1 - (n : ℤ)) * x))
        atTop (nhds 1) :=
      (tendsto_auxHPrime_cobounded t N S hq1 hres').comp hcob1
    have hprod := (hγ'_tend.mul (hp_num_tend.pow N)).mul (hH'_tend.div hQ'_tend2 hκ)
    simpa only [zero_mul, Pi.div_apply] using hprod
  have hts := hasSum_of_telescope hD'_ne hsum hstep hlim
  have hB0 : B 0 / D' = auxHPrime t N S q ξ ω (q * x) /
      (Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) * dualPoly Q S (q * x) *
        (TauCeti.qPochhammerInf (ξ / x) q) ^ N) := by
    dsimp only [B, D', γ₀']
    simp only [Nat.cast_zero, sub_zero, zpow_one, pow_zero, TauCeti.qPochhammer_zero,
      one_pow, one_mul, div_div]
    congr 1
    ring
  rwa [hB0] at hts

/-- **Repaired Eq. (19)** (`main.tex` line 214): unilateral $q$-hypergeometric representation of
$H'(q x)$,
\[
  H'(q x) = \kappa (1 - \omega^{-1} q^S \xi^N) Q'(q x) (\xi / x; q)_\infty^N
    \sum_{n=0}^\infty \frac{(\omega^{-1} q^S \xi^N)^n}{Q'(q^{-n} x) Q'(q^{1-n} x)}
      \frac{((\xi x)^{-1}; q)_n^N}{(\xi / x; q)_n^N}.
\]
Note: in `arXiv:2303.17729v1` (`main.tex` line 214), the denominator factor is printed with $+n$
exponents as $Q'(q^{n+1} x) Q'(q^n x)$ rather than $Q'(q^{-n} x) Q'(q^{1-n} x)$. -/
theorem auxHPrime_eq_tsum_qPochhammer {t Q : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (hγ₀' : ‖ω⁻¹ * q ^ S * ξ ^ N‖ < 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht : IsTransferMatrix N S q ξ ω t) (hQdeg : Q.natDegree ≤ S) (hκ : Q.coeff S ≠ 0)
    (hTQ : BaxterTQEquation t Q q ξ ω N S) {x : ℂ} (hx : x ≠ 0) (hξ : ξ ≠ 0)
    (hξx : ∀ n : ℕ, q ^ n * ξ / x ≠ 1)
    (hQx : ∀ n : ℕ, Q.eval (q ^ (1 - (n : ℤ)) * x) ≠ 0) :
    auxHPrime t N S q ξ ω (q * x) =
      Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) * dualPoly Q S (q * x) *
        (TauCeti.qPochhammerInf (ξ / x) q) ^ N *
        ∑' n : ℕ,
          (ω⁻¹ * q ^ S * ξ ^ N) ^ n /
            (dualPoly Q S (q ^ (-(n : ℤ)) * x) * dualPoly Q S (q ^ (1 - (n : ℤ)) * x)) *
            (TauCeti.qPochhammer ((ξ * x)⁻¹) q n / TauCeti.qPochhammer (ξ / x) q n) ^ N := by
  have hs := hasSum_auxHPrime_qPochhammer hq0 hq1 hω hγ₀' hres' ht hQdeg hκ hTQ hx hξ hξx hQx
  have hp_inf_ne : TauCeti.qPochhammerInf (ξ / x) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq1 fun k ↦ by
      have hk := hξx k
      rwa [show ξ / x * q ^ k = q ^ k * ξ / x by ring]
  have hQ'qx_ne : dualPoly Q S (q * x) ≠ 0 := by
    rw [dualPoly_apply]
    have h0 := hQx 0
    simp only [Nat.cast_zero, sub_zero, zpow_one] at h0
    exact div_ne_zero h0 (pow_ne_zero S (mul_ne_zero hq0 hx))
  have hden : Q.coeff S * (1 - ω⁻¹ * q ^ S * ξ ^ N) * dualPoly Q S (q * x) *
      (TauCeti.qPochhammerInf (ξ / x) q) ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hκ (one_sub_ne_zero_of_norm_lt_one hγ₀')) hQ'qx_ne)
      (pow_ne_zero N hp_inf_ne)
  rw [hs.tsum_eq, mul_div_cancel₀ _ hden]

/-! ### Bilateral shifted $q$-Pochhammer symbol -/

/-- The bilateral shifted $q$-Pochhammer symbol $(a; q)_n$ for $n \in \mathbb{Z}$ over a field:
`TauCeti.qPochhammer a q k` for $n = k \ge 0$, and
$\bigl(\prod_{j=0}^m (1 - a q^{-(j+1)})\bigr)^{-1}$ for $n = -(m + 1) < 0$. -/
def qPochhammerInt {F : Type*} [Field F] (a q : F) : ℤ → F
  | Int.ofNat k => TauCeti.qPochhammer a q k
  | Int.negSucc m => (∏ j ∈ Finset.range (m + 1), (1 - a * q ^ (-(j + 1 : ℤ))))⁻¹

/-- Explicit pattern-matched formula for `qPochhammerInt`. -/
theorem qPochhammerInt_def {F : Type*} [Field F] (a q : F) (n : ℤ) :
    qPochhammerInt a q n = match n with
      | Int.ofNat k => TauCeti.qPochhammer a q k
      | Int.negSucc m => (∏ j ∈ Finset.range (m + 1), (1 - a * q ^ (-(j + 1 : ℤ))))⁻¹ := by
  rfl

/-- Evaluation of `qPochhammerInt` at $n = 0$. -/
@[simp, grind =]
theorem qPochhammerInt_zero {F : Type*} [Field F] (a q : F) :
    qPochhammerInt a q 0 = 1 := by
  simp [qPochhammerInt_def]

/-- Evaluation of `qPochhammerInt` at a natural number $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem qPochhammerInt_ofNat {F : Type*} [Field F] (a q : F) (k : ℕ) :
    qPochhammerInt a q k = TauCeti.qPochhammer a q k := by
  rfl

/-- Evaluation of `qPochhammerInt` at `Int.negSucc m`. -/
@[simp, grind =]
theorem qPochhammerInt_negSucc {F : Type*} [Field F] (a q : F) (m : ℕ) :
    qPochhammerInt a q (Int.negSucc m) =
      (∏ j ∈ Finset.range (m + 1), (1 - a * q ^ (-(j + 1 : ℤ))))⁻¹ := by
  rfl

/-- Evaluation of `qPochhammerInt` at a negative integer `-(m + 1 : ℤ)`. -/
theorem qPochhammerInt_neg_add_one {F : Type*} [Field F] (a q : F) (m : ℕ) :
    qPochhammerInt a q (-(m + 1 : ℤ)) =
      (∏ j ∈ Finset.range (m + 1), (1 - a * q ^ (-(j + 1 : ℤ))))⁻¹ := by
  rw [show (-(m + 1 : ℤ)) = Int.negSucc m by omega, qPochhammerInt_negSucc]

/-- For $q \ne 0$, the quotient of two bilateral $q$-Pochhammer symbols agrees with
`QCalculus.psi11Ratio` at every integer index $n \in \mathbb{Z}$. -/
theorem qPochhammerInt_div_eq_psi11Ratio {F : Type*} [Field F] {a b q : F} (hq0 : q ≠ 0)
    (n : ℤ) :
    qPochhammerInt a q n / qPochhammerInt b q n = QCalculus.psi11Ratio a b q n := by
  cases n with
  | ofNat k => rfl
  | negSucc m =>
    rw [qPochhammerInt_negSucc, qPochhammerInt_negSucc, inv_div_inv,
      show Int.negSucc m = -(m + 1 : ℤ) by omega, QCalculus.psi11Ratio_neg_add_one_inv hq0 m]
    have hpow : ∀ j : ℕ, q ^ (-(j + 1 : ℤ)) = (q ^ (j + 1))⁻¹ := fun j ↦ by
      rw [show (-(j + 1 : ℤ)) = -((j + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    simp_rw [hpow]

/-- Leftward shift law $(a; q)_{n+1} = (1 - a) (q a; q)_n$ for `qPochhammerInt` across all
$n \in \mathbb{Z}$ whenever $q \ne 0$ and $1 - a \ne 0$. -/
theorem qPochhammerInt_add_one_eq_mul_shift {F : Type*} [Field F] {a q : F} (hq0 : q ≠ 0)
    (ha : 1 - a ≠ 0) (n : ℤ) :
    qPochhammerInt a q (n + 1) = (1 - a) * qPochhammerInt (q * a) q n := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      qPochhammerInt_ofNat, qPochhammerInt_ofNat, TauCeti.qPochhammer_succ_left, mul_comm a q]
  | negSucc m =>
    cases m with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 by rfl, qPochhammerInt_zero, qPochhammerInt_negSucc,
        Finset.prod_range_one, Nat.cast_zero, zero_add, zpow_neg_one]
      have h0 : 1 - q * a * q⁻¹ = 1 - a := by field_simp [hq0]
      rw [h0, mul_inv_cancel₀ ha]
    | succ r =>
      rw [show Int.negSucc (r + 1) + 1 = Int.negSucc r by omega, qPochhammerInt_negSucc,
        qPochhammerInt_negSucc, Finset.prod_range_succ' _ (r + 1)]
      have h0 : 1 - q * a * q ^ (-((0 : ℕ) + 1 : ℤ)) = 1 - a := by
        rw [Nat.cast_zero, zero_add, zpow_neg_one]
        field_simp [hq0]
      have hprod : (∏ k ∈ Finset.range (r + 1), (1 - q * a * q ^ (-((k + 1 : ℕ) + 1 : ℤ)))) =
          ∏ k ∈ Finset.range (r + 1), (1 - a * q ^ (-((k : ℕ) + 1 : ℤ))) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        congr 1
        rw [show -((k + 1 : ℕ) + 1 : ℤ) = -1 + -((k : ℕ) + 1 : ℤ) by push_cast; omega,
          zpow_add₀ hq0, zpow_neg_one]
        field_simp [hq0]
      rw [h0, hprod]
      field_simp [ha]

end Papers.arxiv_2303_17729
