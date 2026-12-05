module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Lin, Jinhong Yuan, "On Delay-Doppler
   Plane Orthogonal Pulse", arXiv:2301.06721 (v1), https://arxiv.org/abs/2301.06721, DOI:
   https://doi.org/10.1109/GLOBECOM48099.2022.10001406. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06721.GeneralDDOP

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Frequency-Domain Ambiguity Periodicity Analysis and Counterexample

This module analyzes the Section VI-C ambiguity-periodicity claim for Hai Lin and Jinhong Yuan,
*"On Delay-Doppler Plane Orthogonal Pulse"* (`arXiv:2301.06721v1`), under standard Lean axioms.

While exact delay-periodicity with period $T$ holds whenever CP and CS are sufficiently extended
(`crossAmbiguity_cyclicDdop_ddop_periodic_delay`), frequency-periodicity with period $1 / T$
holds only partially:
1. All off-grid lattice points $(m \frac{T}{M}, n \frac{1}{NT})$ with $|m| \le M - 1$ and
   $N \nmid n$ (in particular $n = n_0 + kN$ with $1 \le |n_0| \le N - 1$ and arbitrary $k \in
   \mathbb{Z}$, including combined delay shifts $m + rM$ when $T_a + |r|T \le DT$) remain
   identically zero (`crossAmbiguity_cyclicDdop_ddop_freq_mod_zero`,
   `crossAmbiguity_cyclicDdop_ddop_freq_shift_zero`,
   `crossAmbiguity_cyclicDdop_ddop_delay_freq_shift_zero`).
2. Exact repetition with frequency period $1 / T$ fails universally at every nonzero integer
   multiple $k / T$ ($k \ne 0$): writing the periodized sub-pulse fold $\tilde{u}(t) =
   \sum_{r=-D}^{0} a(t - rT)$ gives $\mathcal{A}_{u_c, u}(0, k / T) = N \int_0^T \|\tilde{u}(t)\|^2
   e^{-j 2\pi k t / T}\,dt$, which satisfies $\|\mathcal{A}_{u_c, u}(0, k / T)\| < 1$ for every
   valid SRN sub-pulse $a$ (`norm_crossAmbiguity_cyclicDdop_ddop_freq_shift_lt_one`).
3. On the intended-domain $D = 2$ SRN witness `twoBurstSrnPulse` ($M = 4, N = 2, T = 1, T_a = 3/2$),
   $\mathcal{A}_{u_c, u}(0, 1) = -(2/\pi)i \ne 1$ and $\mathcal{A}_{u_c, u}(1/4, 1) =
   \frac{\sqrt{2}-1}{\pi}(1+i) \ne 0 = \mathcal{A}_{u_c, u}(1/4, 0)$
   (`literal_freq_periodicity_counterexample`), together with joint standing-hypothesis non-vacuity
   (`literal_freq_periodicity_nonvacuity`).

## Main declarations

- `Papers.«arxiv-2301.06721».crossAmbiguity_cyclicDdop_ddop_freq_mod_zero`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_cyclicDdop_ddop_freq_shift_zero`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_cyclicDdop_ddop_delay_freq_shift_zero`: vanishing of
  $\mathcal{A}_{u_c, u}$ at all Doppler indices not divisible by $N$.
- `Papers.«arxiv-2301.06721».tildeU`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_cyclicDdop_ddop_zero_delay_int_freq`,
  `Papers.«arxiv-2301.06721».integral_Ioo_norm_sq_tildeU`,
  `Papers.«arxiv-2301.06721».norm_crossAmbiguity_cyclicDdop_ddop_freq_period_lt_one`,
  `Papers.«arxiv-2301.06721».norm_crossAmbiguity_cyclicDdop_ddop_freq_shift_lt_one`,
  `Papers.«arxiv-2301.06721».norm_crossAmbiguity_cyclicDdop_ddop_delay_freq_shift_lt_one`:
  periodized sub-pulse integral representation and universal strict peak decay $< 1$ at $k / T$.
- `Papers.«arxiv-2301.06721».crossAmbiguity_twoBurstSrnPulse_zero_one`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_twoBurstSrnPulse_quarter_one`,
  `Papers.«arxiv-2301.06721».literal_freq_periodicity_counterexample`,
  `Papers.«arxiv-2301.06721».literal_freq_periodicity_nonvacuity`: explicit `twoBurstSrnPulse`
  evaluations and non-vacuity witness.

## Source correspondence

- Section VI-C, `ddop_gc22_arxiv.tex` line 927 (ambiguity-periodicity remark):
  `crossAmbiguity_cyclicDdop_ddop_freq_mod_zero`,
  `crossAmbiguity_cyclicDdop_ddop_freq_shift_zero`,
  `crossAmbiguity_cyclicDdop_ddop_delay_freq_shift_zero`,
  `norm_crossAmbiguity_cyclicDdop_ddop_freq_shift_lt_one`,
  `literal_freq_periodicity_counterexample`.
-/

public section
noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2301_06721

/-! ### Partial Frequency Periodicity at Non-Multiples of $N$ -/

private lemma sum_range_exp_neg_two_pi_div_eq_zero_of_not_dvd {N : ℕ} (hN : 1 ≤ N)
    {n : ℤ} (hn : ¬ (N : ℤ) ∣ n) :
    (∑ n' ∈ Finset.range N,
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) * (n' : ℝ) / (N : ℝ))) = 0 := by
  set r : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) / (N : ℝ))
  have hpow : ∀ n' : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) * (n' : ℝ) / (N : ℝ)) = r ^ n' := by
    intro n'; dsimp [r]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1 : r ≠ 1 := by
    intro hr
    rw [Complex.exp_eq_one_iff] at hr
    rcases hr with ⟨m, hm⟩
    have hpiI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hrel : ((-n : ℤ) : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) := by
      apply mul_right_cancel₀ hpiI
      calc
        ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
          = (-2 * Real.pi * Complex.I * (n : ℝ) / (N : ℝ)) * (N : ℂ) := by
            push_cast; field_simp [hNc]
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by rw [hm]
        _ = ((m * (N : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    have hint_eq : -n = m * (N : ℤ) := Int.cast_injective hrel
    exact hn ⟨-m, by linarith⟩
  rw [geom_sum_eq hr1]
  have hrN : r ^ N = 1 := by
    dsimp [r]; rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (-n)]; congr 1
    push_cast; field_simp [hNc]
  rw [hrN, sub_self, zero_div]

private lemma not_dvd_add_mul_int {N : ℕ} {n₀ : ℤ} (k : ℤ)
    (hn₀_pos : 1 ≤ |n₀|) (hn₀_le : |n₀| ≤ (N : ℤ) - 1) :
    ¬ (N : ℤ) ∣ n₀ + k * (N : ℤ) := by
  rintro ⟨q, hq⟩
  have hn₀_eq : n₀ = (q - k) * (N : ℤ) := by linarith
  have hne0 : n₀ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hn₀_pos; linarith
  have hqk0 : q - k ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hn₀_eq; exact hne0 hn₀_eq
  have habs : |n₀| = |q - k| * (N : ℤ) := by
    rw [hn₀_eq, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
  have hge : (N : ℤ) ≤ |n₀| := by
    rw [habs]; exact le_mul_of_one_le_left (Int.natCast_nonneg N) (Int.one_le_abs hqk0)
  omega

/-- Positive partial frequency periodicity: whenever $|m| \le M - 1$ and $N \nmid n$, the
cross-ambiguity $\mathcal{A}_{u_c, u}(m\frac{T}{M}, n\frac{1}{NT})$ vanishes identically for any
$T_a \le DT$. -/
theorem crossAmbiguity_cyclicDdop_ddop_freq_mod_zero
    {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    {m n : ℤ} (hm : |m| ≤ (M : ℤ) - 1) (hn : ¬ (N : ℤ) ∣ n) :
    crossAmbiguity (cyclicDdop a T N D) (ddop a T N)
      ((m : ℝ) * (T / (M : ℝ))) ((n : ℝ) * (1 / ((N : ℝ) * T))) = 0 := by
  rw [crossAmbiguity_cyclicDdop_ddop_factorization hM hT hD hsupp ha_lp hm n,
    sum_range_exp_neg_two_pi_div_eq_zero_of_not_dvd hN hn, zero_mul]

/-- For every off-zero base index $1 \le |n_0| \le N - 1$ and arbitrary $k \in \mathbb{Z}$, the
cross-ambiguity $\mathcal{A}_{u_c, u}(m\frac{T}{M}, (n_0 + kN)\frac{1}{NT})$ remains zero for
all $|m| \le M - 1$. -/
theorem crossAmbiguity_cyclicDdop_ddop_freq_shift_zero
    {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    {m n₀ : ℤ} (k : ℤ) (hm : |m| ≤ (M : ℤ) - 1)
    (hn₀_pos : 1 ≤ |n₀|) (hn₀_le : |n₀| ≤ (N : ℤ) - 1) :
    crossAmbiguity (cyclicDdop a T N D) (ddop a T N)
      ((m : ℝ) * (T / (M : ℝ))) (((n₀ + k * (N : ℤ) : ℤ) : ℝ) * (1 / ((N : ℝ) * T))) = 0 :=
  crossAmbiguity_cyclicDdop_ddop_freq_mod_zero hM hN hT hD hsupp ha_lp hm
    (not_dvd_add_mul_int k hn₀_pos hn₀_le)

/-- Combined delay-and-frequency shift vanishing: under extended CP/CS $T_a + |r|T \le DT$,
$\mathcal{A}_{u_c, u}((m + rM)\frac{T}{M}, (n_0 + kN)\frac{1}{NT}) = 0$ for every $|m| \le M - 1$,
$1 \le |n_0| \le N - 1$, and $k \in \mathbb{Z}$. -/
theorem crossAmbiguity_cyclicDdop_ddop_delay_freq_shift_zero
    {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    {r m n₀ : ℤ} (k : ℤ) (hD : T_a + (|r| : ℝ) * T ≤ (D : ℝ) * T)
    (hm : |m| ≤ (M : ℤ) - 1) (hn₀_pos : 1 ≤ |n₀|) (hn₀_le : |n₀| ≤ (N : ℤ) - 1) :
    crossAmbiguity (cyclicDdop a T N D) (ddop a T N)
      (((m + r * (M : ℤ) : ℤ) : ℝ) * (T / (M : ℝ)))
      (((n₀ + k * (N : ℤ) : ℤ) : ℝ) * (1 / ((N : ℝ) * T))) = 0 := by
  have hr_nonneg : 0 ≤ (|r| : ℝ) * T := mul_nonneg (by exact_mod_cast abs_nonneg r) hT.le
  rw [crossAmbiguity_cyclicDdop_ddop_periodic_delay hM hN hT hsupp hD hm]
  exact crossAmbiguity_cyclicDdop_ddop_freq_shift_zero hM hN hT (by linarith) hsupp ha_lp k hm
    hn₀_pos hn₀_le

/-! ### Periodized Sub-Pulse Representation and Universal Peak Decay at $k / T$ -/

/-- Periodized sub-pulse fold $\tilde{u}(t) = \sum_{r = -D}^{0} a(t - rT)$, agreeing with
`cyclicDdop a T N D (t + q * T)` on $t \in (0, T)$ for every $0 \le q < D$. -/
def tildeU (a : ℝ → ℂ) (T : ℝ) (D : ℕ) (t : ℝ) : ℂ :=
  ∑ r ∈ Finset.Icc (-(D : ℤ)) 0, a (t - (r : ℝ) * T)

theorem tildeU_def (a : ℝ → ℂ) (T : ℝ) (D : ℕ) :
    tildeU a T D = fun t ↦ ∑ r ∈ Finset.Icc (-(D : ℤ)) 0, a (t - (r : ℝ) * T) := by rfl

@[simp]
theorem tildeU_apply (a : ℝ → ℂ) (T : ℝ) (D : ℕ) (t : ℝ) :
    tildeU a T D t = ∑ r ∈ Finset.Icc (-(D : ℤ)) 0, a (t - (r : ℝ) * T) := by rfl

private lemma memLp_tildeU {a : ℝ → ℂ} (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (T : ℝ) (D : ℕ) : MemLp (tildeU a T D) 2 (volume : Measure ℝ) := by
  have hdef : tildeU a T D = ∑ r ∈ Finset.Icc (-(D : ℤ)) 0, fun t : ℝ ↦ a (t - (r : ℝ) * T) := by
    ext t; simp [tildeU_apply]
  rw [hdef]
  exact MeasureTheory.memLp_finsetSum' _ fun r _ ↦
    ha_lp.comp_measurePreserving (measurePreserving_sub_right volume ((r : ℝ) * T))

private lemma integrable_norm_sq_tildeU {a : ℝ → ℂ} (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (T : ℝ) (D : ℕ) : Integrable (fun t : ℝ ↦ ‖tildeU a T D t‖ ^ 2) volume := by
  have hmul : Integrable (fun t : ℝ ↦ tildeU a T D t * starRingEnd ℂ (tildeU a T D t)) volume :=
    integrable_mul_conj_of_memLp (memLp_tildeU ha_lp T D) (memLp_tildeU ha_lp T D)
  have hre : Integrable (fun t : ℝ ↦
      (tildeU a T D t * starRingEnd ℂ (tildeU a T D t)).re) volume :=
    Complex.reCLM.integrable_comp hmul
  refine hre.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma integrable_cyclicDdop_mul_conj_exp {a : ℝ → ℂ}
    (ha_lp : MemLp a 2 (volume : Measure ℝ)) (T : ℝ) (N D : ℕ) (ν : ℝ) :
    Integrable (fun s : ℝ ↦ cyclicDdop a T N D s * starRingEnd ℂ (a s) *
      Complex.exp (-2 * Real.pi * Complex.I * ν * s)) volume := by
  have hprod : Integrable (fun s : ℝ ↦ cyclicDdop a T N D s * starRingEnd ℂ (a s)) volume :=
    integrable_mul_conj_of_memLp (memLp_cyclicDdop ha_lp T N D) ha_lp
  have hcont : Continuous (fun s : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * (s : ℂ))) := by fun_prop
  refine hprod.norm.mono' (hprod.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  have hnorm : ‖Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * (s : ℂ))‖ = 1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (ν : ℂ) * (s : ℂ) =
      ((-2 * Real.pi * ν * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hnorm, mul_one]

private lemma cyclicDdop_add_nat_mul_eq_tildeU_on_Ioo {a : ℝ → ℂ} {T T_a : ℝ} {N D : ℕ}
    (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    {q : ℕ} (hq : q ∈ Finset.range D) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    cyclicDdop a T N D (t + (q : ℝ) * T) = tildeU a T D t := by
  rw [cyclicDdop_apply, tildeU_apply]
  rw [Finset.mem_range] at hq
  have hshift :
      (∑ n ∈ Finset.Icc (-(D : ℤ)) ((N : ℤ) - 1 + (D : ℤ)), a (t + (q : ℝ) * T - (n : ℝ) * T)) =
      ∑ r ∈ Finset.Icc (-(D : ℤ) - (q : ℤ)) ((N : ℤ) - 1 + (D : ℤ) - (q : ℤ)),
        a (t - (r : ℝ) * T) := by
    refine Finset.sum_bij (fun n _ ↦ n - (q : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
    · intro n₁ _ n₂ _ h; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      refine ⟨r + (q : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n _; congr 1; push_cast; ring
  rw [hshift]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
  · intro r hr hnot
    rw [Finset.mem_Icc] at hr hnot
    refine hsupp (t - (r : ℝ) * T) fun hmem ↦ ?_
    have hcases : r ≤ -(D : ℤ) - 1 ∨ 1 ≤ r := by omega
    rcases hcases with hlo | hhi
    · have hr_le : (r : ℝ) ≤ -(D : ℝ) - 1 := by exact_mod_cast hlo
      have hmul : (r : ℝ) * T ≤ (-(D : ℝ) - 1) * T := mul_le_mul_of_nonneg_right hr_le hT.le
      linarith [ht.1, hmem.2, hD]
    · have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hhi
      have hmul : T ≤ (r : ℝ) * T := by linarith [mul_le_mul_of_nonneg_right hr_ge hT.le]
      linarith [ht.2, hmem.1]

private lemma sum_range_shift_eq_tildeU_on_Ioo {a : ℝ → ℂ} {T T_a : ℝ} {D : ℕ}
    (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    (∑ q ∈ Finset.range D, a (t + (q : ℝ) * T)) = tildeU a T D t := by
  rw [tildeU_apply]
  have hshift :
      (∑ q ∈ Finset.range D, a (t + (q : ℝ) * T)) =
      ∑ r ∈ Finset.Icc (-(D : ℤ) + 1) 0, a (t - (r : ℝ) * T) := by
    refine Finset.sum_bij (fun (q : ℕ) _ ↦ -(q : ℤ)) ?_ ?_ ?_ ?_
    · intro q hq; rw [Finset.mem_range] at hq; rw [Finset.mem_Icc]; omega
    · intro q₁ _ q₂ _ h; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      refine ⟨(-r).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro q _; congr 1; push_cast; ring
  rw [hshift]
  refine Finset.sum_subset ?_ ?_
  · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
  · intro r hr hnot
    rw [Finset.mem_Icc] at hr hnot
    have hr_eq : r = -(D : ℤ) := by omega
    subst hr_eq
    refine hsupp _ fun hmem ↦ ?_
    push_cast at hmem
    linarith [ht.1, hmem.2, hD]

/-- Exact single-period integral representation of $\mathcal{A}_{u_c, u}(0, k / T)$ in terms of
the periodized sub-pulse fold $\tilde{u}(t) = \sum_{r=-D}^{0} a(t - rT)$ for every integer
$k \in \mathbb{Z}$. -/
theorem crossAmbiguity_cyclicDdop_ddop_zero_delay_int_freq
    {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ)) (k : ℤ) :
    crossAmbiguity (cyclicDdop a T N D) (ddop a T N) 0 ((k : ℝ) / T) =
      (N : ℂ) * ∫ t in Set.Ioo 0 T,
        ((‖tildeU a T D t‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hzero : (0 : ℝ) = ((0 : ℤ) : ℝ) * (T / (M : ℝ)) := by simp
  have hfreq : (k : ℝ) / T = ((k * (N : ℤ) : ℤ) : ℝ) * (1 / ((N : ℝ) * T)) := by
    push_cast; field_simp [hN_pos.ne', hT.ne']
  nth_rw 1 [hzero]
  rw [hfreq,
    crossAmbiguity_cyclicDdop_ddop_factorization hM hT hD hsupp ha_lp (m := 0) (by simp; omega)
      (k * (N : ℤ))]
  have hsum_N : (∑ n' ∈ Finset.range N,
      Complex.exp (-2 * Real.pi * Complex.I * ((k * (N : ℤ) : ℤ) : ℝ) * (n' : ℝ) / (N : ℝ))) =
      (N : ℂ) := by
    have hterm : ∀ n' ∈ Finset.range N,
        Complex.exp (-2 * Real.pi * Complex.I * ((k * (N : ℤ) : ℤ) : ℝ) * (n' : ℝ) / (N : ℝ)) =
        1 := by
      intro n' _
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (((k * (N : ℤ) : ℤ) : ℝ) : ℂ) * (n' : ℝ) /
            (N : ℝ) =
          ((-(k * (n' : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            push_cast; field_simp [hNc],
        Complex.exp_int_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum_N]
  congr 1
  set F : ℝ → ℂ := fun s ↦ cyclicDdop a T N D s * starRingEnd ℂ (a s) *
    Complex.exp (-2 * Real.pi * Complex.I * ((k : ℝ) / T) * s)
  have hF_eq : (∫ s : ℝ, cyclicDdop a T N D s *
      starRingEnd ℂ (a (s - ((0 : ℤ) : ℝ) * (T / (M : ℝ)))) *
      Complex.exp (-2 * Real.pi * Complex.I *
        (((k * (N : ℤ) : ℤ) : ℝ) * (1 / ((N : ℝ) * T))) *
        (s - ((0 : ℤ) : ℝ) * (T / (M : ℝ))))) = ∫ s : ℝ, F s := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [Int.cast_zero, zero_mul, sub_zero, F]
    congr 2
    push_cast
    field_simp [hNc, hTc]
    ring
  have hF_int : Integrable F volume := by
    simpa [F] using integrable_cyclicDdop_mul_conj_exp ha_lp T N D ((k : ℝ) / T)
  have hF_supp : ∀ s : ℝ, s ∉ Set.Icc 0 ((D : ℝ) * T) → F s = 0 := by
    intro s hs
    have hsa : s ∉ Set.Icc 0 T_a := fun hmem ↦ hs ⟨hmem.1, hmem.2.trans hD⟩
    simp [F, hsupp s hsa]
  have hDT_nonneg : 0 ≤ (D : ℝ) * T := mul_nonneg (Nat.cast_nonneg D) hT.le
  have hF_split :
      (∫ s : ℝ, F s) = ∑ q ∈ Finset.range D, ∫ t in Set.Ioo 0 T, F (t + (q : ℝ) * T) := by
    have hind : (∫ s : ℝ, F s) = ∫ s in Set.Icc 0 ((D : ℝ) * T), F s := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [Set.indicator_apply]
      split_ifs with hs
      · rfl
      · exact hF_supp s hs
    have hsum_adj :
        (∑ q ∈ Finset.range D, ∫ s in ((q : ℝ) * T)..(((q + 1 : ℕ) : ℝ) * T), F s) =
        ∫ s in (0 : ℝ)..((D : ℝ) * T), F s := by
      have h1 := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun q : ℕ ↦ (q : ℝ) * T) (n := D) (μ := volume) (f := F)
        (fun _ _ ↦ hF_int.intervalIntegrable)
      simpa using h1
    rw [hind, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hDT_nonneg,
      ← hsum_adj]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hshift := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := T) F ((q : ℝ) * T)
    rw [zero_add, show T + (q : ℝ) * T = ((q + 1 : ℕ) : ℝ) * T by push_cast; ring] at hshift
    rw [← hshift, intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hF_eq, hF_split, ← MeasureTheory.integral_finsetSum (Finset.range D)
    (f := fun q t ↦ F (t + (q : ℝ) * T)) fun q _ ↦
    (hF_int.comp_add_right ((q : ℝ) * T)).integrableOn]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hterm : ∀ q ∈ Finset.range D,
      F (t + (q : ℝ) * T) =
      tildeU a T D t * starRingEnd ℂ (a (t + (q : ℝ) * T)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T) := by
    intro q hq
    dsimp [F]
    rw [cyclicDdop_add_nat_mul_eq_tildeU_on_Ioo hN hT hD hsupp hq ht]
    congr 1
    trans Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T +
        ((-(k * (q : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I))
    · congr 1
      push_cast
      field_simp [hTc]
      ring
    · rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      push_cast
      rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum,
    sum_range_shift_eq_tildeU_on_Ioo hD hsupp ht, Complex.mul_conj', Complex.ofReal_pow]

/-- Normalization of the periodized sub-pulse fold $\tilde{u}$ on $(0, T)$: for any SRN sub-pulse
$a$ with symbol interval $T / M$ and energy $1 / N$ supported in $[0, T_a]$ ($T_a \le DT$),
$N \int_0^T \|\tilde{u}(t)\|^2\,dt = 1$. -/
theorem integral_Ioo_norm_sq_tildeU
    {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ))) :
    (N : ℝ) * ∫ t in Set.Ioo 0 T, ‖tildeU a T D t‖ ^ 2 = 1 := by
  have h1 := crossAmbiguity_cyclicDdop_ddop hM hN hT hD hsupp ha_lp ha (m := 0) (n := 0)
    (by simp; omega) (by simp; omega)
  simp only [Int.cast_zero, zero_mul, kroneckerDelta_zero, mul_one] at h1
  have h0 := crossAmbiguity_cyclicDdop_ddop_zero_delay_int_freq hM hN hT hD hsupp ha_lp 0
  simp only [Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
    mul_one] at h0
  have h_comm := Complex.ofRealCLM.integral_comp_comm
    ((integrable_norm_sq_tildeU ha_lp T D).integrableOn (s := Set.Ioo 0 T))
  simp only [Complex.ofRealCLM_apply] at h_comm
  rw [h1, h_comm] at h0
  have hre := congrArg Complex.re h0.symm
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.ofReal_re, Complex.one_re] at hre
  exact hre

private lemma countable_re_mul_exp_eq_one {T : ℝ} (hT : 0 < T) {k : ℤ} (hk : k ≠ 0) (ζ : ℂ)
    (hζ : ‖ζ‖ = 1) :
    Set.Countable {t : ℝ |
      (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re = 1} := by
  set E : Set ℝ := {t : ℝ |
    (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re = 1}
  by_cases hne : E.Nonempty
  · rcases hne with ⟨t₀, ht₀⟩
    have hw_eq_one : ∀ t ∈ E,
        ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T) = 1 := by
      intro t ht
      set w : ℂ := ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)
      have hw_norm : ‖w‖ = 1 := by
        dsimp [w]
        rw [norm_mul, hζ, one_mul]
        convert Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * (k : ℝ) * t / T) using 2
        push_cast; ring
      have hw_re : w.re = 1 := ht
      have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have hns : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
        rw [Complex.normSq_apply, hw_norm, one_pow, ← sq, ← sq] at hns
        exact hns
      rw [hw_re, one_pow] at hsq
      have him : w.im = 0 := sq_eq_zero_iff.mp (by linarith)
      exact Complex.ext hw_re him
    have hζ_ne : ζ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hζ; exact zero_ne_one hζ
    have hsubset : E ⊆ Set.range (fun n : ℤ ↦ t₀ - (n : ℝ) * T / (k : ℝ)) := by
      intro t ht
      have heq : Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T) =
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t₀ / T) := by
        apply mul_left_cancel₀ hζ_ne
        rw [hw_eq_one t ht, hw_eq_one t₀ ht₀]
      rw [Complex.exp_eq_exp_iff_exists_int] at heq
      rcases heq with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hpiI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hkc : ((k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
      have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
      have hsub : ((t : ℝ) : ℂ) = ((t₀ - (n : ℝ) * T / (k : ℝ) : ℝ) : ℂ) := by
        have h1 : (-2 * Real.pi * Complex.I * (k : ℝ) * (t : ℂ) / (T : ℂ) +
            2 * Real.pi * Complex.I * (k : ℝ) * (t₀ : ℂ) / (T : ℂ)) =
            (n : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hn
        have h2 : (2 * Real.pi * Complex.I) * ((k : ℂ) / (T : ℂ) * ((t₀ : ℂ) - (t : ℂ))) =
            (2 * Real.pi * Complex.I) * (n : ℂ) := by
          linear_combination h1
        have h3 : (k : ℂ) / (T : ℂ) * ((t₀ : ℂ) - (t : ℂ)) = (n : ℂ) :=
          mul_left_cancel₀ hpiI h2
        have h4 : (t : ℂ) = (t₀ : ℂ) - (n : ℂ) * (T : ℂ) / (k : ℂ) := by
          field_simp [hkc, hTc] at h3 ⊢; linear_combination -h3
        push_cast; exact h4
      exact (Complex.ofReal_injective hsub).symm
    exact (Set.countable_range _).mono hsubset
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.countable_empty

/-- Universal refutation of exact frequency periodicity with period $1 / T$: for every SRN
sub-pulse $a \in L^2(\mathbb{R})$ supported on $[0, T_a]$ ($T_a \le DT$) and every nonzero
integer $k \ne 0$, $\|\mathcal{A}_{u_c, u}(0, k / T)\| < 1$. -/
theorem norm_crossAmbiguity_cyclicDdop_ddop_freq_period_lt_one
    {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ)))
    {k : ℤ} (hk : k ≠ 0) :
    ‖crossAmbiguity (cyclicDdop a T N D) (ddop a T N) 0 ((k : ℝ) / T)‖ < 1 := by
  set z : ℂ := crossAmbiguity (cyclicDdop a T N D) (ddop a T N) 0 ((k : ℝ) / T)
  by_cases hz : z = 0
  · rw [hz, norm_zero]; exact zero_lt_one
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set ζ : ℂ := starRingEnd ℂ z / (‖z‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp [ζ]
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self hz_pos.ne']
    have hζz : (ζ * z).re = ‖z‖ := by
      dsimp [ζ]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        mul_div_cancel_left₀ _ hz_pos.ne', Complex.ofReal_re]
    have hz_eq := crossAmbiguity_cyclicDdop_ddop_zero_delay_int_freq hM hN hT hD hsupp ha_lp k
    change z = _ at hz_eq
    have hint_sq : IntegrableOn (fun t : ℝ ↦ ‖tildeU a T D t‖ ^ 2) (Set.Ioo 0 T) volume :=
      (integrable_norm_sq_tildeU ha_lp T D).integrableOn
    have hint_base : IntegrableOn (fun t : ℝ ↦
        ((‖tildeU a T D t‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)) (Set.Ioo 0 T) volume := by
      have hcont : Continuous (fun t : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (t : ℂ) / (T : ℂ))) := by fun_prop
      refine hint_sq.mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hint_sq.aestronglyMeasurable).mul
          hcont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ↦ ?_)
      have hexp_norm :
          ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * (t : ℂ) / (T : ℂ))‖ = 1 := by
        convert Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * (k : ℝ) * t / T) using 2
        push_cast; ring
      rw [norm_mul, hexp_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
    have hζz_int : ζ * z = ∫ t in Set.Ioo 0 T,
        ((N : ℝ) * ‖tildeU a T D t‖ ^ 2 : ℝ) *
          (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)) := by
      rw [hz_eq, ← mul_assoc, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      push_cast; ring
    have hint_prod : IntegrableOn (fun t : ℝ ↦
        (((N : ℝ) * ‖tildeU a T D t‖ ^ 2 : ℝ) : ℂ) *
          (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)))
        (Set.Ioo 0 T) volume := by
      have heq : (fun t : ℝ ↦ (((N : ℝ) * ‖tildeU a T D t‖ ^ 2 : ℝ) : ℂ) *
          (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T))) =
          fun t : ℝ ↦ (ζ * (N : ℂ)) * (((‖tildeU a T D t‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)) := by
        ext t; push_cast; ring
      rw [heq]
      exact hint_base.const_mul _
    have hre_eq : ‖z‖ = ∫ t in Set.Ioo 0 T, (N : ℝ) * ‖tildeU a T D t‖ ^ 2 *
        (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re := by
      rw [← hζz, hζz_int, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_prod]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    by_contra hge
    rw [not_lt] at hge
    set g : ℝ → ℝ := fun t ↦ (N : ℝ) * ‖tildeU a T D t‖ ^ 2 *
      (1 - (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re)
    have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := by
      intro t
      have hw_norm : ‖ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)‖ = 1 := by
        rw [norm_mul, hζ_norm, one_mul]
        convert Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * (k : ℝ) * t / T) using 2
        push_cast; ring
      have hw_le : (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re ≤ 1 :=
        (Complex.re_le_norm _).trans_eq hw_norm
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _)) (sub_nonneg.mpr hw_le)
    have hint_Nsq : IntegrableOn (fun t : ℝ ↦ (N : ℝ) * ‖tildeU a T D t‖ ^ 2)
        (Set.Ioo 0 T) volume := hint_sq.const_mul _
    have hint_re : IntegrableOn (fun t : ℝ ↦ (N : ℝ) * ‖tildeU a T D t‖ ^ 2 *
        (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re)
        (Set.Ioo 0 T) volume := by
      have h1 := Complex.reCLM.integrable_comp hint_prod
      refine h1.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    have hg_int : IntegrableOn g (Set.Ioo 0 T) volume := by
      have heq : g = fun t ↦ (N : ℝ) * ‖tildeU a T D t‖ ^ 2 - (N : ℝ) * ‖tildeU a T D t‖ ^ 2 *
          (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re := by
        ext t; dsimp [g]; ring
      rw [heq]
      exact hint_Nsq.sub hint_re
    have hnorm_one := integral_Ioo_norm_sq_tildeU hM hN hT hD hsupp ha_lp ha
    have hg_zero : ∫ t in Set.Ioo 0 T, g t = 0 := by
      have hsplit : (∫ t in Set.Ioo 0 T, g t) =
          (∫ t in Set.Ioo 0 T, (N : ℝ) * ‖tildeU a T D t‖ ^ 2) -
            ∫ t in Set.Ioo 0 T, (N : ℝ) * ‖tildeU a T D t‖ ^ 2 *
              (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re := by
        have heq : g = fun t ↦ (N : ℝ) * ‖tildeU a T D t‖ ^ 2 - (N : ℝ) * ‖tildeU a T D t‖ ^ 2 *
            (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re := by
          ext t; dsimp [g]; ring
        rw [heq, MeasureTheory.integral_sub hint_Nsq hint_re]
      rw [MeasureTheory.integral_const_mul, hnorm_one, ← hre_eq] at hsplit
      have hge0 : 0 ≤ ∫ t in Set.Ioo 0 T, g t :=
        MeasureTheory.integral_nonneg hg_nonneg
      linarith
    have hg_ae : g =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall hg_nonneg) hg_int).mp hg_zero
    have hE_zero : volume {t : ℝ |
        (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re = 1} = 0 :=
      (countable_re_mul_exp_eq_one hT hk ζ hζ_norm).measure_zero volume
    have hE_all : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ),
        (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re ≠ 1 := by
      rw [MeasureTheory.ae_iff]
      simpa only [not_not] using hE_zero
    have hE_ae : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioo 0 T)),
        (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re ≠ 1 :=
      ae_restrict_of_ae hE_all
    have htilde_ae : (fun t : ℝ ↦ ‖tildeU a T D t‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
      filter_upwards [hg_ae, hE_ae] with t hgt hne1
      dsimp only [Pi.zero_apply] at hgt ⊢
      dsimp only [g] at hgt
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub_ne : 1 - (ζ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℝ) * t / T)).re ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm hne1)
      rcases mul_eq_zero.mp hgt with hleft | hright
      · exact (mul_eq_zero.mp hleft).resolve_left hN_ne
      · exact absurd hright hsub_ne
    have hint0 : ∫ t in Set.Ioo 0 T, ‖tildeU a T D t‖ ^ 2 = 0 :=
      MeasureTheory.integral_eq_zero_of_ae htilde_ae
    rw [hint0, mul_zero] at hnorm_one
    exact zero_ne_one hnorm_one

/-- Universal refutation at the lattice frequency index $n = kN$ ($k \ne 0$):
$\|\mathcal{A}_{u_c, u}(0, k N \frac{1}{NT})\| < 1$. -/
theorem norm_crossAmbiguity_cyclicDdop_ddop_freq_shift_lt_one
    {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ)))
    {k : ℤ} (hk : k ≠ 0) :
    ‖crossAmbiguity (cyclicDdop a T N D) (ddop a T N) 0
      (((k * (N : ℤ) : ℤ) : ℝ) * (1 / ((N : ℝ) * T)))‖ < 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show ((k * (N : ℤ) : ℤ) : ℝ) * (1 / ((N : ℝ) * T)) = (k : ℝ) / T by
    push_cast; field_simp [hN_pos.ne', hT.ne']]
  exact norm_crossAmbiguity_cyclicDdop_ddop_freq_period_lt_one hM hN hT hD hsupp ha_lp ha hk

/-- Combined delay-and-frequency peak-decay bound: under extended CP/CS $T_a + |r|T \le DT$,
$\|\mathcal{A}_{u_c, u}(rM \frac{T}{M}, kN \frac{1}{NT})\| < 1$ for every $r \in \mathbb{Z}$ and
every $k \ne 0$. -/
theorem norm_crossAmbiguity_cyclicDdop_ddop_delay_freq_shift_lt_one
    {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ)))
    {r k : ℤ} (hD : T_a + (|r| : ℝ) * T ≤ (D : ℝ) * T) (hk : k ≠ 0) :
    ‖crossAmbiguity (cyclicDdop a T N D) (ddop a T N)
      (((r * (M : ℤ) : ℤ) : ℝ) * (T / (M : ℝ)))
      (((k * (N : ℤ) : ℤ) : ℝ) * (1 / ((N : ℝ) * T)))‖ < 1 := by
  have hr_nonneg : 0 ≤ (|r| : ℝ) * T := mul_nonneg (by exact_mod_cast abs_nonneg r) hT.le
  have hzero := crossAmbiguity_cyclicDdop_ddop_periodic_delay hM hN hT hsupp hD (m := 0)
    (by simp; omega) (((k * (N : ℤ) : ℤ) : ℝ) * (1 / ((N : ℝ) * T)))
  simp only [zero_add, Int.cast_zero, zero_mul] at hzero
  rw [hzero]
  exact norm_crossAmbiguity_cyclicDdop_ddop_freq_shift_lt_one hM hN hT (by linarith) hsupp ha_lp ha
    hk

/-! ### Concrete $D = 2$ Counterexample (`twoBurstSrnPulse`) and Standing Non-Vacuity -/

private lemma intervalIntegral_exp_neg_two_pi_I (a b : ℝ) :
    (∫ t in a..b, Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))) =
      (Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ)) -
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ))) / (-2 * Real.pi * Complex.I) := by
  let c : ℂ := -2 * Real.pi * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
      have hsmul : HasDerivAt (fun x : ℝ ↦ x • c) ((1 : ℝ) • c) t :=
        (hasDerivAt_id t).smul_const c
      rwa [show (fun x : ℝ ↦ x • c) = fun x : ℝ ↦ c * (x : ℂ) by
        ext x; rw [Complex.real_smul, mul_comm], one_smul] at hsmul
    convert h1.cexp.div_const c using 1
    exact (mul_div_cancel_right₀ _ hc).symm
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) volume a b :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint |>.trans (by
    dsimp [c]; rw [sub_div])

private lemma twoBurstSrnPulse_of_Ico0 {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (1 / 4)) :
    twoBurstSrnPulse t = 1 := by
  rw [twoBurstSrnPulse_apply, Set.indicator_of_mem ht,
    Set.indicator_of_notMem (fun h : t ∈ Set.Ico (5 / 4) (11 / 8) ↦ by linarith [ht.2, h.1]),
    Set.indicator_of_notMem (fun h : t ∈ Set.Ico (11 / 8) (3 / 2) ↦ by linarith [ht.2, h.1])]
  ring

private lemma twoBurstSrnPulse_of_Ico1 {t : ℝ} (ht : t ∈ Set.Ico (5 / 4 : ℝ) (11 / 8)) :
    twoBurstSrnPulse t = 1 := by
  rw [twoBurstSrnPulse_apply,
    Set.indicator_of_notMem (fun h : t ∈ Set.Ico 0 (1 / 4) ↦ by linarith [ht.1, h.2]),
    Set.indicator_of_mem ht,
    Set.indicator_of_notMem (fun h : t ∈ Set.Ico (11 / 8) (3 / 2) ↦ by linarith [ht.2, h.1])]
  ring

private lemma twoBurstSrnPulse_of_Ico2 {t : ℝ} (ht : t ∈ Set.Ico (11 / 8 : ℝ) (3 / 2)) :
    twoBurstSrnPulse t = -1 := by
  rw [twoBurstSrnPulse_apply,
    Set.indicator_of_notMem (fun h : t ∈ Set.Ico 0 (1 / 4) ↦ by linarith [ht.1, h.2]),
    Set.indicator_of_notMem (fun h : t ∈ Set.Ico (5 / 4) (11 / 8) ↦ by linarith [ht.1, h.2]),
    Set.indicator_of_mem ht]
  ring

private lemma twoBurstSrnPulse_of_notMem {t : ℝ}
    (h0 : t ∉ Set.Ico (0 : ℝ) (1 / 4)) (h1 : t ∉ Set.Ico (5 / 4 : ℝ) (11 / 8))
    (h2 : t ∉ Set.Ico (11 / 8 : ℝ) (3 / 2)) :
    twoBurstSrnPulse t = 0 := by
  rw [twoBurstSrnPulse_apply, Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
    Set.indicator_of_notMem h2]
  ring

private lemma tildeU_twoBurstSrnPulse_on_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((‖tildeU twoBurstSrnPulse 1 2 t‖ ^ 2 : ℝ) : ℂ) =
      if t ∈ Set.Ioo (0 : ℝ) (1 / 2) then 1 else 0 := by
  have hset : Finset.Icc (-((2 : ℕ) : ℤ)) 0 = ({-2, -1, 0} : Finset ℤ) := by decide
  rw [tildeU_apply, hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have h2 : twoBurstSrnPulse (t - ((-2 : ℤ) : ℝ) * 1) = 0 :=
    twoBurstSrnPulse_eq_zero_of_not_mem_Icc fun h ↦ by push_cast at h; linarith [ht.1, h.2]
  rw [h2, zero_add]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_mul, one_mul, zero_mul, sub_neg_eq_add,
    sub_zero]
  by_cases ht_half : t < 1 / 2
  · have hmem : t ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨ht.1, ht_half⟩
    simp only [hmem, ↓reduceIte]
    by_cases ht14 : t < 1 / 4
    · rw [twoBurstSrnPulse_of_Ico0 ⟨ht.1.le, ht14⟩,
        twoBurstSrnPulse_of_notMem (fun h ↦ by linarith [ht.1, h.2])
          (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.1]),
        zero_add, norm_one, one_pow, Complex.ofReal_one]
    · have ha0 : twoBurstSrnPulse t = 0 := twoBurstSrnPulse_of_notMem
        (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.1])
      by_cases ht38 : t < 3 / 8
      · rw [ha0, twoBurstSrnPulse_of_Ico1 ⟨by linarith, by linarith⟩, add_zero, norm_one, one_pow,
          Complex.ofReal_one]
      · rw [ha0, twoBurstSrnPulse_of_Ico2 ⟨by linarith, by linarith⟩, add_zero, norm_neg, norm_one,
          one_pow, Complex.ofReal_one]
  · have hnmem : t ∉ Set.Ioo (0 : ℝ) (1 / 2) := fun h ↦ ht_half h.2
    simp only [hnmem, ↓reduceIte]
    rw [twoBurstSrnPulse_of_notMem (fun h ↦ by linarith [ht.1, h.2]) (fun h ↦ by linarith [h.2])
        (fun h ↦ by linarith [h.2]),
      twoBurstSrnPulse_of_notMem (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [ht.2, h.1])
        (fun h ↦ by linarith [ht.2, h.1]),
      add_zero, norm_zero, sq, mul_zero, Complex.ofReal_zero]

/-- Explicit non-unit peak value on `twoBurstSrnPulse` at `(m, n) = (0, 2)`:
$\mathcal{A}_{u_c, u}(0, 1) = -(2 / \pi)i$. -/
theorem crossAmbiguity_twoBurstSrnPulse_zero_one :
    crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2) 0 (1 : ℝ) =
      -(2 / Real.pi) * Complex.I := by
  have hrep := crossAmbiguity_cyclicDdop_ddop_zero_delay_int_freq
    (a := twoBurstSrnPulse) (T := 1) (T_a := 3 / 2) (M := 4) (N := 2) (D := 2)
    (by omega) (by omega) (by norm_num) (by norm_num)
    (fun _ ht ↦ twoBurstSrnPulse_eq_zero_of_not_mem_Icc ht) memLp_twoBurstSrnPulse 1
  simp only [Int.cast_one, Complex.ofReal_one, mul_one, div_one] at hrep
  rw [hrep]
  have hcongr :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        ((‖tildeU twoBurstSrnPulse 1 2 t‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ))) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (Set.Ioo (0 : ℝ) (1 / 2)).indicator
          (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))) t := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [tildeU_twoBurstSrnPulse_on_Ioo ht, Set.indicator_apply]
    split_ifs <;> simp
  rw [hcongr, MeasureTheory.setIntegral_indicator measurableSet_Ioo]
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioo 0 (1 / 2) = Set.Ioo (0 : ℝ) (1 / 2) := by
    ext t; constructor <;> intro h
    · exact h.2
    · exact ⟨⟨h.1, by linarith [h.2]⟩, h⟩
  rw [hinter, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral_exp_neg_two_pi_I 0 (1 / 2)]
  have hexp_half : Complex.exp (-2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hexp_half, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast
  field_simp [hpi, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

private lemma twoBurstSrnPulse_quarter_integrand (u : ℝ) :
    cyclicDdop twoBurstSrnPulse 1 2 2 (u + 1 / 4) * starRingEnd ℂ (twoBurstSrnPulse u) *
      Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ)) =
      (Set.Ico (0 : ℝ) (1 / 8)).indicator
        (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))) u -
      (Set.Ico (1 / 8 : ℝ) (1 / 4)).indicator
        (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))) u := by
  by_cases hu014 : u ∈ Set.Ico (0 : ℝ) (1 / 4)
  · have huc : cyclicDdop twoBurstSrnPulse 1 2 2 (u + 1 / 4) = twoBurstSrnPulse (u + 5 / 4) := by
      rw [cyclicDdop_apply, Finset.sum_eq_single (-1 : ℤ)]
      · congr 1; push_cast; ring
      · intro k hk hne
        rw [Finset.mem_Icc] at hk
        by_cases hk0 : k = 0
        · subst hk0
          exact twoBurstSrnPulse_of_notMem
            (fun h ↦ by push_cast at h; linarith [hu014.1, h.2])
            (fun h ↦ by push_cast at h; linarith [hu014.2, h.1])
            (fun h ↦ by push_cast at h; linarith [hu014.2, h.1])
        · rcases (by omega : k ≤ -2 ∨ 1 ≤ k) with hlo | hhi
          · have hkr : (k : ℝ) ≤ -2 := by exact_mod_cast hlo
            exact twoBurstSrnPulse_eq_zero_of_not_mem_Icc fun h ↦ by linarith [hu014.1, h.2]
          · have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hhi
            exact twoBurstSrnPulse_eq_zero_of_not_mem_Icc fun h ↦ by linarith [hu014.2, h.1]
      · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)).elim
    rw [huc, twoBurstSrnPulse_of_Ico0 hu014, map_one, mul_one]
    by_cases hu18 : u < 1 / 8
    · have hm1 : u ∈ Set.Ico (0 : ℝ) (1 / 8) := ⟨hu014.1, hu18⟩
      have hm2 : u ∉ Set.Ico (1 / 8 : ℝ) (1 / 4) := fun h ↦ by linarith [hu18, h.1]
      rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, sub_zero,
        twoBurstSrnPulse_of_Ico1 ⟨by linarith [hu014.1], by linarith⟩, one_mul]
    · have hm1 : u ∉ Set.Ico (0 : ℝ) (1 / 8) := fun h ↦ hu18 h.2
      have hm2 : u ∈ Set.Ico (1 / 8 : ℝ) (1 / 4) := ⟨not_lt.mp hu18, hu014.2⟩
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, zero_sub,
        twoBurstSrnPulse_of_Ico2 ⟨by linarith [hm2.1], by linarith [hu014.2]⟩, neg_one_mul]
  · have hm1 : u ∉ Set.Ico (0 : ℝ) (1 / 8) := fun h ↦ hu014 ⟨h.1, by linarith [h.2]⟩
    have hm2 : u ∉ Set.Ico (1 / 8 : ℝ) (1 / 4) := fun h ↦ hu014 ⟨by linarith [h.1], h.2⟩
    rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, sub_zero]
    by_cases hu54 : u ∈ Set.Ico (5 / 4 : ℝ) (3 / 2)
    · have huc0 : cyclicDdop twoBurstSrnPulse 1 2 2 (u + 1 / 4) = 0 := by
        rw [cyclicDdop_apply]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        by_cases hk0 : k ≤ 0
        · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
          exact twoBurstSrnPulse_of_notMem (fun h ↦ by linarith [hu54.1, h.2])
            (fun h ↦ by linarith [hu54.1, h.2]) (fun h ↦ by linarith [hu54.1, h.2])
        · by_cases hk1 : k = 1
          · subst hk1
            exact twoBurstSrnPulse_of_notMem
              (fun h ↦ by push_cast at h; linarith [hu54.1, h.2])
              (fun h ↦ by push_cast at h; linarith [hu54.2, h.1])
              (fun h ↦ by push_cast at h; linarith [hu54.2, h.1])
          · have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
            exact twoBurstSrnPulse_eq_zero_of_not_mem_Icc fun h ↦ by linarith [hu54.2, h.1]
      rw [huc0, zero_mul, zero_mul]
    · rw [twoBurstSrnPulse_of_notMem hu014 (fun h ↦ hu54 ⟨h.1, by linarith [h.2]⟩)
        (fun h ↦ hu54 ⟨by linarith [h.1], h.2⟩), map_zero, mul_zero, zero_mul]

/-- Explicit nonzero sidelobe value on `twoBurstSrnPulse` at `(m, n) = (1, 2)`:
$\mathcal{A}_{u_c, u}(1 / 4, 1) = \frac{\sqrt{2} - 1}{\pi}(1 + i)$. -/
theorem crossAmbiguity_twoBurstSrnPulse_quarter_one :
    crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2)
        (1 / 4 : ℝ) (1 : ℝ) =
      (((Real.sqrt 2 - 1) / Real.pi : ℝ) : ℂ) * (1 + Complex.I) := by
  have hfac := crossAmbiguity_cyclicDdop_ddop_factorization
    (a := twoBurstSrnPulse) (T := 1) (T_a := 3 / 2) (M := 4) (N := 2) (D := 2)
    (by omega) (by norm_num) (by norm_num)
    (fun _ ht ↦ twoBurstSrnPulse_eq_zero_of_not_mem_Icc ht) memLp_twoBurstSrnPulse
    (m := 1) (by decide) 2
  have hτ : ((1 : ℤ) : ℝ) * ((1 : ℝ) / (4 : ℕ)) = 1 / 4 := by norm_num
  have hν : ((2 : ℤ) : ℝ) * (1 / (((2 : ℕ) : ℝ) * 1)) = 1 := by norm_num
  rw [hτ, hν] at hfac
  rw [hfac]
  have hsum : (∑ n' ∈ Finset.range 2,
      Complex.exp (-2 * Real.pi * Complex.I * ((2 : ℤ) : ℝ) * (n' : ℝ) / ((2 : ℕ) : ℝ))) =
      2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : Complex.exp (-2 * Real.pi * Complex.I * ((2 : ℤ) : ℝ) * ((0 : ℕ) : ℝ) /
        ((2 : ℕ) : ℝ)) = 1 := by simp
    have h1 : Complex.exp (-2 * Real.pi * Complex.I * ((2 : ℤ) : ℝ) * ((1 : ℕ) : ℝ) /
        ((2 : ℕ) : ℝ)) = 1 := by
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (((2 : ℤ) : ℝ) : ℂ) * (((1 : ℕ) : ℝ) : ℂ) /
          (((2 : ℕ) : ℝ) : ℂ) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [h0, h1]; norm_num
  rw [hsum]
  rw [show (∫ s : ℝ, _) =
      ∫ u : ℝ,
        ((Set.Ico (0 : ℝ) (1 / 8)).indicator
          (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))) u -
        (Set.Ico (1 / 8 : ℝ) (1 / 4)).indicator
          (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))) u) from by
    rw [← MeasureTheory.integral_add_right_eq_self _ (1 / 4)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    refine Eq.trans ?_ (twoBurstSrnPulse_quarter_integrand u)
    congr 2
    · congr 2
      ring
    · congr 1 <;> (push_cast; ring)]
  have hint1 : Integrable ((Set.Ico (0 : ℝ) (1 / 8)).indicator
      (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)))) volume := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ico
    exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  have hint2 : Integrable ((Set.Ico (1 / 8 : ℝ) (1 / 4)).indicator
      (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ)))) volume := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ico
    exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  rw [MeasureTheory.integral_sub hint1 hint2,
    MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8),
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4),
    intervalIntegral_exp_neg_two_pi_I 0 (1 / 8),
    intervalIntegral_exp_neg_two_pi_I (1 / 8) (1 / 4)]
  have hexp18 : Complex.exp (-2 * Real.pi * Complex.I * ((1 / 8 : ℝ) : ℂ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((1 / 8 : ℝ) : ℂ) =
        ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hexp14 : Complex.exp (-2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((1 / 4 : ℝ) : ℂ) =
        ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hexp18, hexp14, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast
  field_simp [hpi, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Concrete counterexample on the intended-domain $D = 2$ SRN witness `twoBurstSrnPulse`
($M = 4, N = 2, T = 1, T_a = 3/2, D = 2$) refuting literal frequency periodicity with period
$1 / T$: at $(m, n) = (0, 2)$ ($\nu = 1$) the cross-ambiguity is $-(2/\pi)i$ with norm $< 1$
(hence $\ne \mathcal{A}_{u_c, u}(0, 0) = 1$), and at $(m, n) = (1, 2)$ it is
$\frac{\sqrt{2} - 1}{\pi}(1 + i) \ne 0 = \mathcal{A}_{u_c, u}(1/4, 0)$. -/
theorem literal_freq_periodicity_counterexample :
    crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2) 0 (1 : ℝ) =
      -(2 / Real.pi) * Complex.I ∧
    ‖crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2) 0 (1 : ℝ)‖ <
      1 ∧
    crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2) 0 (1 : ℝ) ≠
      crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2) 0 0 ∧
    crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2)
        (1 / 4 : ℝ) (1 : ℝ) =
      (((Real.sqrt 2 - 1) / Real.pi : ℝ) : ℂ) * (1 + Complex.I) ∧
    crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2)
        (1 / 4 : ℝ) (1 : ℝ) ≠
      crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2)
        (1 / 4 : ℝ) 0 := by
  have h01 := crossAmbiguity_twoBurstSrnPulse_zero_one
  have hq1 := crossAmbiguity_twoBurstSrnPulse_quarter_one
  have hnorm : ‖crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2)
      0 (1 : ℝ)‖ < 1 := by
    rw [h01, norm_mul, norm_neg, Complex.norm_I, mul_one,
      show (2 : ℂ) / (Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)]
    exact (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have h00 : crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2)
      0 0 = 1 := by
    have h := crossAmbiguity_cyclicDdop_ddop
      (a := twoBurstSrnPulse) (T := 1) (T_a := 3 / 2) (M := 4) (N := 2) (D := 2)
      (by omega) (by omega) (by norm_num) (by norm_num)
      (fun _ ht ↦ twoBurstSrnPulse_eq_zero_of_not_mem_Icc ht) memLp_twoBurstSrnPulse
      (by simpa using isSrnPulse_twoBurstSrnPulse) (m := 0) (n := 0) (by decide) (by decide)
    simpa using h
  have hq0 : crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2)
      (1 / 4 : ℝ) 0 = 0 := by
    have h := crossAmbiguity_cyclicDdop_ddop
      (a := twoBurstSrnPulse) (T := 1) (T_a := 3 / 2) (M := 4) (N := 2) (D := 2)
      (by omega) (by omega) (by norm_num) (by norm_num)
      (fun _ ht ↦ twoBurstSrnPulse_eq_zero_of_not_mem_Icc ht) memLp_twoBurstSrnPulse
      (by simpa using isSrnPulse_twoBurstSrnPulse) (m := 1) (n := 0) (by decide) (by decide)
    simpa [kroneckerDelta_of_ne one_ne_zero] using h
  have hne_01 : crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2)
      0 (1 : ℝ) ≠
      crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2) 0 0 := by
    intro heq
    rw [heq, h00, norm_one] at hnorm
    exact lt_irrefl (1 : ℝ) hnorm
  have hne_q1 : crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2)
      (1 / 4 : ℝ) (1 : ℝ) ≠
      crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2)
        (1 / 4 : ℝ) 0 := by
    rw [hq1, hq0]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero ?_ Real.pi_ne_zero)) ?_
    · have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
        have : (1 : ℝ) ^ 2 < 2 := by norm_num
        exact (Real.lt_sqrt (by norm_num)).mpr this
      linarith
    · intro h0
      have hre := congrArg Complex.re h0
      simp at hre
  exact ⟨h01, hnorm, hne_01, hq1, hne_q1⟩

/-- Joint non-vacuity witness showing all standing hypotheses of
`norm_crossAmbiguity_cyclicDdop_ddop_freq_shift_lt_one` hold simultaneously on
`twoBurstSrnPulse` ($M = 4, N = 2, T = 1, T_a = 3/2, D = 2, k = 1$). -/
theorem literal_freq_periodicity_nonvacuity :
    1 ≤ (4 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (0 : ℝ) < 1 ∧ (3 / 2 : ℝ) ≤ ((2 : ℕ) : ℝ) * 1 ∧
      (∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) (3 / 2) → twoBurstSrnPulse t = 0) ∧
      MemLp twoBurstSrnPulse 2 (volume : Measure ℝ) ∧
      IsSrnPulse twoBurstSrnPulse (1 / ((4 : ℕ) : ℝ)) (1 / ((2 : ℕ) : ℂ)) ∧
      (1 : ℤ) ≠ 0 ∧
      ‖crossAmbiguity (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2) 0
        ((((1 : ℤ) * ((2 : ℕ) : ℤ) : ℤ) : ℝ) * (1 / (((2 : ℕ) : ℝ) * 1)))‖ < 1 := by
  refine ⟨by omega, by omega, by norm_num, by norm_num,
    fun _ ht ↦ twoBurstSrnPulse_eq_zero_of_not_mem_Icc ht, memLp_twoBurstSrnPulse,
    by simpa using isSrnPulse_twoBurstSrnPulse, one_ne_zero, ?_⟩
  exact norm_crossAmbiguity_cyclicDdop_ddop_freq_shift_lt_one
    (a := twoBurstSrnPulse) (T := 1) (T_a := 3 / 2) (M := 4) (N := 2) (D := 2)
    (by omega) (by omega) (by norm_num) (by norm_num)
    (fun _ ht ↦ twoBurstSrnPulse_eq_zero_of_not_mem_Icc ht) memLp_twoBurstSrnPulse
    (by simpa using isSrnPulse_twoBurstSrnPulse) one_ne_zero

end Papers.arxiv_2301_06721
