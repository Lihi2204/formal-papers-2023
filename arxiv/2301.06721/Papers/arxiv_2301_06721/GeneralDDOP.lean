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

public import Papers.arxiv_2301_06721.Basic
public import Papers.arxiv_2301_06721.FrequencyTimeOrthogonality
public import Papers.arxiv_2301_06721.WHRegimes

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# General DDOP Design and Cyclically Extended Local Biorthogonality

This module formalizes the general delay-Doppler plane orthogonal pulse (DDOP) design,
Section V segment decomposition, cyclic prefix/suffix periodicity, local biorthogonality,
unextended short-pulse local orthogonality, extended-CP/CS delay-periodicity, the
overcritical-vs-local-orthogonality resolution theorem, and a concrete $D = 2$
overlapping-sub-pulse witness for Hai Lin and Jinhong Yuan, *"On Delay-Doppler Plane Orthogonal
Pulse"* (`arXiv:2301.06721v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.06721».memLp_ddop`, `Papers.«arxiv-2301.06721».memLp_cyclicDdop`,
  `Papers.«arxiv-2301.06721».ddop_eq_zero_of_not_mem_Icc`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_ddop_eq_setIntegral_Icc`:
  $L^2(\mathbb{R})$ membership, compact support $[0, (N-1)T + T_a]$ of $u(t)$, and finite-window
  cross-ambiguity integral reduction.
- `Papers.«arxiv-2301.06721».ddop_eq_on_Ioo_of_le`,
  `Papers.«arxiv-2301.06721».ddop_ae_eq_on_Ico_of_le`,
  `Papers.«arxiv-2301.06721».ddop_eq_on_Ico_of_lt`,
  `Papers.«arxiv-2301.06721».cyclicDdop_eq_sub_of_mem_Ioo`,
  `Papers.«arxiv-2301.06721».ddop_eq_sum_segments_of_mem_Ico`,
  `Papers.«arxiv-2301.06721».ddop_eq_ae_sum_segments_of_le`,
  `Papers.«arxiv-2301.06721».ddop_eq_sum_segments_of_lt`:
  Section V segment decomposition of $u(t)$ and $D = 1$ $u_c(t)$ on $[nT, (n + 1)T)$ when
  $T_a \le T$ (pointwise on open intervals and everywhere under $T_a < T$; Lebesgue-a.e. under
  $T_a \le T$).
- `Papers.«arxiv-2301.06721».cyclicDdop_eq_ddop_of_mem_Ioo`,
  `Papers.«arxiv-2301.06721».cyclicDdop_periodic_on_Icc`,
  `Papers.«arxiv-2301.06721».cyclicDdop_add_period_on_Icc`,
  `Papers.«arxiv-2301.06721».cyclicDdop_add_nat_mul_period`:
  agreement of $u_c(t)$ with $u(t)$ on $(T_a - T, NT)$ and exact period-$T$ invariance on
  $[-(M-1)\frac{T}{M}, (MN-1)\frac{T}{M} + T_a]$ and sub-pulse support windows.
- `Papers.«arxiv-2301.06721».crossAmbiguity_cyclicDdop_ddop_factorization`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_cyclicDdop_ddop`,
  `Papers.«arxiv-2301.06721».isLocallyBiorthogonal_cyclicDdop_ddop`,
  `Papers.«arxiv-2301.06721».isLocallyBiorthogonal_cyclicDdop_ddop_ceil`,
  `Papers.«arxiv-2301.06721».oddm_overcritical_locallyBiorthogonal`,
  `Papers.«arxiv-2301.06721».inner_gaborSystemLp_cyclicDdop_ddop`,
  `Papers.«arxiv-2301.06721».isLocallyBiorthogonal_cyclicDdop_ddop_of_symm_support`:
  cross-ambiguity factorization, Kronecker-delta evaluation, local biorthogonality of $(u_c, u)$
  for arbitrary SRN sub-pulse duration $T_a \le DT$ (including $D = \lceil T_a/T \rceil_+$ and
  symmetric support $[-T_a/2, T_a/2]$), coexistence of local biorthogonality with global
  WH impossibility at $\mathcal{R}_{\mathrm{DD}} = \frac{1}{MN} < 1$, and $L^2(\mathbb{R})$
  Gabor-system biorthonormality.
- `Papers.«arxiv-2301.06721».crossAmbiguity_ddop_self_of_delay_add_le`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_ddop_self_of_le_div`,
  `Papers.«arxiv-2301.06721».isLocallyOrthogonal_ddop_of_le_div`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_ddop_self_of_le_div_symm_support`,
  `Papers.«arxiv-2301.06721».isLocallyOrthogonal_ddop_of_le_div_symm_support`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_cyclicDdop_ddop_periodic_delay`,
  `Papers.«arxiv-2301.06721».crossAmbiguity_cyclicDdop_ddop_shift_period`:
  self-orthogonality of unextended $u(t)$ when $|m|\frac{T}{M} + T_a \le T$ (in particular for
  $T_a \le \frac{T}{M}$ under both $[0, T_a]$ and symmetric $[-T_a/2, T_a/2]$ support), and
  period-$T$ delay repetition of $\mathcal{A}_{u_c, u}$ under extended CP/CS
  ($T_a + |r|T \le DT$).
- `Papers.«arxiv-2301.06721».twoBurstSrnPulse`,
  `Papers.«arxiv-2301.06721».isSrnPulse_twoBurstSrnPulse`,
  `Papers.«arxiv-2301.06721».isLocallyBiorthogonal_twoBurstSrnPulse`,
  `Papers.«arxiv-2301.06721».cyclicDdop_twoBurstSrnPulse_ne_one_ext`,
  `Papers.«arxiv-2301.06721».literal_cycforinte_counterexample`:
  explicit overlapping-sub-pulse SRN witness with $T = 1$, $T_a = 3/2 > T$, $M = 4$, $N = 2$,
  and $D = 2$, plus upper-endpoint counterexample for the literal range in Eq. (19).

## Source correspondence

- Section III-B, Eq. (8) `\label{orth}` and Section V $D = 0$ remark:
  `crossAmbiguity_ddop_self_of_delay_add_le`, `crossAmbiguity_ddop_self_of_le_div`,
  `isLocallyOrthogonal_ddop_of_le_div`,
  `crossAmbiguity_ddop_self_of_le_div_symm_support`,
  `isLocallyOrthogonal_ddop_of_le_div_symm_support`, `oddm_overcritical_locallyBiorthogonal`.
- Section V, Lemma 2 and Eqs. (17)–(20) `\label{l2}`, `\label{afgceg}`, `\label{ncpcs}`,
  `\label{cycforinte}`, `\label{orthoam}`:
  `ddop_eq_on_Ioo_of_le`, `ddop_ae_eq_on_Ico_of_le`, `ddop_eq_on_Ico_of_lt`,
  `cyclicDdop_eq_sub_of_mem_Ioo`, `ddop_eq_sum_segments_of_mem_Ico`,
  `ddop_eq_ae_sum_segments_of_le`, `ddop_eq_sum_segments_of_lt`,
  `cyclicDdop_periodic_on_Icc`, `cyclicDdop_add_period_on_Icc`, `cyclicDdop_add_nat_mul_period`,
  `crossAmbiguity_ddop_eq_setIntegral_Icc`, `crossAmbiguity_cyclicDdop_ddop_factorization`,
  `crossAmbiguity_cyclicDdop_ddop`, `isLocallyBiorthogonal_cyclicDdop_ddop`,
  `isLocallyBiorthogonal_cyclicDdop_ddop_ceil`.
- Section VI-C ambiguity-periodicity remark and $D = 2$ design regime:
  `crossAmbiguity_cyclicDdop_ddop_periodic_delay`, `crossAmbiguity_cyclicDdop_ddop_shift_period`,
  `twoBurstSrnPulse`, `isLocallyBiorthogonal_twoBurstSrnPulse`.
-/

public section
noncomputable section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2301_06721

/-! ### Square-Integrability, Support, and Finite-Window Cross-Ambiguity of DDOPs -/

private lemma memLp_finset_sum_two {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 (volume : Measure ℝ)) :
    MemLp (fun t : ℝ ↦ ∑ i ∈ s, f i t) 2 (volume : Measure ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_c {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero ℝ ℂ volume
  | @insert a s ha ih =>
    have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := funext fun _ ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_c {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail : Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) volume :=
      integrable_finset_sum_c s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := funext fun _ ↦ Finset.sum_insert ha
    rw [heq, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s)) htail,
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_sub_right {f : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ)) (c : ℝ) :
    MemLp (fun t : ℝ ↦ f (t - c)) 2 (volume : Measure ℝ) :=
  hf.comp_measurePreserving (measurePreserving_sub_right volume c)

private lemma integrable_mul_conj_shift_exp {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℝ)) (hg : MemLp g 2 (volume : Measure ℝ)) (c τ ν : ℝ) :
    Integrable (fun t : ℝ ↦ f t * starRingEnd ℂ (g (t - c)) *
      Complex.exp (-2 * Real.pi * Complex.I * ν * (t - τ))) volume := by
  have hprod : Integrable (fun t : ℝ ↦ f t * starRingEnd ℂ (g (t - c))) volume :=
    integrable_mul_conj_of_memLp hf (memLp_sub_right hg c)
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) := by fun_prop
  refine hprod.norm.mono' (hprod.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hnorm : ‖Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))‖ = 1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)) =
      ((-2 * Real.pi * ν * (t - τ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hnorm, mul_one]

/-- If the sub-pulse $a$ belongs to $L^2(\mathbb{R})$, then the DDOP $u = \mathrm{ddop}\,a\,T\,N$
belongs to $L^2(\mathbb{R})$. -/
theorem memLp_ddop {a : ℝ → ℂ} (ha_lp : MemLp a 2 (volume : Measure ℝ)) (T : ℝ) (N : ℕ) :
    MemLp (ddop a T N) 2 (volume : Measure ℝ) := by
  rw [ddop_def]
  exact memLp_finset_sum_two (Finset.range N) fun n' _ ↦ memLp_sub_right ha_lp ((n' : ℝ) * T)

/-- If the sub-pulse $a$ belongs to $L^2(\mathbb{R})$, then the cyclically extended DDOP
$u_c = \mathrm{cyclicDdop}\,a\,T\,N\,D$ belongs to $L^2(\mathbb{R})$. -/
theorem memLp_cyclicDdop {a : ℝ → ℂ} (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (T : ℝ) (N D : ℕ) :
    MemLp (cyclicDdop a T N D) 2 (volume : Measure ℝ) := by
  rw [cyclicDdop_def]
  exact memLp_finset_sum_two (Finset.Icc (-(D : ℤ)) ((N : ℤ) - 1 + (D : ℤ)))
    fun k _ ↦ memLp_sub_right ha_lp ((k : ℝ) * T)

/-- If $a$ vanishes outside $[0, T_a]$, $N \ge 1$, and $T \ge 0$, then $\mathrm{ddop}\,a\,T\,N$
vanishes outside $[0, (N - 1)T + T_a]$. -/
theorem ddop_eq_zero_of_not_mem_Icc {a : ℝ → ℂ} {T T_a : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hT : 0 ≤ T) (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    {t : ℝ} (ht : t ∉ Set.Icc 0 (((N : ℝ) - 1) * T + T_a)) :
    ddop a T N t = 0 := by
  rw [ddop_apply]
  refine Finset.sum_eq_zero fun n' hn' ↦ hsupp (t - (n' : ℝ) * T) fun hmem ↦ ht ?_
  rw [Finset.mem_range] at hn'
  have hn'_le : (n' : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (n' : ℤ) ≤ (N : ℤ) - 1 := by omega
    exact_mod_cast h1
  exact ⟨by linarith [hmem.1, mul_nonneg (Nat.cast_nonneg n') hT],
    by linarith [hmem.2, mul_le_mul_of_nonneg_right hn'_le hT]⟩

/-- When $a$ vanishes outside $[0, T_a]$, the cross-ambiguity function $\mathcal{A}_{g, u}(\tau,
\nu)$ reduces to the integral over $[\tau, \tau + (N - 1)T + T_a]$. -/
theorem crossAmbiguity_ddop_eq_setIntegral_Icc (g : ℝ → ℂ) {a : ℝ → ℂ} {T T_a : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hT : 0 ≤ T) (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0) (τ ν : ℝ) :
    crossAmbiguity g (ddop a T N) τ ν =
      ∫ t in Set.Icc τ (τ + (((N : ℝ) - 1) * T + T_a)),
        g t * starRingEnd ℂ (ddop a T N (t - τ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ν * (t - τ)) := by
  rw [crossAmbiguity_def, ← MeasureTheory.integral_indicator measurableSet_Icc]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc τ (τ + (((N : ℝ) - 1) * T + T_a))
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht]
    dsimp only
    have ht_sub : t - τ ∉ Set.Icc 0 (((N : ℝ) - 1) * T + T_a) := fun hmem ↦
      ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [ddop_eq_zero_of_not_mem_Icc hN hT hsupp ht_sub, map_zero, mul_zero, zero_mul]

/-! ### Segment Decomposition of DDOP ($T_a \le T$) -/

private lemma ddop_eq_sub_of_bounds {a : ℝ → ℂ} {T T_a : ℝ} {N : ℕ}
    (hT : 0 < T) (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    {n : ℕ} (hn : n ∈ Finset.range N) {t : ℝ}
    (hlo : (n : ℝ) * T - T + T_a < t) (hhi : t < ((n : ℝ) + 1) * T) :
    ddop a T N t = a (t - (n : ℝ) * T) := by
  rw [ddop_apply]
  refine Finset.sum_eq_single n (fun n' _ hn'n ↦ hsupp _ fun hmem ↦ ?_)
    (fun hnot ↦ (hnot hn).elim)
  rcases lt_or_gt_of_ne hn'n with hlt | hgt
  · have hn1 : (n' : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hlo, hmem.2, mul_le_mul_of_nonneg_right hn1 hT.le]
  · have hn1 : (n : ℝ) + 1 ≤ (n' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hhi, hmem.1, mul_le_mul_of_nonneg_right hn1 hT.le]

/-- When $T > 0$, $T_a \le T$, and $a$ vanishes outside $[0, T_a]$, on the open sub-interval
$(nT, (n + 1)T)$ ($n < N$) the DDOP $\mathrm{ddop}\,a\,T\,N$ collapses to the single sub-pulse
$a(t - nT)$. -/
theorem ddop_eq_on_Ioo_of_le {a : ℝ → ℂ} {T T_a : ℝ} {N : ℕ}
    (hT : 0 < T) (hTa : T_a ≤ T) (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    {n : ℕ} (hn : n ∈ Finset.range N) {t : ℝ}
    (ht : t ∈ Set.Ioo ((n : ℝ) * T) (((n : ℝ) + 1) * T)) :
    ddop a T N t = a (t - (n : ℝ) * T) :=
  ddop_eq_sub_of_bounds hT hsupp hn (by linarith [ht.1, hTa]) ht.2

/-- When $T > 0$, $T_a \le T$, and $a$ vanishes outside $[0, T_a]$, on each segment
$[nT, (n + 1)T)$ ($n < N$) the DDOP $\mathrm{ddop}\,a\,T\,N$ agrees Lebesgue-a.e. with
$t \mapsto a(t - nT)$ (differing at most at the left endpoint $t = nT$ when $T_a = T$ and
$a(T) \ne 0$). -/
theorem ddop_ae_eq_on_Ico_of_le {a : ℝ → ℂ} {T T_a : ℝ} {N : ℕ}
    (hT : 0 < T) (hTa : T_a ≤ T) (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    {n : ℕ} (hn : n ∈ Finset.range N) :
    ddop a T N =ᵐ[volume.restrict (Set.Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T))]
      fun t ↦ a (t - (n : ℝ) * T) := by
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ico, MeasureTheory.ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton ((n : ℝ) * T))
  by_contra hne
  exact ht fun hmem ↦
    ddop_eq_on_Ioo_of_le hT hTa hsupp hn ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne), hmem.2⟩

/-- Under strict duration $T_a < T$, the DDOP $\mathrm{ddop}\,a\,T\,N$ agrees pointwise with
$a(t - nT)$ everywhere on the half-open segment $[nT, (n + 1)T)$ ($n < N$). -/
theorem ddop_eq_on_Ico_of_lt {a : ℝ → ℂ} {T T_a : ℝ} {N : ℕ}
    (hT : 0 < T) (hTa : T_a < T) (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    {n : ℕ} (hn : n ∈ Finset.range N) {t : ℝ}
    (ht : t ∈ Set.Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T)) :
    ddop a T N t = a (t - (n : ℝ) * T) :=
  ddop_eq_sub_of_bounds hT hsupp hn (by linarith [ht.1, hTa]) ht.2

/-- For $D = 1$ ($T_a \le T$), on each open interval $(kT, (k + 1)T)$ with $-1 \le k \le N$, the
cyclically extended DDOP $\mathrm{cyclicDdop}\,a\,T\,N\,1$ collapses to $a(t - kT)$. -/
theorem cyclicDdop_eq_sub_of_mem_Ioo {a : ℝ → ℂ} {T T_a : ℝ} {N : ℕ}
    (hT : 0 < T) (hTa : T_a ≤ T) (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    {k : ℤ} (hk_lo : -1 ≤ k) (hk_hi : k ≤ (N : ℤ)) {t : ℝ}
    (ht : t ∈ Set.Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T)) :
    cyclicDdop a T N 1 t = a (t - (k : ℝ) * T) := by
  rw [cyclicDdop_apply]
  have hk_mem : k ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((N : ℤ) - 1 + ((1 : ℕ) : ℤ)) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine Finset.sum_eq_single k (fun n _ hnk ↦ hsupp _ fun hmem ↦ ?_)
    (fun hnot ↦ (hnot hk_mem).elim)
  rcases lt_or_gt_of_ne hnk with hlt | hgt
  · have hn1 : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ k)
    linarith [ht.1, hmem.2, hTa, mul_le_mul_of_nonneg_right hn1 hT.le]
  · have hn1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
    linarith [ht.2, hmem.1, mul_le_mul_of_nonneg_right hn1 hT.le]

/-- On $[0, NT)$, $\mathrm{ddop}\,a\,T\,N$ decomposes pointwise into its $N$ disjoint segments
supported on $[nT, (n + 1)T)$ ($0 \le n < N$). -/
theorem ddop_eq_sum_segments_of_mem_Ico {a : ℝ → ℂ} {T : ℝ} {N : ℕ}
    (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Ico 0 ((N : ℝ) * T)) :
    ddop a T N t =
      ∑ n ∈ Finset.range N,
        (Set.Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T)).indicator (ddop a T N) t := by
  let k : ℕ := ⌊t / T⌋₊
  have hdiv_nonneg : 0 ≤ t / T := div_nonneg ht.1 hT.le
  have hk_lt : k < N := (Nat.floor_lt hdiv_nonneg).mpr ((div_lt_iff₀ hT).mpr ht.2)
  have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr hk_lt
  have htk : t ∈ Set.Ico ((k : ℝ) * T) (((k : ℝ) + 1) * T) :=
    ⟨(le_div_iff₀ hT).mp (Nat.floor_le hdiv_nonneg),
      (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))⟩
  symm
  rw [Finset.sum_eq_single k (fun n _ hnk ↦ Set.indicator_of_notMem (fun hn ↦ ?_) _)
    (fun hnot ↦ (hnot hk_mem).elim)]
  · exact Set.indicator_of_mem htk _
  · rcases lt_or_gt_of_ne hnk with hlt | hgt
    · have hn1 : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hn.2, htk.1, mul_le_mul_of_nonneg_right hn1 hT.le]
    · have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [htk.2, hn.1, mul_le_mul_of_nonneg_right hk1 hT.le]

private lemma ddop_eq_sum_segments_of_not_mem_Ico {a : ℝ → ℂ} {T T_a : ℝ} {N : ℕ}
    (hT : 0 < T) (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0) {t : ℝ}
    (ht : t ∉ Set.Ico 0 ((N : ℝ) * T))
    (htop : 0 ≤ t → 1 ≤ N → ((N : ℝ) - 1) * T + T_a < t) :
    ddop a T N t =
      ∑ n ∈ Finset.range N,
        (Set.Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T)).indicator (ddop a T N) t := by
  have hind : ∀ n ∈ Finset.range N,
      (Set.Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T)).indicator (ddop a T N) t = 0 := by
    intro n hn
    refine Set.indicator_of_notMem (fun h ↦ ht ?_) _
    rw [Finset.mem_range] at hn
    have hn1 : ((n : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hn
    exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg n) hT.le) h.1,
      lt_of_lt_of_le h.2 (mul_le_mul_of_nonneg_right hn1 hT.le)⟩
  rw [Finset.sum_eq_zero hind]
  rcases lt_or_ge t 0 with ht_neg | ht_nonneg
  · rw [ddop_apply]
    exact Finset.sum_eq_zero fun n _ ↦ hsupp _ fun hmem ↦
      by linarith [hmem.1, mul_nonneg (Nat.cast_nonneg n) hT.le]
  · by_cases hN0 : N = 0
    · subst hN0; exact ddop_zero a T t
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      refine ddop_eq_zero_of_not_mem_Icc hN1 hT.le hsupp fun h ↦ ?_
      linarith [h.2, htop ht_nonneg hN1]

/-- Under $T > 0$, $T_a \le T$, and $\mathrm{supp}(a) \subseteq [0, T_a]$, the DDOP
$\mathrm{ddop}\,a\,T\,N$ agrees Lebesgue-a.e. with the sum of its $N$ segments on $[nT, (n + 1)T)$
(differing at most at $t = NT$ when $N \ge 1$, $T_a = T$, and $a(T) \ne 0$). -/
theorem ddop_eq_ae_sum_segments_of_le {a : ℝ → ℂ} {T T_a : ℝ} {N : ℕ}
    (hT : 0 < T) (hTa : T_a ≤ T) (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0) :
    ddop a T N =ᵐ[volume] fun t ↦
      ∑ n ∈ Finset.range N,
        (Set.Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T)).indicator (ddop a T N) t := by
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton ((N : ℝ) * T))
  by_contra hne
  apply ht
  by_cases ht_mem : t ∈ Set.Ico 0 ((N : ℝ) * T)
  · exact ddop_eq_sum_segments_of_mem_Ico hT ht_mem
  · refine ddop_eq_sum_segments_of_not_mem_Ico hT hsupp ht_mem fun h0 _ ↦ ?_
    have hgt : (N : ℝ) * T < t :=
      lt_of_le_of_ne (not_lt.mp fun hlt ↦ ht_mem ⟨h0, hlt⟩) (Ne.symm hne)
    linarith [hTa]

/-- Under strict duration $T_a < T$, the segment decomposition of $\mathrm{ddop}\,a\,T\,N$ into
$[nT, (n + 1)T)$ holds pointwise everywhere on $\mathbb{R}$. -/
theorem ddop_eq_sum_segments_of_lt {a : ℝ → ℂ} {T T_a : ℝ} {N : ℕ}
    (hT : 0 < T) (hTa : T_a < T) (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0) (t : ℝ) :
    ddop a T N t =
      ∑ n ∈ Finset.range N,
        (Set.Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T)).indicator (ddop a T N) t := by
  by_cases ht_mem : t ∈ Set.Ico 0 ((N : ℝ) * T)
  · exact ddop_eq_sum_segments_of_mem_Ico hT ht_mem
  · refine ddop_eq_sum_segments_of_not_mem_Ico hT hsupp ht_mem fun h0 _ ↦ ?_
    have hle : (N : ℝ) * T ≤ t := not_lt.mp fun hlt ↦ ht_mem ⟨h0, hlt⟩
    linarith [hTa]

/-! ### Periodicity of the Cyclically Extended DDOP -/

private lemma sub_term_eq_zero_of_mem_Ioo {a : ℝ → ℂ} {T T_a : ℝ} {N D : ℕ}
    (hT : 0 < T) (hsupp : ∀ x : ℝ, x ∉ Set.Icc 0 T_a → a x = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (T_a - ((D : ℝ) + 1) * T) (((N : ℝ) + (D : ℝ)) * T))
    {k : ℤ} (hk : k ∉ Finset.Icc (-(D : ℤ)) ((N : ℤ) - 1 + (D : ℤ))) :
    a (t - (k : ℝ) * T) = 0 := by
  refine hsupp (t - (k : ℝ) * T) fun hmem ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hcases : k ≤ -(D : ℤ) - 1 ∨ (N : ℤ) + (D : ℤ) ≤ k := by omega
  rcases hcases with hk_lo | hk_hi
  · have hk_real : (k : ℝ) ≤ -(D : ℝ) - 1 := by exact_mod_cast hk_lo
    have hmul : (k : ℝ) * T ≤ (-(D : ℝ) - 1) * T := mul_le_mul_of_nonneg_right hk_real hT.le
    linarith [ht.1, hmem.2]
  · have hk_real : (N : ℝ) + (D : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_hi
    have hmul : ((N : ℝ) + (D : ℝ)) * T ≤ (k : ℝ) * T := mul_le_mul_of_nonneg_right hk_real hT.le
    linarith [ht.2, hmem.1]

/-- On $(T_a - T, NT)$, all cyclic prefix and suffix sub-pulses vanish, so
$\mathrm{cyclicDdop}\,a\,T\,N\,D$ agrees pointwise with $\mathrm{ddop}\,a\,T\,N$. -/
theorem cyclicDdop_eq_ddop_of_mem_Ioo {a : ℝ → ℂ} {T T_a : ℝ} {N D : ℕ}
    (hT : 0 < T) (hsupp : ∀ x : ℝ, x ∉ Set.Icc 0 T_a → a x = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (T_a - T) ((N : ℝ) * T)) :
    cyclicDdop a T N D t = ddop a T N t := by
  rw [← cyclicDdop_zero_ext a T N t, cyclicDdop_apply, cyclicDdop_apply]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    simp only [Nat.cast_zero, neg_zero, add_zero] at hk
    omega
  · intro k _ hk_not
    have ht0 : t ∈ Set.Ioo (T_a - (((0 : ℕ) : ℝ) + 1) * T) (((N : ℝ) + ((0 : ℕ) : ℝ)) * T) := by
      simpa using ht
    exact sub_term_eq_zero_of_mem_Ioo hT hsupp ht0 hk_not

/-- Integer-multiple period-$T$ invariance of $\mathrm{cyclicDdop}\,a\,T\,N\,D$ whenever both $t$
and $t + qT$ lie in $(T_a - (D + 1)T, (N + D)T)$. -/
theorem cyclicDdop_shift_int_of_mem_Ioo {a : ℝ → ℂ} {T T_a : ℝ} {N D : ℕ}
    (hT : 0 < T) (hsupp : ∀ x : ℝ, x ∉ Set.Icc 0 T_a → a x = 0) (q : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo (T_a - ((D : ℝ) + 1) * T) (((N : ℝ) + (D : ℝ)) * T))
    (htq : t + (q : ℝ) * T ∈ Set.Ioo (T_a - ((D : ℝ) + 1) * T) (((N : ℝ) + (D : ℝ)) * T)) :
    cyclicDdop a T N D (t + (q : ℝ) * T) = cyclicDdop a T N D t := by
  classical
  rw [cyclicDdop_apply, cyclicDdop_apply]
  set S : Finset ℤ := Finset.Icc (-(D : ℤ)) ((N : ℤ) - 1 + (D : ℤ))
  set S' : Finset ℤ := S.image fun k' : ℤ ↦ k' - q
  have hshift : (∑ n ∈ S, a (t + (q : ℝ) * T - (n : ℝ) * T)) = ∑ k ∈ S', a (t - (k : ℝ) * T) := by
    rw [Finset.sum_image fun x _ y _ hxy ↦ by omega]
    refine Finset.sum_congr rfl fun k' _ ↦ congrArg a ?_
    push_cast; ring
  rw [hshift]
  have h1 : (∑ k ∈ S, a (t - (k : ℝ) * T)) = ∑ k ∈ S ∪ S', a (t - (k : ℝ) * T) :=
    Finset.sum_subset Finset.subset_union_left fun k _ hk ↦
      sub_term_eq_zero_of_mem_Ioo hT hsupp ht hk
  have h2 : (∑ k ∈ S', a (t - (k : ℝ) * T)) = ∑ k ∈ S ∪ S', a (t - (k : ℝ) * T) := by
    refine Finset.sum_subset Finset.subset_union_right fun k _ hk' ↦ ?_
    have hkq_not : k + q ∉ S := fun hmem ↦ hk' (Finset.mem_image.mpr ⟨k + q, hmem, by omega⟩)
    have harg : t - (k : ℝ) * T = t + (q : ℝ) * T - ((k + q : ℤ) : ℝ) * T := by push_cast; ring
    rw [harg]
    exact sub_term_eq_zero_of_mem_Ioo hT hsupp htq hkq_not
  exact h2.trans h1.symm

private lemma mem_Ioo_window_of_mem_Icc_lemma2 {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T) {t : ℝ}
    (ht : t ∈ Set.Icc (-(((M : ℝ) - 1) * (T / (M : ℝ))))
      (((M : ℝ) * (N : ℝ) - 1) * (T / (M : ℝ)) + T_a)) :
    t ∈ Set.Ioo (T_a - ((D : ℝ) + 1) * T) (((N : ℝ) + (D : ℝ)) * T) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTM_pos : 0 < T / (M : ℝ) := div_pos hT hM_pos
  have hlo_eq : -(((M : ℝ) - 1) * (T / (M : ℝ))) = -T + T / (M : ℝ) := by
    field_simp [hM_pos.ne']; ring
  have hhi_eq : ((M : ℝ) * (N : ℝ) - 1) * (T / (M : ℝ)) + T_a =
      (N : ℝ) * T - T / (M : ℝ) + T_a := by
    have h : ((M : ℝ) * (N : ℝ) - 1) * (T / (M : ℝ)) = (N : ℝ) * T - T / (M : ℝ) := by
      field_simp [hM_pos.ne']
    linarith
  exact ⟨by linarith [ht.1, hlo_eq, hTM_pos, hD], by linarith [ht.2, hhi_eq, hTM_pos, hD]⟩

/-- Periodicity of $\mathrm{cyclicDdop}\,a\,T\,N\,D$ with period $T$ across
$[-(M - 1)\frac{T}{M}, (MN - 1)\frac{T}{M} + T_a]$ whenever $T_a \le DT$: for any integer $q$ such
that both $t$ and $t + qT$ lie in this interval, $u_c(t + qT) = u_c(t)$. -/
theorem cyclicDdop_periodic_on_Icc {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc 0 T_a → a x = 0) (q : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc (-(((M : ℝ) - 1) * (T / (M : ℝ))))
      (((M : ℝ) * (N : ℝ) - 1) * (T / (M : ℝ)) + T_a))
    (htq : t + (q : ℝ) * T ∈ Set.Icc (-(((M : ℝ) - 1) * (T / (M : ℝ))))
      (((M : ℝ) * (N : ℝ) - 1) * (T / (M : ℝ)) + T_a)) :
    cyclicDdop a T N D (t + (q : ℝ) * T) = cyclicDdop a T N D t :=
  cyclicDdop_shift_int_of_mem_Ioo hT hsupp q
    (mem_Ioo_window_of_mem_Icc_lemma2 hM hT hD ht)
    (mem_Ioo_window_of_mem_Icc_lemma2 hM hT hD htq)

/-- Fundamental period-$T$ identity $u_c(t + T) = u_c(t)$ whenever both $t$ and $t + T$ belong to
$[-(M - 1)\frac{T}{M}, (MN - 1)\frac{T}{M} + T_a]$. -/
theorem cyclicDdop_add_period_on_Icc {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc 0 T_a → a x = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (-(((M : ℝ) - 1) * (T / (M : ℝ))))
      (((M : ℝ) * (N : ℝ) - 1) * (T / (M : ℝ)) + T_a))
    (ht1 : t + T ∈ Set.Icc (-(((M : ℝ) - 1) * (T / (M : ℝ))))
      (((M : ℝ) * (N : ℝ) - 1) * (T / (M : ℝ)) + T_a)) :
    cyclicDdop a T N D (t + T) = cyclicDdop a T N D t := by
  simpa using cyclicDdop_periodic_on_Icc hM hT hD hsupp 1 ht (by simpa using ht1)

/-- Sub-pulse shift periodicity $u_c(s + \dot{n}T) = u_c(s)$ for $|m| \le M - 1$,
$s \in [m\frac{T}{M}, m\frac{T}{M} + T_a]$, and $0 \le \dot{n} < N$. -/
theorem cyclicDdop_add_nat_mul_period {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc 0 T_a → a x = 0) {m : ℤ} (hm : |m| ≤ (M : ℤ) - 1)
    {s : ℝ} (hs : s ∈ Set.Icc ((m : ℝ) * (T / (M : ℝ))) ((m : ℝ) * (T / (M : ℝ)) + T_a))
    {n' : ℕ} (hn' : n' ∈ Finset.range N) :
    cyclicDdop a T N D (s + (n' : ℝ) * T) = cyclicDdop a T N D s := by
  rw [Finset.mem_range] at hn'
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTM_nonneg : 0 ≤ T / (M : ℝ) := (div_pos hT hM_pos).le
  rw [abs_le] at hm
  have hm_lo : -((M : ℝ) - 1) ≤ (m : ℝ) := by exact_mod_cast hm.1
  have hm_hi : (m : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast hm.2
  have hn'_hi : (n' : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (n' : ℤ) ≤ (N : ℤ) - 1 := by omega
    exact_mod_cast h1
  have hn'_nonneg : 0 ≤ (n' : ℝ) * T := mul_nonneg (Nat.cast_nonneg n') hT.le
  have hlo_m : -(((M : ℝ) - 1) * (T / (M : ℝ))) ≤ (m : ℝ) * (T / (M : ℝ)) := by
    linarith [mul_le_mul_of_nonneg_right hm_lo hTM_nonneg]
  have hhi_m : (m : ℝ) * (T / (M : ℝ)) ≤ ((M : ℝ) - 1) * (T / (M : ℝ)) :=
    mul_le_mul_of_nonneg_right hm_hi hTM_nonneg
  have hhi_n : (n' : ℝ) * T ≤ ((N : ℝ) - 1) * T := mul_le_mul_of_nonneg_right hn'_hi hT.le
  have htop_eq : ((M : ℝ) - 1) * (T / (M : ℝ)) + T_a + ((N : ℝ) - 1) * T =
      ((M : ℝ) * (N : ℝ) - 1) * (T / (M : ℝ)) + T_a := by
    have h : ((M : ℝ) - 1) * (T / (M : ℝ)) + ((N : ℝ) - 1) * T =
        ((M : ℝ) * (N : ℝ) - 1) * (T / (M : ℝ)) := by field_simp [hM_pos.ne']; ring
    linarith
  have hs_mem : s ∈ Set.Icc (-(((M : ℝ) - 1) * (T / (M : ℝ))))
      (((M : ℝ) * (N : ℝ) - 1) * (T / (M : ℝ)) + T_a) :=
    ⟨by linarith [hs.1], by linarith [hs.2, hn'_nonneg, hhi_n, htop_eq]⟩
  have hsn_mem : s + ((n' : ℤ) : ℝ) * T ∈ Set.Icc (-(((M : ℝ) - 1) * (T / (M : ℝ))))
      (((M : ℝ) * (N : ℝ) - 1) * (T / (M : ℝ)) + T_a) := by
    simp only [Int.cast_natCast]
    exact ⟨by linarith [hs.1, hn'_nonneg], by linarith [hs.2, hhi_n, htop_eq]⟩
  simpa using cyclicDdop_periodic_on_Icc hM hT hD hsupp (n' : ℤ) hs_mem hsn_mem

/-! ### General DDOP Cross-Ambiguity Evaluation and Local Biorthogonality -/

/-- Root-of-unity sum factorization of $\mathcal{A}_{u_c, u}(m\frac{T}{M}, n\frac{1}{NT})$ into
$(\sum_{\dot{n}=0}^{N-1} e^{-j 2\pi n \dot{n}/N})$ times the single-sub-pulse integral against
$u_c$, valid for all $|m| \le M - 1$ and all $n \in \mathbb{Z}$. -/
theorem crossAmbiguity_cyclicDdop_ddop_factorization {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ)) {m : ℤ} (hm : |m| ≤ (M : ℤ) - 1) (n : ℤ) :
    crossAmbiguity (cyclicDdop a T N D) (ddop a T N)
      ((m : ℝ) * (T / (M : ℝ))) ((n : ℝ) * (1 / ((N : ℝ) * T))) =
      (∑ n' ∈ Finset.range N,
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) * (n' : ℝ) / (N : ℝ))) *
        ∫ s : ℝ, cyclicDdop a T N D s *
          starRingEnd ℂ (a (s - (m : ℝ) * (T / (M : ℝ)))) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ((n : ℝ) * (1 / ((N : ℝ) * T))) * (s - (m : ℝ) * (T / (M : ℝ)))) := by
  set τ : ℝ := (m : ℝ) * (T / (M : ℝ))
  set ν : ℝ := (n : ℝ) * (1 / ((N : ℝ) * T))
  have huc_lp := memLp_cyclicDdop ha_lp T N D
  rw [crossAmbiguity_def]
  have hexpand : (fun t : ℝ ↦ cyclicDdop a T N D t * starRingEnd ℂ (ddop a T N (t - τ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) =
      fun t : ℝ ↦ ∑ n' ∈ Finset.range N,
        cyclicDdop a T N D t * starRingEnd ℂ (a (t - (τ + (n' : ℝ) * T))) *
          Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ))) := by
    ext t
    rw [ddop_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n' _ ↦ by rw [sub_sub]
  rw [hexpand, integral_finset_sum_c (Finset.range N) fun n' _ ↦
    integrable_mul_conj_shift_exp huc_lp ha_lp (τ + (n' : ℝ) * T) τ ν, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n' hn' ↦ ?_
  rw [← MeasureTheory.integral_add_right_eq_self _ ((n' : ℝ) * T),
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  have hsub : s + (n' : ℝ) * T - (τ + (n' : ℝ) * T) = s - τ := by ring
  rw [hsub]
  by_cases hs : s - τ ∈ Set.Icc 0 T_a
  · have hs_shift : s ∈ Set.Icc ((m : ℝ) * (T / (M : ℝ))) ((m : ℝ) * (T / (M : ℝ)) + T_a) :=
      ⟨by dsimp [τ] at hs; linarith [hs.1], by dsimp [τ] at hs; linarith [hs.2]⟩
    rw [cyclicDdop_add_nat_mul_period hM hT hD hsupp hm hs_shift hn']
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) *
          (((s + (n' : ℝ) * T : ℝ) : ℂ) - (τ : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) * (n' : ℝ) / (N : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((s : ℂ) - (τ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1
      by_cases hN0 : N = 0
      · subst hN0; simp [ν]
      · have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
        have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
        dsimp [ν]; push_cast; field_simp [hNc, hTc]; ring
    have hντ : Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((s : ℂ) - (τ : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I *
          (((n : ℝ) : ℂ) * (1 / (((N : ℝ) : ℂ) * (T : ℂ)))) *
          ((s : ℂ) - ((m : ℝ) : ℂ) * ((T : ℂ) / ((M : ℝ) : ℂ)))) := by
      dsimp [τ, ν]; congr 1; push_cast; ring
    rw [hexp, hντ]; ring
  · rw [hsupp (s - τ) hs, map_zero, mul_zero, zero_mul, mul_zero, zero_mul, mul_zero]

/-- Cross-ambiguity evaluation for the cyclically extended DDOP: if $a \in L^2(\mathbb{R})$ is an
SRN pulse for interval $T / M$ with energy $1 / N$ supported on $[0, T_a]$ and $T_a \le DT$, then
$\mathcal{A}_{u_c, u}(m\frac{T}{M}, n\frac{1}{NT}) = \delta(m)\delta(n)$ for all
$|m| \le M - 1$ and $|n| \le N - 1$. -/
theorem crossAmbiguity_cyclicDdop_ddop {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ)))
    {m n : ℤ} (hm : |m| ≤ (M : ℤ) - 1) (hn : |n| ≤ (N : ℤ) - 1) :
    crossAmbiguity (cyclicDdop a T N D) (ddop a T N)
      ((m : ℝ) * (T / (M : ℝ))) ((n : ℝ) * (1 / ((N : ℝ) * T))) =
      kroneckerDelta m * kroneckerDelta n := by
  rw [crossAmbiguity_cyclicDdop_ddop_factorization hM hT hD hsupp ha_lp hm n,
    sum_range_exp_neg_two_pi_div hN hn]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [kroneckerDelta_zero, mul_one, Int.cast_zero, zero_mul, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero]
    set S : Finset ℤ := Finset.Icc (-(D : ℤ)) ((N : ℤ) - 1 + (D : ℤ))
    have hexpand : (fun s : ℝ ↦ cyclicDdop a T N D s *
        starRingEnd ℂ (a (s - (m : ℝ) * (T / (M : ℝ))))) =
        fun s : ℝ ↦ ∑ k ∈ S, a (s - (k : ℝ) * T) *
          starRingEnd ℂ (a (s - (m : ℝ) * (T / (M : ℝ)))) :=
      funext fun s ↦ by rw [cyclicDdop_apply, Finset.sum_mul]
    rw [hexpand, integral_finset_sum_c S fun k _ ↦
      integrable_mul_conj_of_memLp (memLp_sub_right ha_lp ((k : ℝ) * T))
        (memLp_sub_right ha_lp ((m : ℝ) * (T / (M : ℝ))))]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ k ∈ S,
        (∫ s : ℝ, a (s - (k : ℝ) * T) *
          starRingEnd ℂ (a (s - (m : ℝ) * (T / (M : ℝ))))) =
          (1 / (N : ℂ)) * kroneckerDelta (m - k * (M : ℤ)) := by
      intro k _
      rw [← MeasureTheory.integral_add_right_eq_self _ ((k : ℝ) * T)]
      have hcongr : (fun s : ℝ ↦ a (s + (k : ℝ) * T - (k : ℝ) * T) *
          starRingEnd ℂ (a (s + (k : ℝ) * T - (m : ℝ) * (T / (M : ℝ))))) =
          fun s : ℝ ↦ a s *
            starRingEnd ℂ (a (s - (((m - k * (M : ℤ) : ℤ) : ℝ) * (T / (M : ℝ))))) := by
        ext s; rw [add_sub_cancel_right]; congr 3; push_cast; field_simp [hM_pos.ne']; ring
      rw [hcongr, ← l2Inner_def]
      exact (isSrnPulse_def _ _ _).mp ha (m - k * (M : ℤ))
    rw [Finset.sum_congr rfl hterm]
    have h0_mem : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (0 : ℤ) (fun k _ hk0 ↦ ?_) (fun hnot ↦ (hnot h0_mem).elim)]
    · simp only [zero_mul, sub_zero]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← mul_assoc, mul_one_div_cancel hNc, one_mul]
    · have hne : m - k * (M : ℤ) ≠ 0 := by
        intro heq
        have hm_eq : m = k * (M : ℤ) := sub_eq_zero.mp heq
        have habs : |m| = |k| * (M : ℤ) := by
          rw [hm_eq, abs_mul, abs_of_nonneg (Int.natCast_nonneg M)]
        have hge : (M : ℤ) ≤ |m| := by
          rw [habs]; exact le_mul_of_one_le_left (Int.natCast_nonneg M) (Int.one_le_abs hk0)
        omega
      rw [kroneckerDelta_of_ne hne, mul_zero]
  · rw [kroneckerDelta_of_ne hn0, mul_zero, zero_mul, mul_zero]

/-- Local biorthogonality on $\mathbb{Z}_M \times \mathbb{Z}_N$ between the cyclically extended
transmit pulse $\mathrm{cyclicDdop}\,a\,T\,N\,D$ and receive pulse $\mathrm{ddop}\,a\,T\,N$ for any
SRN sub-pulse $a \in L^2(\mathbb{R})$ of duration $T_a \le DT$. -/
theorem isLocallyBiorthogonal_cyclicDdop_ddop {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ))) :
    IsLocallyBiorthogonal (cyclicDdop a T N D) (ddop a T N)
      (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N :=
  (isLocallyBiorthogonal_iff_crossAmbiguity _ _ _ _ hM hN).mpr fun _ hm _ hn ↦
    crossAmbiguity_cyclicDdop_ddop hM hN hT hD hsupp ha_lp ha hm hn

/-- Local biorthogonality of $(\mathrm{cyclicDdop}\,a\,T\,N\,\lceil T_a / T \rceil_+,
\mathrm{ddop}\,a\,T\,N)$ on $\mathbb{Z}_M \times \mathbb{Z}_N$ with the canonical ceiling extension
parameter $D = \lceil T_a / T \rceil_+$. -/
theorem isLocallyBiorthogonal_cyclicDdop_ddop_ceil {a : ℝ → ℂ} {T T_a : ℝ} {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ))) :
    IsLocallyBiorthogonal (cyclicDdop a T N ⌈T_a / T⌉₊) (ddop a T N)
      (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N :=
  isLocallyBiorthogonal_cyclicDdop_ddop hM hN hT ((div_le_iff₀ hT).mp (Nat.le_ceil (T_a / T)))
    hsupp ha_lp ha

/-- Hilbert-space $L^2(\mathbb{R})$ Gabor-system biorthonormality on $\mathbb{Z}_M \times
\mathbb{Z}_N$ between `Gabor.gaborSystemLp` of $\mathrm{ddop}\,a\,T\,N$ and
$\mathrm{cyclicDdop}\,a\,T\,N\,D$. -/
theorem inner_gaborSystemLp_cyclicDdop_ddop {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ)))
    {m m' n n' : ℤ} (hm : m ∈ indexSet M) (hm' : m' ∈ indexSet M)
    (hn : n ∈ indexSet N) (hn' : n' ∈ indexSet N) :
    ⟪Gabor.gaborSystemLp ((memLp_ddop ha_lp T N).toLp (ddop a T N))
        (T / (M : ℝ)) (1 / ((N : ℝ) * T)) (m', n'),
      Gabor.gaborSystemLp ((memLp_cyclicDdop ha_lp T N D).toLp (cyclicDdop a T N D))
        (T / (M : ℝ)) (1 / ((N : ℝ) * T)) (m, n)⟫_ℂ =
      kroneckerDelta (m - m') * kroneckerDelta (n - n') := by
  have hbio := (isLocallyBiorthogonal_def _ _ _ _ _ _).mp
    (isLocallyBiorthogonal_cyclicDdop_ddop hM hN hT hD hsupp ha_lp ha) m hm m' hm' n hn n' hn'
  set T_res : ℝ := T / (M : ℝ)
  set F_res : ℝ := 1 / ((N : ℝ) * T)
  have huc_lp := memLp_cyclicDdop ha_lp T N D
  have hu_lp := memLp_ddop ha_lp T N
  rw [l2Inner_eq_inner_toLp (memLp_whShift huc_lp T_res F_res m n)
      (memLp_whShift hu_lp T_res F_res m' n'),
    toLp_whShift_eq_smul_gaborSystemLp huc_lp T_res F_res m n,
    toLp_whShift_eq_smul_gaborSystemLp hu_lp T_res F_res m' n',
    inner_smul_left, inner_smul_right, starRingEnd_apply] at hbio
  by_cases heq : (m, n) = (m', n')
  · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    have hphase :
        star (Complex.exp (-2 * Real.pi * Complex.I * ((m : ℝ) * T_res) * ((n : ℝ) * F_res))) *
          (Complex.exp (-2 * Real.pi * Complex.I * ((m : ℝ) * T_res) * ((n : ℝ) * F_res)) *
            ⟪Gabor.gaborSystemLp (hu_lp.toLp (ddop a T N)) T_res F_res (m, n),
              Gabor.gaborSystemLp (huc_lp.toLp (cyclicDdop a T N D)) T_res F_res (m, n)⟫_ℂ) =
          ⟪Gabor.gaborSystemLp (hu_lp.toLp (ddop a T N)) T_res F_res (m, n),
            Gabor.gaborSystemLp (huc_lp.toLp (cyclicDdop a T N D)) T_res F_res (m, n)⟫_ℂ := by
      rw [← mul_assoc, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have hzero : (starRingEnd ℂ)
            (-2 * Real.pi * Complex.I * ((m : ℝ) * T_res) * ((n : ℝ) * F_res)) +
          -2 * Real.pi * Complex.I * ((m : ℝ) * T_res) * ((n : ℝ) * F_res) = 0 := by
        simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hzero, Complex.exp_zero, one_mul]
    rwa [hphase] at hbio
  · have hne : m - m' ≠ 0 ∨ n - n' ≠ 0 := by
      by_contra hcon; push Not at hcon; exact heq (Prod.ext (by omega) (by omega))
    have hdelta : kroneckerDelta (m - m') * kroneckerDelta (n - n') = 0 := by
      rcases hne with hm0 | hn0
      · rw [kroneckerDelta_of_ne hm0, zero_mul]
      · rw [kroneckerDelta_of_ne hn0, mul_zero]
    rw [hdelta, mul_eq_zero, mul_eq_zero] at hbio
    have hnz1 : star (Complex.exp
        (-2 * Real.pi * Complex.I * ((m' : ℝ) * T_res) * ((n' : ℝ) * F_res))) ≠ 0 :=
      star_ne_zero.mpr (Complex.exp_ne_zero _)
    have hnz2 : Complex.exp
        (-2 * Real.pi * Complex.I * ((m : ℝ) * T_res) * ((n : ℝ) * F_res)) ≠ 0 :=
      Complex.exp_ne_zero _
    rw [hdelta]
    exact (hbio.resolve_left hnz1).resolve_left hnz2

private lemma isSrnPulse_sub_right {a : ℝ → ℂ} {T_res c : ℝ} {E : ℂ}
    (ha : IsSrnPulse a T_res E) : IsSrnPulse (fun t ↦ a (t - c)) T_res E := by
  rw [isSrnPulse_def]
  intro k
  rw [l2Inner_def]
  simp_rw [sub_right_comm _ ((k : ℝ) * T_res) c]
  rw [MeasureTheory.integral_sub_right_eq_self
    (fun u : ℝ ↦ a u * starRingEnd ℂ (a (u - (k : ℝ) * T_res))) c, ← l2Inner_def]
  exact (isSrnPulse_def _ _ _).mp ha k

private lemma crossAmbiguity_eq_exp_mul_sub_right (f g : ℝ → ℂ) (c τ ν : ℝ) :
    crossAmbiguity f g τ ν =
      Complex.exp (2 * Real.pi * Complex.I * ν * c) *
        crossAmbiguity (fun t ↦ f (t - c)) (fun t ↦ g (t - c)) τ ν := by
  rw [crossAmbiguity_def, crossAmbiguity_def, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_sub_right_eq_self _ c]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) *
        (((t - c : ℝ) : ℂ) - (τ : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (c : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsub : t - c - τ = t - τ - c := by ring
  rw [hsub, hexp]; ring

/-- Cross-ambiguity evaluation for an SRN sub-pulse $a \in L^2(\mathbb{R})$ with symmetric support
$[-T_a / 2, T_a / 2]$ and $T_a \le DT$. -/
theorem crossAmbiguity_cyclicDdop_ddop_of_symm_support {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc (-T_a / 2) (T_a / 2) → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ)))
    {m n : ℤ} (hm : |m| ≤ (M : ℤ) - 1) (hn : |n| ≤ (N : ℤ) - 1) :
    crossAmbiguity (cyclicDdop a T N D) (ddop a T N)
      ((m : ℝ) * (T / (M : ℝ))) ((n : ℝ) * (1 / ((N : ℝ) * T))) =
      kroneckerDelta m * kroneckerDelta n := by
  let a_c : ℝ → ℂ := fun t ↦ a (t - T_a / 2)
  have hsupp_c : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a_c t = 0 := fun t ht ↦
    hsupp (t - T_a / 2) fun hmem ↦ ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have huc : (fun t : ℝ ↦ cyclicDdop a T N D (t - T_a / 2)) = cyclicDdop a_c T N D := by
    ext t; rw [cyclicDdop_apply, cyclicDdop_apply]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg a (by ring)
  have hu : (fun t : ℝ ↦ ddop a T N (t - T_a / 2)) = ddop a_c T N := by
    ext t; rw [ddop_apply, ddop_apply]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg a (by ring)
  rw [crossAmbiguity_eq_exp_mul_sub_right _ _ (T_a / 2), huc, hu,
    crossAmbiguity_cyclicDdop_ddop hM hN hT hD hsupp_c (memLp_sub_right ha_lp (T_a / 2))
      (isSrnPulse_sub_right ha) hm hn]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [kroneckerDelta_of_ne hn0, mul_zero, mul_zero]

/-- Local biorthogonality of $(\mathrm{cyclicDdop}\,a\,T\,N\,D, \mathrm{ddop}\,a\,T\,N)$ for an SRN
sub-pulse $a \in L^2(\mathbb{R})$ with symmetric support $[-T_a / 2, T_a / 2]$ and
$T_a \le DT$. -/
theorem isLocallyBiorthogonal_cyclicDdop_ddop_of_symm_support {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hD : T_a ≤ (D : ℝ) * T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc (-T_a / 2) (T_a / 2) → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ))) :
    IsLocallyBiorthogonal (cyclicDdop a T N D) (ddop a T N)
      (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N :=
  (isLocallyBiorthogonal_iff_crossAmbiguity _ _ _ _ hM hN).mpr fun _ hm _ hn ↦
    crossAmbiguity_cyclicDdop_ddop_of_symm_support hM hN hT hD hsupp ha_lp ha hm hn

/-! ### Unextended DDOP Orthogonality ($D = 0$) and Extended-CP/CS Delay Periodicity -/

/-- Self-ambiguity evaluation of the unextended DDOP $\mathrm{ddop}\,a\,T\,N$ at any delay index $m$
satisfying $|m|\frac{T}{M} + T_a \le T$ and Doppler index $|n| \le N - 1$. -/
theorem crossAmbiguity_ddop_self_of_delay_add_le {a : ℝ → ℂ} {T T_a : ℝ} {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ)))
    {m n : ℤ} (hdelay : |(m : ℝ)| * (T / (M : ℝ)) + T_a ≤ T) (hn : |n| ≤ (N : ℤ) - 1) :
    crossAmbiguity (ddop a T N) (ddop a T N)
      ((m : ℝ) * (T / (M : ℝ))) ((n : ℝ) * (1 / ((N : ℝ) * T))) =
      kroneckerDelta m * kroneckerDelta n := by
  set τ : ℝ := (m : ℝ) * (T / (M : ℝ))
  set ν : ℝ := (n : ℝ) * (1 / ((N : ℝ) * T))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ_abs : |τ| + T_a ≤ T := by
    dsimp [τ]; rwa [abs_mul, abs_of_nonneg (div_pos hT hM_pos).le]
  have hu_lp := memLp_ddop ha_lp T N
  rw [crossAmbiguity_def]
  have hexp1 : (fun t : ℝ ↦ ddop a T N t * starRingEnd ℂ (ddop a T N (t - τ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) =
      fun t : ℝ ↦ ∑ n' ∈ Finset.range N,
        ddop a T N t * starRingEnd ℂ (a (t - (τ + (n' : ℝ) * T))) *
          Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ))) := by
    ext t
    rw [ddop_apply a T N (t - τ), map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n' _ ↦ by rw [sub_sub]
  rw [hexp1, integral_finset_sum_c (Finset.range N) fun n' _ ↦
    integrable_mul_conj_shift_exp hu_lp ha_lp (τ + (n' : ℝ) * T) τ ν]
  have hdiag : ∀ n' ∈ Finset.range N,
      (∫ t : ℝ, ddop a T N t * starRingEnd ℂ (a (t - (τ + (n' : ℝ) * T))) *
        Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) =
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) * (n' : ℝ) / (N : ℝ)) *
        ∫ s : ℝ, a s * starRingEnd ℂ (a (s - τ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((s : ℂ) - (τ : ℂ))) := by
    intro n' hn'
    have hexp2 : (fun t : ℝ ↦ ddop a T N t * starRingEnd ℂ (a (t - (τ + (n' : ℝ) * T))) *
        Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ)))) =
        fun t : ℝ ↦ ∑ k ∈ Finset.range N,
          a (t - (k : ℝ) * T) * starRingEnd ℂ (a (t - (τ + (n' : ℝ) * T))) *
            Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ))) :=
      funext fun t ↦ by rw [ddop_apply, Finset.sum_mul, Finset.sum_mul]
    rw [hexp2, integral_finset_sum_c (Finset.range N) fun k _ ↦
      integrable_mul_conj_shift_exp (memLp_sub_right ha_lp ((k : ℝ) * T)) ha_lp
        (τ + (n' : ℝ) * T) τ ν]
    rw [Finset.sum_eq_single n' (fun k _ hkn ↦ ?_) (fun hnot ↦ (hnot hn').elim)]
    · rw [← MeasureTheory.integral_add_right_eq_self _ ((n' : ℝ) * T),
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only
      have h1 : s + (n' : ℝ) * T - (n' : ℝ) * T = s := by ring
      have h2 : s + (n' : ℝ) * T - (τ + (n' : ℝ) * T) = s - τ := by ring
      rw [h1, h2]
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) *
            (((s + (n' : ℝ) * T : ℝ) : ℂ) - (τ : ℂ))) =
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) * (n' : ℝ) / (N : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((s : ℂ) - (τ : ℂ))) := by
        rw [← Complex.exp_add]; congr 1
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
        dsimp [ν]; push_cast; field_simp [hNc, hTc]; ring
      rw [hexp]; ring
    · have hsingleton : ∃ c : ℝ, ∀ t : ℝ, t ≠ c →
          a (t - (k : ℝ) * T) * starRingEnd ℂ (a (t - (τ + (n' : ℝ) * T))) *
            Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ))) = 0 := by
        rcases lt_or_gt_of_ne hkn with hlt | hgt
        · refine ⟨(k : ℝ) * T + T_a, fun t htc ↦ ?_⟩
          by_cases hk_mem : t - (k : ℝ) * T ∈ Set.Icc 0 T_a
          · have hn'_not : t - (τ + (n' : ℝ) * T) ∉ Set.Icc 0 T_a := fun hn'_mem ↦ htc <| by
              have hk1 : (k : ℝ) + 1 ≤ (n' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              linarith [hk_mem.2, hn'_mem.1, mul_le_mul_of_nonneg_right hk1 hT.le,
                neg_abs_le τ, hτ_abs]
            rw [hsupp _ hn'_not, map_zero, mul_zero, zero_mul]
          · rw [hsupp _ hk_mem, zero_mul, zero_mul]
        · refine ⟨(k : ℝ) * T, fun t htc ↦ ?_⟩
          by_cases hk_mem : t - (k : ℝ) * T ∈ Set.Icc 0 T_a
          · have hn'_not : t - (τ + (n' : ℝ) * T) ∉ Set.Icc 0 T_a := fun hn'_mem ↦ htc <| by
              have hn1 : (n' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              linarith [hk_mem.1, hn'_mem.2, mul_le_mul_of_nonneg_right hn1 hT.le,
                le_abs_self τ, hτ_abs]
            rw [hsupp _ hn'_not, map_zero, mul_zero, zero_mul]
          · rw [hsupp _ hk_mem, zero_mul, zero_mul]
      rcases hsingleton with ⟨c, hc⟩
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton c)
      by_contra hne_c
      exact ht (hc t hne_c)
  rw [Finset.sum_congr rfl hdiag, ← Finset.sum_mul, sum_range_exp_neg_two_pi_div hN hn]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [kroneckerDelta_zero, mul_one, Int.cast_zero, zero_mul, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, ν]
    rw [← l2Inner_def, (isSrnPulse_def _ _ _).mp ha m]
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_assoc, mul_one_div_cancel hNc, one_mul]
  · rw [kroneckerDelta_of_ne hn0, mul_zero, zero_mul, mul_zero]

/-- When the sub-pulse duration satisfies $T_a \le \frac{T}{M}$, the unextended DDOP
$\mathrm{ddop}\,a\,T\,N$ satisfies $\mathcal{A}_{u, u}(m\frac{T}{M}, n\frac{1}{NT}) =
\delta(m)\delta(n)$ for all $|m| \le M - 1$ and $|n| \le N - 1$. -/
theorem crossAmbiguity_ddop_self_of_le_div {a : ℝ → ℂ} {T T_a : ℝ} {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hTa : T_a ≤ T / (M : ℝ))
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ)))
    {m n : ℤ} (hm : |m| ≤ (M : ℤ) - 1) (hn : |n| ≤ (N : ℤ) - 1) :
    crossAmbiguity (ddop a T N) (ddop a T N)
      ((m : ℝ) * (T / (M : ℝ))) ((n : ℝ) * (1 / ((N : ℝ) * T))) =
      kroneckerDelta m * kroneckerDelta n := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_real : |(m : ℝ)| ≤ (M : ℝ) - 1 := by rw [← Int.cast_abs]; exact_mod_cast hm
  have hmul : |(m : ℝ)| * (T / (M : ℝ)) ≤ ((M : ℝ) - 1) * (T / (M : ℝ)) :=
    mul_le_mul_of_nonneg_right hm_real (div_pos hT hM_pos).le
  have hsum : ((M : ℝ) - 1) * (T / (M : ℝ)) + T / (M : ℝ) = T := by field_simp [hM_pos.ne']; ring
  exact crossAmbiguity_ddop_self_of_delay_add_le hM hN hT hsupp ha_lp ha
    (by linarith [hmul, hTa, hsum]) hn

/-- When $T_a \le \frac{T}{M}$, the unextended DDOP $\mathrm{ddop}\,a\,T\,N$ is locally orthogonal
on $\mathbb{Z}_M \times \mathbb{Z}_N$ with resolutions $\mathcal{T} = \frac{T}{M}$ and
$\mathcal{F} = \frac{1}{NT}$. -/
theorem isLocallyOrthogonal_ddop_of_le_div {a : ℝ → ℂ} {T T_a : ℝ} {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hTa : T_a ≤ T / (M : ℝ))
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ))) :
    IsLocallyOrthogonal (ddop a T N) (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N :=
  (isLocallyOrthogonal_iff_crossAmbiguity _ _ _ hM hN).mpr fun _ hm _ hn ↦
    crossAmbiguity_ddop_self_of_le_div hM hN hT hTa hsupp ha_lp ha hm hn

/-- When $a \in L^2(\mathbb{R})$ has symmetric support $[-T_a / 2, T_a / 2]$ with
$T_a \le \frac{T}{M}$, the unextended DDOP $\mathrm{ddop}\,a\,T\,N$ satisfies
$\mathcal{A}_{u, u}(m\frac{T}{M}, n\frac{1}{NT}) = \delta(m)\delta(n)$ for all
$|m| \le M - 1$ and $|n| \le N - 1$ (Eq. (8) under the Section I symmetric-support convention). -/
theorem crossAmbiguity_ddop_self_of_le_div_symm_support {a : ℝ → ℂ} {T T_a : ℝ} {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hTa : T_a ≤ T / (M : ℝ))
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc (-T_a / 2) (T_a / 2) → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ)))
    {m n : ℤ} (hm : |m| ≤ (M : ℤ) - 1) (hn : |n| ≤ (N : ℤ) - 1) :
    crossAmbiguity (ddop a T N) (ddop a T N)
      ((m : ℝ) * (T / (M : ℝ))) ((n : ℝ) * (1 / ((N : ℝ) * T))) =
      kroneckerDelta m * kroneckerDelta n := by
  let a_c : ℝ → ℂ := fun t ↦ a (t - T_a / 2)
  have hsupp_c : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a_c t = 0 := fun t ht ↦
    hsupp (t - T_a / 2) fun hmem ↦ ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hu : (fun t : ℝ ↦ ddop a T N (t - T_a / 2)) = ddop a_c T N := by
    ext t; rw [ddop_apply, ddop_apply]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg a (by ring)
  rw [crossAmbiguity_eq_exp_mul_sub_right _ _ (T_a / 2), hu,
    crossAmbiguity_ddop_self_of_le_div hM hN hT hTa hsupp_c (memLp_sub_right ha_lp (T_a / 2))
      (isSrnPulse_sub_right ha) hm hn]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [kroneckerDelta_of_ne hn0, mul_zero, mul_zero]

/-- When $a \in L^2(\mathbb{R})$ has symmetric support $[-T_a / 2, T_a / 2]$ with
$T_a \le \frac{T}{M}$, the unextended DDOP $\mathrm{ddop}\,a\,T\,N$ is locally orthogonal on
$\mathbb{Z}_M \times \mathbb{Z}_N$ with resolutions $\mathcal{T} = \frac{T}{M}$ and
$\mathcal{F} = \frac{1}{NT}$. -/
theorem isLocallyOrthogonal_ddop_of_le_div_symm_support {a : ℝ → ℂ} {T T_a : ℝ} {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T) (hTa : T_a ≤ T / (M : ℝ))
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc (-T_a / 2) (T_a / 2) → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ))) :
    IsLocallyOrthogonal (ddop a T N) (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N :=
  (isLocallyOrthogonal_iff_crossAmbiguity _ _ _ hM hN).mpr fun _ hm _ hn ↦
    crossAmbiguity_ddop_self_of_le_div_symm_support hM hN hT hTa hsupp ha_lp ha hm hn

/-- Delay-period-$T$ repetition of $\mathcal{A}_{u_c, u}$ under extended CP and CS: if
$T_a + |r|T \le DT$ for $r \in \mathbb{Z}$, then shifting the delay index $m$ ($|m| \le M - 1$) by
$rM$ (a delay shift by $rT$) leaves $\mathcal{A}_{u_c, u}((m + rM)\frac{T}{M}, \nu)$ unchanged at
every Doppler frequency $\nu \in \mathbb{R}$. -/
theorem crossAmbiguity_cyclicDdop_ddop_periodic_delay {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    {r m : ℤ} (hD : T_a + (|r| : ℝ) * T ≤ (D : ℝ) * T) (hm : |m| ≤ (M : ℤ) - 1) (ν : ℝ) :
    crossAmbiguity (cyclicDdop a T N D) (ddop a T N)
      (((m + r * (M : ℤ) : ℤ) : ℝ) * (T / (M : ℝ))) ν =
      crossAmbiguity (cyclicDdop a T N D) (ddop a T N) ((m : ℝ) * (T / (M : ℝ))) ν := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTM_pos : 0 < T / (M : ℝ) := div_pos hT hM_pos
  have hshift_delay : ((m + r * (M : ℤ) : ℤ) : ℝ) * (T / (M : ℝ)) =
      (m : ℝ) * (T / (M : ℝ)) + (r : ℝ) * T := by push_cast; field_simp [hM_pos.ne']
  rw [hshift_delay, crossAmbiguity_def, crossAmbiguity_def,
    ← MeasureTheory.integral_add_right_eq_self _ ((r : ℝ) * T)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hsub : t + (r : ℝ) * T - ((m : ℝ) * (T / (M : ℝ)) + (r : ℝ) * T) =
      t - (m : ℝ) * (T / (M : ℝ)) := by ring
  simp only [← Complex.ofReal_sub, hsub]
  by_cases ht_supp : t - (m : ℝ) * (T / (M : ℝ)) ∈ Set.Icc 0 (((N : ℝ) - 1) * T + T_a)
  · rw [abs_le] at hm
    have hm_lo : -((M : ℝ) - 1) ≤ (m : ℝ) := by exact_mod_cast hm.1
    have hm_hi : (m : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast hm.2
    have hlo_m : -(((M : ℝ) - 1) * (T / (M : ℝ))) ≤ (m : ℝ) * (T / (M : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_right hm_lo hTM_pos.le]
    have hhi_m : (m : ℝ) * (T / (M : ℝ)) ≤ ((M : ℝ) - 1) * (T / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hm_hi hTM_pos.le
    have hlo_eq : -(((M : ℝ) - 1) * (T / (M : ℝ))) = -T + T / (M : ℝ) := by
      field_simp [hM_pos.ne']; ring
    have hhi_eq : ((M : ℝ) - 1) * (T / (M : ℝ)) + (((N : ℝ) - 1) * T + T_a) =
        (N : ℝ) * T - T / (M : ℝ) + T_a := by
      have h : ((M : ℝ) - 1) * (T / (M : ℝ)) + ((N : ℝ) - 1) * T =
          (N : ℝ) * T - T / (M : ℝ) := by field_simp [hM_pos.ne']; ring
      linarith
    have hr_abs_nonneg : 0 ≤ (|r| : ℝ) * T :=
      mul_nonneg (by exact_mod_cast abs_nonneg r) hT.le
    have hr_le : (r : ℝ) * T ≤ (|r| : ℝ) * T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_abs_self r) hT.le
    have hr_ge : -((|r| : ℝ) * T) ≤ (r : ℝ) * T := by
      have h : -(|r| : ℝ) ≤ (r : ℝ) := by exact_mod_cast neg_abs_le r
      linarith [mul_le_mul_of_nonneg_right h hT.le]
    have ht_win : t ∈ Set.Ioo (T_a - ((D : ℝ) + 1) * T) (((N : ℝ) + (D : ℝ)) * T) :=
      ⟨by linarith [ht_supp.1, hlo_m, hlo_eq, hTM_pos, hr_abs_nonneg, hD],
       by linarith [ht_supp.2, hhi_m, hhi_eq, hTM_pos, hr_abs_nonneg, hD]⟩
    have htr_win : t + (r : ℝ) * T ∈
        Set.Ioo (T_a - ((D : ℝ) + 1) * T) (((N : ℝ) + (D : ℝ)) * T) :=
      ⟨by linarith [ht_supp.1, hlo_m, hlo_eq, hTM_pos, hr_ge, hD],
       by linarith [ht_supp.2, hhi_m, hhi_eq, hTM_pos, hr_le, hD]⟩
    rw [cyclicDdop_shift_int_of_mem_Ioo hT hsupp r ht_win htr_win]
  · rw [ddop_eq_zero_of_not_mem_Icc hN hT.le hsupp ht_supp, map_zero, mul_zero, zero_mul,
      mul_zero, zero_mul]

/-- Under extended CP and CS ($T_a + |r|T \le DT$), shifting $m$ by $rM$ reproduces the exact
Kronecker-delta cross-ambiguity value $\delta(m)\delta(n)$ for all $|m| \le M - 1$ and
$|n| \le N - 1$. -/
theorem crossAmbiguity_cyclicDdop_ddop_shift_period {a : ℝ → ℂ} {T T_a : ℝ} {M N D : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 0 < T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ)))
    {r m n : ℤ} (hD : T_a + (|r| : ℝ) * T ≤ (D : ℝ) * T)
    (hm : |m| ≤ (M : ℤ) - 1) (hn : |n| ≤ (N : ℤ) - 1) :
    crossAmbiguity (cyclicDdop a T N D) (ddop a T N)
      (((m + r * (M : ℤ) : ℤ) : ℝ) * (T / (M : ℝ))) ((n : ℝ) * (1 / ((N : ℝ) * T))) =
      kroneckerDelta m * kroneckerDelta n := by
  have hr_nonneg : 0 ≤ (|r| : ℝ) * T := mul_nonneg (by exact_mod_cast abs_nonneg r) hT.le
  rw [crossAmbiguity_cyclicDdop_ddop_periodic_delay hM hN hT hsupp hD hm]
  exact crossAmbiguity_cyclicDdop_ddop hM hN hT (by linarith) hsupp ha_lp ha hm hn

/-! ### Concrete Overlapping-Sub-Pulse SRN Witness for $D = 2$ ($T_a > T$) -/

private def eighthChip (k : ℤ) (t : ℝ) : ℂ :=
  (Set.Ico ((k : ℝ) / 8) (((k : ℝ) + 1) / 8)).indicator (fun _ ↦ (1 : ℂ)) t

private lemma memLp_eighthChip (k : ℤ) : MemLp (eighthChip k) 2 (volume : Measure ℝ) :=
  memLp_indicator_const (μ := (volume : Measure ℝ)) 2 measurableSet_Ico.nullMeasurableSet (1 : ℂ)
    (Or.inr measure_Ico_lt_top.ne)

private lemma eighthChip_shift (k m : ℤ) (t : ℝ) :
    eighthChip k (t - (m : ℝ) * (1 / 4)) = eighthChip (k + 2 * m) t := by
  dsimp [eighthChip]
  by_cases ht : t ∈ Set.Ico (((k + 2 * m : ℤ) : ℝ) / 8) ((((k + 2 * m : ℤ) : ℝ) + 1) / 8)
  · have ht' : t - (m : ℝ) * (1 / 4) ∈ Set.Ico ((k : ℝ) / 8) (((k : ℝ) + 1) / 8) := by
      rcases ht with ⟨h1, h2⟩
      exact ⟨by push_cast at h1; linarith, by push_cast at h2; linarith⟩
    rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht]
  · have ht' : t - (m : ℝ) * (1 / 4) ∉ Set.Ico ((k : ℝ) / 8) (((k : ℝ) + 1) / 8) := fun h ↦
      ht ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩
    rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]

private lemma l2Inner_eighthChip (j k : ℤ) :
    l2Inner (eighthChip j) (eighthChip k) = if j = k then (1 / 8 : ℂ) else 0 := by
  rw [l2Inner_def]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hfun : (fun t : ℝ ↦ eighthChip j t * starRingEnd ℂ (eighthChip j t)) =
        (Set.Ico ((j : ℝ) / 8) (((j : ℝ) + 1) / 8)).indicator fun _ ↦ (1 : ℂ) := by
      ext t; dsimp [eighthChip]
      by_cases ht : t ∈ Set.Ico ((j : ℝ) / 8) (((j : ℝ) + 1) / 8)
      · rw [Set.indicator_of_mem ht]; simp
      · rw [Set.indicator_of_notMem ht]; simp
    rw [hfun, MeasureTheory.integral_indicator measurableSet_Ico,
      MeasureTheory.setIntegral_const, Real.volume_real_Ico_of_le (by linarith),
      Complex.real_smul, mul_one]
    push_cast; ring
  · simp only [hjk, ↓reduceIte]
    have hfun : (fun t : ℝ ↦ eighthChip j t * starRingEnd ℂ (eighthChip k t)) =
        fun _ ↦ (0 : ℂ) := by
      ext t; dsimp [eighthChip]
      by_cases ht : t ∈ Set.Ico ((j : ℝ) / 8) (((j : ℝ) + 1) / 8)
      · have htk : t ∉ Set.Ico ((k : ℝ) / 8) (((k : ℝ) + 1) / 8) := fun hk ↦ by
          rcases (by omega : j + 1 ≤ k ∨ k + 1 ≤ j) with h1 | h2
          · have hr : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
            linarith [ht.2, hk.1]
          · have hr : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h2
            linarith [hk.2, ht.1]
        rw [Set.indicator_of_notMem htk, map_zero, mul_zero]
      · rw [Set.indicator_of_notMem ht, zero_mul]
    rw [hfun, MeasureTheory.integral_zero]

/-- Explicit two-burst piecewise-constant SRN sub-pulse supported on $[0, 3/2]$ for symbol interval
$\mathcal{T} = 1/4$ and pulse energy $1/N = 1/2$ ($M = 4, N = 2, T = 1$), having duration
$T_a = 3/2 > T = 1$ and cyclic extension parameter $D = \lceil T_a / T \rceil = 2$. -/
def twoBurstSrnPulse (t : ℝ) : ℂ :=
  (Set.Ico (0 : ℝ) (1 / 4)).indicator (fun _ ↦ (1 : ℂ)) t +
    (Set.Ico (5 / 4 : ℝ) (11 / 8)).indicator (fun _ ↦ (1 : ℂ)) t -
    (Set.Ico (11 / 8 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℂ)) t

theorem twoBurstSrnPulse_def :
    twoBurstSrnPulse = fun t : ℝ ↦
      (Set.Ico (0 : ℝ) (1 / 4)).indicator (fun _ ↦ (1 : ℂ)) t +
        (Set.Ico (5 / 4 : ℝ) (11 / 8)).indicator (fun _ ↦ (1 : ℂ)) t -
        (Set.Ico (11 / 8 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℂ)) t := by rfl

@[simp]
theorem twoBurstSrnPulse_apply (t : ℝ) :
    twoBurstSrnPulse t =
      (Set.Ico (0 : ℝ) (1 / 4)).indicator (fun _ ↦ (1 : ℂ)) t +
        (Set.Ico (5 / 4 : ℝ) (11 / 8)).indicator (fun _ ↦ (1 : ℂ)) t -
        (Set.Ico (11 / 8 : ℝ) (3 / 2)).indicator (fun _ ↦ (1 : ℂ)) t := by rfl

private lemma twoBurstSrnPulse_eq_chips (t : ℝ) :
    twoBurstSrnPulse t =
      ∑ i : Fin 4, (![1, 1, 1, -1] i : ℂ) * eighthChip (![0, 1, 10, 11] i) t := by
  rw [twoBurstSrnPulse_apply, Fin.sum_univ_four]
  dsimp [eighthChip]
  have h01 : (Set.Ico (0 : ℝ) (1 / 4)).indicator (fun _ ↦ (1 : ℂ)) t =
      (Set.Ico (0 : ℝ) (1 / 8)).indicator (fun _ ↦ (1 : ℂ)) t +
        (Set.Ico (1 / 8 : ℝ) (1 / 4)).indicator (fun _ ↦ (1 : ℂ)) t := by
    by_cases h0 : t ∈ Set.Ico (0 : ℝ) (1 / 8)
    · have h04 : t ∈ Set.Ico (0 : ℝ) (1 / 4) := ⟨h0.1, by linarith [h0.2]⟩
      rw [Set.indicator_of_mem h04, Set.indicator_of_mem h0,
        Set.indicator_of_notMem fun h : t ∈ Set.Ico (1 / 8 : ℝ) (1 / 4) ↦ by linarith [h0.2, h.1]]
      ring
    · by_cases h1 : t ∈ Set.Ico (1 / 8 : ℝ) (1 / 4)
      · have h04 : t ∈ Set.Ico (0 : ℝ) (1 / 4) := ⟨by linarith [h1.1], h1.2⟩
        rw [Set.indicator_of_mem h04, Set.indicator_of_notMem h0, Set.indicator_of_mem h1]; ring
      · have hnot : t ∉ Set.Ico (0 : ℝ) (1 / 4) := fun h ↦ by
          by_cases hm : t < 1 / 8
          · exact h0 ⟨h.1, hm⟩
          · exact h1 ⟨by linarith, h.2⟩
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]
        ring
  rw [h01]; norm_num; ring

/-- `twoBurstSrnPulse` is supported in $[0, 3/2]$. -/
theorem twoBurstSrnPulse_eq_zero_of_not_mem_Icc {t : ℝ}
    (ht : t ∉ Set.Icc (0 : ℝ) (3 / 2)) :
    twoBurstSrnPulse t = 0 := by
  rw [twoBurstSrnPulse_apply,
    Set.indicator_of_notMem (fun h : t ∈ Set.Ico (0 : ℝ) (1 / 4) ↦ ht ⟨h.1, by linarith [h.2]⟩),
    Set.indicator_of_notMem (fun h : t ∈ Set.Ico (5 / 4 : ℝ) (11 / 8) ↦
      ht ⟨by linarith [h.1], by linarith [h.2]⟩),
    Set.indicator_of_notMem (fun h : t ∈ Set.Ico (11 / 8 : ℝ) (3 / 2) ↦
      ht ⟨by linarith [h.1], h.2.le⟩)]
  ring

/-- `twoBurstSrnPulse` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_twoBurstSrnPulse : MemLp twoBurstSrnPulse 2 (volume : Measure ℝ) := by
  have heq : twoBurstSrnPulse = fun t ↦
      ∑ i : Fin 4, (![1, 1, 1, -1] i : ℂ) * eighthChip (![0, 1, 10, 11] i) t :=
    funext twoBurstSrnPulse_eq_chips
  rw [heq]
  exact memLp_finset_sum_two Finset.univ fun i _ ↦
    (memLp_eighthChip (![0, 1, 10, 11] i)).const_mul _

/-- `twoBurstSrnPulse` is an exact SRN pulse for symbol interval $\mathcal{T} = 1/4$ with pulse
energy $1 / 2$. -/
theorem isSrnPulse_twoBurstSrnPulse : IsSrnPulse twoBurstSrnPulse (1 / 4) (1 / 2) := by
  rw [isSrnPulse_def]
  intro m
  let idx : Fin 4 → ℤ := ![0, 1, 10, 11]
  let wt : Fin 4 → ℂ := ![1, 1, 1, -1]
  rw [l2Inner_def]
  have hexp : (fun t : ℝ ↦ twoBurstSrnPulse t *
      starRingEnd ℂ (twoBurstSrnPulse (t - (m : ℝ) * (1 / 4)))) =
      fun t : ℝ ↦ ∑ i : Fin 4, ∑ j : Fin 4,
        (wt i * starRingEnd ℂ (wt j)) * (eighthChip (idx i) t *
          starRingEnd ℂ (eighthChip (idx j + 2 * m) t)) := by
    ext t
    rw [twoBurstSrnPulse_eq_chips t, twoBurstSrnPulse_eq_chips (t - (m : ℝ) * (1 / 4)),
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eighthChip_shift, map_mul]; dsimp [idx, wt]; ring
  have hint_pair : ∀ (i j : Fin 4), Integrable (fun t : ℝ ↦
      (wt i * starRingEnd ℂ (wt j)) * (eighthChip (idx i) t *
        starRingEnd ℂ (eighthChip (idx j + 2 * m) t))) volume := fun i j ↦
    (integrable_mul_conj_of_memLp (memLp_eighthChip (idx i))
      (memLp_eighthChip (idx j + 2 * m))).const_mul _
  rw [hexp, integral_finset_sum_c Finset.univ fun i _ ↦
    integrable_finset_sum_c Finset.univ fun j _ ↦ hint_pair i j]
  have hinner : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      (∫ t : ℝ, ∑ j : Fin 4, (wt i * starRingEnd ℂ (wt j)) *
        (eighthChip (idx i) t * starRingEnd ℂ (eighthChip (idx j + 2 * m) t))) =
      ∑ j : Fin 4, (wt i * starRingEnd ℂ (wt j)) *
        (if idx i = idx j + 2 * m then (1 / 8 : ℂ) else 0) := by
    intro i _
    rw [integral_finset_sum_c Finset.univ fun j _ ↦ hint_pair i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, ← l2Inner_def, l2Inner_eighthChip]
  rw [Finset.sum_congr rfl hinner]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [kroneckerDelta_zero, mul_one, Fin.sum_univ_four, idx, wt]
    norm_num
  · rw [kroneckerDelta_of_ne hm0, mul_zero]
    by_cases hm5 : m = 5
    · subst hm5; simp only [Fin.sum_univ_four, idx, wt]; norm_num
    · by_cases hmn5 : m = -5
      · subst hmn5; simp only [Fin.sum_univ_four, idx, wt]; norm_num
      · have hne : ∀ i j : Fin 4, idx i ≠ idx j + 2 * m := by
          intro i j; fin_cases i <;> fin_cases j <;> dsimp [idx] <;> omega
        simp [hne]

/-- Concrete intended-domain witness in the $D = 2$ overlapping-sub-pulse regime ($M = 4, N = 2,
T = 1, T_a = 3/2 > T, D = 2$): `cyclicDdop twoBurstSrnPulse 1 2 2` and `ddop twoBurstSrnPulse 1 2`
are locally biorthogonal on $\mathbb{Z}_4 \times \mathbb{Z}_2$ at delay resolution $1 / 4$ and
Doppler resolution $1 / 2$. -/
theorem isLocallyBiorthogonal_twoBurstSrnPulse :
    IsLocallyBiorthogonal (cyclicDdop twoBurstSrnPulse 1 2 2) (ddop twoBurstSrnPulse 1 2)
      (1 / 4) (1 / 2) 4 2 := by
  have hT_res : (1 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num
  have hF_res : (1 : ℝ) / (((2 : ℕ) : ℝ) * 1) = 1 / 2 := by norm_num
  have hE : (1 : ℂ) / ((2 : ℕ) : ℂ) = 1 / 2 := by norm_num
  rw [← hT_res, ← hF_res]
  refine isLocallyBiorthogonal_cyclicDdop_ddop (T_a := 3 / 2) (by omega) (by omega) (by norm_num)
    (by norm_num) (fun _ ht ↦ twoBurstSrnPulse_eq_zero_of_not_mem_Icc ht) memLp_twoBurstSrnPulse ?_
  rw [hT_res, hE]
  exact isSrnPulse_twoBurstSrnPulse

/-- Inside the periodicity window $[-3/4, 15/4]$, the $D = 2$ cyclic prefix term ($k = -2$) of
`twoBurstSrnPulse` is genuinely nonzero, distinguishing $D = 2$ from $D = 1$ at $t = -5/8$. -/
theorem cyclicDdop_twoBurstSrnPulse_ne_one_ext :
    cyclicDdop twoBurstSrnPulse 1 2 2 (-5 / 8) ≠ cyclicDdop twoBurstSrnPulse 1 2 1 (-5 / 8) := by
  rw [cyclicDdop_apply, cyclicDdop_apply]
  have hset : Finset.Icc (-((2 : ℕ) : ℤ)) (((2 : ℕ) : ℤ) - 1 + ((2 : ℕ) : ℤ)) =
      insert (-2 : ℤ) (insert (3 : ℤ)
        (Finset.Icc (-((1 : ℕ) : ℤ)) (((2 : ℕ) : ℤ) - 1 + ((1 : ℕ) : ℤ)))) := by decide
  have hm2_not : (-2 : ℤ) ∉ insert (3 : ℤ)
      (Finset.Icc (-((1 : ℕ) : ℤ)) (((2 : ℕ) : ℤ) - 1 + ((1 : ℕ) : ℤ))) := by decide
  have h3_not : (3 : ℤ) ∉ Finset.Icc (-((1 : ℕ) : ℤ)) (((2 : ℕ) : ℤ) - 1 + ((1 : ℕ) : ℤ)) := by
    decide
  rw [hset, Finset.sum_insert hm2_not, Finset.sum_insert h3_not]
  have hm2 : twoBurstSrnPulse (-5 / 8 - ((-2 : ℤ) : ℝ) * 1) = -1 := by
    have harg : (-5 / 8 : ℝ) - ((-2 : ℤ) : ℝ) * 1 = 11 / 8 := by norm_num
    rw [harg, twoBurstSrnPulse_apply,
      Set.indicator_of_notMem (fun h : (11 / 8 : ℝ) ∈ Set.Ico 0 (1 / 4) ↦ by linarith [h.2]),
      Set.indicator_of_notMem (fun h : (11 / 8 : ℝ) ∈ Set.Ico (5 / 4) (11 / 8) ↦ by
        linarith [h.2]),
      Set.indicator_of_mem (show (11 / 8 : ℝ) ∈ Set.Ico (11 / 8) (3 / 2) from
        ⟨by norm_num, by norm_num⟩)]
    ring
  have h3 : twoBurstSrnPulse (-5 / 8 - ((3 : ℤ) : ℝ) * 1) = 0 :=
    twoBurstSrnPulse_eq_zero_of_not_mem_Icc fun h ↦ by push_cast at h; linarith [h.1]
  rw [hm2, h3, zero_add]
  intro heq
  have hsub := congrArg (fun z : ℂ ↦ z -
    ∑ n ∈ Finset.Icc (-((1 : ℕ) : ℤ)) (((2 : ℕ) : ℤ) - 1 + ((1 : ℕ) : ℤ)),
      twoBurstSrnPulse (-5 / 8 - (n : ℝ) * 1)) heq
  rw [add_sub_cancel_right, sub_self] at hsub
  exact neg_ne_zero.mpr one_ne_zero hsub

/-- Resolution of the delay-Doppler overcritical sampling paradox: for $M, N \ge 1$ with
$1 < M N$ and $T > 0$, the ODDM joint time-frequency resolution satisfies
$\mathcal{R}_{\mathrm{DD}} = \frac{1}{MN} < 1$, so no $L^2(\mathbb{R})$ prototype pair can achieve
global WH biorthogonality, yet `(cyclicDdop a T N ⌈T_a / T⌉₊, ddop a T N)` achieves exact local
biorthogonality on $\mathbb{Z}_M \times \mathbb{Z}_N$. -/
theorem oddm_overcritical_locallyBiorthogonal {a : ℝ → ℂ} {T T_a : ℝ} {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : 1 < M * N) (hT : 0 < T)
    (hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 T_a → a t = 0)
    (ha_lp : MemLp a 2 (volume : Measure ℝ))
    (ha : IsSrnPulse a (T / (M : ℝ)) (1 / (N : ℂ))) :
    jtfr (T / (M : ℝ)) (1 / ((N : ℝ) * T)) = 1 / ((M : ℝ) * (N : ℝ)) ∧
      jtfr (T / (M : ℝ)) (1 / ((N : ℝ) * T)) < 1 ∧
      (∀ g γ : ℝ → ℂ, MemLp g 2 (volume : Measure ℝ) → MemLp γ 2 (volume : Measure ℝ) →
        ¬ IsGloballyBiorthogonal g γ (T / (M : ℝ)) (1 / ((N : ℝ) * T))) ∧
      IsLocallyBiorthogonal (cyclicDdop a T N ⌈T_a / T⌉₊) (ddop a T N)
        (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF_res : 0 < 1 / ((N : ℝ) * T) := one_div_pos.mpr (mul_pos hN_pos hT)
  have hjtfr : jtfr (T / (M : ℝ)) (1 / ((N : ℝ) * T)) = 1 / ((M : ℝ) * (N : ℝ)) := by
    rw [jtfr_def]; field_simp [hM_pos.ne', hN_pos.ne', hT.ne']
  have hMN_gt : (1 : ℝ) < (M : ℝ) * (N : ℝ) := by exact_mod_cast hMN
  have hlt1 : jtfr (T / (M : ℝ)) (1 / ((N : ℝ) * T)) < 1 := by
    rw [hjtfr]; exact div_lt_one (by linarith) |>.mpr hMN_gt
  refine ⟨hjtfr, hlt1, fun g γ hg hγ ↦ ?_,
    isLocallyBiorthogonal_cyclicDdop_ddop_ceil hM hN hT hsupp ha_lp ha⟩
  refine not_isGloballyBiorthogonal_of_mul_eq_rat_lt hF_res (p := 1) (q := M * N)
    zero_lt_one hMN ?_ hg hγ
  rw [← jtfr_def, hjtfr]; push_cast; rfl

/-- On the intended-domain SRN witness `twoBurstSrnPulse` ($M = 4, N = 2, T = 1, T_a = 3/2,
D = \lceil T_a / T \rceil = 2, T_u = (N - 1)T + T_a = 5/2$), taking $m = 3$, $\dot{n} = 1$, and
$t = 25/8 \in [m\frac{T}{M}, m\frac{T}{M} + T_u] = [3/4, 13/4]$ gives $u_c(t) = 1$ whereas
$u_c(t + \dot{n}T) = 0 \ne u_c(t)$, showing that the identity $u_c(s) = u_c(s + \dot{n}T)$ holds on
$[m\frac{T}{M}, m\frac{T}{M} + T_a]$ rather than all of $[m\frac{T}{M}, m\frac{T}{M} + T_u]$. -/
theorem literal_cycforinte_counterexample :
    (25 / 8 : ℝ) ∈ Set.Icc
      (((3 : ℤ) : ℝ) * ((1 : ℝ) / (4 : ℕ)))
      (((3 : ℤ) : ℝ) * ((1 : ℝ) / (4 : ℕ)) + ((((2 : ℕ) : ℝ) - 1) * 1 + 3 / 2)) ∧
      cyclicDdop twoBurstSrnPulse 1 2 2 (25 / 8) = 1 ∧
      cyclicDdop twoBurstSrnPulse 1 2 2 (25 / 8 + ((1 : ℕ) : ℝ) * 1) = 0 ∧
      cyclicDdop twoBurstSrnPulse 1 2 2 (25 / 8) ≠
        cyclicDdop twoBurstSrnPulse 1 2 2 (25 / 8 + ((1 : ℕ) : ℝ) * 1) := by
  have hmem : (25 / 8 : ℝ) ∈ Set.Icc
      (((3 : ℤ) : ℝ) * ((1 : ℝ) / (4 : ℕ)))
      (((3 : ℤ) : ℝ) * ((1 : ℝ) / (4 : ℕ)) + ((((2 : ℕ) : ℝ) - 1) * 1 + 3 / 2)) := by
    rw [Set.mem_Icc]; push_cast; constructor <;> norm_num
  have h1 : cyclicDdop twoBurstSrnPulse 1 2 2 (25 / 8) = 1 := by
    rw [cyclicDdop_apply, Finset.sum_eq_single (3 : ℤ)]
    · have harg : (25 / 8 : ℝ) - ((3 : ℤ) : ℝ) * 1 = 1 / 8 := by norm_num
      rw [harg, twoBurstSrnPulse_apply,
        Set.indicator_of_mem (show (1 / 8 : ℝ) ∈ Set.Ico 0 (1 / 4) from ⟨by norm_num, by norm_num⟩),
        Set.indicator_of_notMem (fun h : (1 / 8 : ℝ) ∈ Set.Ico (5 / 4) (11 / 8) ↦ by
          linarith [h.1]),
        Set.indicator_of_notMem (fun h : (1 / 8 : ℝ) ∈ Set.Ico (11 / 8) (3 / 2) ↦ by
          linarith [h.1])]
      ring
    · intro k hk hk3
      rw [Finset.mem_Icc] at hk
      have hk_le : k ≤ 2 := by omega
      by_cases hk2 : k = 2
      · subst hk2
        have harg : (25 / 8 : ℝ) - ((2 : ℤ) : ℝ) * 1 = 9 / 8 := by norm_num
        rw [harg, twoBurstSrnPulse_apply,
          Set.indicator_of_notMem (fun h : (9 / 8 : ℝ) ∈ Set.Ico 0 (1 / 4) ↦ by linarith [h.2]),
          Set.indicator_of_notMem (fun h : (9 / 8 : ℝ) ∈ Set.Ico (5 / 4) (11 / 8) ↦ by
            linarith [h.1]),
          Set.indicator_of_notMem (fun h : (9 / 8 : ℝ) ∈ Set.Ico (11 / 8) (3 / 2) ↦ by
            linarith [h.1])]
        ring
      · have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
        exact twoBurstSrnPulse_eq_zero_of_not_mem_Icc fun h ↦ by linarith [h.2, hk1]
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)).elim
  have h2 : cyclicDdop twoBurstSrnPulse 1 2 2 (25 / 8 + ((1 : ℕ) : ℝ) * 1) = 0 := by
    rw [cyclicDdop_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    by_cases hk3 : k = 3
    · subst hk3
      have harg : (25 / 8 : ℝ) + ((1 : ℕ) : ℝ) * 1 - ((3 : ℤ) : ℝ) * 1 = 9 / 8 := by norm_num
      rw [harg, twoBurstSrnPulse_apply,
        Set.indicator_of_notMem (fun h : (9 / 8 : ℝ) ∈ Set.Ico 0 (1 / 4) ↦ by linarith [h.2]),
        Set.indicator_of_notMem (fun h : (9 / 8 : ℝ) ∈ Set.Ico (5 / 4) (11 / 8) ↦ by
          linarith [h.1]),
        Set.indicator_of_notMem (fun h : (9 / 8 : ℝ) ∈ Set.Ico (11 / 8) (3 / 2) ↦ by
          linarith [h.1])]
      ring
    · have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
      exact twoBurstSrnPulse_eq_zero_of_not_mem_Icc fun h ↦ by
        push_cast at h; linarith [h.2, hk2]
  exact ⟨hmem, h1, h2, by rw [h1, h2]; exact one_ne_zero⟩

end Papers.arxiv_2301_06721
