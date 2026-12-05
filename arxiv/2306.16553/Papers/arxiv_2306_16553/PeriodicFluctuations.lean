module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import Papers.arxiv_2306_16553.SwitchingTimes

/-!
# Periodic Influencer Fluctuations and Asymptotic Oscillation Bounds

This module formalizes Subsection 4.2 (deterministic periodic influencer fluctuations,
Assumption 4.1, Theorem 4.2, and Remark 4.2) and Appendix A.4 (proof of Theorem 4.2) of
`arXiv:2306.16553v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.16553».eq_fadsInfluencerTrajectory_iff_influencerSwitchTime`:
  characterization of the alternating period-`T` trajectory by $x^0(0) = 1$ and
  $\sigma^0_k = k T$.
* `Papers.«arxiv-2306.16553».periodicMkvSeq`, `Papers.«arxiv-2306.16553».periodicMinSeq`,
  `Papers.«arxiv-2306.16553».periodicMaxSeq`, `Papers.«arxiv-2306.16553».periodicLimInf`,
  `Papers.«arxiv-2306.16553».periodicLimSup`: scalar mean-field trajectory under periodic
  alternating major-influencer opinions, local extrema sequences, and asymptotic oscillation bounds.
* `Papers.«arxiv-2306.16553».periodicMkvSeq_mono_active`,
  `Papers.«arxiv-2306.16553».periodicMkvSeq_anti_inactive`,
  `Papers.«arxiv-2306.16553».liminf_periodicMkvSeq`,
  `Papers.«arxiv-2306.16553».limsup_periodicMkvSeq`,
  `Papers.«arxiv-2306.16553».ae_mkvPublicOpinion_periodic_fluctuations`: piecewise monotonicity and
  exact `liminf`/`limsup` formulas for `periodicMkvSeq` and almost surely for `mkvPublicOpinion`.
* `Papers.«arxiv-2306.16553».scalarLinearFeatureMeasure`,
  `Papers.«arxiv-2306.16553».isLinearMeanFieldSetup_scalarLinearFeatureMeasure`: concrete
  single-community probability measure inhabiting `IsLinearMeanFieldSetup` with zero initial
  opinion.
* `Papers.«arxiv-2306.16553».periodicLimInf_eq_pow_mul_periodicLimSup`,
  `Papers.«arxiv-2306.16553».periodicLimSup_sub_periodicLimInf`,
  `Papers.«arxiv-2306.16553».periodicAmplitude_mono_period`,
  `Papers.«arxiv-2306.16553».periodicAmplitude_strictMono_period`: oscillation ratio and
  monotonicity of the asymptotic amplitude in the cycle length $T$.

## Source correspondence

* Subsection 4.2 (`\label{subs:X0det}`, Assumption 4.1 `\label{Hypregfluc}`, Theorem 4.2
  `\label{theofluctu}`, Remark 4.2, lines 1192--1248) and Appendix A.4 (`\label{proof:theofluctu}`,
  lines 2448--2526).

## Formalization notes

None in the scope of this module (see `OptimalSwitching.lean` for Example 4.4).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal NNReal Topology

/-! ### Subsection 4.2 and Appendix A.4: Periodic fluctuations and Theorem 4.2 -/

section PeriodicFluctuations

private lemma nat_div_eq_of_lt_succ_mul {T k t : ℕ} (hk : k * T ≤ t) (ht : t < (k + 1) * T) :
    t / T = k := by
  have hT : 0 < T := by nlinarith
  have hdiv := Nat.div_add_mod t T; rw [Nat.mul_comm] at hdiv
  have hmod := Nat.mod_lt t hT
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul := Nat.mul_le_mul_right T (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hmul; omega
  · have hmul := Nat.mul_le_mul_right T (Nat.succ_le_of_lt hgt)
    change (k + 1) * T ≤ (t / T) * T at hmul; omega

/-- A single-influencer binary trajectory `x0 : ℕ → Fin 1 → Fin 2` equals the period-`T`
alternating trajectory `fadsInfluencerTrajectory T` (for `T ≥ 1`) if and only if it starts at `1`
and its switching times satisfy $\sigma^0_k = k T$ for all $k \in \mathbb{N}$. -/
theorem eq_fadsInfluencerTrajectory_iff_influencerSwitchTime {T : ℕ} (hT : 1 ≤ T)
    (x0 : ℕ → Fin 1 → Fin 2) :
    x0 = fadsInfluencerTrajectory T ↔
      x0 0 0 = 1 ∧ ∀ k : ℕ, influencerSwitchTime x0 k = ((k * T : ℕ) : ℕ∞) := by
  refine ⟨fun h ↦ ?_, fun ⟨hx0, hsw⟩ ↦ ?_⟩
  · subst h
    exact ⟨by simp [fadsInfluencerTrajectory_apply],
      influencerSwitchTime_fadsInfluencerTrajectory hT⟩
  · have hgrid (k : ℕ) : x0 (k * T) 0 = if k % 2 = 0 then 1 else 0 := by
      induction k with
      | zero => simpa using hx0
      | succ k ih =>
          obtain ⟨_, hne, _⟩ := (influencerSwitchTime_succ_eq_coe_iff (hsw k)).mp (hsw (k + 1))
          have hne0 : x0 ((k + 1) * T) 0 ≠ x0 (k * T) 0 := fun heq ↦ hne <| by
            ext m; rw [Subsingleton.elim m 0, heq]
          have hval : x0 ((k + 1) * T) 0 = 0 ∨ x0 ((k + 1) * T) 0 = 1 := by
            generalize hz : x0 ((k + 1) * T) 0 = z
            fin_cases z <;> simp
          have hmod : (k + 1) % 2 = 0 ↔ ¬k % 2 = 0 := by omega
          by_cases hk2 : k % 2 = 0 <;> rcases hval with h0 | h1 <;> simp_all
    ext t m
    rw [Subsingleton.elim m 0, fadsInfluencerTrajectory_apply]
    have hdiv := Nat.div_add_mod t T; rw [Nat.mul_comm] at hdiv
    have hmod := Nat.mod_lt t (by omega : 0 < T)
    have hkt : (t / T) * T ≤ t := by omega
    have ht_lt : t < (t / T + 1) * T := by rw [Nat.add_mul, one_mul]; omega
    have hconst := eq_of_influencerSwitchTime_le_of_lt_succ (hsw (t / T)) hkt
      (hsw (t / T + 1) ▸ Nat.cast_lt.mpr ht_lt)
    rw [congrFun hconst 0, hgrid (t / T)]

/-- Scalar linear McKean--Vlasov public-opinion sequence $P^{\mathrm{MKV}}(t)$ for a single
community ($K = 1$) starting at $P^{\mathrm{MKV}}(0) = 0$ under the period-`T` alternating
major-influencer trajectory `fadsInfluencerTrajectory T`. -/
def periodicMkvSeq (c c0 : ℝ) (T t : ℕ) : ℝ :=
  linearMkvProcess (Matrix.of fun _ _ : Fin 1 ↦ c) 0
    (fun s _ ↦ c0 * opinionVal (fadsInfluencerTrajectory T s 0)) t 0

@[simp, grind =] lemma periodicMkvSeq_zero (c c0 : ℝ) (T : ℕ) :
    periodicMkvSeq c c0 T 0 = 0 := rfl

@[simp, grind =] lemma periodicMkvSeq_succ (c c0 : ℝ) (T t : ℕ) :
    periodicMkvSeq c c0 T (t + 1) =
      c * periodicMkvSeq c c0 T t + c0 * opinionVal (fadsInfluencerTrajectory T t 0) := by
  simp [periodicMkvSeq, Matrix.mulVec, dotProduct]

/-- Variation-of-constants sum representation of `periodicMkvSeq`. -/
theorem periodicMkvSeq_eq_sum (c c0 : ℝ) (T t : ℕ) :
    periodicMkvSeq c c0 T t =
      ∑ s ∈ Finset.range t,
        c ^ s * (c0 * opinionVal (fadsInfluencerTrajectory T (t - 1 - s) 0)) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [periodicMkvSeq_succ, ih, Finset.mul_sum, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show t - (s + 1) = t - 1 - s by omega, ← mul_assoc, ← pow_succ']

/-- Forward-stepping identity for `periodicMkvSeq` from any base time `σ` by `d` steps. -/
theorem periodicMkvSeq_add (c c0 : ℝ) (T σ d : ℕ) :
    periodicMkvSeq c c0 T (σ + d) =
      c ^ d * periodicMkvSeq c c0 T σ +
        ∑ s ∈ Finset.range d,
          c ^ s * (c0 * opinionVal (fadsInfluencerTrajectory T (σ + d - 1 - s) 0)) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← Nat.add_assoc, periodicMkvSeq_succ, ih, mul_add, ← mul_assoc, ← pow_succ',
        Finset.mul_sum, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
      have hcongr :
          (∑ s ∈ Finset.range d,
              c * (c ^ s * (c0 * opinionVal (fadsInfluencerTrajectory T (σ + d - 1 - s) 0)))) =
            ∑ s ∈ Finset.range d,
              c ^ (s + 1) * (c0 * opinionVal (fadsInfluencerTrajectory T (σ + d - (s + 1)) 0)) :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [show σ + d - (s + 1) = σ + d - 1 - s by omega, ← mul_assoc, ← pow_succ']
      rw [hcongr]; ring

/-- Closed-form evolution of `periodicMkvSeq` across an active half-cycle
$\llbracket 2kT, 2kT + T \rrbracket$ where the major influencer holds opinion `1`. -/
theorem periodicMkvSeq_active_step {c : ℝ} (hc : c ≠ 1) (c0 : ℝ) (T k : ℕ)
    {t : ℕ} (ht : t ≤ T) :
    periodicMkvSeq c c0 T (2 * k * T + t) =
      c ^ t * periodicMkvSeq c c0 T (2 * k * T) + (1 - c ^ t) * (c0 / (1 - c)) := by
  rw [periodicMkvSeq_add]
  congr 1
  have hterm (s : ℕ) (hs : s ∈ Finset.range t) :
      c ^ s * (c0 * opinionVal (fadsInfluencerTrajectory T (2 * k * T + t - 1 - s) 0)) =
        c ^ s * c0 := by
    have hslt := Finset.mem_range.mp hs
    have hdiv : (2 * k * T + t - 1 - s) / T = 2 * k :=
      nat_div_eq_of_lt_succ_mul (by omega) (by rw [Nat.add_mul, one_mul]; omega)
    simp [fadsInfluencerTrajectory_apply, hdiv]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, geom_sum_eq hc]
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc
  field_simp [h1c, hc1]; ring

/-- Closed-form geometric decay of `periodicMkvSeq` across an inactive half-cycle
$\llbracket (2k+1)T, (2k+2)T \rrbracket$ where the major influencer holds opinion `0`. -/
theorem periodicMkvSeq_inactive_step (c c0 : ℝ) (T k : ℕ) {t : ℕ} (ht : t ≤ T) :
    periodicMkvSeq c c0 T ((2 * k + 1) * T + t) =
      c ^ t * periodicMkvSeq c c0 T ((2 * k + 1) * T) := by
  rw [periodicMkvSeq_add]
  have hterm (s : ℕ) (hs : s ∈ Finset.range t) :
      c ^ s * (c0 * opinionVal (fadsInfluencerTrajectory T ((2 * k + 1) * T + t - 1 - s) 0)) =
        0 := by
    have hslt := Finset.mem_range.mp hs
    have hdiv : ((2 * k + 1) * T + t - 1 - s) / T = 2 * k + 1 :=
      nat_div_eq_of_lt_succ_mul (by omega)
        (by rw [show (2 * k + 1 + 1) * T = (2 * k + 1) * T + T by ring]; omega)
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp [fadsInfluencerTrajectory_apply, hdiv, hmod]
  rw [Finset.sum_eq_zero hterm, add_zero]

/-- Two-sided framing $0 \le P^{\mathrm{MKV}}(t) \le \frac{c^0}{1 - c}$ for all $t \in \mathbb{N}$
when $0 \le c < 1$ and $c^0 \ge 0$. -/
theorem periodicMkvSeq_bounds {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hc0_nonneg : 0 ≤ c0)
    (T t : ℕ) :
    0 ≤ periodicMkvSeq c c0 T t ∧ periodicMkvSeq c c0 T t ≤ c0 / (1 - c) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  induction t with
  | zero => exact ⟨le_rfl, div_nonneg hc0_nonneg h1c.le⟩
  | succ t ih =>
      rw [periodicMkvSeq_succ]
      refine ⟨add_nonneg (mul_nonneg hc0 ih.1) (mul_nonneg hc0_nonneg (opinionVal_nonneg _)), ?_⟩
      calc
        c * periodicMkvSeq c c0 T t + c0 * opinionVal (fadsInfluencerTrajectory T t 0) ≤
            c * (c0 / (1 - c)) + c0 * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ih.2 hc0)
            (mul_le_mul_of_nonneg_left (opinionVal_le_one _) hc0_nonneg)
        _ = c0 / (1 - c) := by field_simp [h1c.ne']; ring

/-- Strict upper bound $P^{\mathrm{MKV}}(t) < \frac{c^0}{1 - c}$ for all $t \in \mathbb{N}$ when
$0 < c < 1$ and $c^0 > 0$. -/
theorem periodicMkvSeq_lt_upper {c c0 : ℝ} (hc_pos : 0 < c) (hc1 : c < 1) (hc0_pos : 0 < c0)
    (T t : ℕ) :
    periodicMkvSeq c c0 T t < c0 / (1 - c) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  induction t with
  | zero => simp [div_pos hc0_pos h1c]
  | succ t ih =>
      rw [periodicMkvSeq_succ]
      calc
        c * periodicMkvSeq c c0 T t + c0 * opinionVal (fadsInfluencerTrajectory T t 0) <
            c * (c0 / (1 - c)) + c0 * 1 :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ih hc_pos)
            (mul_le_mul_of_nonneg_left (opinionVal_le_one _) hc0_pos.le)
        _ = c0 / (1 - c) := by field_simp [h1c.ne']; ring

/-- Strict positivity $0 < P^{\mathrm{MKV}}(t)$ for all $t \ge 1$ when $0 < c$, $c^0 > 0$, and
$T \ge 1$. -/
theorem periodicMkvSeq_pos {c c0 : ℝ} (hc_pos : 0 < c) (hc0_pos : 0 < c0)
    {T : ℕ} (hT : 1 ≤ T) {t : ℕ} (ht : 1 ≤ t) :
    0 < periodicMkvSeq c c0 T t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction m with
  | zero =>
      have hdiv : 0 / T = 0 := Nat.div_eq_of_lt (by omega : 0 < T)
      simp [fadsInfluencerTrajectory_apply, hdiv, hc0_pos]
  | succ m ih =>
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, periodicMkvSeq_succ]
      exact add_pos_of_pos_of_nonneg (mul_pos hc_pos ih)
        (mul_nonneg hc0_pos.le (opinionVal_nonneg _))

/-- Step-by-step nondecreasing property of `periodicMkvSeq` on each active half-cycle
$\llbracket 2kT, (2k+1)T \llbracket$. -/
theorem periodicMkvSeq_le_succ_active {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hc0_nonneg : 0 ≤ c0) {T k t : ℕ} (hlo : 2 * k * T ≤ t) (hhi : t < (2 * k + 1) * T) :
    periodicMkvSeq c c0 T t ≤ periodicMkvSeq c c0 T (t + 1) := by
  have hdiv : t / T = 2 * k := nat_div_eq_of_lt_succ_mul hlo hhi
  have hbd := (periodicMkvSeq_bounds hc0 hc1 hc0_nonneg T t).2
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hmul : (1 - c) * periodicMkvSeq c c0 T t ≤ c0 :=
    (le_div_iff₀' h1c).mp hbd
  rw [periodicMkvSeq_succ, fadsInfluencerTrajectory_apply]
  simp only [hdiv, Nat.mul_mod_right, ↓reduceIte, opinionVal_one, mul_one]
  linarith

/-- Strict step-by-step increase of `periodicMkvSeq` on $\llbracket 2kT, (2k+1)T \llbracket$ when
$0 < c < 1$ and $c^0 > 0$. -/
theorem periodicMkvSeq_lt_succ_active {c c0 : ℝ} (hc_pos : 0 < c) (hc1 : c < 1)
    (hc0_pos : 0 < c0) {T k t : ℕ} (hlo : 2 * k * T ≤ t) (hhi : t < (2 * k + 1) * T) :
    periodicMkvSeq c c0 T t < periodicMkvSeq c c0 T (t + 1) := by
  have hdiv : t / T = 2 * k := nat_div_eq_of_lt_succ_mul hlo hhi
  have hlt := periodicMkvSeq_lt_upper hc_pos hc1 hc0_pos T t
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hmul : (1 - c) * periodicMkvSeq c c0 T t < c0 :=
    (lt_div_iff₀' h1c).mp hlt
  rw [periodicMkvSeq_succ, fadsInfluencerTrajectory_apply]
  simp only [hdiv, Nat.mul_mod_right, ↓reduceIte, opinionVal_one, mul_one]
  linarith

/-- Step-by-step nonincreasing property of `periodicMkvSeq` on each inactive half-cycle
$\llbracket (2k+1)T, (2k+2)T \llbracket$. -/
theorem periodicMkvSeq_succ_le_inactive {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hc0_nonneg : 0 ≤ c0) {T k t : ℕ}
    (hlo : (2 * k + 1) * T ≤ t) (hhi : t < (2 * k + 2) * T) :
    periodicMkvSeq c c0 T (t + 1) ≤ periodicMkvSeq c c0 T t := by
  have hdiv : t / T = 2 * k + 1 := nat_div_eq_of_lt_succ_mul hlo hhi
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hnonneg := (periodicMkvSeq_bounds hc0 hc1 hc0_nonneg T t).1
  rw [periodicMkvSeq_succ, fadsInfluencerTrajectory_apply]
  simp only [hdiv, hmod, one_ne_zero, ↓reduceIte, opinionVal_zero, mul_zero, add_zero]
  nlinarith

/-- Strict step-by-step decrease of `periodicMkvSeq` on $\llbracket (2k+1)T, (2k+2)T \llbracket$
when $0 < c < 1$ and $c^0 > 0$. -/
theorem periodicMkvSeq_succ_lt_inactive {c c0 : ℝ} (hc_pos : 0 < c) (hc1 : c < 1)
    (hc0_pos : 0 < c0) {T k t : ℕ}
    (hlo : (2 * k + 1) * T ≤ t) (hhi : t < (2 * k + 2) * T) :
    periodicMkvSeq c c0 T (t + 1) < periodicMkvSeq c c0 T t := by
  have hT : 1 ≤ T := by nlinarith
  have hdiv : t / T = 2 * k + 1 := nat_div_eq_of_lt_succ_mul hlo hhi
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hpos := periodicMkvSeq_pos hc_pos hc0_pos hT (by nlinarith : 1 ≤ t)
  rw [periodicMkvSeq_succ, fadsInfluencerTrajectory_apply]
  simp only [hdiv, hmod, one_ne_zero, ↓reduceIte, opinionVal_zero, mul_zero, add_zero]
  nlinarith

/-- Two-point nondecreasing monotonicity of `periodicMkvSeq` on the closed interval
$\llbracket 2kT, (2k+1)T \rrbracket$. -/
theorem periodicMkvSeq_mono_active {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hc0_nonneg : 0 ≤ c0)
    {T k u v : ℕ} (hu : 2 * k * T ≤ u) (huv : u ≤ v) (hv : v ≤ (2 * k + 1) * T) :
    periodicMkvSeq c c0 T u ≤ periodicMkvSeq c c0 T v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  clear huv
  induction d with
  | zero => simp
  | succ d ih =>
      exact (ih (by omega)).trans
        (periodicMkvSeq_le_succ_active hc0 hc1 hc0_nonneg (T := T) (k := k)
          (by omega) (by omega))

/-- Two-point nonincreasing monotonicity of `periodicMkvSeq` on the closed interval
$\llbracket (2k+1)T, (2k+2)T \rrbracket$. -/
theorem periodicMkvSeq_anti_inactive {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hc0_nonneg : 0 ≤ c0)
    {T k u v : ℕ} (hu : (2 * k + 1) * T ≤ u) (huv : u ≤ v) (hv : v ≤ (2 * k + 2) * T) :
    periodicMkvSeq c c0 T v ≤ periodicMkvSeq c c0 T u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  clear huv
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← Nat.add_assoc]
      exact (periodicMkvSeq_succ_le_inactive hc0 hc1 hc0_nonneg (T := T) (k := k) (t := u + d)
        (by omega) (by omega)).trans (ih (by omega))

/-- Sequence of successive local minima $P^{\min}_k := P^{\mathrm{MKV}}(2 k T)$. -/
def periodicMinSeq (c c0 : ℝ) (T k : ℕ) : ℝ := periodicMkvSeq c c0 T (2 * k * T)

lemma periodicMinSeq_def (c c0 : ℝ) (T k : ℕ) :
    periodicMinSeq c c0 T k = periodicMkvSeq c c0 T (2 * k * T) := rfl

/-- Sequence of successive local maxima $P^{\max}_k := P^{\mathrm{MKV}}((2 k + 1) T)$. -/
def periodicMaxSeq (c c0 : ℝ) (T k : ℕ) : ℝ := periodicMkvSeq c c0 T ((2 * k + 1) * T)

lemma periodicMaxSeq_def (c c0 : ℝ) (T k : ℕ) :
    periodicMaxSeq c c0 T k = periodicMkvSeq c c0 T ((2 * k + 1) * T) := rfl

/-- Asymptotic oscillation lower bound $P^{\min}_\infty := \frac{c^T}{1 + c^T}\frac{c^0}{1 - c}$. -/
def periodicLimInf (c c0 : ℝ) (T : ℕ) : ℝ := (c ^ T / (1 + c ^ T)) * (c0 / (1 - c))

lemma periodicLimInf_def (c c0 : ℝ) (T : ℕ) :
    periodicLimInf c c0 T = (c ^ T / (1 + c ^ T)) * (c0 / (1 - c)) := rfl

/-- Asymptotic oscillation upper bound $P^{\max}_\infty := \frac{1}{1 + c^T}\frac{c^0}{1 - c}$. -/
def periodicLimSup (c c0 : ℝ) (T : ℕ) : ℝ := (1 / (1 + c ^ T)) * (c0 / (1 - c))

lemma periodicLimSup_def (c c0 : ℝ) (T : ℕ) :
    periodicLimSup c c0 T = (1 / (1 + c ^ T)) * (c0 / (1 - c)) := rfl

@[simp, grind =] lemma periodicMinSeq_zero (c c0 : ℝ) (T : ℕ) :
    periodicMinSeq c c0 T 0 = 0 := by simp [periodicMinSeq]

/-- Coupled recurrence $P^{\max}_k = c^T P^{\min}_k + (1 - c^T)\frac{c^0}{1 - c}$. -/
theorem periodicMaxSeq_eq_rec {c : ℝ} (hc : c ≠ 1) (c0 : ℝ) (T k : ℕ) :
    periodicMaxSeq c c0 T k =
      c ^ T * periodicMinSeq c c0 T k + (1 - c ^ T) * (c0 / (1 - c)) := by
  simpa [periodicMaxSeq, periodicMinSeq, Nat.add_mul, one_mul] using
    periodicMkvSeq_active_step hc c0 T k le_rfl

/-- Coupled recurrence $P^{\min}_{k+1} = c^T P^{\max}_k$. -/
theorem periodicMinSeq_succ_eq_rec (c c0 : ℝ) (T k : ℕ) :
    periodicMinSeq c c0 T (k + 1) = c ^ T * periodicMaxSeq c c0 T k := by
  have hidx : 2 * (k + 1) * T = (2 * k + 1) * T + T := by ring
  simpa [periodicMinSeq, periodicMaxSeq, hidx] using
    periodicMkvSeq_inactive_step c c0 T k le_rfl

/-- Decoupled one-step recurrence
$P^{\min}_{k+1} = c^{2T} P^{\min}_k + c^T (1 - c^T)\frac{c^0}{1 - c}$. -/
theorem periodicMinSeq_succ_closed_rec {c : ℝ} (hc : c ≠ 1) (c0 : ℝ) (T k : ℕ) :
    periodicMinSeq c c0 T (k + 1) =
      c ^ (2 * T) * periodicMinSeq c c0 T k + c ^ T * (1 - c ^ T) * (c0 / (1 - c)) := by
  rw [periodicMinSeq_succ_eq_rec c c0 T k, periodicMaxSeq_eq_rec hc c0 T k, pow_mul c 2 T, sq]
  ring

/-- Exact closed-form formulas for `periodicMinSeq` and `periodicMaxSeq` in terms of
`periodicLimInf` and `periodicLimSup`. -/
theorem periodicMinMaxSeq_eq_closed {c : ℝ} {T : ℕ} (hc : c ≠ 1) (hcT : 1 + c ^ T ≠ 0)
    (c0 : ℝ) (k : ℕ) :
    periodicMinSeq c c0 T k = (1 - c ^ (2 * k * T)) * periodicLimInf c c0 T ∧
      periodicMaxSeq c c0 T k = (1 - c ^ ((2 * k + 2) * T)) * periodicLimSup c c0 T := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  induction k with
  | zero =>
      refine ⟨by simp, ?_⟩
      rw [periodicMaxSeq_eq_rec hc c0 T 0, periodicMinSeq_zero, mul_zero, zero_add]
      dsimp only [periodicLimSup]
      have hsq : 1 - c ^ ((2 * 0 + 2) * T) = (1 - c ^ T) * (1 + c ^ T) := by
        rw [show (2 * 0 + 2) * T = T + T by omega, pow_add]; ring
      rw [hsq]; field_simp [hcT, h1c]
  | succ k ih =>
      have hmin : periodicMinSeq c c0 T (k + 1) =
          (1 - c ^ (2 * (k + 1) * T)) * periodicLimInf c c0 T := by
        rw [periodicMinSeq_succ_eq_rec c c0 T k, ih.2]
        dsimp only [periodicLimSup, periodicLimInf]
        rw [show 2 * (k + 1) * T = (2 * k + 2) * T by ring]
        ring
      refine ⟨hmin, ?_⟩
      rw [periodicMaxSeq_eq_rec hc c0 T (k + 1), hmin]
      dsimp only [periodicLimInf, periodicLimSup]
      rw [show (2 * (k + 1) + 2) * T = 2 * (k + 1) * T + T + T by ring, pow_add, pow_add]
      field_simp [hcT, h1c]; ring

theorem periodicMinSeq_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (c0 : ℝ) (T k : ℕ) :
    periodicMinSeq c c0 T k = (1 - c ^ (2 * k * T)) * periodicLimInf c c0 T :=
  (periodicMinMaxSeq_eq_closed hc1.ne (by positivity) c0 k).1

theorem periodicMaxSeq_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (c0 : ℝ) (T k : ℕ) :
    periodicMaxSeq c c0 T k = (1 - c ^ ((2 * k + 2) * T)) * periodicLimSup c c0 T :=
  (periodicMinMaxSeq_eq_closed hc1.ne (by positivity) c0 k).2

/-- The local-minima sequence `periodicMinSeq c c0 T` is nondecreasing. -/
theorem monotone_periodicMinSeq {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hc0_nonneg : 0 ≤ c0)
    (T : ℕ) :
    Monotone (periodicMinSeq c c0 T) := by
  intro i j hij
  rw [periodicMinSeq_eq hc0 hc1 c0 T i, periodicMinSeq_eq hc0 hc1 c0 T j]
  have hlim_nonneg : 0 ≤ periodicLimInf c c0 T := by
    dsimp only [periodicLimInf]
    exact mul_nonneg (div_nonneg (pow_nonneg hc0 T) (by positivity))
      (div_nonneg hc0_nonneg (sub_nonneg.mpr hc1.le))
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ 1) hlim_nonneg
  exact pow_le_pow_of_le_one hc0 hc1.le
    (Nat.mul_le_mul_right T (Nat.mul_le_mul_left 2 hij))

/-- The local-maxima sequence `periodicMaxSeq c c0 T` is nondecreasing. -/
theorem monotone_periodicMaxSeq {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hc0_nonneg : 0 ≤ c0)
    (T : ℕ) :
    Monotone (periodicMaxSeq c c0 T) := by
  intro i j hij
  rw [periodicMaxSeq_eq hc0 hc1 c0 T i, periodicMaxSeq_eq hc0 hc1 c0 T j]
  have hlim_nonneg : 0 ≤ periodicLimSup c c0 T := by
    dsimp only [periodicLimSup]
    exact mul_nonneg (div_nonneg zero_le_one (by positivity))
      (div_nonneg hc0_nonneg (sub_nonneg.mpr hc1.le))
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ 1) hlim_nonneg
  exact pow_le_pow_of_le_one hc0 hc1.le (by nlinarith)

/-- Convergence $P^{\min}_k \to P^{\min}_\infty$ as $k \to \infty$. -/
theorem tendsto_periodicMinSeq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (c0 : ℝ)
    {T : ℕ} (hT : 1 ≤ T) :
    Tendsto (periodicMinSeq c c0 T) atTop (𝓝 (periodicLimInf c c0 T)) := by
  rw [funext (periodicMinSeq_eq hc0 hc1 c0 T)]
  have hsub : Tendsto (fun k : ℕ ↦ 2 * k * T) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩
  have hpow : Tendsto (fun k : ℕ ↦ c ^ (2 * k * T)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp hsub
  have htend := (tendsto_const_nhds (x := (1 : ℝ)).sub hpow).mul_const (periodicLimInf c c0 T)
  simpa using htend

/-- Convergence $P^{\max}_k \to P^{\max}_\infty$ as $k \to \infty$. -/
theorem tendsto_periodicMaxSeq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (c0 : ℝ)
    {T : ℕ} (hT : 1 ≤ T) :
    Tendsto (periodicMaxSeq c c0 T) atTop (𝓝 (periodicLimSup c c0 T)) := by
  rw [funext (periodicMaxSeq_eq hc0 hc1 c0 T)]
  have hsub : Tendsto (fun k : ℕ ↦ (2 * k + 2) * T) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩
  have hpow : Tendsto (fun k : ℕ ↦ c ^ ((2 * k + 2) * T)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp hsub
  have htend := (tendsto_const_nhds (x := (1 : ℝ)).sub hpow).mul_const (periodicLimSup c c0 T)
  simpa using htend

/-- Cycle-wise bracketing of `periodicMkvSeq` between `periodicMinSeq` and `periodicMaxSeq` at
cycle index `t / (2 * T)`. -/
theorem periodicMkvSeq_mem_cycle_Icc {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hc0_nonneg : 0 ≤ c0) {T : ℕ} (hT : 1 ≤ T) (t : ℕ) :
    periodicMinSeq c c0 T (t / (2 * T)) ≤ periodicMkvSeq c c0 T t ∧
      periodicMkvSeq c c0 T t ≤ periodicMaxSeq c c0 T (t / (2 * T)) := by
  let k := t / (2 * T)
  have hdiv := Nat.div_add_mod t (2 * T)
  have hmod := Nat.mod_lt t (by omega : 0 < 2 * T)
  have hk_eq : 2 * k * T + t % (2 * T) = t := by
    calc
      2 * k * T + t % (2 * T) = 2 * T * k + t % (2 * T) := by ring
      _ = t := hdiv
  have hlo : 2 * k * T ≤ t := by omega
  have hhi : t < (2 * k + 2) * T := by rw [show (2 * k + 2) * T = 2 * k * T + 2 * T by ring]; omega
  by_cases hmid : t ≤ (2 * k + 1) * T
  · exact ⟨periodicMkvSeq_mono_active hc0 hc1 hc0_nonneg le_rfl hlo hmid,
      periodicMkvSeq_mono_active hc0 hc1 hc0_nonneg hlo hmid le_rfl⟩
  · push Not at hmid
    refine ⟨(monotone_periodicMinSeq hc0 hc1 hc0_nonneg T (Nat.le_succ k)).trans ?_,
      periodicMkvSeq_anti_inactive hc0 hc1 hc0_nonneg le_rfl hmid.le hhi.le⟩
    rw [periodicMinSeq, show 2 * (k + 1) * T = (2 * k + 2) * T by ring]
    exact periodicMkvSeq_anti_inactive hc0 hc1 hc0_nonneg hmid.le hhi.le le_rfl

/-- Explicit upper-boundedness guard ensuring `Filter.limsup` of `periodicMkvSeq` never evaluates
at an unbounded set. -/
theorem isBoundedUnder_le_periodicMkvSeq {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hc0_nonneg : 0 ≤ c0) (T : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (periodicMkvSeq c c0 T) :=
  ⟨c0 / (1 - c), eventually_map.mpr <|
    Eventually.of_forall fun t ↦ (periodicMkvSeq_bounds hc0 hc1 hc0_nonneg T t).2⟩

/-- Explicit lower-boundedness guard ensuring `Filter.liminf` of `periodicMkvSeq` never evaluates
at an unbounded set. -/
theorem isBoundedUnder_ge_periodicMkvSeq {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hc0_nonneg : 0 ≤ c0) (T : ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (periodicMkvSeq c c0 T) :=
  ⟨0, eventually_map.mpr <|
    Eventually.of_forall fun t ↦ (periodicMkvSeq_bounds hc0 hc1 hc0_nonneg T t).1⟩

private lemma tendsto_div_two_mul_atTop {T : ℕ} (hT : 1 ≤ T) :
    Tendsto (fun t : ℕ ↦ t / (2 * T)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b * T, fun t ht ↦ by
    have hdiv := Nat.div_add_mod t (2 * T); rw [Nat.mul_comm] at hdiv
    have hmod := Nat.mod_lt t (by omega : 0 < 2 * T)
    by_contra hlt; push Not at hlt
    have hle : t / (2 * T) + 1 ≤ b := hlt
    nlinarith⟩

/-- Exact `liminf` formula $\liminf_{t \to \infty} P^{\mathrm{MKV}}(t) =
\frac{c^T}{1 + c^T} \frac{c^0}{1 - c}$. -/
theorem liminf_periodicMkvSeq {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hc0_nonneg : 0 ≤ c0)
    {T : ℕ} (hT : 1 ≤ T) :
    Filter.liminf (periodicMkvSeq c c0 T) atTop = periodicLimInf c c0 T := by
  have hbdd_le := isBoundedUnder_le_periodicMkvSeq hc0 hc1 hc0_nonneg T
  have hbdd_ge := isBoundedUnder_ge_periodicMkvSeq hc0 hc1 hc0_nonneg T
  refine le_antisymm ?_ ?_
  · have hsub : Tendsto (fun k : ℕ ↦ 2 * k * T) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩
    have hcomp_bdd : IsBoundedUnder (· ≤ ·) (map (fun k : ℕ ↦ 2 * k * T) atTop)
        (periodicMkvSeq c c0 T) := ⟨c0 / (1 - c), eventually_map.mpr <| eventually_map.mpr <|
      Eventually.of_forall fun k ↦ (periodicMkvSeq_bounds hc0 hc1 hc0_nonneg T _).2⟩
    calc
      Filter.liminf (periodicMkvSeq c c0 T) atTop ≤
          Filter.liminf (periodicMinSeq c c0 T) atTop :=
        hsub.liminf_le_liminf_comp hcomp_bdd.isCoboundedUnder_ge hbdd_ge
      _ = periodicLimInf c c0 T := (tendsto_periodicMinSeq hc0 hc1 c0 hT).liminf_eq
  · have hlow_tendsto :
        Tendsto (fun t : ℕ ↦ periodicMinSeq c c0 T (t / (2 * T))) atTop
          (𝓝 (periodicLimInf c c0 T)) :=
      (tendsto_periodicMinSeq hc0 hc1 c0 hT).comp (tendsto_div_two_mul_atTop hT)
    calc
      periodicLimInf c c0 T =
          Filter.liminf (fun t : ℕ ↦ periodicMinSeq c c0 T (t / (2 * T))) atTop :=
        hlow_tendsto.liminf_eq.symm
      _ ≤ Filter.liminf (periodicMkvSeq c c0 T) atTop :=
        Filter.liminf_le_liminf
          (Eventually.of_forall fun t ↦ (periodicMkvSeq_mem_cycle_Icc hc0 hc1 hc0_nonneg hT t).1)
          hlow_tendsto.isBoundedUnder_ge hbdd_le.isCoboundedUnder_ge

/-- Exact `limsup` formula $\limsup_{t \to \infty} P^{\mathrm{MKV}}(t) =
\frac{1}{1 + c^T} \frac{c^0}{1 - c}$. -/
theorem limsup_periodicMkvSeq {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hc0_nonneg : 0 ≤ c0)
    {T : ℕ} (hT : 1 ≤ T) :
    Filter.limsup (periodicMkvSeq c c0 T) atTop = periodicLimSup c c0 T := by
  have hbdd_le := isBoundedUnder_le_periodicMkvSeq hc0 hc1 hc0_nonneg T
  have hbdd_ge := isBoundedUnder_ge_periodicMkvSeq hc0 hc1 hc0_nonneg T
  refine le_antisymm ?_ ?_
  · have hhigh_tendsto :
        Tendsto (fun t : ℕ ↦ periodicMaxSeq c c0 T (t / (2 * T))) atTop
          (𝓝 (periodicLimSup c c0 T)) :=
      (tendsto_periodicMaxSeq hc0 hc1 c0 hT).comp (tendsto_div_two_mul_atTop hT)
    calc
      Filter.limsup (periodicMkvSeq c c0 T) atTop ≤
          Filter.limsup (fun t : ℕ ↦ periodicMaxSeq c c0 T (t / (2 * T))) atTop :=
        Filter.limsup_le_limsup
          (Eventually.of_forall fun t ↦ (periodicMkvSeq_mem_cycle_Icc hc0 hc1 hc0_nonneg hT t).2)
          hbdd_ge.isCoboundedUnder_le hhigh_tendsto.isBoundedUnder_le
      _ = periodicLimSup c c0 T := hhigh_tendsto.limsup_eq
  · have hsub : Tendsto (fun k : ℕ ↦ (2 * k + 1) * T) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩
    have hcomp_bdd : IsBoundedUnder (· ≥ ·) (map (fun k : ℕ ↦ (2 * k + 1) * T) atTop)
        (periodicMkvSeq c c0 T) := ⟨0, eventually_map.mpr <| eventually_map.mpr <|
      Eventually.of_forall fun k ↦ (periodicMkvSeq_bounds hc0 hc1 hc0_nonneg T _).1⟩
    calc
      periodicLimSup c c0 T = Filter.limsup (periodicMaxSeq c c0 T) atTop :=
        (tendsto_periodicMaxSeq hc0 hc1 c0 hT).limsup_eq.symm
      _ ≤ Filter.limsup (periodicMkvSeq c c0 T) atTop :=
        hsub.limsup_comp_le_limsup hcomp_bdd.isCoboundedUnder_le hbdd_le

/-- Almost-sure identification and exact `liminf`/`limsup` oscillation formulas for the canonical
`mkvPublicOpinion` process in a single community ($K = 1, M_0 = 1$) under `IsLinearMeanFieldSetup`,
synchronized updates $h = 1$, zero initial opinion, and the period-`T` alternating influencer. -/
theorem ae_mkvPublicOpinion_periodic_fluctuations {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {c c0 : ℝ}
    {χ : Fin N → Ω → AgentFeatures 1 1} {X0 : ℕ → Ω → Fin 1 → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} {T : ℕ} (hT : 1 ≤ T)
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ c0) (χ 0))
    (hinit : P.real {ω | (χ 0 ω).initOpinion = 1} = 0)
    (hX0 : ∀ᵐ ω ∂P, ∀ t : ℕ, X0 t ω = fadsInfluencerTrajectory T t) :
    ∀ᵐ ω ∂P,
      (∀ t : ℕ, mkvPublicOpinion P (Matrix.of fun _ _ ↦ c) χ X0 B t ω 0 =
        periodicMkvSeq c c0 T t) ∧
      Filter.liminf (fun t : ℕ ↦ mkvPublicOpinion P (Matrix.of fun _ _ ↦ c) χ X0 B t ω 0) atTop =
        periodicLimInf c c0 T ∧
      Filter.limsup (fun t : ℕ ↦ mkvPublicOpinion P (Matrix.of fun _ _ ↦ c) χ X0 B t ω 0) atTop =
        periodicLimSup c c0 T := by
  have hc0 : 0 ≤ c := hlin.c_nonneg 0 0
  have hc1 : c < 1 := by simpa using hlin.peer_row_sum_lt_one 0
  have hc0_nonneg : 0 ≤ c0 := hlin.c0_nonneg 0 0
  have hcomm1 : P.real {ω | (χ 0 ω).community = 0} = 1 := by
    simpa using sum_community_probReal_eq_one P hlin.measurable_features
  have hC : linearPeerMatrix P (Matrix.of fun _ _ : Fin 1 ↦ c) (χ 0) =
      Matrix.of fun _ _ : Fin 1 ↦ c := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [hcomm1]
  have hp0 : (fun k : Fin 1 ↦ P.real {ω | (χ 0 ω).initOpinion = 1 ∧ (χ 0 ω).community = k}) =
      0 := by
    ext k; rw [Subsingleton.elim k 0]
    have hsub : {ω | (χ 0 ω).initOpinion = 1 ∧ (χ 0 ω).community = 0} ⊆
        {ω | (χ 0 ω).initOpinion = 1} := fun _ hω ↦ hω.1
    exact le_antisymm ((measureReal_mono hsub).trans_eq hinit) measureReal_nonneg
  filter_upwards [ae_forall_mkvPublicOpinion_eq_linearMkvProcess hiid hclocks hlin, hX0] with ω hω
    hX0ω
  have hpath (t : ℕ) :
      mkvPublicOpinion P (Matrix.of fun _ _ ↦ c) χ X0 B t ω 0 = periodicMkvSeq c c0 T t := by
    have hP0 : (fun s : ℕ ↦ weightedInfluencerProcess P (Matrix.of fun _ _ : Fin 1 ↦ c0) (χ 0)
        X0 s ω) = fun s _ ↦ c0 * opinionVal (fadsInfluencerTrajectory T s 0) := by
      ext s m; rw [Subsingleton.elim m 0]
      simp [weightedInfluencerProcess_def, Matrix.mulVec, dotProduct, hcomm1, hX0ω s]
    rw [hω t, hC, hp0, hP0]; rfl
  refine ⟨hpath, ?_, ?_⟩
  · simp_rw [hpath]; exact liminf_periodicMkvSeq hc0 hc1 hc0_nonneg hT
  · simp_rw [hpath]; exact limsup_periodicMkvSeq hc0 hc1 hc0_nonneg hT

/-- Single-community feature law on `AgentFeatures 1 1` with initial opinion `0`, deterministic
influencer weight `c0`, and uniform `[0, 1]` threshold. -/
def scalarLinearFeatureMeasure (c0 : ℝ) : Measure (AgentFeatures 1 1) :=
  (TauCeti.Probability.uniformMeasure 0 1).map (fun s : ℝ ↦ ⟨0, 0, fun _ ↦ c0, s⟩)

instance isProbabilityMeasure_scalarLinearFeatureMeasure (c0 : ℝ) :
    IsProbabilityMeasure (scalarLinearFeatureMeasure c0) := by
  have _ : Measurable (fun s : ℝ ↦ (⟨0, 0, fun _ ↦ c0, s⟩ : AgentFeatures 1 1)) :=
    AgentFeatures.measurable_mk measurable_const measurable_const measurable_const measurable_id
  dsimp only [scalarLinearFeatureMeasure]; infer_instance

private lemma measurableSet_scalarInfluencerWeight_eq (c0 : ℝ) :
    MeasurableSet {x : AgentFeatures 1 1 | ∀ m : Fin 1, x.influencerWeight m = c0} := by
  have hset : ({x : AgentFeatures 1 1 | ∀ m : Fin 1, x.influencerWeight m = c0} :
      Set (AgentFeatures 1 1)) = ⋂ m : Fin 1, {x | x.influencerWeight m = c0} := by ext; simp
  rw [hset]
  exact MeasurableSet.iInter fun m ↦ measurableSet_eq_fun
    ((measurable_pi_apply m).comp AgentFeatures.measurable_influencerWeight) measurable_const

/-- Concrete verification of `IsLinearMeanFieldSetup` on `scalarLinearFeatureMeasure c0` for all
$c \ge 0$, $c^0 > 0$ with $c + c^0 \le 1$. -/
theorem isLinearMeanFieldSetup_scalarLinearFeatureMeasure {c c0 : ℝ}
    (hc0 : 0 ≤ c) (hc0_pos : 0 < c0) (hsum : c + c0 ≤ 1) :
    IsLinearMeanFieldSetup (scalarLinearFeatureMeasure c0)
      (Matrix.of fun _ _ : Fin 1 ↦ c) (Matrix.of fun _ _ : Fin 1 ↦ c0) id := by
  let emb : ℝ → AgentFeatures 1 1 := fun s ↦ ⟨0, 0, fun _ ↦ c0, s⟩
  have hemb : Measurable emb :=
    AgentFeatures.measurable_mk measurable_const measurable_const measurable_const measurable_id
  have hmp : MeasurePreserving emb (TauCeti.Probability.uniformMeasure 0 1)
      (scalarLinearFeatureMeasure c0) := ⟨hemb, rfl⟩
  refine ⟨measurable_id, fun _ _ ↦ hc0, fun _ _ ↦ hc0_pos.le, fun _ ↦ ⟨0, hc0_pos.ne'⟩,
    fun _ ↦ by simpa using hsum, ?_, ?_, ?_⟩
  · rw [← hmp.map_eq]
    change ∀ᵐ ω ∂Measure.map emb _, ∀ m : Fin 1, ω.influencerWeight m = c0
    rw [ae_map_iff hemb.aemeasurable (measurableSet_scalarInfluencerWeight_eq c0)]
    exact Eventually.of_forall fun _ _ ↦ rfl
  · refine ⟨AgentFeatures.measurable_threshold.aemeasurable, ?_⟩
    change (scalarLinearFeatureMeasure c0).map AgentFeatures.threshold = _
    rw [← hmp.map_eq, Measure.map_map AgentFeatures.measurable_threshold hemb]
    exact Measure.map_id
  · have hcomm_const :
        (AgentFeatures.community : AgentFeatures 1 1 → Fin 1) = fun _ ↦ (0 : Fin 1) := by
      funext ω; exact Subsingleton.elim _ _
    change IndepFun AgentFeatures.threshold AgentFeatures.community (scalarLinearFeatureMeasure c0)
    rw [hcomm_const]; exact indepFun_const_right AgentFeatures.threshold (0 : Fin 1)

theorem scalarLinearFeatureMeasure_initOpinion_probReal (c0 : ℝ) :
    (scalarLinearFeatureMeasure c0).real {ω | ω.initOpinion = 1} = 0 := by
  let emb : ℝ → AgentFeatures 1 1 := fun s ↦ ⟨0, 0, fun _ ↦ c0, s⟩
  have hemb : Measurable emb :=
    AgentFeatures.measurable_mk measurable_const measurable_const measurable_const measurable_id
  have hm : MeasurableSet {ω : AgentFeatures 1 1 | ω.initOpinion = 1} :=
    measurableSet_eq_fun AgentFeatures.measurable_initOpinion measurable_const
  dsimp only [scalarLinearFeatureMeasure]; rw [map_measureReal_apply hemb hm]
  have hempty : emb ⁻¹' {ω | ω.initOpinion = 1} = ∅ := by ext s; simp [emb]
  rw [hempty, measureReal_empty]

/-- Concrete multi-agent product-space realization of `ae_mkvPublicOpinion_periodic_fluctuations`
on `CanonicalSpace N 1 1` under `canonicalMeasure (scalarLinearFeatureMeasure c0)
(fadsInfluencerMeasure T) 1 M`, witnessing joint intended-domain consistency of all hypotheses. -/
theorem scalarPeriodicCanonicalMeasure_fluctuations {N M T : ℕ} [NeZero N]
    (hM1 : 1 ≤ M) (hMN : M ≤ N) (hT : 1 ≤ T) {c c0 : ℝ}
    (hc0 : 0 ≤ c) (hc0_pos : 0 < c0) (hsum : c + c0 ≤ 1) :
    let P := canonicalMeasure (N := N) (scalarLinearFeatureMeasure c0) (fadsInfluencerMeasure T)
      1 M
    ∀ᵐ ω ∂P,
      (∀ t : ℕ, mkvPublicOpinion P (Matrix.of fun _ _ ↦ c) canonicalFeatures canonicalInfluencers
        canonicalClocks t ω 0 = periodicMkvSeq c c0 T t) ∧
      Filter.liminf (fun t : ℕ ↦ mkvPublicOpinion P (Matrix.of fun _ _ ↦ c) canonicalFeatures
        canonicalInfluencers canonicalClocks t ω 0) atTop = periodicLimInf c c0 T ∧
      Filter.limsup (fun t : ℕ ↦ mkvPublicOpinion P (Matrix.of fun _ _ ↦ c) canonicalFeatures
        canonicalInfluencers canonicalClocks t ω 0) atTop = periodicLimSup c c0 T := by
  intro P
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_canonicalMeasure (scalarLinearFeatureMeasure c0)
      (fadsInfluencerMeasure T) 1 hMN
  obtain ⟨hiid, hclocks, _, _, hlaw_χ, hlaw_X0⟩ :=
    canonicalMeasure_realizes_all (N := N) (scalarLinearFeatureMeasure c0)
      (fadsInfluencerMeasure T) 1 zero_lt_one hM1 hMN
  have hlin0 := isLinearMeanFieldSetup_scalarLinearFeatureMeasure hc0 hc0_pos hsum
  have hf0 : Measurable (@canonicalFeatures N 1 1 0) := measurable_canonicalFeatures 0
  have hmap0 := (hlaw_χ 0).map_eq
  have hlin : IsLinearMeanFieldSetup P (Matrix.of fun _ _ : Fin 1 ↦ c)
      (Matrix.of fun _ _ : Fin 1 ↦ c0) (canonicalFeatures 0) := by
    refine ⟨hf0, hlin0.c_nonneg, hlin0.c0_nonneg, hlin0.c0_row_nonzero, hlin0.row_sum_le_one,
      ?_, ?_, ?_⟩
    · have hae : ∀ᵐ x ∂P.map (canonicalFeatures 0), ∀ m : Fin 1, x.influencerWeight m = c0 := by
        rw [hmap0]; simpa using hlin0.influencerWeight_ae_eq
      simpa using (ae_map_iff hf0.aemeasurable (measurableSet_scalarInfluencerWeight_eq c0)).mp hae
    · refine ⟨(AgentFeatures.measurable_threshold.comp hf0).aemeasurable, ?_⟩
      change P.map (AgentFeatures.threshold ∘ canonicalFeatures 0) = _
      rw [← Measure.map_map AgentFeatures.measurable_threshold hf0, hmap0]
      exact hlin0.hasLaw_threshold.map_eq
    · have hcomm_const : (fun ω : CanonicalSpace N 1 1 ↦ (canonicalFeatures 0 ω).community) =
          fun _ ↦ (0 : Fin 1) := by funext ω; exact Subsingleton.elim _ _
      rw [hcomm_const]
      exact indepFun_const_right _ (0 : Fin 1)
  have hinit : P.real {ω | (canonicalFeatures 0 ω).initOpinion = 1} = 0 := by
    have hm : MeasurableSet {x : AgentFeatures 1 1 | x.initOpinion = 1} :=
      measurableSet_eq_fun AgentFeatures.measurable_initOpinion measurable_const
    change P.real ((canonicalFeatures 0) ⁻¹' {x | x.initOpinion = 1}) = 0
    rw [← map_measureReal_apply hf0 hm, hmap0]
    exact scalarLinearFeatureMeasure_initOpinion_probReal c0
  have hX0 : ∀ᵐ ω ∂P, ∀ t : ℕ, canonicalInfluencers t ω = fadsInfluencerTrajectory T t := by
    have hmeas_traj : Measurable (fun ω : CanonicalSpace N 1 1 ↦ fun t ↦
        canonicalInfluencers t ω) := measurable_pi_iff.mpr measurable_canonicalInfluencers
    have hm_sing : MeasurableSet ({fadsInfluencerTrajectory T} : Set (ℕ → Fin 1 → Fin 2)) :=
      measurableSet_singleton _
    have hae_dirac : ∀ᵐ x ∂(fadsInfluencerMeasure T), x = fadsInfluencerTrajectory T :=
      (ae_dirac_iff hm_sing).mpr rfl
    rw [← hlaw_X0.map_eq, ae_map_iff hmeas_traj.aemeasurable hm_sing] at hae_dirac
    filter_upwards [hae_dirac] with ω hω t using congrFun hω t
  exact ae_mkvPublicOpinion_periodic_fluctuations hT hiid hclocks hlin hinit hX0

end PeriodicFluctuations

/-! ### Remark 4.2: Oscillation ratio and amplitude monotonicity in the cycle length -/

section OscillationAmplitude

/-- Exact proportionality $P^{\min}_\infty = c^T P^{\max}_\infty$. -/
theorem periodicLimInf_eq_pow_mul_periodicLimSup (c c0 : ℝ) (T : ℕ) :
    periodicLimInf c c0 T = c ^ T * periodicLimSup c c0 T := by
  dsimp only [periodicLimInf, periodicLimSup]; ring

/-- Asymptotic oscillation amplitude
$P^{\max}_\infty - P^{\min}_\infty = \frac{1 - c^T}{1 + c^T} \frac{c^0}{1 - c}$. -/
theorem periodicLimSup_sub_periodicLimInf (c c0 : ℝ) (T : ℕ) :
    periodicLimSup c c0 T - periodicLimInf c c0 T =
      ((1 - c ^ T) / (1 + c ^ T)) * (c0 / (1 - c)) := by
  dsimp only [periodicLimInf, periodicLimSup]; ring

/-- Longer switching periods yield nondecreasing asymptotic oscillation amplitude for
$c \in [0, 1)$ and $c^0 \ge 0$. -/
theorem periodicAmplitude_mono_period {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hc0_nonneg : 0 ≤ c0) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    periodicLimSup c c0 T₁ - periodicLimInf c c0 T₁ ≤
      periodicLimSup c c0 T₂ - periodicLimInf c c0 T₂ := by
  rw [periodicLimSup_sub_periodicLimInf, periodicLimSup_sub_periodicLimInf]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hc0_nonneg (sub_nonneg.mpr hc1.le))
  have hp1 : 0 < 1 + c ^ T₁ := by positivity
  have hp2 : 0 < 1 + c ^ T₂ := by positivity
  have hpow : c ^ T₂ ≤ c ^ T₁ := pow_le_pow_of_le_one hc0 hc1.le hT
  rw [div_le_div_iff₀ hp1 hp2]
  nlinarith

/-- Strictly longer switching periods yield strictly larger asymptotic oscillation amplitude
whenever $0 < c < 1$ and $c^0 > 0$. -/
theorem periodicAmplitude_strictMono_period {c c0 : ℝ} (hc_pos : 0 < c) (hc1 : c < 1)
    (hc0_pos : 0 < c0) {T₁ T₂ : ℕ} (hT : T₁ < T₂) :
    periodicLimSup c c0 T₁ - periodicLimInf c c0 T₁ <
      periodicLimSup c c0 T₂ - periodicLimInf c c0 T₂ := by
  rw [periodicLimSup_sub_periodicLimInf, periodicLimSup_sub_periodicLimInf]
  refine mul_lt_mul_of_pos_right ?_ (div_pos hc0_pos (sub_pos.mpr hc1))
  have hp1 : 0 < 1 + c ^ T₁ := by positivity
  have hp2 : 0 < 1 + c ^ T₂ := by positivity
  have hpow : c ^ T₂ < c ^ T₁ := pow_lt_pow_right_of_lt_one₀ hc_pos hc1 hT
  rw [div_lt_div_iff₀ hp1 hp2]
  nlinarith

end OscillationAmplitude

end Papers.arxiv_2306_16553
