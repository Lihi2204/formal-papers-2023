module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On a Dini
   type blow-up condition for nonlinear higher order differential inequalities",
   arXiv:2312.17326v1, https://arxiv.org/abs/2312.17326. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17326.Defs
public import Papers.arxiv_2312_17326.Examples
import Papers.arxiv_2312_17326.KellerOssermanDecay
import Papers.arxiv_2312_17326.TestFunctionEstimate

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Dini-Type Blow-Up Theorem and Unconditioned Specializations

Formalizes the main result of Kon'kov and Shishkov (`arXiv:2312.17326v1`), **Theorem 2.1**,
together with the unconditioned versions of **Lemma 3.2**,
**Theorem 3.1**, **Remark 2.1**, **Example 2.1**,
and **Example 2.2**, as well as concrete intended-domain non-vacuity checks.

## Main declarations

- `Papers.arxiv_2312_17326.lemma_3_2`: unconditional Lemma 3.2 combining `lemma_3_1` with Jensen's
  inequality on half-annuli.
- `Papers.arxiv_2312_17326.theorem_3_1`: unconditional Theorem 3.1 ($L^1$ ball-average decay
  under the upper Keller–Osserman-type condition).
- `Papers.arxiv_2312_17326.remark_2_1`: unconditional Remark 2.1 (triviality of global weak
  solutions in dimension $1 \le n \le m$).
- `Papers.arxiv_2312_17326.theorem_2_1`: **Theorem 2.1**, proving that for
  $n > m \ge 1$ under both Dini-type integral conditions, every global weak solution of
  $\sum_{|\alpha| = m} \partial^\alpha a_\alpha(x, u) \ge g(|u|)$ in $\mathbb{R}^n$ is trivial.
- `Papers.arxiv_2312_17326.example_2_1`: unconditional Example 2.1.
- `Papers.arxiv_2312_17326.example_2_2`: unconditional Example 2.2.
- `Papers.arxiv_2312_17326.nonVacuity_theorem_2_1_zero_solution`: joint satisfiability witness
  showing all hypotheses of `theorem_2_1` hold simultaneously on a concrete operator and solution.

## Source correspondence

- `main.tex`, Section 2 and Section 3 (Theorem 3.1, Lemma 3.2, and proof of Theorem 2.1).
- Target source version: `arXiv:2312.17326v1`.

## Formalization Notes

See `README.md#formalization-notes` regarding Example 2.2 for $\mu > 0$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2312_17326

/-! ### Unconditioned Section 3 Prerequisites and Remark 2.1 -/

/-- **Lemma 3.2**: There exist positive constants `C, σ` depending only on `A`, `m`, and `n` such
that for any Carathéodory coefficients `a` with linear growth bound `A`, any admissible nonlinearity
`g`, and any global weak solution `u` of `∑_{|α|=m} ∂^α a_α(x, u) ≥ g(|u|)`,
$$E(r) - E(r/2) \ge C r^n g\!\left(\frac{\sigma}{r^{n-m}} E(r/2)\right)$$
for all $r > 0$. -/
theorem lemma_3_2 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {A : ℝ} (hA : 0 < A) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧
      ∀ {a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        (∀ α, IsCaratheodory (a α)) →
        HasLinearGrowthBound A a →
        ∀ {g : ℝ → ℝ}, AdmissibleNonlinearity g →
        ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
        IsGlobalWeakSolution m a g u →
        ∀ r : ℝ, 0 < r →
          C * r ^ n * g (σ / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2)) ≤
            ballEnergy g u r - ballEnergy g u (r / 2) := by
  obtain ⟨C₀, hC₀_pos, hL31⟩ := lemma_3_1 hm hA
  let κ : ℝ := (1 - (1 / 2 : ℝ) ^ n) * unitBallVolume n
  have hpow_half : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hn
  have hκ_pos : 0 < κ := mul_pos (by linarith) (unitBallVolume_pos hn)
  refine ⟨κ, C₀ / (κ * (2 : ℝ) ^ m), hκ_pos, by positivity,
    fun {a} ha_meas ha_bound {g} hg {u} hu r hr ↦ ?_⟩
  let A_ann : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2)
  have hvol_ann : volume.real A_ann = κ * r ^ n := volume_real_annulus_half hn hr
  have hshell := hL31 ha_meas ha_bound hg hu (r / 2) r (by linarith) (by linarith) (by linarith)
  have hsub_half : r - r / 2 = r / 2 := by ring
  rw [hsub_half] at hshell
  have havg_ge :
      C₀ / (κ * (2 : ℝ) ^ m) / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2) ≤
        (∫ x in A_ann, |u x| ∂volume) / volume.real A_ann := by
    rw [hvol_ann, le_div_iff₀ (mul_pos hκ_pos (pow_pos hr n))]
    have hrpow : r ^ ((n : ℝ) - m) = r ^ n / r ^ m := by
      rw [Real.rpow_sub hr, Real.rpow_natCast, Real.rpow_natCast]
    have halg : C₀ / (κ * (2 : ℝ) ^ m) / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2) *
        (κ * r ^ n) = C₀ * (r / 2) ^ m * ballEnergy g u (r / 2) := by
      rw [hrpow, div_pow]
      have hκ_ne : κ ≠ 0 := hκ_pos.ne'
      have hrn_ne : r ^ n ≠ 0 := (pow_pos hr n).ne'
      have hrm_ne : r ^ m ≠ 0 := (pow_pos hr m).ne'
      have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hκ_ne, hrn_ne, hrm_ne, h2m_ne]
    rw [halg]
    exact hshell
  have harg_nonneg :
      0 ≤ C₀ / (κ * (2 : ℝ) ^ m) / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2) := by
    have : 0 < r ^ ((n : ℝ) - m) := Real.rpow_pos_of_pos hr _
    exact mul_nonneg (by positivity) (ballEnergy_nonneg hg u (r / 2))
  have hg_mono :
      g (C₀ / (κ * (2 : ℝ) ^ m) / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2)) ≤
        g ((∫ x in A_ann, |u x| ∂volume) / volume.real A_ann) :=
    hg.mono harg_nonneg havg_ge
  rw [hvol_ann] at hg_mono
  have hj := jensen_annulus_half hn hr hg hu.1 hu.2.1
  rw [hvol_ann] at hj
  calc
    κ * r ^ n * g (C₀ / (κ * (2 : ℝ) ^ m) / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2))
      ≤ κ * r ^ n * g ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2), |u x| ∂volume) / (κ * r ^ n)) :=
        mul_le_mul_of_nonneg_left hg_mono (mul_pos hκ_pos (pow_pos hr n)).le
    _ ≤ ballEnergy g u r - ballEnergy g u (r / 2) := hj

/-- **Theorem 3.1**: Under the upper Dini-type condition (2.1),
$\lim_{r \to \infty} r^{-n} \int_{B_r} |u| \, dx = 0$ for every global weak solution $u$. -/
theorem theorem_3_1 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {A : ℝ}
    {a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (ha_meas : ∀ α, IsCaratheodory (a α))
    (ha_bound : HasLinearGrowthBound A a)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    (hDini : DiniUpperCondition m g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGlobalWeakSolution m a g u) :
    Tendsto (fun r : ℝ ↦ (1 / r ^ n) *
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, |u x| ∂volume)
      atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀_pos, hL31⟩ := lemma_3_1 hm ha_bound.1
  exact theorem_3_1_of_shell_estimate hn hm hg hDini hu.1 hu.2.1
    ⟨C₀, hC₀_pos, hL31 ha_meas ha_bound hg hu⟩

/-- **Remark 2.1**: In dimension $1 \le n \le m$, the upper Dini-type condition
(2.1) alone forces every global weak solution of (1.1) to be trivial. -/
theorem remark_2_1 {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {A : ℝ}
    {a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (ha_meas : ∀ α, IsCaratheodory (a α))
    (ha_bound : HasLinearGrowthBound A a)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    (hDini : DiniUpperCondition m g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGlobalWeakSolution m a g u) :
    IsTrivialSolution u := by
  obtain ⟨C₀, hC₀_pos, hL31⟩ := lemma_3_1 (hn.trans hnm) ha_bound.1
  exact remark_2_1_of_shell_estimate hn hnm hg hDini hu.1 hu.2.1
    ⟨C₀, hC₀_pos, hL31 ha_meas ha_bound hg hu⟩

/-! ### Private Helpers for Theorem 2.1 -/

private lemma critExp_gt_one {m n : ℕ} (hm : 1 ≤ m) (hnm : m < n) :
    1 < (n : ℝ) / ((n : ℝ) - m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub_pos : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (Nat.cast_lt.mpr hnm)
  rw [one_lt_div hsub_pos]
  linarith

private lemma auxRatio_nonneg {m n : ℕ} {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    {ζ : ℝ} (hζ : 0 < ζ) :
    0 ≤ auxRatio m n g ζ := by
  rw [auxRatio_def]
  exact div_nonneg (hg.nonneg_of_nonneg hζ.le) (Real.rpow_nonneg hζ.le _)

private lemma lowerEnvelopeRatio_bounds {m n : ℕ} (hnm : m < n)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g) {ζ : ℝ} (hζ : 0 < ζ) :
    (1 / (2 : ℝ) ^ n) * auxRatio m n g ζ ≤ lowerEnvelopeRatio m n g ζ ∧
      lowerEnvelopeRatio m n g ζ ≤ auxRatio m n g ζ := by
  have hsub_pos : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (Nat.cast_lt.mpr hnm)
  have hpow2 : (1 : ℝ) < (2 : ℝ) ^ (n - m) :=
    one_lt_pow₀ (by norm_num) (Nat.sub_ne_zero_of_lt hnm)
  have hmid_mem : ((1 + (2 : ℝ) ^ (n - m)) / 2) * ζ ∈
      Ioo ζ ((2 : ℝ) ^ (n - m) * ζ) := by
    constructor <;> nlinarith
  have hne : (auxRatio m n g '' Ioo ζ ((2 : ℝ) ^ (n - m) * ζ)).Nonempty :=
    ⟨_, ⟨_, hmid_mem, rfl⟩⟩
  have hbdd : BddBelow (auxRatio m n g '' Ioo ζ ((2 : ℝ) ^ (n - m) * ζ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact auxRatio_nonneg hg (hζ.trans hy.1)
  have hexp_eq : ((n - m : ℕ) : ℝ) * ((n : ℝ) / ((n : ℝ) - m)) = (n : ℝ) := by
    rw [Nat.cast_sub hnm.le]
    field_simp [hsub_pos.ne']
  have hlow : (1 / (2 : ℝ) ^ n) * auxRatio m n g ζ ≤ lowerEnvelopeRatio m n g ζ := by
    rw [lowerEnvelopeRatio_def]
    refine le_csInf hne ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy_pos : 0 < y := hζ.trans hy.1
    have hgy : g ζ ≤ g y := hg.mono hζ.le hy.1.le
    have hypow : y ^ ((n : ℝ) / ((n : ℝ) - m)) ≤
        (2 : ℝ) ^ n * ζ ^ ((n : ℝ) / ((n : ℝ) - m)) := by
      have h1 : y ^ ((n : ℝ) / ((n : ℝ) - m)) ≤
          ((2 : ℝ) ^ (n - m) * ζ) ^ ((n : ℝ) / ((n : ℝ) - m)) :=
        Real.rpow_le_rpow hy_pos.le hy.2.le (by positivity)
      rw [Real.mul_rpow (by positivity) hζ.le, ← Real.rpow_natCast (2 : ℝ) (n - m),
        ← Real.rpow_mul (by positivity), hexp_eq, Real.rpow_natCast] at h1
      exact h1
    rw [auxRatio_def, auxRatio_def]
    calc
      (1 / (2 : ℝ) ^ n) * (g ζ / ζ ^ ((n : ℝ) / ((n : ℝ) - m)))
        = g ζ / ((2 : ℝ) ^ n * ζ ^ ((n : ℝ) / ((n : ℝ) - m))) := by ring
      _ ≤ g y / y ^ ((n : ℝ) / ((n : ℝ) - m)) :=
          div_le_div₀ (hg.nonneg_of_nonneg hy_pos.le) hgy
            (Real.rpow_pos_of_pos hy_pos _) hypow
  have hup : lowerEnvelopeRatio m n g ζ ≤ auxRatio m n g ζ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont : ContinuousAt (auxRatio m n g) ζ := by
      have hfun : auxRatio m n g = fun t : ℝ ↦ g t / t ^ ((n : ℝ) / ((n : ℝ) - m)) :=
        funext (auxRatio_def m n g)
      rw [hfun]
      have hcg : ContinuousAt g ζ :=
        hg.2.2.1.continuousAt (Ici_mem_nhds hζ)
      have hcp : ContinuousAt (fun t : ℝ ↦ t ^ ((n : ℝ) / ((n : ℝ) - m))) ζ :=
        Real.continuousAt_rpow_const _ _ (Or.inl hζ.ne')
      exact hcg.div hcp (Real.rpow_pos_of_pos hζ _).ne'
    have hev_lt : ∀ᶠ y : ℝ in 𝓝[>] ζ, auxRatio m n g y < auxRatio m n g ζ + ε :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (lt_add_of_pos_right _ hε))
    have hev_mem : ∀ᶠ y : ℝ in 𝓝[>] ζ, y ∈ Ioo ζ ((2 : ℝ) ^ (n - m) * ζ) :=
      Ioo_mem_nhdsGT (by nlinarith)
    obtain ⟨y, hy_lt, hy_mem⟩ := (hev_lt.and hev_mem).exists
    exact (csInf_le hbdd ⟨y, hy_mem, rfl⟩).trans hy_lt.le
  exact ⟨hlow, hup⟩

private lemma lowerEnvelopeRatio_measurable_Ioi {m n : ℕ} (hnm : m < n)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g) :
    Measurable fun x : Ioi (0 : ℝ) ↦ lowerEnvelopeRatio m n g x.1 := by
  refine measurable_of_Iio fun c ↦ ?_
  refine IsOpen.measurableSet ?_
  rw [isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_preimage, mem_Iio] at hx
  have hx_pos : 0 < x.1 := x.2
  have hpow2 : (1 : ℝ) < (2 : ℝ) ^ (n - m) :=
    one_lt_pow₀ (by norm_num) (Nat.sub_ne_zero_of_lt hnm)
  have hne : (auxRatio m n g '' Ioo x.1 ((2 : ℝ) ^ (n - m) * x.1)).Nonempty :=
    ⟨auxRatio m n g (((1 + (2 : ℝ) ^ (n - m)) / 2) * x.1),
      ⟨((1 + (2 : ℝ) ^ (n - m)) / 2) * x.1, ⟨by nlinarith, by nlinarith⟩, rfl⟩⟩
  have hbdd : BddBelow (auxRatio m n g '' Ioo x.1 ((2 : ℝ) ^ (n - m) * x.1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact auxRatio_nonneg hg (hx_pos.trans hy.1)
  rw [lowerEnvelopeRatio_def, csInf_lt_iff hbdd hne] at hx
  obtain ⟨_, ⟨y, hy_mem, rfl⟩, hy_lt⟩ := hx
  have hopen_sub : IsOpen {z : Ioi (0 : ℝ) | z.1 < y ∧ y < (2 : ℝ) ^ (n - m) * z.1} :=
    (isOpen_lt continuous_subtype_val continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val))
  refine Filter.mem_of_superset (hopen_sub.mem_nhds hy_mem) fun z hz ↦ ?_
  simp only [mem_preimage, mem_Iio]
  have hbdd_z : BddBelow (auxRatio m n g '' Ioo z.1 ((2 : ℝ) ^ (n - m) * z.1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact auxRatio_nonneg hg (z.2.trans hw.1)
  rw [lowerEnvelopeRatio_def]
  exact (csInf_le hbdd_z ⟨y, hz, rfl⟩).trans_lt hy_lt

private lemma lowerEnvelopeRatio_integrableOn {m n : ℕ} (hnm : m < n)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g) {σ a b : ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun ζ : ℝ ↦ lowerEnvelopeRatio m n g (σ * ζ) / ζ) (Ioc a b) volume := by
  have hg_cont : ContinuousOn g (Icc (σ * a) (σ * b)) :=
    hg.2.2.1.mono fun x hx ↦ (mul_pos hσ ha).le.trans hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hM_nonneg : 0 ≤ M :=
    (abs_nonneg (g (σ * a))).trans (hM (σ * a) ⟨le_rfl, mul_le_mul_of_nonneg_left hab hσ.le⟩)
  have hmeas_sub : Measurable fun x : Ioi (0 : ℝ) ↦ lowerEnvelopeRatio m n g x.1 :=
    lowerEnvelopeRatio_measurable_Ioi hnm hg
  let c₀ : ℝ := σ * a / 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hmeas_fun : AEStronglyMeasurable
      (fun ζ : ℝ ↦ lowerEnvelopeRatio m n g (σ * ζ) / ζ) (volume.restrict (Ioc a b)) := by
    have hmap : Measurable fun ζ : ℝ ↦
        (⟨max (σ * ζ) c₀, Set.mem_Ioi.mpr (hc₀_pos.trans_le (le_max_right _ _))⟩ : Ioi (0 : ℝ)) :=
      ((continuous_const.mul continuous_id).max continuous_const).measurable.subtype_mk
    have hcomp := (hmeas_sub.comp hmap).div measurable_id
    refine hcomp.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ζ hζ
    change lowerEnvelopeRatio m n g (max (σ * ζ) c₀) / ζ = lowerEnvelopeRatio m n g (σ * ζ) / ζ
    have hc₀_le : c₀ ≤ σ * a := half_le_self (mul_pos hσ ha).le
    have h1 : σ * a ≤ σ * ζ := mul_le_mul_of_nonneg_left hζ.1.le hσ.le
    rw [max_eq_left (hc₀_le.trans h1)]
  let q : ℝ := (n : ℝ) / ((n : ℝ) - m)
  refine Integrable.mono'
    (integrableOn_const (C := M / (σ * a) ^ q / a)
      (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top))
    hmeas_fun ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ζ hζ
  have hζ_pos : 0 < ζ := ha.trans hζ.1
  have hσζ_pos : 0 < σ * ζ := mul_pos hσ hζ_pos
  obtain ⟨hlow, hup⟩ := lowerEnvelopeRatio_bounds hnm hg hσζ_pos
  have hnonneg : 0 ≤ lowerEnvelopeRatio m n g (σ * ζ) / ζ :=
    div_nonneg ((mul_nonneg (by positivity) (auxRatio_nonneg hg hσζ_pos)).trans hlow) hζ_pos.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hmem_Icc : σ * ζ ∈ Icc (σ * a) (σ * b) :=
    ⟨mul_le_mul_of_nonneg_left hζ.1.le hσ.le, mul_le_mul_of_nonneg_left hζ.2 hσ.le⟩
  have hg_le : g (σ * ζ) ≤ M :=
    (le_abs_self _).trans (hM (σ * ζ) hmem_Icc)
  have hsub_pos : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (Nat.cast_lt.mpr hnm)
  have hpow_ge : (σ * a) ^ q ≤ (σ * ζ) ^ q :=
    Real.rpow_le_rpow (mul_pos hσ ha).le (mul_le_mul_of_nonneg_left hζ.1.le hσ.le) (by positivity)
  have haux_le : auxRatio m n g (σ * ζ) ≤ M / (σ * a) ^ q := by
    rw [auxRatio_def]
    exact div_le_div₀ hM_nonneg hg_le (Real.rpow_pos_of_pos (mul_pos hσ ha) _) hpow_ge
  exact div_le_div₀ (by positivity) (hup.trans haux_le) ha hζ.1.le

private lemma lowerEnvelopeRatio_intervalIntegrable {m n : ℕ} (hnm : m < n)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g) {σ x y : ℝ}
    (hσ : 0 < σ) (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun ζ : ℝ ↦ lowerEnvelopeRatio m n g (σ * ζ) / ζ) volume x y := by
  rcases le_total x y with hxy | hyx
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
      (lowerEnvelopeRatio_integrableOn hnm hg hσ hx hxy)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hyx).mpr
      (lowerEnvelopeRatio_integrableOn hnm hg hσ hy hyx)).symm

private lemma lowerEnvelopeRatio_intervalIntegral_nonpos_of_le {m n : ℕ} (hnm : m < n)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g) {σ x y : ℝ}
    (hσ : 0 < σ) (hx : 0 < x) (hxy : x ≤ y) :
    ∫ ζ in y..x, lowerEnvelopeRatio m n g (σ * ζ) / ζ ≤ 0 := by
  rw [intervalIntegral.integral_symm, neg_nonpos]
  refine intervalIntegral.integral_nonneg hxy fun ζ hζ ↦ ?_
  have hζ_pos : 0 < ζ := hx.trans_le hζ.1
  have hσζ_pos : 0 < σ * ζ := mul_pos hσ hζ_pos
  have hlow := (lowerEnvelopeRatio_bounds hnm hg hσζ_pos).1
  exact div_nonneg ((mul_nonneg (by positivity) (auxRatio_nonneg hg hσζ_pos)).trans hlow) hζ_pos.le

private lemma single_dyadic_step_integral {n m : ℕ} (hm : 1 ≤ m) (hnm : m < n)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgu_loc : LocallyIntegrable (fun x ↦ g |u x|) volume)
    {C₂ σ' : ℝ} (hC₂ : 0 < C₂) (hσ' : 0 < σ')
    (hL32 : ∀ r : ℝ, 0 < r →
      C₂ * r ^ n * g (σ' / r ^ ((n : ℝ) - m) * ballEnergy g u (r / 2)) ≤
        ballEnergy g u r - ballEnergy g u (r / 2))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hE₀ : 0 < ballEnergy g u r₀)
    {j : ℕ}
    (hj : j ∈ descentIndices m g u r₀) :
    let q : ℝ := (n : ℝ) / ((n : ℝ) - m)
    let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * r₀
    let φ : ℕ → ℝ := fun k ↦ ballEnergy g u (r k) / (r k) ^ (n - m)
    let σ : ℝ := σ' / (2 : ℝ) ^ (n - m)
    let C₃ : ℝ := (1 / (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ (n - m)) * C₂ * (2 : ℝ) ^ n * σ ^ q
    C₃ * ∫ ζ in φ (j + 1)..φ j, lowerEnvelopeRatio m n g (σ * ζ) / ζ ≤
      ∫ ζ in ballEnergy g u (r j)..ballEnergy g u (r (j + 1)), ζ ^ (-q) := by
  intro q r φ σ C₃
  have hsub_pos : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (Nat.cast_lt.mpr hnm)
  have hq_gt : 1 < q := critExp_gt_one hm hnm
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt
  have hrj_pos : 0 < r j := by positivity
  have hrj1_pos : 0 < r (j + 1) := by positivity
  have hrj_le : r₀ ≤ r j := by
    dsimp only [r]
    calc
      r₀ = 1 * r₀ := (one_mul r₀).symm
      _ ≤ (2 : ℝ) ^ j * r₀ := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) hr₀.le
  have hrj_lt_rj1 : r j ≤ r (j + 1) := by
    dsimp only [r]
    rw [pow_succ']
    linarith
  have hEj_pos : 0 < ballEnergy g u (r j) :=
    hE₀.trans_le (ballEnergy_mono hg hgu_loc hrj_le)
  have hEj_le_Ej1 : ballEnergy g u (r j) ≤ ballEnergy g u (r (j + 1)) :=
    ballEnergy_mono hg hgu_loc hrj_lt_rj1
  have hEj1_pos : 0 < ballEnergy g u (r (j + 1)) := hEj_pos.trans_le hEj_le_Ej1
  have hφj_pos : 0 < φ j := div_pos hEj_pos (pow_pos hrj_pos _)
  have hφj1_pos : 0 < φ (j + 1) := div_pos hEj1_pos (pow_pos hrj1_pos _)
  rw [descentIndices_def] at hj
  have hφ_lt : φ (j + 1) < φ j := hj
  have hr_succ_eq : r (j + 1) = 2 * r j := by
    dsimp only [r]
    rw [pow_succ']
    ring
  have hEj1_le_2Ej : ballEnergy g u (r (j + 1)) ≤ (2 : ℝ) ^ (n - m) * ballEnergy g u (r j) := by
    have h1 : φ (j + 1) ≤ φ j := hφ_lt.le
    dsimp only [φ] at h1
    rw [hr_succ_eq, mul_pow] at h1
    have hden_pos : 0 < (2 : ℝ) ^ (n - m) * (r j) ^ (n - m) := by positivity
    rw [div_le_div_iff₀ hden_pos (pow_pos hrj_pos _)] at h1
    have hcancel : ballEnergy g u (2 * r j) * (r j) ^ (n - m) ≤
        ((2 : ℝ) ^ (n - m) * ballEnergy g u (r j)) * (r j) ^ (n - m) := by
      calc
        ballEnergy g u (2 * r j) * (r j) ^ (n - m)
          ≤ ballEnergy g u (r j) * ((2 : ℝ) ^ (n - m) * (r j) ^ (n - m)) := h1
        _ = ((2 : ℝ) ^ (n - m) * ballEnergy g u (r j)) * (r j) ^ (n - m) := by ring
    rw [hr_succ_eq]
    exact le_of_mul_le_mul_right hcancel (pow_pos hrj_pos _)
  have hφj_le_2φj1 : φ j ≤ (2 : ℝ) ^ (n - m) * φ (j + 1) := by
    change ballEnergy g u (r j) / (r j) ^ (n - m) ≤
      (2 : ℝ) ^ (n - m) * (ballEnergy g u (r (j + 1)) / (r (j + 1)) ^ (n - m))
    have h2r_pow : (2 * r j) ^ (n - m) = (2 : ℝ) ^ (n - m) * (r j) ^ (n - m) :=
      mul_pow 2 (r j) (n - m)
    rw [hr_succ_eq, h2r_pow, mul_div_assoc', div_le_div_iff₀ (pow_pos hrj_pos _)
      (mul_pos (by positivity) (pow_pos hrj_pos _))]
    calc
      ballEnergy g u (r j) * ((2 : ℝ) ^ (n - m) * (r j) ^ (n - m))
        ≤ ballEnergy g u (2 * r j) * ((2 : ℝ) ^ (n - m) * (r j) ^ (n - m)) :=
            mul_le_mul_of_nonneg_right (hr_succ_eq ▸ hEj_le_Ej1) (by positivity)
      _ = (2 : ℝ) ^ (n - m) * ballEnergy g u (2 * r j) * (r j) ^ (n - m) := by ring
  have hexp_eq : ((n - m : ℕ) : ℝ) * q = (n : ℝ) := by
    dsimp only [q]
    rw [Nat.cast_sub hnm.le]
    field_simp [hsub_pos.ne']
  have hleft_int : (1 / (2 : ℝ) ^ n) * (ballEnergy g u (r (j + 1)) - ballEnergy g u (r j)) /
      (ballEnergy g u (r j)) ^ q ≤
      ∫ ζ in ballEnergy g u (r j)..ballEnergy g u (r (j + 1)), ζ ^ (-q) := by
    have hcont : ContinuousOn (fun ζ : ℝ ↦ ζ ^ (-q))
        (uIcc (ballEnergy g u (r j)) (ballEnergy g u (r (j + 1)))) := by
      rw [uIcc_of_le hEj_le_Ej1]
      exact fun ζ hζ ↦ (Real.continuousAt_rpow_const _ _
        (Or.inl (hEj_pos.trans_le hζ.1).ne')).continuousWithinAt
    have hmin_bound : ∀ ζ ∈ Icc (ballEnergy g u (r j)) (ballEnergy g u (r (j + 1))),
        (1 / (2 : ℝ) ^ n) / (ballEnergy g u (r j)) ^ q ≤ ζ ^ (-q) := by
      intro ζ hζ
      have hζ_pos : 0 < ζ := hEj_pos.trans_le hζ.1
      have hζ_le : ζ ≤ (2 : ℝ) ^ (n - m) * ballEnergy g u (r j) := hζ.2.trans hEj1_le_2Ej
      have hpow_le : ζ ^ q ≤ (2 : ℝ) ^ n * (ballEnergy g u (r j)) ^ q := by
        have h1 := Real.rpow_le_rpow hζ_pos.le hζ_le hq_pos.le
        rw [Real.mul_rpow (by positivity) hEj_pos.le, ← Real.rpow_natCast (2 : ℝ) (n - m),
          ← Real.rpow_mul (by positivity), hexp_eq, Real.rpow_natCast] at h1
        exact h1
      rw [Real.rpow_neg hζ_pos.le]
      calc
        (1 / (2 : ℝ) ^ n) / (ballEnergy g u (r j)) ^ q
          = ((2 : ℝ) ^ n * (ballEnergy g u (r j)) ^ q)⁻¹ := by ring
        _ ≤ (ζ ^ q)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hζ_pos _) hpow_le
    have hconst_int := intervalIntegral.integral_mono_on (μ := volume) hEj_le_Ej1
      intervalIntegrable_const hcont.intervalIntegrable hmin_bound
    rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_int
    calc
      (1 / (2 : ℝ) ^ n) * (ballEnergy g u (r (j + 1)) - ballEnergy g u (r j)) /
          (ballEnergy g u (r j)) ^ q
        = (ballEnergy g u (r (j + 1)) - ballEnergy g u (r j)) *
            ((1 / (2 : ℝ) ^ n) / (ballEnergy g u (r j)) ^ q) := by ring
      _ ≤ ∫ ζ in ballEnergy g u (r j)..ballEnergy g u (r (j + 1)), ζ ^ (-q) := hconst_int
  have hσ_pos : 0 < σ := by positivity
  have hright_int : ∫ ζ in φ (j + 1)..φ j, lowerEnvelopeRatio m n g (σ * ζ) / ζ ≤
      (2 : ℝ) ^ (n - m) * ((auxRatio m n g (σ * φ j) / φ j) * (φ j - φ (j + 1))) := by
    have hint_env : IntervalIntegrable
        (fun ζ : ℝ ↦ lowerEnvelopeRatio m n g (σ * ζ) / ζ) volume (φ (j + 1)) (φ j) :=
      lowerEnvelopeRatio_intervalIntegrable hnm hg hσ_pos hφj1_pos hφj_pos
    rw [intervalIntegral.integral_of_le hφ_lt.le]
    have hconst_eq :
        (2 : ℝ) ^ (n - m) * ((auxRatio m n g (σ * φ j) / φ j) * (φ j - φ (j + 1))) =
        ∫ _ in Ioc (φ (j + 1)) (φ j), (2 : ℝ) ^ (n - m) * (auxRatio m n g (σ * φ j) / φ j) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    rw [hconst_eq]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hφ_lt.le).mp hint_env)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top))
      measurableSet_Ioc fun ζ hζ ↦ ?_
    have hζ_pos : 0 < ζ := hφj1_pos.trans hζ.1
    have hσζ_pos : 0 < σ * ζ := mul_pos hσ_pos hζ_pos
    have hφj_le_2ζ : φ j ≤ (2 : ℝ) ^ (n - m) * ζ :=
      hφj_le_2φj1.trans (mul_le_mul_of_nonneg_left hζ.1.le (by positivity))
    have hcs : lowerEnvelopeRatio m n g (σ * ζ) ≤ auxRatio m n g (σ * φ j) := by
      rcases eq_or_lt_of_le hζ.2 with rfl | hζ_lt
      · exact (lowerEnvelopeRatio_bounds hnm hg hσζ_pos).2
      · have hmem_ioo : σ * φ j ∈ Ioo (σ * ζ) ((2 : ℝ) ^ (n - m) * (σ * ζ)) := by
          refine ⟨mul_lt_mul_of_pos_left hζ_lt hσ_pos, ?_⟩
          have h1 : φ j < (2 : ℝ) ^ (n - m) * ζ :=
            hφj_le_2φj1.trans_lt (mul_lt_mul_of_pos_left hζ.1 (by positivity))
          nlinarith
        have hbdd : BddBelow (auxRatio m n g '' Ioo (σ * ζ) ((2 : ℝ) ^ (n - m) * (σ * ζ))) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          exact auxRatio_nonneg hg (hσζ_pos.trans hy.1)
        rw [lowerEnvelopeRatio_def]
        exact csInf_le hbdd ⟨σ * φ j, hmem_ioo, rfl⟩
    have hinv_le : (1 : ℝ) / ζ ≤ (2 : ℝ) ^ (n - m) / φ j := by
      rw [div_le_div_iff₀ hζ_pos hφj_pos, one_mul]
      exact hφj_le_2ζ
    calc
      lowerEnvelopeRatio m n g (σ * ζ) / ζ
        = lowerEnvelopeRatio m n g (σ * ζ) * (1 / ζ) := by ring
      _ ≤ auxRatio m n g (σ * φ j) * ((2 : ℝ) ^ (n - m) / φ j) :=
          mul_le_mul hcs hinv_le (by positivity) (auxRatio_nonneg hg (mul_pos hσ_pos hφj_pos))
      _ = (2 : ℝ) ^ (n - m) * (auxRatio m n g (σ * φ j) / φ j) := by ring
  have h32_step := hL32 (r (j + 1)) hrj1_pos
  have hr_half : r (j + 1) / 2 = r j := by
    rw [hr_succ_eq]
    ring
  rw [hr_half] at h32_step
  have harg_eq : σ' / (r (j + 1)) ^ ((n : ℝ) - m) * ballEnergy g u (r j) = σ * φ j := by
    rw [hr_succ_eq, ← Nat.cast_sub hnm.le, Real.rpow_natCast, mul_pow]
    dsimp only [σ, φ]
    have h2ne : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
    have hrne : (r j) ^ (n - m) ≠ 0 := by positivity
    field_simp [h2ne, hrne]
  rw [harg_eq] at h32_step
  have hC₃_nonneg : 0 ≤ C₃ := by positivity
  have h1_ge_diff : (φ j - φ (j + 1)) / φ j ≤ 1 := by
    rw [div_le_one hφj_pos]
    linarith
  have haux_nonneg : 0 ≤ auxRatio m n g (σ * φ j) := auxRatio_nonneg hg (mul_pos hσ_pos hφj_pos)
  have hmid_alg :
      C₃ * ((2 : ℝ) ^ (n - m) * ((auxRatio m n g (σ * φ j) / φ j) * (φ j - φ (j + 1)))) ≤
      (1 / (2 : ℝ) ^ n) * (ballEnergy g u (r (j + 1)) - ballEnergy g u (r j)) /
        (ballEnergy g u (r j)) ^ q := by
    have hstep1 : (auxRatio m n g (σ * φ j) / φ j) * (φ j - φ (j + 1)) ≤
        auxRatio m n g (σ * φ j) := by
      have : (auxRatio m n g (σ * φ j) / φ j) * (φ j - φ (j + 1)) =
          auxRatio m n g (σ * φ j) * ((φ j - φ (j + 1)) / φ j) := by ring
      rw [this]
      exact mul_le_of_le_one_right haux_nonneg h1_ge_diff
    have hEj_pow_eq : (ballEnergy g u (r j)) ^ q = (φ j) ^ q * (r j) ^ n := by
      dsimp only [φ]
      rw [Real.div_rpow hEj_pos.le (pow_nonneg hrj_pos.le _), ← Real.rpow_natCast (r j) (n - m),
        ← Real.rpow_mul hrj_pos.le, hexp_eq, Real.rpow_natCast]
      have hrne : (r j) ^ n ≠ 0 := (pow_pos hrj_pos n).ne'
      field_simp [hrne]
    have hσ_rpow : σ ^ q * auxRatio m n g (σ * φ j) =
        g (σ * φ j) / (φ j) ^ q := by
      rw [auxRatio_def, Real.mul_rpow hσ_pos.le hφj_pos.le]
      dsimp only [q]
      have hσq_ne : σ ^ ((n : ℝ) / ((n : ℝ) - m)) ≠ 0 :=
        (Real.rpow_pos_of_pos hσ_pos _).ne'
      have hφq_ne : (φ j) ^ ((n : ℝ) / ((n : ℝ) - m)) ≠ 0 :=
        (Real.rpow_pos_of_pos hφj_pos _).ne'
      field_simp [hσq_ne, hφq_ne]
    have h2nm_ne : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
    calc
      C₃ * ((2 : ℝ) ^ (n - m) * ((auxRatio m n g (σ * φ j) / φ j) * (φ j - φ (j + 1))))
        ≤ C₃ * ((2 : ℝ) ^ (n - m) * auxRatio m n g (σ * φ j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep1 (by positivity)) hC₃_nonneg
      _ = (1 / (2 : ℝ) ^ n) * C₂ * (2 : ℝ) ^ n * (σ ^ q * auxRatio m n g (σ * φ j)) := by
          dsimp only [C₃]
          field_simp [h2nm_ne]
      _ = (1 / (2 : ℝ) ^ n) * (C₂ * (2 * r j) ^ n * g (σ * φ j)) /
            ((φ j) ^ q * (r j) ^ n) := by
          rw [hσ_rpow, mul_pow]
          have hφq_ne : (φ j) ^ q ≠ 0 := (Real.rpow_pos_of_pos hφj_pos q).ne'
          have hrne : (r j) ^ n ≠ 0 := (pow_pos hrj_pos n).ne'
          field_simp [hφq_ne, hrne]
      _ ≤ (1 / (2 : ℝ) ^ n) * (ballEnergy g u (r (j + 1)) - ballEnergy g u (r j)) /
            (ballEnergy g u (r j)) ^ q := by
          rw [hEj_pow_eq, ← hr_succ_eq]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h32_step (by positivity))
            (mul_nonneg (Real.rpow_nonneg hφj_pos.le q) (pow_nonneg hrj_pos.le n))
  exact (mul_le_mul_of_nonneg_left hright_int hC₃_nonneg).trans (hmid_alg.trans hleft_int)

private lemma rpow_neg_q_integral_le {m n : ℕ} (hm : 1 ≤ m) (hnm : m < n)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ ζ in a..b, ζ ^ (-((n : ℝ) / ((n : ℝ) - m))) ≤
      ((n : ℝ) - m) / m * a ^ (-((m : ℝ) / ((n : ℝ) - m))) := by
  set q : ℝ := (n : ℝ) / ((n : ℝ) - m)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub_pos : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (Nat.cast_lt.mpr hnm)
  have hq_gt : 1 < q := critExp_gt_one hm hnm
  have hexp_eq : -q + 1 = -((m : ℝ) / ((n : ℝ) - m)) := by
    dsimp only [q]
    field_simp [hsub_pos.ne']
    ring
  have hftc : ∫ ζ in a..b, ζ ^ (-q) =
      (b ^ (-q + 1) - a ^ (-q + 1)) / (-q + 1) :=
    integral_rpow (Or.inr ⟨by linarith, by
      rw [uIcc_of_le hab]
      intro hmem
      linarith [hmem.1]⟩)
  rw [hftc, hexp_eq]
  have hb_pos : 0 < b := ha.trans_le hab
  have hb_nonneg : 0 ≤ b ^ (-((m : ℝ) / ((n : ℝ) - m))) := Real.rpow_nonneg hb_pos.le _
  calc
    (b ^ (-((m : ℝ) / ((n : ℝ) - m))) - a ^ (-((m : ℝ) / ((n : ℝ) - m)))) /
        (-((m : ℝ) / ((n : ℝ) - m)))
      = ((n : ℝ) - m) / m *
          (a ^ (-((m : ℝ) / ((n : ℝ) - m))) - b ^ (-((m : ℝ) / ((n : ℝ) - m)))) := by
          field_simp [hm_pos.ne', hsub_pos.ne']
          ring
    _ ≤ ((n : ℝ) - m) / m * a ^ (-((m : ℝ) / ((n : ℝ) - m))) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hsub_pos.le hm_pos.le)
          linarith

/-! ### Main Theorem 2.1 -/

/-- **Theorem 2.1**: Let $n > m \ge 1$, let $a_\alpha$ be Carathéodory functions
satisfying $|a_\alpha(x, \zeta)| \le A |\zeta|$ ($A > 0$) for almost every $x \in \mathbb{R}^n$ and
all $\zeta \in \mathbb{R}$, and let $g : [0, \infty) \to \mathbb{R}$ be non-decreasing, convex,
continuous, and positive on $(0, \infty)$. Assume both Dini-type integral conditions:
1. $\int_1^\infty g^{-1/m}(\zeta) \zeta^{1/m - 1} \, d\zeta < \infty$ (`DiniUpperCondition`), and
2. $\int_0^1 \frac{g(r)}{r^{1 + n / (n - m)}} \, dr = \infty$ (`DiniLowerBlowupCondition`).

Then every global weak solution $u$ of
$$\sum_{|\alpha| = m} \partial^\alpha a_\alpha(x, u) \ge g(|u|) \quad \text{in } \mathbb{R}^n$$
is trivial ($u = 0$ almost everywhere on $\mathbb{R}^n$). -/
theorem theorem_2_1 {n m : ℕ} (hm : 1 ≤ m) (hnm : m < n) {A : ℝ}
    {a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (ha_meas : ∀ α, IsCaratheodory (a α))
    (ha_bound : HasLinearGrowthBound A a)
    {g : ℝ → ℝ} (hg : AdmissibleNonlinearity g)
    (hUpper : DiniUpperCondition m g)
    (hLower : DiniLowerBlowupCondition m n g)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGlobalWeakSolution m a g u) :
    IsTrivialSolution u := by
  classical
  have hn : 1 ≤ n := le_trans hm hnm.le
  by_contra hnt
  obtain ⟨r₀, hr₀_pos, hE₀_pos⟩ := exists_pos_ballEnergy_of_not_trivial hg hu.2.1 hnt
  obtain ⟨C₀, hC₀_pos, hL31_all⟩ := lemma_3_1 hm ha_bound.1
  have hL31 := hL31_all ha_meas ha_bound hg hu
  obtain ⟨C₂, σ', hC₂_pos, hσ'_pos, hL32⟩ :=
    lemma_3_2_of_shell_estimate hn hm hg hu.1 hu.2.1 ⟨C₀, hC₀_pos, hL31⟩
  have hT31 := theorem_3_1_of_shell_estimate hn hm hg hUpper hu.1 hu.2.1 ⟨C₀, hC₀_pos, hL31⟩
  let q : ℝ := (n : ℝ) / ((n : ℝ) - m)
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * r₀
  let φ : ℕ → ℝ := fun k ↦ ballEnergy g u (r k) / (r k) ^ (n - m)
  let σ : ℝ := σ' / (2 : ℝ) ^ (n - m)
  let C₃ : ℝ := (1 / (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ (n - m)) * C₂ * (2 : ℝ) ^ n * σ ^ q
  have hσ_pos : 0 < σ := by positivity
  have hC₃_pos : 0 < C₃ := by positivity
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by positivity
  have hr_mono : Monotone r := by
    intro a b hab
    dsimp only [r]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab) hr₀_pos.le
  have hr0_eq : r 0 = r₀ := by simp [r]
  have hE_pos : ∀ k : ℕ, 0 < ballEnergy g u (r k) := fun k ↦
    hE₀_pos.trans_le (hr0_eq ▸ ballEnergy_mono hg hu.2.1 (hr_mono (Nat.zero_le k)))
  have hφ_pos : ∀ k : ℕ, 0 < φ k := fun k ↦ div_pos (hE_pos k) (pow_pos (hr_pos k) _)
  -- Step 1: `φ k → 0` as `k → ∞` from Lemma 3.1 and Theorem 3.1.
  have hφ_tendsto : Tendsto φ atTop (𝓝 0) := by
    have hr_tendsto : Tendsto (fun k : ℕ ↦ 2 * r k) atTop atTop := by
      have hpow_tendsto : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact (hpow_tendsto.atTop_mul_const hr₀_pos).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    have hcomp : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ n / C₀ *
        ((1 / (2 * r k) ^ n) *
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r k), |u x| ∂volume))
        atTop (𝓝 0) := by
      simpa using (hT31.comp hr_tendsto).const_mul ((2 : ℝ) ^ n / C₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
      (fun k ↦ (hφ_pos k).le) fun k ↦ ?_
    have hshell := hL31 (r k) (2 * r k) (hr_pos k) (by linarith [hr_pos k]) le_rfl
    have hsub : 2 * r k - r k = r k := by ring
    rw [hsub] at hshell
    have hint_2r : IntegrableOn (fun x ↦ |u x|)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r k)) volume :=
      ((hu.1.integrableOn_isCompact (isCompact_closedBall 0 (2 * r k))).mono_set
        Metric.ball_subset_closedBall).norm
    have hshell_le :
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r k) \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r k), |u x| ∂volume ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r k), |u x| ∂volume :=
      setIntegral_mono_set hint_2r (ae_of_all _ fun x ↦ abs_nonneg (u x))
        (ae_of_all _ fun _ hx ↦ hx.1)
    have hcomb : C₀ * (r k) ^ m * ballEnergy g u (r k) ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r k), |u x| ∂volume :=
      hshell.trans hshell_le
    have hexp_n : (r k) ^ n = (r k) ^ (n - m) * (r k) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hnm.le]
    dsimp only [φ]
    rw [div_le_iff₀ (pow_pos (hr_pos k) _)]
    have h2rn_pos : (0 : ℝ) < (2 * r k) ^ n := pow_pos (by linarith [hr_pos k]) n
    calc
      ballEnergy g u (r k)
        = (2 : ℝ) ^ n / C₀ * ((1 / (2 * r k) ^ n) *
            (C₀ * (r k) ^ m * ballEnergy g u (r k))) * (r k) ^ (n - m) := by
            rw [mul_pow, hexp_n]
            have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
            have hrne : (r k) ^ (n - m) ≠ 0 := (pow_pos (hr_pos k) _).ne'
            have hrmne : (r k) ^ m ≠ 0 := (pow_pos (hr_pos k) _).ne'
            field_simp [hC₀_pos.ne', h2ne, hrne, hrmne]
      _ ≤ (2 : ℝ) ^ n / C₀ * ((1 / (2 * r k) ^ n) *
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r k), |u x| ∂volume) *
            (r k) ^ (n - m) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcomb (by positivity))
                (by positivity))
              (pow_nonneg (hr_pos k).le _)
  -- Step 2: Descent indices occur infinitely often (`∀ K, ∃ j ≥ K, j ∈ descentIndices`).
  have hexists_descent : ∀ K : ℕ, ∃ j : ℕ, K ≤ j ∧ j ∈ descentIndices m g u r₀ := by
    intro K
    by_contra hnone
    push Not at hnone
    have hmono_tail : ∀ d : ℕ, φ K ≤ φ (K + d) := by
      intro d
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        have hnot := hnone (K + d) (Nat.le_add_right K d)
        rw [descentIndices_def, mem_ofPred_eq, not_lt] at hnot
        exact ih.trans hnot
    have hev := hφ_tendsto.eventually (gt_mem_nhds (hφ_pos K))
    obtain ⟨N, hN_lt, hN_ge⟩ := (hev.and (eventually_ge_atTop K)).exists
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN_ge
    exact not_lt.mpr (hmono_tail d) hN_lt
  -- Step 3: Interval telescoping on `[a, b)` when every `j ∈ [a, b)` is in `descentIndices`.
  have hinterval_telescope : ∀ a b : ℕ, a ≤ b →
      (∀ j : ℕ, a ≤ j → j < b → j ∈ descentIndices m g u r₀) →
      C₃ * ∫ ζ in φ b..φ a, lowerEnvelopeRatio m n g (σ * ζ) / ζ ≤
        ∫ ζ in ballEnergy g u (r a)..ballEnergy g u (r b), ζ ^ (-q) := by
    intro a b hab hdesc
    have hleft_sum : ∑ j ∈ Finset.Ico a b,
        ∫ ζ in ballEnergy g u (r j)..ballEnergy g u (r (j + 1)), ζ ^ (-q) =
        ∫ ζ in ballEnergy g u (r a)..ballEnergy g u (r b), ζ ^ (-q) := by
      refine intervalIntegral.sum_integral_adjacent_intervals_Ico hab fun j hj ↦ ?_
      rw [Set.mem_Ico] at hj
      have hEj_le := ballEnergy_mono hg hu.2.1 (hr_mono (Nat.le_succ j))
      refine ContinuousOn.intervalIntegrable fun ζ hζ ↦ ?_
      rw [uIcc_of_le hEj_le] at hζ
      exact (Real.continuousAt_rpow_const _ _
        (Or.inl ((hE_pos j).trans_le hζ.1).ne')).continuousWithinAt
    have hright_sum : ∑ j ∈ Finset.Ico a b,
        ∫ ζ in φ (j + 1)..φ j, lowerEnvelopeRatio m n g (σ * ζ) / ζ =
        ∫ ζ in φ b..φ a, lowerEnvelopeRatio m n g (σ * ζ) / ζ := by
      have hneg : ∑ j ∈ Finset.Ico a b,
          ∫ ζ in φ j..φ (j + 1), lowerEnvelopeRatio m n g (σ * ζ) / ζ =
          ∫ ζ in φ a..φ b, lowerEnvelopeRatio m n g (σ * ζ) / ζ := by
        refine intervalIntegral.sum_integral_adjacent_intervals_Ico hab fun j hj ↦ ?_
        rw [Set.mem_Ico] at hj
        exact lowerEnvelopeRatio_intervalIntegrable hnm hg hσ_pos (hφ_pos j) (hφ_pos (j + 1))
      calc
        ∑ j ∈ Finset.Ico a b, ∫ ζ in φ (j + 1)..φ j, lowerEnvelopeRatio m n g (σ * ζ) / ζ
          = ∑ j ∈ Finset.Ico a b,
              -(∫ ζ in φ j..φ (j + 1), lowerEnvelopeRatio m n g (σ * ζ) / ζ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [intervalIntegral.integral_symm]
        _ = -(∑ j ∈ Finset.Ico a b, ∫ ζ in φ j..φ (j + 1), lowerEnvelopeRatio m n g (σ * ζ) / ζ) :=
              Finset.sum_neg_distrib
                (f := fun j ↦ ∫ ζ in φ j..φ (j + 1), lowerEnvelopeRatio m n g (σ * ζ) / ζ)
        _ = -(∫ ζ in φ a..φ b, lowerEnvelopeRatio m n g (σ * ζ) / ζ) := by rw [hneg]
        _ = ∫ ζ in φ b..φ a, lowerEnvelopeRatio m n g (σ * ζ) / ζ := by
              rw [intervalIntegral.integral_symm, neg_neg]
    rw [← hleft_sum, ← hright_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    exact single_dyadic_step_integral hm hnm hg hu.2.1 hC₂_pos hσ'_pos hL32
      hr₀_pos hE₀_pos (hdesc j hj.1 hj.2)
  -- Step 4: Construct the alternating descent intervals `Ξ = ⋃_{i=1}^∞ [s_i, l_i)`
  -- to obtain an upper index `s_init` and arbitrarily small lower values `φ (m_end)`
  -- satisfying the uniform energy-integral bound.
  have hglobal_telescope : ∃ s_init : ℕ, 1 ≤ s_init ∧
      ∀ ε : ℝ, 0 < ε → ∃ m_end : ℕ, s_init ≤ m_end ∧ φ m_end ≤ φ s_init ∧ φ m_end < ε ∧
        C₃ * ∫ ζ in φ m_end..φ s_init, lowerEnvelopeRatio m n g (σ * ζ) / ζ ≤
          ((n : ℝ) - m) / m * (ballEnergy g u (r s_init)) ^ (-((m : ℝ) / ((n : ℝ) - m))) := by
    by_cases htail : ∃ K : ℕ, 1 ≤ K ∧ ∀ j : ℕ, K ≤ j → j ∈ descentIndices m g u r₀
    · obtain ⟨K, hK1, hK_all⟩ := htail
      refine ⟨K, hK1, fun ε hε ↦ ?_⟩
      obtain ⟨N, hN_lt, hN_ge⟩ :=
        ((hφ_tendsto.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop K)).exists
      have hφ_le_add : ∀ d : ℕ, φ (K + d) ≤ φ K := by
        intro d
        induction d with
        | zero => exact le_rfl
        | succ d ih =>
          have hstep := hK_all (K + d) (Nat.le_add_right K d)
          rw [descentIndices_def, mem_ofPred_eq] at hstep
          exact hstep.le.trans ih
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN_ge
      refine ⟨K + d, hN_ge, hφ_le_add d, hN_lt, ?_⟩
      have htel := hinterval_telescope K (K + d) hN_ge fun j hj1 _ ↦ hK_all j hj1
      have hE_le := ballEnergy_mono hg hu.2.1 (hr_mono hN_ge)
      exact htel.trans (rpow_neg_q_integral_le hm hnm (hE_pos K) hE_le)
    · push Not at htail
      let nextStep : ℕ × ℕ → ℕ × ℕ := fun p ↦
        let s_next := Nat.find (hexists_descent p.2)
        let l_next := Nat.find (htail (s_next + 1) (by omega))
        (s_next, l_next)
      let sl : ℕ → ℕ × ℕ := Nat.rec
        (let s0 := Nat.find (hexists_descent 1)
         let l0 := Nat.find (htail (s0 + 1) (by omega))
         (s0, l0))
        (fun _ prev ↦ nextStep prev)
      let s : ℕ → ℕ := fun i ↦ (sl i).1
      let l : ℕ → ℕ := fun i ↦ (sl i).2
      have hsl_zero : 1 ≤ s 0 ∧ s 0 < l 0 ∧
          (∀ j : ℕ, s 0 ≤ j → j < l 0 → j ∈ descentIndices m g u r₀) := by
        have hs0 : 1 ≤ s 0 ∧ s 0 ∈ descentIndices m g u r₀ := Nat.find_spec (hexists_descent 1)
        have hl0 : s 0 + 1 ≤ l 0 ∧ l 0 ∉ descentIndices m g u r₀ :=
          Nat.find_spec (htail (s 0 + 1) (by omega))
        refine ⟨hs0.1, by omega, fun j hj1 hj2 ↦ ?_⟩
        rcases eq_or_lt_of_le hj1 with rfl | hj_gt
        · exact hs0.2
        · by_contra hnot
          have hmin : l 0 ≤ j := Nat.find_min' (htail (s 0 + 1) (by omega)) ⟨by omega, hnot⟩
          omega
      have hsl_succ : ∀ i : ℕ, l i ≤ s (i + 1) ∧ s (i + 1) < l (i + 1) ∧
          (∀ j : ℕ, l i ≤ j → j < s (i + 1) → j ∉ descentIndices m g u r₀) ∧
          (∀ j : ℕ, s (i + 1) ≤ j → j < l (i + 1) → j ∈ descentIndices m g u r₀) := by
        intro i
        have hsi : l i ≤ s (i + 1) ∧ s (i + 1) ∈ descentIndices m g u r₀ :=
          Nat.find_spec (hexists_descent (l i))
        have hli : s (i + 1) + 1 ≤ l (i + 1) ∧ l (i + 1) ∉ descentIndices m g u r₀ :=
          Nat.find_spec (htail (s (i + 1) + 1) (by omega))
        refine ⟨hsi.1, by omega, fun j hj1 hj2 ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
        · by_contra hin
          have hmin : s (i + 1) ≤ j := Nat.find_min' (hexists_descent (l i)) ⟨hj1, hin⟩
          omega
        · rcases eq_or_lt_of_le hj1 with rfl | hj_gt
          · exact hsi.2
          · by_contra hnot
            have hmin : l (i + 1) ≤ j :=
              Nat.find_min' (htail (s (i + 1) + 1) (by omega)) ⟨by omega, hnot⟩
            omega
      have hl_grow : ∀ i : ℕ, i + 2 ≤ l i := by
        intro i
        induction i with
        | zero =>
          have h1 := hsl_zero.1
          have h2 := hsl_zero.2.1
          omega
        | succ i ih =>
          have h1 := (hsl_succ i).1
          have h2 := (hsl_succ i).2.1
          omega
      have hl_ge_s0 : ∀ N : ℕ, s 0 ≤ l N := by
        intro N
        induction N with
        | zero => exact hsl_zero.2.1.le
        | succ N ih => exact ih.trans ((hsl_succ N).1.trans (hsl_succ N).2.1.le)
      have hgap_phi : ∀ i : ℕ, φ (l i) ≤ φ (s (i + 1)) := by
        intro i
        have hgap_add : ∀ d : ℕ, l i + d ≤ s (i + 1) → φ (l i) ≤ φ (l i + d) := by
          intro d
          induction d with
          | zero => intro _; exact le_rfl
          | succ d ih =>
            intro hd
            have hlt : l i + d < s (i + 1) := by omega
            have hnot := (hsl_succ i).2.2.1 (l i + d) (Nat.le_add_right _ d) hlt
            rw [descentIndices_def, mem_ofPred_eq, not_lt] at hnot
            exact (ih hlt.le).trans hnot
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hsl_succ i).1
        rw [hd]
        exact hgap_add d (by omega)
      have hprefix_bound : ∀ N : ℕ,
          C₃ * ∫ ζ in φ (l N)..φ (s 0), lowerEnvelopeRatio m n g (σ * ζ) / ζ ≤
            ∫ ζ in ballEnergy g u (r (s 0))..ballEnergy g u (r (l N)), ζ ^ (-q) := by
        intro N
        induction N with
        | zero =>
          exact hinterval_telescope (s 0) (l 0) hsl_zero.2.1.le hsl_zero.2.2
        | succ N ih =>
          have hstep_tel := hinterval_telescope (s (N + 1)) (l (N + 1))
            (hsl_succ N).2.1.le (hsl_succ N).2.2.2
          have hphi_split :
              ∫ ζ in φ (l (N + 1))..φ (s 0), lowerEnvelopeRatio m n g (σ * ζ) / ζ =
              (∫ ζ in φ (l (N + 1))..φ (s (N + 1)), lowerEnvelopeRatio m n g (σ * ζ) / ζ) +
              (∫ ζ in φ (s (N + 1))..φ (l N), lowerEnvelopeRatio m n g (σ * ζ) / ζ) +
              (∫ ζ in φ (l N)..φ (s 0), lowerEnvelopeRatio m n g (σ * ζ) / ζ) := by
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (lowerEnvelopeRatio_intervalIntegrable hnm hg hσ_pos
                (hφ_pos (l (N + 1))) (hφ_pos (s (N + 1))))
              (lowerEnvelopeRatio_intervalIntegrable hnm hg hσ_pos
                (hφ_pos (s (N + 1))) (hφ_pos (l N)))
            have h2 := intervalIntegral.integral_add_adjacent_intervals
              (lowerEnvelopeRatio_intervalIntegrable hnm hg hσ_pos
                (hφ_pos (l (N + 1))) (hφ_pos (l N)))
              (lowerEnvelopeRatio_intervalIntegrable hnm hg hσ_pos
                (hφ_pos (l N)) (hφ_pos (s 0)))
            linarith
          have hgap_neg :
              ∫ ζ in φ (s (N + 1))..φ (l N), lowerEnvelopeRatio m n g (σ * ζ) / ζ ≤ 0 :=
            lowerEnvelopeRatio_intervalIntegral_nonpos_of_le hnm hg hσ_pos
              (hφ_pos (l N)) (hgap_phi N)
          have henergy_split :
              ∫ ζ in ballEnergy g u (r (s 0))..ballEnergy g u (r (l (N + 1))), ζ ^ (-q) =
              (∫ ζ in ballEnergy g u (r (s 0))..ballEnergy g u (r (l N)), ζ ^ (-q)) +
              (∫ ζ in ballEnergy g u (r (l N))..ballEnergy g u (r (s (N + 1))), ζ ^ (-q)) +
              (∫ ζ in ballEnergy g u (r (s (N + 1)))..ballEnergy g u (r (l (N + 1))),
                ζ ^ (-q)) := by
            have hint_rpow : ∀ a b : ℕ, a ≤ b →
                IntervalIntegrable (fun ζ : ℝ ↦ ζ ^ (-q)) volume
                  (ballEnergy g u (r a)) (ballEnergy g u (r b)) := by
              intro a b hab
              have hEle := ballEnergy_mono hg hu.2.1 (hr_mono hab)
              refine ContinuousOn.intervalIntegrable fun ζ hζ ↦ ?_
              rw [uIcc_of_le hEle] at hζ
              exact (Real.continuousAt_rpow_const _ _
                (Or.inl ((hE_pos a).trans_le hζ.1).ne')).continuousWithinAt
            have h1 := intervalIntegral.integral_add_adjacent_intervals
              (hint_rpow (s 0) (l N) (hl_ge_s0 N))
              (hint_rpow (l N) (s (N + 1)) (hsl_succ N).1)
            have h2 := intervalIntegral.integral_add_adjacent_intervals
              (hint_rpow (s 0) (s (N + 1)) ((hl_ge_s0 N).trans (hsl_succ N).1))
              (hint_rpow (s (N + 1)) (l (N + 1)) (hsl_succ N).2.1.le)
            linarith
          have hgap_energy_nonneg :
              0 ≤ ∫ ζ in ballEnergy g u (r (l N))..ballEnergy g u (r (s (N + 1))), ζ ^ (-q) := by
            have hEle := ballEnergy_mono hg hu.2.1 (hr_mono (hsl_succ N).1)
            refine intervalIntegral.integral_nonneg hEle fun ζ hζ ↦ ?_
            exact Real.rpow_nonneg ((hE_pos (l N)).trans_le hζ.1).le _
          rw [hphi_split, henergy_split]
          linarith [mul_le_mul_of_nonneg_left hgap_neg hC₃_pos.le]
      refine ⟨s 0, hsl_zero.1, fun ε hε ↦ ?_⟩
      let ε' : ℝ := min ε (φ (s 0))
      have hε'_pos : 0 < ε' := lt_min hε (hφ_pos (s 0))
      have hev := hφ_tendsto.eventually (gt_mem_nhds hε'_pos)
      rw [eventually_atTop] at hev
      obtain ⟨N₀, hN₀⟩ := hev
      have hl_ge : N₀ ≤ l N₀ := by
        have h1 := hl_grow N₀
        omega
      have hφl_lt : φ (l N₀) < ε' := hN₀ (l N₀) hl_ge
      refine ⟨l N₀, hl_ge_s0 N₀, hφl_lt.le.trans (min_le_right _ _),
        hφl_lt.trans_le (min_le_left _ _), ?_⟩
      have hE_le := ballEnergy_mono hg hu.2.1 (hr_mono (hl_ge_s0 N₀))
      exact (hprefix_bound N₀).trans (rpow_neg_q_integral_le hm hnm (hE_pos (s 0)) hE_le)
  -- Step 5: Change variables `t = σ * ζ` and deduce
  -- `IntegrableOn (fun t ↦ g t / t ^ (1 + q)) (Ioc 0 1)` via monotone convergence as `a → 0⁺`,
  -- contradicting `DiniLowerBlowupCondition m n g`.
  obtain ⟨s_init, _, htel_all⟩ := hglobal_telescope
  let B : ℝ := σ * φ s_init
  have hB_pos : 0 < B := mul_pos hσ_pos (hφ_pos s_init)
  let M_bound : ℝ := (2 : ℝ) ^ n / C₃ *
    (((n : ℝ) - m) / m * (ballEnergy g u (r s_init)) ^ (-((m : ℝ) / ((n : ℝ) - m))))
  have hM_nonneg : 0 ≤ M_bound := by
    have hsub_pos : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (Nat.cast_lt.mpr hnm)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hEs_pos : 0 < ballEnergy g u (r s_init) := hE_pos s_init
    positivity
  have hbound_Ioc : ∀ a : ℝ, 0 < a → a < B →
      ∫ t in Ioc a B, g t / t ^ (1 + q) ≤ M_bound := by
    intro a ha haB
    obtain ⟨m_end, _, _, hφ_lt, htel_end⟩ := htel_all (a / σ) (div_pos ha hσ_pos)
    have ha_ge_σφ : σ * φ m_end ≤ a := by
      rw [lt_div_iff₀ hσ_pos, mul_comm] at hφ_lt
      exact hφ_lt.le
    have hσφ_pos : 0 < σ * φ m_end := mul_pos hσ_pos (hφ_pos m_end)
    have hint_g_Ioc : IntegrableOn (fun t : ℝ ↦ g t / t ^ (1 + q))
        (Ioc (σ * φ m_end) B) volume := by
      have hcont_g : ContinuousOn (fun t : ℝ ↦ g t / t ^ (1 + q))
          (Icc (σ * φ m_end) B) := by
        intro t ht
        have ht_pos : 0 < t := hσφ_pos.trans_le ht.1
        have hcg : ContinuousAt g t := hg.2.2.1.continuousAt (Ici_mem_nhds ht_pos)
        have hcp : ContinuousAt (fun x : ℝ ↦ x ^ (1 + q)) t :=
          Real.continuousAt_rpow_const _ _ (Or.inl ht_pos.ne')
        exact (hcg.div hcp (Real.rpow_pos_of_pos ht_pos _).ne').continuousWithinAt
      exact hcont_g.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hnonneg_g : ∀ t ∈ Ioc (σ * φ m_end) B, 0 ≤ g t / t ^ (1 + q) := by
      intro t ht
      have ht_pos : 0 < t := hσφ_pos.trans ht.1
      exact div_nonneg (hg.nonneg_of_nonneg ht_pos.le) (Real.rpow_nonneg ht_pos.le _)
    have hsub_int : ∫ t in Ioc a B, g t / t ^ (1 + q) ≤
        ∫ t in Ioc (σ * φ m_end) B, g t / t ^ (1 + q) :=
      setIntegral_mono_set hint_g_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg_g)
        (ae_of_all _ fun _ hx ↦ Ioc_subset_Ioc_left ha_ge_σφ hx)
    have hcov : ∫ t in Ioc (σ * φ m_end) B, g t / t ^ (1 + q) =
        ∫ ζ in φ m_end..φ s_init, auxRatio m n g (σ * ζ) / ζ := by
      rw [← intervalIntegral.integral_of_le (ha_ge_σφ.trans haB.le)]
      have hscale := intervalIntegral.integral_comp_mul_left
        (fun t : ℝ ↦ g t / t ^ (1 + q)) hσ_pos.ne' (a := φ m_end) (b := φ s_init)
      rw [smul_eq_mul] at hscale
      have hφ_le_ab : φ m_end ≤ φ s_init :=
        (mul_le_mul_iff_of_pos_left hσ_pos).mp (ha_ge_σφ.trans haB.le)
      have hrel : (∫ ζ in φ m_end..φ s_init, auxRatio m n g (σ * ζ) / ζ) =
          σ * ∫ ζ in φ m_end..φ s_init, g (σ * ζ) / (σ * ζ) ^ (1 + q) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
        rw [uIcc_of_le hφ_le_ab] at hζ
        have hζ_pos : 0 < ζ := (hφ_pos m_end).trans_le hζ.1
        have hσζ_pos : 0 < σ * ζ := mul_pos hσ_pos hζ_pos
        rw [auxRatio_def, Real.rpow_add hσζ_pos, Real.rpow_one]
        dsimp only [q]
        have hpow_ne : (σ * ζ) ^ ((n : ℝ) / ((n : ℝ) - m)) ≠ 0 :=
          (Real.rpow_pos_of_pos hσζ_pos _).ne'
        have hζ_ne : ζ ≠ 0 := hζ_pos.ne'
        field_simp [hσ_pos.ne', hζ_ne, hpow_ne]
      rw [hscale, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul] at hrel
      dsimp only [B]
      exact hrel.symm
    have hlow_cmp : ∫ ζ in φ m_end..φ s_init, auxRatio m n g (σ * ζ) / ζ ≤
        (2 : ℝ) ^ n * ∫ ζ in φ m_end..φ s_init, lowerEnvelopeRatio m n g (σ * ζ) / ζ := by
      have hφ_le : φ m_end ≤ φ s_init :=
        (mul_le_mul_iff_of_pos_left hσ_pos).mp (ha_ge_σφ.trans haB.le)
      have hcont_aux : ContinuousOn (fun ζ : ℝ ↦ auxRatio m n g (σ * ζ) / ζ)
          (Icc (φ m_end) (φ s_init)) := by
        have hfun : (fun ζ : ℝ ↦ auxRatio m n g (σ * ζ) / ζ) =
            (fun x : ℝ ↦ g (σ * x)) / fun x : ℝ ↦ (σ * x) ^ ((n : ℝ) / ((n : ℝ) - m)) * x := by
          ext ζ
          simp [auxRatio_def, div_div]
        rw [hfun]
        intro ζ hζ
        have hζ_pos : 0 < ζ := (hφ_pos m_end).trans_le hζ.1
        have hσζ_pos : 0 < σ * ζ := mul_pos hσ_pos hζ_pos
        have hcg : ContinuousAt g (σ * ζ) := hg.2.2.1.continuousAt (Ici_mem_nhds hσζ_pos)
        have hcp : ContinuousAt (fun x : ℝ ↦ (σ * x) ^ ((n : ℝ) / ((n : ℝ) - m))) ζ :=
          (Real.continuousAt_rpow_const (σ * ζ) ((n : ℝ) / ((n : ℝ) - m))
            (Or.inl hσζ_pos.ne')).comp (continuousAt_const.mul continuousAt_id)
        have hnum : ContinuousAt (fun x : ℝ ↦ g (σ * x)) ζ :=
          hcg.comp (continuousAt_const.mul continuousAt_id)
        have hden : ContinuousAt (fun x : ℝ ↦ (σ * x) ^ ((n : ℝ) / ((n : ℝ) - m)) * x) ζ :=
          hcp.mul continuousAt_id
        exact (hnum.div hden
          (mul_pos (Real.rpow_pos_of_pos hσζ_pos _) hζ_pos).ne').continuousWithinAt
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hφ_le
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hφ_le).mpr
          (hcont_aux.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
        ((lowerEnvelopeRatio_intervalIntegrable hnm hg hσ_pos
          (hφ_pos m_end) (hφ_pos s_init)).const_mul _)
        fun ζ hζ ↦ ?_
      have hζ_pos : 0 < ζ := (hφ_pos m_end).trans_le hζ.1
      have hσζ_pos : 0 < σ * ζ := mul_pos hσ_pos hζ_pos
      have hlow := (lowerEnvelopeRatio_bounds hnm hg hσζ_pos).1
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hmul_le : auxRatio m n g (σ * ζ) ≤ (2 : ℝ) ^ n * lowerEnvelopeRatio m n g (σ * ζ) := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀' h2n_pos] at hlow
        exact hlow
      calc
        auxRatio m n g (σ * ζ) / ζ
          ≤ ((2 : ℝ) ^ n * lowerEnvelopeRatio m n g (σ * ζ)) / ζ :=
              div_le_div_of_nonneg_right hmul_le hζ_pos.le
        _ = (2 : ℝ) ^ n * (lowerEnvelopeRatio m n g (σ * ζ) / ζ) := by ring
    have hfinal_mul : (2 : ℝ) ^ n *
        ∫ ζ in φ m_end..φ s_init, lowerEnvelopeRatio m n g (σ * ζ) / ζ ≤ M_bound := by
      have htel_div : ∫ ζ in φ m_end..φ s_init, lowerEnvelopeRatio m n g (σ * ζ) / ζ ≤
          (((n : ℝ) - m) / m *
            (ballEnergy g u (r s_init)) ^ (-((m : ℝ) / ((n : ℝ) - m)))) / C₃ := by
        rw [le_div_iff₀' hC₃_pos]
        exact htel_end
      calc
        (2 : ℝ) ^ n * ∫ ζ in φ m_end..φ s_init, lowerEnvelopeRatio m n g (σ * ζ) / ζ
          ≤ (2 : ℝ) ^ n * ((((n : ℝ) - m) / m *
              (ballEnergy g u (r s_init)) ^ (-((m : ℝ) / ((n : ℝ) - m)))) / C₃) :=
              mul_le_mul_of_nonneg_left htel_div (by positivity)
        _ = M_bound := by
              dsimp only [M_bound]
              ring
    exact hsub_int.trans (hcov.le.trans (hlow_cmp.trans hfinal_mul))
  -- Apply monotone convergence on `(0, B]` as `a_k = B / (k + 2) → 0`.
  let seq : ℕ → ℝ := fun k ↦ B / ((k : ℝ) + 2)
  have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ by positivity
  have hseq_lt : ∀ k : ℕ, seq k < B := fun k ↦ by
    dsimp only [seq]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hint_Ioc_0B : IntegrableOn (fun t : ℝ ↦ g t / t ^ (1 + q)) (Ioc 0 B) volume := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := M_bound)
      (fun k ↦ ?_) hseq_tendsto (Eventually.of_forall fun k ↦ ?_)
    · have hcont_k : ContinuousOn (fun t : ℝ ↦ g t / t ^ (1 + q)) (Icc (seq k) B) := by
        intro t ht
        have ht_pos : 0 < t := (hseq_pos k).trans_le ht.1
        have hcg : ContinuousAt g t := hg.2.2.1.continuousAt (Ici_mem_nhds ht_pos)
        have hcp : ContinuousAt (fun x : ℝ ↦ x ^ (1 + q)) t :=
          Real.continuousAt_rpow_const _ _ (Or.inl ht_pos.ne')
        exact (hcg.div hcp (Real.rpow_pos_of_pos ht_pos _).ne').continuousWithinAt
      exact hcont_k.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have hcongr : ∫ t in Ioc (seq k) B, ‖g t / t ^ (1 + q)‖ =
          ∫ t in Ioc (seq k) B, g t / t ^ (1 + q) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have ht_pos : 0 < t := (hseq_pos k).trans ht.1
        rw [Real.norm_eq_abs, abs_of_nonneg
          (div_nonneg (hg.nonneg_of_nonneg ht_pos.le) (Real.rpow_nonneg ht_pos.le _))]
      rw [hcongr]
      exact hbound_Ioc (seq k) (hseq_pos k) (hseq_lt k)
  -- Extend integrability from `(0, B]` to `(0, 1]`.
  rw [diniLowerBlowupCondition_def] at hLower
  apply hLower
  change IntegrableOn (fun t : ℝ ↦ g t / t ^ (1 + q)) (Ioc 0 1) volume
  rcases le_or_gt 1 B with h1B | hB1
  · exact hint_Ioc_0B.mono_set (Ioc_subset_Ioc_right h1B)
  · have hint_B1 : IntegrableOn (fun t : ℝ ↦ g t / t ^ (1 + q)) (Ioc B 1) volume := by
      have hcont_B1 : ContinuousOn (fun t : ℝ ↦ g t / t ^ (1 + q)) (Icc B 1) := by
        intro t ht
        have ht_pos : 0 < t := hB_pos.trans_le ht.1
        have hcg : ContinuousAt g t := hg.2.2.1.continuousAt (Ici_mem_nhds ht_pos)
        have hcp : ContinuousAt (fun x : ℝ ↦ x ^ (1 + q)) t :=
          Real.continuousAt_rpow_const _ _ (Or.inl ht_pos.ne')
        exact (hcg.div hcp (Real.rpow_pos_of_pos ht_pos _).ne').continuousWithinAt
      exact hcont_B1.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hunion : Ioc (0 : ℝ) 1 = Ioc 0 B ∪ Ioc B 1 := (Ioc_union_Ioc_eq_Ioc hB_pos.le hB1.le).symm
    rw [hunion]
    exact hint_Ioc_0B.union hint_B1

/-! ### Unconditioned Examples 2.1 and 2.2 -/

/-- **Example 2.1**: For $n > m \ge 1$, $c_0 > 0$, and
$1 < \lambda \le \frac{n}{n-m}$, every global weak solution of
$\sum_{|\alpha| = m} \partial^\alpha a_\alpha(x, u) \ge c_0 |u|^\lambda$
in $\mathbb{R}^n$ is trivial. -/
theorem example_2_1 {n m : ℕ} (hm : 1 ≤ m) (hnm : m < n) {A : ℝ}
    {a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (ha_meas : ∀ α, IsCaratheodory (a α))
    (ha_bound : HasLinearGrowthBound A a)
    {c₀ lam : ℝ} (hc₀ : 0 < c₀) (hlam₁ : 1 < lam)
    (hlam₂ : lam ≤ (n : ℝ) / ((n : ℝ) - m))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGlobalWeakSolution m a (powerNonlinearity c₀ lam) u) :
    IsTrivialSolution u :=
  example_2_1_of_blowup hm hnm hc₀ hlam₁ hlam₂
    (fun hg hUp hLow hsol ↦ theorem_2_1 hm hnm ha_meas ha_bound hg hUp hLow hsol) hu

/-- **Example 2.2**: For $n > m \ge 1$, $c_0 > 0$, and $\mu \ge -1$, every global
weak solution of
$\sum_{|\alpha| = m} \partial^\alpha a_\alpha(x, u) \ge c_0 |u|^{n/(n-m)} \log^\mu(e + 1/|u|)$
in $\mathbb{R}^n$ is trivial. -/
theorem example_2_2 {n m : ℕ} (hm : 1 ≤ m) (hnm : m < n) {A : ℝ}
    {a : TauCeti.MultiIndex n m → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (ha_meas : ∀ α, IsCaratheodory (a α))
    (ha_bound : HasLinearGrowthBound A a)
    {c₀ μ : ℝ} (hc₀ : 0 < c₀) (hμ : -1 ≤ μ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGlobalWeakSolution m a
      (criticalLogNonlinearity c₀ ((n : ℝ) / ((n : ℝ) - m)) μ) u) :
    IsTrivialSolution u :=
  example_2_2_of_blowup hm hnm hc₀ hμ
    (fun hg hUp hLow hsol ↦ theorem_2_1 hm hnm ha_meas ha_bound hg hUp hLow hsol) hu

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Joint satisfiability witness on $\mathbb{R}^2$ ($n = 2, m = 1$, $a_\alpha(x, \zeta) = \zeta$,
$g(\zeta) = \zeta^2$, $u = 0$): every hypothesis of `theorem_2_1` holds simultaneously and
`theorem_2_1` concludes `IsTrivialSolution 0`. -/
theorem nonVacuity_theorem_2_1_zero_solution :
    let a : TauCeti.MultiIndex 2 1 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ζ ↦ ζ
    let g : ℝ → ℝ := powerNonlinearity 1 2
    (∀ α, IsCaratheodory (a α)) ∧
      HasLinearGrowthBound 1 a ∧
      AdmissibleNonlinearity g ∧
      DiniUpperCondition 1 g ∧
      DiniLowerBlowupCondition 1 2 g ∧
      IsGlobalWeakSolution 1 a g 0 ∧
      IsTrivialSolution (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  intro a g
  have ha_meas : ∀ α, IsCaratheodory (a α) := fun _ ↦
    ⟨fun _ ↦ measurable_const, ae_of_all _ fun _ ↦ continuous_id⟩
  have ha_bound : HasLinearGrowthBound 1 a :=
    ⟨zero_lt_one, fun _ ↦ ae_of_all _ fun _ ζ ↦ by simp [a]⟩
  have hadm : AdmissibleNonlinearity g :=
    admissibleNonlinearity_powerNonlinearity (n := 2) (m := 1) le_rfl (by omega)
      zero_lt_one (by norm_num) (by norm_num)
  have hUp : DiniUpperCondition 1 g :=
    diniUpperCondition_powerNonlinearity le_rfl zero_lt_one (by norm_num)
  have hLow : DiniLowerBlowupCondition 1 2 g :=
    diniLowerBlowupCondition_powerNonlinearity (n := 2) (m := 1) (by omega)
      zero_lt_one (by norm_num)
  have hsol : IsGlobalWeakSolution 1 a g 0 := by
    refine ⟨locallyIntegrable_const (0 : ℝ), ?_, fun φ _ ↦ ?_⟩
    · have hg0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          g |(0 : EuclideanSpace ℝ (Fin 2) → ℝ) x|) =
          fun _ ↦ 0 := by
        ext _
        simp [g]
      rw [hg0]
      exact locallyIntegrable_const (0 : ℝ)
    · simp [a, g]
  exact ⟨ha_meas, ha_bound, hadm, hUp, hLow, hsol,
    theorem_2_1 le_rfl (by omega) ha_meas ha_bound hadm hUp hLow hsol⟩

/-- Non-degeneracy check: the constant function $u(x) = 1$ on $\mathbb{R}^2$ is not trivial,
and thus cannot be a global weak solution in `nonVacuity_theorem_2_1_zero_solution`. -/
theorem nonVacuity_const_one_not_trivial :
    ¬ IsTrivialSolution (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) := by
  rw [isTrivialSolution_def]
  intro hae
  have hne_zero : (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
    intro h0
    have hpos := unitBallVolume_pos (n := 2) (by omega)
    rw [unitBallVolume_def, h0] at hpos
    simp at hpos
  have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin 2))) := ⟨hne_zero⟩
  obtain ⟨x, hx⟩ := hae.exists
  simp at hx

end Papers.arxiv_2312_17326
