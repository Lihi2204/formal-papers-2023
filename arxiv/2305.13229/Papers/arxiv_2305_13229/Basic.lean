module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "On a central limit theorem in renewal theory", arXiv:2305.13229,
https://arxiv.org/abs/2305.13229. Original paper copyright (c) 2023 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2305.13229/README.md. -/

public import PaperLib.Probability.SkorokhodSpace.Cylindrical
public import TauCeti.Probability.Renewal.Measure

import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Processes with Regenerative Increments over Renewal Times (`arXiv:2305.13229`, Section 1)

This module formalizes Section 1 of Svante Janson, *On a central limit theorem in renewal theory*
(`main.tex`, `arXiv:2305.13229v1`).

Given nonnegative interarrival times $\xi_0, \xi_1, \dots$ on a measurable space $\Omega$, we use
the canonical arrival times $T_n = \mathrm{arrival}\ \xi\ n$, natural renewal counts
$N(t) = \mathrm{renewalCountNat}\ \xi\ t$, renewal measure $\mathrm{Measure.renewalMeasure}$, and
renewal function $\mathrm{Measure.renewalFunction}$ from `TauCeti.Probability`. For a real-valued
càdlàg process $Z : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$, we bundle the stopped cycle paths
$t \mapsto Z(\min(t, \xi_n) + T_n) - Z(T_n)$ into `ProbabilityTheory.SkorokhodSpace ℝ`
(`regenCyclePath`), formulate Definition 1.1 and Remark 1.2 (`HasRegenerativeIncrements`), define
the cycle increments $\eta_n$, partial sums $V_n$, closed and half-open cycle suprema $M_n$
(`regenCycleSup`) and $M_n'$ (`regenCycleSupIco`), mean interarrival time $\mu$ (`regenMean`),
asymptotic drift $a$ (`regenDrift`), and drift-centered process $\widehat{Z}(t) = Z(t) - a t$
(`regenCentered`), and establish joint measurability, i.i.d. factorization, pathwise oscillation
bounds, centering stability, Remark 1.3 (`serfozo_open_interval_remark`), and a concrete
non-degenerate Poisson counting witness (`HasRegenerativeIncrements.exists_witness`).

## Main declarations

* **Skorokhod measurability and functionals** (in `Papers.«arxiv-2305.13229»`):
  `measurable_eval_of_isRightContinuous`, `measurable_skorokhod_eval_prod`, `skorokhodSupIcc`,
  `skorokhodSupIco`, `skorokhodIntegralIcc`, `skorokhodSupIcc_eq_max_skorokhodSupIco`,
  `measurable_skorokhodSupIcc`, `measurable_skorokhodSupIco`, `measurable_skorokhodIntegralIcc`.
* **Regenerative cycle paths, Definition 1.1, and cycle functionals**: `regenCyclePath`,
  `HasRegenerativeIncrements`, `regenCycleInc`, `regenCycleSum`, `regenCycleSup`,
  `regenCycleSupIco`, `regenMean`, `regenDrift`, `regenCentered`.
* **Core structural properties** (on `HasRegenerativeIncrements`): `isProbabilityMeasure`,
  `iIndepFun_ξ`, `identDistrib_ξ`, `ae_pos_ξ_all`, `ae_tendsto_arrival_atTop`, `regenMean_pos`,
  `iIndepFun_pair_inc`, `identDistrib_pair_inc`, `iIndepFun_pair_sup`, `identDistrib_pair_sup`,
  `iIndepFun_pair_supIco`, `identDistrib_pair_supIco`, `regenCycleSup_eq_max_supIco`,
  `abs_sub_arrival_renewalCountNat_le`, `abs_sub_arrival_renewalCountNat_succ_le`, `sub_linear`,
  `regenCycleSup_regenCentered_le`, `exists_witness`; plus `serfozo_open_interval_remark`.

## Source correspondence

All references point to `main.tex` (`arXiv:2305.13229v1`):
* Equations `\label{a1}`–`\label{a4}` and `\label{majU}`: imported directly as
  `TauCeti.Probability.arrival`, `TauCeti.Probability.renewalCountNat`,
  `MeasureTheory.Measure.renewalMeasure`, and `MeasureTheory.Measure.renewalFunction`.
* Definition `\label{D1}`, Equation `\label{z1}`, Remark 1.2, and Remark 1.3:
  `regenCyclePath`, `HasRegenerativeIncrements`, `serfozo_open_interval_remark`.
* Equations `\label{a5}`, `\label{eta}`, `\label{z2}`, `\label{z3}`: `regenCycleInc`,
  `regenCycleSum`, `regenCycleSum_eq`, `HasRegenerativeIncrements.iIndepFun_pair_inc`,
  `HasRegenerativeIncrements.identDistrib_pair_inc`.
* Equations `\label{mn}`, `\label{m1}`, `\label{mn'}`, `\label{mn+}`, `\label{ve3}`, `\label{e2}`:
  `skorokhodSupIcc`, `skorokhodSupIco`, `regenCycleSup`, `regenCycleSupIco`,
  `HasRegenerativeIncrements.regenCycleSup_eq_max_supIco`,
  `HasRegenerativeIncrements.abs_sub_arrival_renewalCountNat_le`,
  `HasRegenerativeIncrements.abs_sub_arrival_renewalCountNat_succ_le`.
* Section 1.1 (`\label{SSnot}`), Theorem `\label{T1}` ($\mu, a$), and Section 5 (`\label{hM}`):
  `regenMean`, `regenDrift`, `regenCentered`, `HasRegenerativeIncrements.sub_linear`,
  `HasRegenerativeIncrements.regenCycleSup_regenCentered_le`, `skorokhodIntegralIcc`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13229

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Right-continuous random-time measurability and Skorokhod functionals -/

section SkorokhodFunctionals

private def dyadicRightApprox (m : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ≥0) + 1) / (2 : ℝ≥0) ^ m

private lemma lt_dyadicRightApprox (m : ℕ) (t : ℝ≥0) : t < dyadicRightApprox m t := by
  rw [← NNReal.coe_lt_coe, dyadicRightApprox]; push_cast
  rw [lt_div_iff₀ (by positivity)]; exact Nat.lt_floor_add_one ((t : ℝ) * (2 : ℝ) ^ m)

private lemma tendsto_dyadicRightApprox (t : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ dyadicRightApprox m t) atTop (𝓝[>] t) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun m ↦ lt_dyadicRightApprox m t)
  rw [← NNReal.tendsto_coe]
  refine tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (g := fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have h1 : (t : ℝ) ≤ (dyadicRightApprox m t : ℝ) :=
    NNReal.coe_le_coe.mpr (lt_dyadicRightApprox m t).le
  have h2 : (dyadicRightApprox m t : ℝ) ≤ (t : ℝ) + (1 / 2 : ℝ) ^ m := by
    simp only [dyadicRightApprox, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat, one_div, inv_pow]
    rw [add_div, one_div]; gcongr; rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith

/-- If a real-valued process $Z : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$ has measurable
fixed-time marginals and right-continuous sample paths, then evaluating $Z$ at any measurable random
time $\tau : \Omega \to \mathbb{R}_{\ge 0}$ yields a measurable random variable
$\omega \mapsto Z(\tau(\omega), \omega)$. -/
theorem measurable_eval_of_isRightContinuous {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0}
    (hZ : ∀ t, Measurable (Z t)) (hrc : ∀ ω, IsRightContinuous (fun t ↦ Z t ω))
    (hτ : Measurable τ) :
    Measurable (fun ω ↦ Z (τ ω) ω) := by
  let idx : ℕ → Ω → ℕ := fun m ω ↦ ⌊(τ ω : ℝ) * (2 : ℝ) ^ m⌋₊
  have hidx : ∀ m, Measurable (idx m) := fun m ↦
    Nat.measurable_floor.comp (hτ.coe_nnreal_real.mul measurable_const)
  have happrox_meas : ∀ m, Measurable (fun ω ↦ Z (((idx m ω : ℝ≥0) + 1) / (2 : ℝ≥0) ^ m) ω) :=
    fun m ↦ (measurable_pi_iff.mpr fun k : ℕ ↦ hZ (((k : ℝ≥0) + 1) / (2 : ℝ≥0) ^ m)).eval_index
      (hidx m)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  exact (hrc ω (τ ω)).tendsto.comp (tendsto_dyadicRightApprox (τ ω))

/-- Joint Borel measurability of the evaluation map $(t, f) \mapsto f(t)$ on
$\mathbb{R}_{\ge 0} \times D([0, \infty), \mathbb{R})$. -/
theorem measurable_skorokhod_eval_prod :
    Measurable (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ p.2 p.1) :=
  measurable_eval_of_isRightContinuous
    (fun t ↦ (SkorokhodSpace.measurable_eval t).comp measurable_snd)
    (fun p ↦ p.2.isRightContinuous) measurable_fst

private lemma bddAbove_abs_image_Icc (u : ℝ≥0) (f : SkorokhodSpace ℝ) :
    BddAbove ((fun s : ℝ≥0 ↦ |f s|) '' Icc 0 u) := by
  rcases (f.isBounded_image_Iic u).exists_pos_norm_le with ⟨M, _, hM⟩
  refine ⟨M, ?_⟩; rintro _ ⟨s, hs, rfl⟩
  simpa [Real.norm_eq_abs] using hM (f s) ⟨s, hs.2, rfl⟩

private lemma bddAbove_abs_image_Ico (u : ℝ≥0) (f : SkorokhodSpace ℝ) :
    BddAbove ((fun s : ℝ≥0 ↦ |f s|) '' Ico 0 u) :=
  (bddAbove_abs_image_Icc u f).mono (image_mono Ico_subset_Icc_self)

/-- Closed-interval supremum functional $\sup_{s \in [0, u]} |f(s)|$ for $u \in \mathbb{R}_{\ge 0}$
and $f \in D([0, \infty), \mathbb{R})$. -/
def skorokhodSupIcc (u : ℝ≥0) (f : SkorokhodSpace ℝ) : ℝ :=
  sSup ((fun s : ℝ≥0 ↦ |f s|) '' Icc 0 u)

theorem skorokhodSupIcc_def (u : ℝ≥0) (f : SkorokhodSpace ℝ) :
    skorokhodSupIcc u f = sSup ((fun s : ℝ≥0 ↦ |f s|) '' Icc 0 u) := (rfl)

/-- Pointwise bound $|f(s)| \le \mathrm{skorokhodSupIcc}\ u\ f$ for $s \in [0, u]$. -/
theorem le_skorokhodSupIcc {u s : ℝ≥0} (hs : s ≤ u) (f : SkorokhodSpace ℝ) :
    |f s| ≤ skorokhodSupIcc u f :=
  le_csSup (bddAbove_abs_image_Icc u f) ⟨s, ⟨zero_le, hs⟩, rfl⟩

/-- Nonnegativity of `skorokhodSupIcc u f`. -/
theorem skorokhodSupIcc_nonneg (u : ℝ≥0) (f : SkorokhodSpace ℝ) :
    0 ≤ skorokhodSupIcc u f :=
  (abs_nonneg (f 0)).trans (le_skorokhodSupIcc zero_le f)

/-- Least-upper-bound property for `skorokhodSupIcc u f`. -/
theorem skorokhodSupIcc_le {u : ℝ≥0} {f : SkorokhodSpace ℝ} {c : ℝ}
    (hc : ∀ s ≤ u, |f s| ≤ c) : skorokhodSupIcc u f ≤ c :=
  csSup_le ⟨|f 0|, 0, ⟨le_rfl, zero_le⟩, rfl⟩ fun _ ⟨s, hs, h⟩ ↦ h ▸ hc s hs.2

/-- Half-open supremum functional $\sup_{s \in [0, u)} |f(s)|$ for $u \in \mathbb{R}_{\ge 0}$ and
$f \in D([0, \infty), \mathbb{R})$ (taking value $0 = \sup \emptyset$ when $u = 0$). -/
def skorokhodSupIco (u : ℝ≥0) (f : SkorokhodSpace ℝ) : ℝ :=
  sSup ((fun s : ℝ≥0 ↦ |f s|) '' Ico 0 u)

theorem skorokhodSupIco_def (u : ℝ≥0) (f : SkorokhodSpace ℝ) :
    skorokhodSupIco u f = sSup ((fun s : ℝ≥0 ↦ |f s|) '' Ico 0 u) := (rfl)

@[simp, grind =]
theorem skorokhodSupIco_zero (f : SkorokhodSpace ℝ) : skorokhodSupIco 0 f = 0 := by
  simp [skorokhodSupIco_def]

/-- Pointwise bound $|f(s)| \le \mathrm{skorokhodSupIco}\ u\ f$ for $s < u$. -/
theorem le_skorokhodSupIco {u s : ℝ≥0} (hs : s < u) (f : SkorokhodSpace ℝ) :
    |f s| ≤ skorokhodSupIco u f :=
  le_csSup (bddAbove_abs_image_Ico u f) ⟨s, ⟨zero_le, hs⟩, rfl⟩

/-- Nonnegativity of `skorokhodSupIco u f`. -/
theorem skorokhodSupIco_nonneg (u : ℝ≥0) (f : SkorokhodSpace ℝ) :
    0 ≤ skorokhodSupIco u f := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu
  · simp
  · exact (abs_nonneg (f 0)).trans (le_skorokhodSupIco hu f)

/-- Upper-bound criterion for `skorokhodSupIco u f` whenever $0 \le c$. -/
theorem skorokhodSupIco_le {u : ℝ≥0} {f : SkorokhodSpace ℝ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ s < u, |f s| ≤ c) :
    skorokhodSupIco u f ≤ c := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu
  · simpa using hc0
  · refine csSup_le ⟨|f 0|, 0, ⟨le_rfl, hu⟩, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩; exact hc s hs.2

/-- For $u > 0$, the closed-interval supremum decomposes into the maximum of the half-open supremum
on $[0, u)$ and the endpoint magnitude $|f(u)|$. -/
theorem skorokhodSupIcc_eq_max_skorokhodSupIco {u : ℝ≥0} (hu : 0 < u) (f : SkorokhodSpace ℝ) :
    skorokhodSupIcc u f = max (skorokhodSupIco u f) |f u| := by
  refine le_antisymm (skorokhodSupIcc_le fun s hs ↦ ?_) ?_
  · rcases eq_or_lt_of_le hs with rfl | hlt
    · exact le_max_right _ _
    · exact (le_skorokhodSupIco hlt f).trans (le_max_left _ _)
  · exact max_le (skorokhodSupIco_le (skorokhodSupIcc_nonneg u f)
      fun s hs ↦ le_skorokhodSupIcc hs.le f) (le_skorokhodSupIcc le_rfl f)

private lemma skorokhodSupIco_eq_iSup_rat (u : ℝ≥0) (f : SkorokhodSpace ℝ) :
    skorokhodSupIco u f =
      ⨆ q : {q : ℚ // 0 ≤ q}, if (q.1 : ℝ) < (u : ℝ) then |f (Real.toNNReal (q.1 : ℝ))| else 0 := by
  let Q := {q : ℚ // 0 ≤ q}
  have : Nonempty Q := ⟨⟨0, le_rfl⟩⟩
  let g : Q → ℝ := fun q ↦ if (q.1 : ℝ) < (u : ℝ) then |f (Real.toNNReal (q.1 : ℝ))| else 0
  have hle_sup : ∀ q : Q, g q ≤ skorokhodSupIco u f := fun q ↦ by
    dsimp only [g]; split_ifs with hq
    · have hlt : Real.toNNReal (q.1 : ℝ) < u := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Rat.cast_nonneg.mpr q.2)]; exact hq
      exact le_skorokhodSupIco hlt f
    · exact skorokhodSupIco_nonneg u f
  have hbdd : BddAbove (range g) := ⟨skorokhodSupIco u f, by rintro _ ⟨q, rfl⟩; exact hle_sup q⟩
  refine le_antisymm ?_ (ciSup_le hle_sup)
  have hg_nn : 0 ≤ ⨆ r : Q, g r :=
    le_ciSup_of_le hbdd ⟨0, le_rfl⟩ (by dsimp only [g]; split_ifs <;> positivity)
  refine skorokhodSupIco_le hg_nn fun s hs ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases Metric.tendsto_nhdsWithin_nhds.mp (f.isRightContinuous s) ε hε with ⟨δ, hδ, hfδ⟩
  obtain ⟨q₀, hq_gt, hq_lt⟩ := exists_rat_btwn
    (lt_min (NNReal.coe_lt_coe.mpr hs) (lt_add_of_pos_right (s : ℝ) hδ))
  have hq_nn : (0 : ℝ) ≤ (q₀ : ℝ) := ((NNReal.coe_nonneg s).trans_lt hq_gt).le
  let q : Q := ⟨q₀, by exact_mod_cast hq_nn⟩
  let tq : ℝ≥0 := Real.toNNReal (q₀ : ℝ)
  have htq_coe : (tq : ℝ) = (q₀ : ℝ) := Real.coe_toNNReal _ hq_nn
  have hdist : dist tq s < δ := by
    rw [NNReal.dist_eq, htq_coe, abs_of_pos (sub_pos.mpr hq_gt)]
    linarith [hq_lt.trans_le (min_le_right _ _)]
  have hclose : |f tq - f s| < ε := by
    simpa [Real.dist_eq] using
      hfδ (show s < tq by rw [← NNReal.coe_lt_coe, htq_coe]; exact hq_gt) hdist
  have hgq : |f tq| ≤ ⨆ r : Q, g r := by
    have hge : g q = |f tq| :=
      ite_eq_left_iff.mpr fun h ↦ (h (hq_lt.trans_le (min_le_left _ _))).elim
    exact hge ▸ le_ciSup hbdd q
  linarith [abs_sub_abs_le_abs_sub (f s) (f tq), abs_sub_comm (f tq) (f s)]

/-- Joint Borel measurability of $(u, f) \mapsto \mathrm{skorokhodSupIco}\ u\ f$ on
$\mathbb{R}_{\ge 0} \times D([0, \infty), \mathbb{R})$. -/
theorem measurable_skorokhodSupIco :
    Measurable (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ skorokhodSupIco p.1 p.2) := by
  have heq : (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ skorokhodSupIco p.1 p.2) =
      fun p ↦ ⨆ q : {q : ℚ // 0 ≤ q},
        if (q.1 : ℝ) < (p.1 : ℝ) then |p.2 (Real.toNNReal (q.1 : ℝ))| else 0 :=
    funext fun p ↦ skorokhodSupIco_eq_iSup_rat p.1 p.2
  rw [heq]
  refine .iSup fun q ↦ Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp measurable_fst)
  · exact continuous_abs.measurable.comp
      ((SkorokhodSpace.measurable_eval (Real.toNNReal (q.1 : ℝ))).comp measurable_snd)

/-- Joint Borel measurability of $(u, f) \mapsto \mathrm{skorokhodSupIcc}\ u\ f$ on
$\mathbb{R}_{\ge 0} \times D([0, \infty), \mathbb{R})$. -/
theorem measurable_skorokhodSupIcc :
    Measurable (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ skorokhodSupIcc p.1 p.2) := by
  have heq : (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ skorokhodSupIcc p.1 p.2) =
      fun p ↦ max (skorokhodSupIco p.1 p.2) |p.2 p.1| := by
    ext ⟨u, f⟩
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu
    · have h0 : skorokhodSupIcc 0 f = |f 0| :=
        le_antisymm (skorokhodSupIcc_le fun s hs ↦ by rw [le_antisymm hs zero_le])
          (le_skorokhodSupIcc le_rfl f)
      simp [h0]
    · exact skorokhodSupIcc_eq_max_skorokhodSupIco hu f
  rw [heq]
  exact measurable_skorokhodSupIco.max
    (continuous_abs.measurable.comp measurable_skorokhod_eval_prod)

/-- Interval Bochner integral functional $\int_0^u f(x)\,dx$ on
$\mathbb{R}_{\ge 0} \times D([0, \infty), \mathbb{R})$. -/
def skorokhodIntegralIcc (u : ℝ≥0) (f : SkorokhodSpace ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(u : ℝ), f x.toNNReal

theorem skorokhodIntegralIcc_def (u : ℝ≥0) (f : SkorokhodSpace ℝ) :
    skorokhodIntegralIcc u f = ∫ x in (0 : ℝ)..(u : ℝ), f x.toNNReal := (rfl)

/-- Joint Borel measurability of $(u, f) \mapsto \mathrm{skorokhodIntegralIcc}\ u\ f$ on
$\mathbb{R}_{\ge 0} \times D([0, \infty), \mathbb{R})$. -/
theorem measurable_skorokhodIntegralIcc :
    Measurable (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ skorokhodIntegralIcc p.1 p.2) := by
  let F : (ℝ≥0 × SkorokhodSpace ℝ) → ℝ → ℝ := fun p x ↦
    if x ∈ Ioc (0 : ℝ) (p.1 : ℝ) then p.2 x.toNNReal else 0
  have heq : (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ skorokhodIntegralIcc p.1 p.2) =
      fun p ↦ ∫ x, F p x := by
    ext p
    rw [skorokhodIntegralIcc_def, intervalIntegral.integral_of_le (NNReal.coe_nonneg p.1),
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext x; dsimp only [F]
    by_cases hx : x ∈ Ioc (0 : ℝ) (p.1 : ℝ)
    · rw [indicator_of_mem hx, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
    · rw [indicator_of_notMem hx, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
  rw [heq]
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd
          (measurable_coe_nnreal_real.comp (measurable_fst.comp measurable_fst)))
    · exact measurable_skorokhod_eval_prod.comp
        ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))
  exact hF_meas.stronglyMeasurable.integral_prod_right.measurable

end SkorokhodFunctionals

/-! ### 2. Stopped cycle paths and Definition 1.1 (`HasRegenerativeIncrements`) -/

section RegenerativeDefs

private lemma isCadlag_stopped_shift {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (u a : ℝ≥0) :
    IsCadlag (fun t : ℝ≥0 ↦ f (min t u + a) - f a) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases htu : t < u
    · rw [ContinuousWithinAt, min_eq_left htu.le]
      have hshift : Tendsto (fun s : ℝ≥0 ↦ s + a) (𝓝[>] t) (𝓝[>] (t + a)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨(continuous_id.add continuous_const).continuousAt.continuousWithinAt, by
            filter_upwards [self_mem_nhdsWithin] with s (hs : t < s); exact add_lt_add_left hs a⟩
      refine (((hf.isRightContinuous (t + a)).tendsto.comp hshift).sub_const (f a)).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htu)] with s (hs : s < u)
      simp [min_eq_left hs.le]
    · have hut : u ≤ t := le_of_not_gt htu
      rw [ContinuousWithinAt, min_eq_right hut]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      simp [min_eq_right (hut.trans hs.le)]
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
    · refine ⟨f (min 0 u + a) - f a, ?_⟩
      rw [show Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]; exact tendsto_bot
    · by_cases htu : t ≤ u
      · obtain ⟨L, hL⟩ := hf.tendsto_nhdsLT (t + a)
        have hshift : Tendsto (fun s : ℝ≥0 ↦ s + a) (𝓝[<] t) (𝓝[<] (t + a)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨(continuous_id.add continuous_const).continuousAt.continuousWithinAt, by
              filter_upwards [self_mem_nhdsWithin] with s (hs : s < t); exact add_lt_add_left hs a⟩
        refine ⟨L - f a, ((hL.comp hshift).sub_const (f a)).congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        simp [min_eq_left (hs.le.trans htu)]
      · refine ⟨f (u + a) - f a, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge htu))] with s (hs : u < s)
        simp [min_eq_right hs.le]

/-- The $n$-th stopped regenerative cycle path in `SkorokhodSpace ℝ`:
$t \mapsto Z(\min(t, \xi_n) + T_n) - Z(T_n)$, where $T_n = \mathrm{arrival}\ \xi\ n$. -/
def regenCyclePath {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0)
    (hZ : ∀ ω, IsCadlag (fun t ↦ Z t ω)) (n : ℕ) (ω : Ω) : SkorokhodSpace ℝ :=
  ⟨fun t ↦ Z (min t (ξ n ω) + arrival ξ n ω) ω - Z (arrival ξ n ω) ω,
    isCadlag_stopped_shift (hZ ω) (ξ n ω) (arrival ξ n ω)⟩

@[simp, grind =]
theorem regenCyclePath_apply {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0)
    (hZ : ∀ ω, IsCadlag (fun t ↦ Z t ω)) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    regenCyclePath Z ξ hZ n ω t =
      Z (min t (ξ n ω) + arrival ξ n ω) ω - Z (arrival ξ n ω) ω := (rfl)

/-- A real-valued stochastic process $Z : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}$ has
*regenerative increments* over the renewal times $T_n = \mathrm{arrival}\ \xi\ n$ under $P$ if
$Z(0) = 0$, $Z$ has càdlàg paths and measurable fixed-time marginals, $\xi$ has measurable
almost-surely positive interarrival times, and the stopped cycle pairs
$(\xi_n, \mathrm{regenCyclePath}\ Z\ \xi\ n)$ are independent and identically distributed in
$\mathbb{R}_{\ge 0} \times D([0, \infty), \mathbb{R})$. -/
structure HasRegenerativeIncrements {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) (P : Measure Ω) : Prop where
  /-- Initial condition $Z(0) = 0$ everywhere. -/
  zero_eq : ∀ ω, Z 0 ω = 0
  /-- Sample paths $t \mapsto Z(t, \omega)$ are càdlàg on $\mathbb{R}_{\ge 0}$. -/
  cadlag : ∀ ω, IsCadlag (fun t ↦ Z t ω)
  /-- Fixed-time marginals $\omega \mapsto Z(t, \omega)$ are measurable. -/
  measurable_Z : ∀ t, Measurable (Z t)
  /-- Interarrival variables $\omega \mapsto \xi_n(\omega)$ are measurable. -/
  measurable_ξ : ∀ n, Measurable (ξ n)
  /-- The interarrival distribution is almost surely strictly positive. -/
  ae_pos_ξ : ∀ᵐ ω ∂P, 0 < ξ 0 ω
  /-- Mutual independence of the cycle pairs $(\xi_n, \mathrm{regenCyclePath}\ Z\ \xi\ n)$. -/
  iIndepFun_cycle : iIndepFun (fun n ω ↦ (ξ n ω, regenCyclePath Z ξ cadlag n ω)) P
  /-- Identical distribution of the cycle pairs $(\xi_n, \mathrm{regenCyclePath}\ Z\ \xi\ n)$. -/
  identDistrib_cycle : ∀ n,
    IdentDistrib (fun ω ↦ (ξ n ω, regenCyclePath Z ξ cadlag n ω))
      (fun ω ↦ (ξ 0 ω, regenCyclePath Z ξ cadlag 0 ω)) P P

/-- The $n$-th cycle increment $\eta_n = Z(T_{n+1}) - Z(T_n)$ (0-indexed). -/
def regenCycleInc {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  Z (arrival ξ (n + 1) ω) ω - Z (arrival ξ n ω) ω

theorem regenCycleInc_def {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    regenCycleInc Z ξ n ω = Z (arrival ξ (n + 1) ω) ω - Z (arrival ξ n ω) ω := (rfl)

/-- When $Z(0, \omega) = 0$, the first cycle increment equals $Z(\xi_0(\omega), \omega)$. -/
@[simp]
theorem regenCycleInc_zero {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} (ξ : ℕ → Ω → ℝ≥0) {ω : Ω}
    (hZ0 : Z 0 ω = 0) : regenCycleInc Z ξ 0 ω = Z (ξ 0 ω) ω := by
  simp [regenCycleInc_def, arrival_succ, hZ0]

/-- Partial sum $V_n = \sum_{i < n} \eta_i$ of the first $n$ cycle increments. -/
def regenCycleSum {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, regenCycleInc Z ξ i ω

theorem regenCycleSum_def {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    regenCycleSum Z ξ n ω = ∑ i ∈ Finset.range n, regenCycleInc Z ξ i ω := (rfl)

/-- Telescoping identity $V_n = Z(T_n)$ whenever $Z(0, \omega) = 0$. -/
@[simp]
theorem regenCycleSum_eq {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} (ξ : ℕ → Ω → ℝ≥0) (n : ℕ) {ω : Ω}
    (hZ0 : Z 0 ω = 0) : regenCycleSum Z ξ n ω = Z (arrival ξ n ω) ω := by
  induction n with
  | zero => simp [regenCycleSum_def, hZ0]
  | succ n ih =>
    rw [regenCycleSum_def, Finset.sum_range_succ, ← regenCycleSum_def, ih, regenCycleInc_def,
      add_sub_cancel]

/-- Closed-cycle supremum $M_n = \sup_{T_n \le t \le T_{n+1}} |Z(t) - Z(T_n)|$ (0-indexed). -/
def regenCycleSup {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun t : ℝ≥0 ↦ |Z t ω - Z (arrival ξ n ω) ω|) '' Icc (arrival ξ n ω) (arrival ξ (n + 1) ω))

theorem regenCycleSup_def {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    regenCycleSup Z ξ n ω = sSup ((fun t : ℝ≥0 ↦ |Z t ω - Z (arrival ξ n ω) ω|) ''
      Icc (arrival ξ n ω) (arrival ξ (n + 1) ω)) := (rfl)

/-- First-cycle supremum formula $M_0 = \sup_{0 \le t \le \xi_0} |Z(t)|$ when $Z(0, \omega) = 0$. -/
@[simp]
theorem regenCycleSup_zero {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} (ξ : ℕ → Ω → ℝ≥0) {ω : Ω}
    (hZ0 : Z 0 ω = 0) :
    regenCycleSup Z ξ 0 ω = sSup ((fun t : ℝ≥0 ↦ |Z t ω|) '' Icc 0 (ξ 0 ω)) := by
  simp [regenCycleSup_def, arrival_succ, hZ0]

/-- Representation of `regenCycleSup` via `skorokhodSupIcc` applied to `regenCyclePath`. -/
theorem regenCycleSup_eq_skorokhodSupIcc {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0)
    (hZ : ∀ ω, IsCadlag (fun t ↦ Z t ω)) (n : ℕ) (ω : Ω) :
    regenCycleSup Z ξ n ω = skorokhodSupIcc (ξ n ω) (regenCyclePath Z ξ hZ n ω) := by
  rw [regenCycleSup_def, skorokhodSupIcc_def]; congr 1; ext y; constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hsub : t - arrival ξ n ω ≤ ξ n ω := by
      rw [tsub_le_iff_right, add_comm]; simpa [arrival_succ] using ht2
    exact ⟨t - arrival ξ n ω, ⟨zero_le, hsub⟩,
      by simp [min_eq_left hsub, tsub_add_cancel_of_le ht1]⟩
  · rintro ⟨s, ⟨_, hs2⟩, rfl⟩
    refine ⟨s + arrival ξ n ω, ⟨le_add_self, ?_⟩, by simp [min_eq_left hs2]⟩
    rw [arrival_succ, add_comm]; exact add_le_add_right hs2 _

/-- Half-open cycle supremum $M_n' = \sup_{T_n \le t < T_{n+1}} |Z(t) - Z(T_n)|$ (0-indexed). -/
def regenCycleSupIco {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun t : ℝ≥0 ↦ |Z t ω - Z (arrival ξ n ω) ω|) '' Ico (arrival ξ n ω) (arrival ξ (n + 1) ω))

theorem regenCycleSupIco_def {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    regenCycleSupIco Z ξ n ω = sSup ((fun t : ℝ≥0 ↦ |Z t ω - Z (arrival ξ n ω) ω|) ''
      Ico (arrival ξ n ω) (arrival ξ (n + 1) ω)) := (rfl)

/-- Representation of `regenCycleSupIco` via `skorokhodSupIco` applied to `regenCyclePath`. -/
theorem regenCycleSupIco_eq_skorokhodSupIco {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0)
    (hZ : ∀ ω, IsCadlag (fun t ↦ Z t ω)) (n : ℕ) (ω : Ω) :
    regenCycleSupIco Z ξ n ω = skorokhodSupIco (ξ n ω) (regenCyclePath Z ξ hZ n ω) := by
  rw [regenCycleSupIco_def, skorokhodSupIco_def]; congr 1; ext y; constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hlt : t - arrival ξ n ω < ξ n ω := lt_of_add_lt_add_right (a := arrival ξ n ω)
      (by simpa [tsub_add_cancel_of_le ht1, arrival_succ, add_comm] using ht2)
    exact ⟨t - arrival ξ n ω, ⟨zero_le, hlt⟩,
      by simp [min_eq_left hlt.le, tsub_add_cancel_of_le ht1]⟩
  · rintro ⟨s, ⟨_, hs2⟩, rfl⟩
    refine ⟨s + arrival ξ n ω, ⟨le_add_self, ?_⟩, by simp [min_eq_left hs2.le]⟩
    rw [arrival_succ, add_comm (arrival ξ n ω) (ξ n ω)]; exact add_lt_add_left hs2 _

/-- Mean interarrival time $\mu = \mathbb{E}[\xi_0]$. -/
def regenMean {Ω : Type*} [MeasurableSpace Ω] (ξ : ℕ → Ω → ℝ≥0) (P : Measure Ω) : ℝ :=
  ∫ ω, (ξ 0 ω : ℝ) ∂P

theorem regenMean_def {Ω : Type*} [MeasurableSpace Ω] (ξ : ℕ → Ω → ℝ≥0) (P : Measure Ω) :
    regenMean ξ P = ∫ ω, (ξ 0 ω : ℝ) ∂P := (rfl)

/-- Asymptotic regenerative drift $a = \mathbb{E}[Z(\xi_0)] / \mu$. -/
def regenDrift {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0)
    (P : Measure Ω) : ℝ :=
  (∫ ω, Z (ξ 0 ω) ω ∂P) / regenMean ξ P

theorem regenDrift_def {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0)
    (P : Measure Ω) : regenDrift Z ξ P = (∫ ω, Z (ξ 0 ω) ω ∂P) / regenMean ξ P := (rfl)

/-- Linearly drift-centered process $\widehat{Z}(t, \omega) = Z(t, \omega) - a t$. -/
def regenCentered {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (a : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Z t ω - a * (t : ℝ)

theorem regenCentered_def {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (a : ℝ) :
    regenCentered Z a = fun t ω ↦ Z t ω - a * (t : ℝ) := (rfl)

@[simp, grind =]
theorem regenCentered_apply {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (a : ℝ) (t : ℝ≥0) (ω : Ω) :
    regenCentered Z a t ω = Z t ω - a * (t : ℝ) := (rfl)

end RegenerativeDefs

/-! ### 3. Structural theorems for `HasRegenerativeIncrements` -/

section CylindricalMeasurableHelper

private lemma measurable_into_skorokhodSpace {α : Type*} [MeasurableSpace α]
    {g : α → SkorokhodSpace ℝ} (hg : ∀ t : ℝ≥0, Measurable (fun a ↦ g a t)) :
    Measurable g := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap g (inferInstance : MeasurableSpace (SkorokhodSpace ℝ)) ≤ _
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]; exact hg t

end CylindricalMeasurableHelper

namespace HasRegenerativeIncrements

section BasicProperties

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}

/-- Any measure supporting `HasRegenerativeIncrements` is automatically a probability measure. -/
theorem isProbabilityMeasure (h : HasRegenerativeIncrements Z ξ P) : IsProbabilityMeasure P :=
  h.iIndepFun_cycle.isProbabilityMeasure

/-- Mutual independence of the interarrival times $\xi_n$. -/
theorem iIndepFun_ξ (h : HasRegenerativeIncrements Z ξ P) : iIndepFun ξ P :=
  h.iIndepFun_cycle.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)

/-- Identical distribution of the interarrival times $\xi_n$ and $\xi_0$. -/
theorem identDistrib_ξ (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) :
    IdentDistrib (ξ n) (ξ 0) P P :=
  (h.identDistrib_cycle n).comp measurable_fst

/-- Every interarrival time $\xi_n$ is almost surely strictly positive. -/
theorem ae_pos_ξ_all (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) : ∀ᵐ ω ∂P, 0 < ξ n ω := by
  have hmeas : MeasurableSet (Ioi (0 : ℝ≥0)) := measurableSet_Ioi
  have hset : ∀ k, {ω | ¬ 0 < ξ k ω} = ξ k ⁻¹' (Ioi 0)ᶜ := fun k ↦ by ext ω; simp
  rw [ae_iff, hset n]
  exact ((h.identDistrib_ξ n).measure_mem_eq hmeas.compl).trans
    (by rw [← hset 0, ← ae_iff]; exact h.ae_pos_ξ)

/-- The event $\{\xi_0 = 0\}$ has measure zero. -/
theorem measure_ξ_zero_eq_zero (h : HasRegenerativeIncrements Z ξ P) :
    P {ω | ξ 0 ω = 0} = 0 :=
  measure_mono_null (fun _ hω ↦ by simp [hω]) (ae_iff.mp h.ae_pos_ξ)

/-- In particular, $P(\xi_0 = 0) < 1$. -/
theorem measure_ξ_zero_lt_one (h : HasRegenerativeIncrements Z ξ P) :
    P {ω | ξ 0 ω = 0} < 1 := by
  rw [h.measure_ξ_zero_eq_zero]; exact zero_lt_one

/-- Almost surely, the renewal arrival times $T_n = \mathrm{arrival}\ \xi\ n$ diverge to
$\infty$. -/
theorem ae_tendsto_arrival_atTop (h : HasRegenerativeIncrements Z ξ P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival ξ n ω) atTop atTop :=
  TauCeti.Probability.ae_tendsto_arrival_atTop h.iIndepFun_ξ h.identDistrib_ξ
    h.measure_ξ_zero_lt_one

/-- When $\xi_0$ is integrable, the mean interarrival time $\mu = \mathrm{regenMean}\ \xi\ P$ is
strictly positive. -/
theorem regenMean_pos (h : HasRegenerativeIncrements Z ξ P)
    (hint : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P) :
    0 < regenMean ξ P := by
  have := h.isProbabilityMeasure
  rw [regenMean_def]
  have hnn : ∀ ω, 0 ≤ (ξ 0 ω : ℝ) := fun ω ↦ NNReal.coe_nonneg (ξ 0 ω)
  refine lt_of_le_of_ne (integral_nonneg hnn) fun heq ↦ ?_
  have hz := (integral_eq_zero_iff_of_nonneg hnn hint).mp heq.symm
  have hbot : ∀ᵐ _ : Ω ∂P, False := by
    filter_upwards [hz, h.ae_pos_ξ] with ω h0 hp
    exact (NNReal.coe_pos.mpr hp).ne' h0
  simp [ae_iff] at hbot

/-- Measurability of the $n$-th stopped cycle path into `SkorokhodSpace ℝ`. -/
@[fun_prop]
theorem measurable_regenCyclePath (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) :
    Measurable (regenCyclePath Z ξ h.cadlag n) := by
  refine measurable_into_skorokhodSpace fun t ↦ ?_
  simp only [regenCyclePath_apply]
  have harr : Measurable (arrival ξ n) := measurable_arrival h.measurable_ξ n
  have hrc : ∀ ω, IsRightContinuous (fun s ↦ Z s ω) := fun ω ↦ (h.cadlag ω).isRightContinuous
  exact (measurable_eval_of_isRightContinuous h.measurable_Z hrc
    ((measurable_const.min (h.measurable_ξ n)).add harr)).sub
    (measurable_eval_of_isRightContinuous h.measurable_Z hrc harr)

private lemma regenCycleInc_eq_cycle_eval (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) (ω : Ω) :
    regenCycleInc Z ξ n ω = regenCyclePath Z ξ h.cadlag n ω (ξ n ω) := by
  simp [regenCycleInc_def, arrival_succ, add_comm]

private lemma measurable_cyclePair (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) :
    Measurable (fun ω ↦ (ξ n ω, regenCyclePath Z ξ h.cadlag n ω)) :=
  (h.measurable_ξ n).prodMk (h.measurable_regenCyclePath n)

/-- Measurability of the $n$-th cycle increment $\eta_n$. -/
@[fun_prop]
theorem measurable_regenCycleInc (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) :
    Measurable (regenCycleInc Z ξ n) := by
  rw [funext (h.regenCycleInc_eq_cycle_eval n)]
  exact measurable_skorokhod_eval_prod.comp (h.measurable_cyclePair n)

/-- Measurability of the $n$-th closed-cycle supremum $M_n$. -/
@[fun_prop]
theorem measurable_regenCycleSup (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) :
    Measurable (regenCycleSup Z ξ n) := by
  rw [funext (regenCycleSup_eq_skorokhodSupIcc Z ξ h.cadlag n)]
  exact measurable_skorokhodSupIcc.comp (h.measurable_cyclePair n)

/-- Measurability of the $n$-th half-open cycle supremum $M_n'$. -/
@[fun_prop]
theorem measurable_regenCycleSupIco (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) :
    Measurable (regenCycleSupIco Z ξ n) := by
  rw [funext (regenCycleSupIco_eq_skorokhodSupIco Z ξ h.cadlag n)]
  exact measurable_skorokhodSupIco.comp (h.measurable_cyclePair n)

private lemma iid_pair_of_cycle {h : HasRegenerativeIncrements Z ξ P}
    {Φ : ℝ≥0 × SkorokhodSpace ℝ → ℝ} (hΦ : Measurable Φ) {Y : ℕ → Ω → ℝ}
    (hY : ∀ n ω, Y n ω = Φ (ξ n ω, regenCyclePath Z ξ h.cadlag n ω)) :
    iIndepFun (fun n ω ↦ (ξ n ω, Y n ω)) P ∧
      ∀ n, IdentDistrib (fun ω ↦ (ξ n ω, Y n ω)) (fun ω ↦ (ξ 0 ω, Y 0 ω)) P P := by
  have hcomp : ∀ n, (fun ω ↦ (ξ n ω, Y n ω)) =
      (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ (p.1, Φ p)) ∘
        (fun ω ↦ (ξ n ω, regenCyclePath Z ξ h.cadlag n ω)) :=
    fun n ↦ funext fun ω ↦ by simp [hY]
  refine ⟨by rw [funext hcomp]; exact h.iIndepFun_cycle.comp _ fun _ ↦ measurable_fst.prodMk hΦ,
    fun n ↦ ?_⟩
  rw [hcomp n, hcomp 0]
  exact (h.identDistrib_cycle n).comp (measurable_fst.prodMk hΦ)

/-- Mutual independence of the interarrival-increment pairs $(\xi_n, \eta_n)$. -/
theorem iIndepFun_pair_inc (h : HasRegenerativeIncrements Z ξ P) :
    iIndepFun (fun n ω ↦ (ξ n ω, regenCycleInc Z ξ n ω)) P :=
  (h.iid_pair_of_cycle measurable_skorokhod_eval_prod h.regenCycleInc_eq_cycle_eval).1

/-- Identical distribution of the interarrival-increment pairs $(\xi_n, \eta_n)$ and
$(\xi_0, \eta_0)$. -/
theorem identDistrib_pair_inc (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) :
    IdentDistrib (fun ω ↦ (ξ n ω, regenCycleInc Z ξ n ω))
      (fun ω ↦ (ξ 0 ω, regenCycleInc Z ξ 0 ω)) P P :=
  (h.iid_pair_of_cycle measurable_skorokhod_eval_prod h.regenCycleInc_eq_cycle_eval).2 n

/-- Mutual independence of the interarrival-supremum pairs $(\xi_n, M_n)$. -/
theorem iIndepFun_pair_sup (h : HasRegenerativeIncrements Z ξ P) :
    iIndepFun (fun n ω ↦ (ξ n ω, regenCycleSup Z ξ n ω)) P :=
  (h.iid_pair_of_cycle measurable_skorokhodSupIcc (regenCycleSup_eq_skorokhodSupIcc Z ξ h.cadlag)).1

/-- Identical distribution of the interarrival-supremum pairs $(\xi_n, M_n)$ and $(\xi_0, M_0)$. -/
theorem identDistrib_pair_sup (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) :
    IdentDistrib (fun ω ↦ (ξ n ω, regenCycleSup Z ξ n ω))
      (fun ω ↦ (ξ 0 ω, regenCycleSup Z ξ 0 ω)) P P :=
  (h.iid_pair_of_cycle measurable_skorokhodSupIcc
    (regenCycleSup_eq_skorokhodSupIcc Z ξ h.cadlag)).2 n

/-- Mutual independence of the half-open cycle supremum pairs $(\xi_n, M_n')$. -/
theorem iIndepFun_pair_supIco (h : HasRegenerativeIncrements Z ξ P) :
    iIndepFun (fun n ω ↦ (ξ n ω, regenCycleSupIco Z ξ n ω)) P :=
  (h.iid_pair_of_cycle measurable_skorokhodSupIco
    (regenCycleSupIco_eq_skorokhodSupIco Z ξ h.cadlag)).1

/-- Identical distribution of the half-open cycle supremum pairs $(\xi_n, M_n')$ and
$(\xi_0, M_0')$. -/
theorem identDistrib_pair_supIco (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) :
    IdentDistrib (fun ω ↦ (ξ n ω, regenCycleSupIco Z ξ n ω))
      (fun ω ↦ (ξ 0 ω, regenCycleSupIco Z ξ 0 ω)) P P :=
  (h.iid_pair_of_cycle measurable_skorokhodSupIco
    (regenCycleSupIco_eq_skorokhodSupIco Z ξ h.cadlag)).2 n

/-- Nonnegativity $0 \le M_n(\omega)$ of every closed-cycle supremum. -/
theorem regenCycleSup_nonneg (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) (ω : Ω) :
    0 ≤ regenCycleSup Z ξ n ω := by
  rw [regenCycleSup_eq_skorokhodSupIcc Z ξ h.cadlag]; exact skorokhodSupIcc_nonneg _ _

/-- Pointwise bound $|Z(t) - Z(T_n)| \le M_n$ for every $t \in [T_n, T_{n+1}]$. -/
theorem abs_sub_le_regenCycleSup (h : HasRegenerativeIncrements Z ξ P) {n : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht1 : arrival ξ n ω ≤ t) (ht2 : t ≤ arrival ξ (n + 1) ω) :
    |Z t ω - Z (arrival ξ n ω) ω| ≤ regenCycleSup Z ξ n ω := by
  rw [regenCycleSup_eq_skorokhodSupIcc Z ξ h.cadlag]
  have hsub : t - arrival ξ n ω ≤ ξ n ω := by
    rw [tsub_le_iff_right, add_comm]; simpa [arrival_succ] using ht2
  have hval : |regenCyclePath Z ξ h.cadlag n ω (t - arrival ξ n ω)| =
      |Z t ω - Z (arrival ξ n ω) ω| := by simp [min_eq_left hsub, tsub_add_cancel_of_le ht1]
  exact hval ▸ le_skorokhodSupIcc hsub (regenCyclePath Z ξ h.cadlag n ω)

/-- Pointwise bound $|\eta_n| \le M_n$ on each cycle increment. -/
theorem abs_inc_le_regenCycleSup (h : HasRegenerativeIncrements Z ξ P) (n : ℕ) (ω : Ω) :
    |regenCycleInc Z ξ n ω| ≤ regenCycleSup Z ξ n ω :=
  h.abs_sub_le_regenCycleSup (monotone_arrival ξ ω (Nat.le_succ n)) le_rfl

/-- First-cycle endpoint bound $|Z(\xi_0(\omega), \omega)| \le M_0(\omega)$. -/
theorem abs_eval_first_le_regenCycleSup (h : HasRegenerativeIncrements Z ξ P) (ω : Ω) :
    |Z (ξ 0 ω) ω| ≤ regenCycleSup Z ξ 0 ω := by
  rw [← regenCycleInc_zero ξ (h.zero_eq ω)]; exact h.abs_inc_le_regenCycleSup 0 ω

/-- Decomposition $M_n = \max(M_n', |\eta_n|)$ whenever $\xi_n(\omega) > 0$. -/
theorem regenCycleSup_eq_max_supIco (h : HasRegenerativeIncrements Z ξ P) {n : ℕ} {ω : Ω}
    (hpos : 0 < ξ n ω) :
    regenCycleSup Z ξ n ω = max (regenCycleSupIco Z ξ n ω) |regenCycleInc Z ξ n ω| := by
  rw [regenCycleSup_eq_skorokhodSupIcc Z ξ h.cadlag,
    regenCycleSupIco_eq_skorokhodSupIco Z ξ h.cadlag, h.regenCycleInc_eq_cycle_eval,
    skorokhodSupIcc_eq_max_skorokhodSupIco hpos]

/-- On any nonexplosive path, $|Z(t) - Z(T_{N(t)})| \le M_{N(t)}$. -/
theorem abs_sub_arrival_renewalCountNat_le (h : HasRegenerativeIncrements Z ξ P)
    {ω : Ω} (hω : Tendsto (fun n ↦ arrival ξ n ω) atTop atTop) (t : ℝ≥0) :
    |Z t ω - Z (arrival ξ (renewalCountNat ξ t ω) ω) ω| ≤
      regenCycleSup Z ξ (renewalCountNat ξ t ω) ω :=
  h.abs_sub_le_regenCycleSup (arrival_renewalCountNat_le hω t)
    (lt_arrival_renewalCountNat_succ hω t).le

/-- On any nonexplosive path, $|Z(t) - Z(T_{N(t)+1})| \le 2 M_{N(t)}$. -/
theorem abs_sub_arrival_renewalCountNat_succ_le (h : HasRegenerativeIncrements Z ξ P)
    {ω : Ω} (hω : Tendsto (fun n ↦ arrival ξ n ω) atTop atTop) (t : ℝ≥0) :
    |Z t ω - Z (arrival ξ (renewalCountNat ξ t ω + 1) ω) ω| ≤
      2 * regenCycleSup Z ξ (renewalCountNat ξ t ω) ω := by
  let N := renewalCountNat ξ t ω
  have h1 := h.abs_sub_arrival_renewalCountNat_le hω t
  have h2 := h.abs_inc_le_regenCycleSup N ω
  rw [regenCycleInc_def] at h2
  linarith [abs_sub_le (Z t ω) (Z (arrival ξ N ω) ω) (Z (arrival ξ (N + 1) ω) ω),
    abs_sub_comm (Z (arrival ξ (N + 1) ω) ω) (Z (arrival ξ N ω) ω)]

end BasicProperties

/-! ### 4. Stability under linear drift centering -/

section Centering

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ≥0 → Ω → ℝ} {ξ : ℕ → Ω → ℝ≥0} {P : Measure Ω}

private def linearCycleTransform (a : ℝ) (p : ℝ≥0 × SkorokhodSpace ℝ) :
    ℝ≥0 × SkorokhodSpace ℝ :=
  (p.1, ⟨fun t ↦ p.2 t - a * ((min t p.1 : ℝ≥0) : ℝ),
    p.2.isCadlag.sub ((continuous_const.mul
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const))).isCadlag)⟩)

private lemma measurable_linearCycleTransform (a : ℝ) :
    Measurable (linearCycleTransform a) := by
  refine measurable_fst.prodMk (measurable_into_skorokhodSpace fun t ↦ ?_)
  change Measurable (fun p : ℝ≥0 × SkorokhodSpace ℝ ↦ p.2 t - a * ((min t p.1 : ℝ≥0) : ℝ))
  exact ((SkorokhodSpace.measurable_eval t).comp measurable_snd).sub
    (measurable_const.mul (measurable_coe_nnreal_real.comp (measurable_const.min measurable_fst)))

private lemma regenCyclePath_regenCentered_eq (h : HasRegenerativeIncrements Z ξ P) (a : ℝ)
    (hcad : ∀ ω, IsCadlag (fun t ↦ regenCentered Z a t ω)) (k : ℕ) :
    (fun ω ↦ (ξ k ω, regenCyclePath (regenCentered Z a) ξ hcad k ω)) =
      linearCycleTransform a ∘ (fun ω ↦ (ξ k ω, regenCyclePath Z ξ h.cadlag k ω)) := by
  ext ω : 1
  refine Prod.ext rfl (SkorokhodSpace.ext fun t ↦ ?_)
  simp only [Function.comp_apply, linearCycleTransform, regenCyclePath_apply,
    regenCentered_apply, SkorokhodSpace.coe_mk, NNReal.coe_add]
  ring

/-- Subtracting a linear drift $t \mapsto a t$ preserves `HasRegenerativeIncrements`. -/
theorem sub_linear (h : HasRegenerativeIncrements Z ξ P) (a : ℝ) :
    HasRegenerativeIncrements (regenCentered Z a) ξ P where
  zero_eq ω := by simp [h.zero_eq ω]
  cadlag ω := (h.cadlag ω).sub ((continuous_const.mul NNReal.continuous_coe).isCadlag)
  measurable_Z t := (h.measurable_Z t).sub measurable_const
  measurable_ξ := h.measurable_ξ
  ae_pos_ξ := h.ae_pos_ξ
  iIndepFun_cycle := by
    have hcomp := funext (h.regenCyclePath_regenCentered_eq a
      (fun ω ↦ (h.cadlag ω).sub ((continuous_const.mul NNReal.continuous_coe).isCadlag)))
    rw [hcomp]
    exact h.iIndepFun_cycle.comp _ fun _ ↦ measurable_linearCycleTransform a
  identDistrib_cycle n := by
    let hcad : ∀ ω, IsCadlag (fun t ↦ regenCentered Z a t ω) := fun ω ↦
      (h.cadlag ω).sub ((continuous_const.mul NNReal.continuous_coe).isCadlag)
    rw [h.regenCyclePath_regenCentered_eq a hcad n, h.regenCyclePath_regenCentered_eq a hcad 0]
    exact (h.identDistrib_cycle n).comp (measurable_linearCycleTransform a)

/-- Cycle-supremum bound $\widehat{M}_n \le M_n + |a| \xi_n$ for the drift-centered process
$\widehat{Z}(t) = Z(t) - a t$. -/
theorem regenCycleSup_regenCentered_le (h : HasRegenerativeIncrements Z ξ P) (a : ℝ) (n : ℕ)
    (ω : Ω) :
    regenCycleSup (regenCentered Z a) ξ n ω ≤
      regenCycleSup Z ξ n ω + |a| * (ξ n ω : ℝ) := by
  have hcad := (h.sub_linear a).cadlag
  rw [regenCycleSup_eq_skorokhodSupIcc (regenCentered Z a) ξ hcad,
    regenCycleSup_eq_skorokhodSupIcc Z ξ h.cadlag]
  refine skorokhodSupIcc_le fun s hs ↦ ?_
  have hval : regenCyclePath (regenCentered Z a) ξ hcad n ω s =
      regenCyclePath Z ξ h.cadlag n ω s - a * ((min s (ξ n ω) : ℝ≥0) : ℝ) := by
    simp only [regenCyclePath_apply, regenCentered_apply, NNReal.coe_add]; ring
  rw [hval]
  refine (abs_sub _ _).trans (add_le_add (le_skorokhodSupIcc hs _) ?_)
  rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg (min s (ξ n ω)))]
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right s (ξ n ω))) (abs_nonneg a)

end Centering

end HasRegenerativeIncrements

/-! ### 5. Half-open cycle degeneracy for renewal-step processes and non-degenerate witness -/

section RemarkAndWitness

/-- For any random sequence $X : \mathbb{N} \to \Omega \to \mathbb{R}$, the renewal-step process
$Z(t, \omega) = X(N(t, \omega), \omega)$ has identically zero increment
$Z(t + T_n, \omega) - Z(T_n, \omega) = 0$ on the half-open cycle interval $0 \le t < \xi_n(\omega)$
for every nonexplosive path with strictly positive interarrival times. Thus restricting cycles to
$[0, \xi_n)$ instead of $[0, \xi_n]$ collapses the path increment to zero regardless of $X$. -/
theorem serfozo_open_interval_remark {Ω : Type*} (X : ℕ → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0) {ω : Ω}
    (hω : Tendsto (fun k ↦ arrival ξ k ω) atTop atTop) (hpos : ∀ k, 0 < ξ k ω)
    {n : ℕ} {t : ℝ≥0} (ht : t < ξ n ω) :
    X (renewalCountNat ξ (t + arrival ξ n ω) ω) ω -
      X (renewalCountNat ξ (arrival ξ n ω) ω) ω = 0 := by
  have hN1 : renewalCountNat ξ (arrival ξ n ω) ω = n :=
    (renewalCountNat_eq_iff hω).mpr ⟨le_rfl, by simpa [arrival_succ] using hpos n⟩
  have hN2 : renewalCountNat ξ (t + arrival ξ n ω) ω = n :=
    (renewalCountNat_eq_iff hω).mpr
      ⟨le_add_self, by simpa [arrival_succ, add_comm] using add_lt_add_left ht (arrival ξ n ω)⟩
  rw [hN1, hN2, sub_self]

private lemma isCadlag_renewalCountNat_real {Ω : Type*} (ξ : ℕ → Ω → ℝ≥0) (ω : Ω) :
    IsCadlag (fun t : ℝ≥0 ↦ (renewalCountNat ξ t ω : ℝ)) := by
  refine ⟨fun t ↦ (continuous_of_discreteTopology (α := ℕ) (β := ℝ)).continuousAt
    |>.comp_continuousWithinAt
    ((continuousWithinAt_renewalCountNat_Ici ξ t ω).mono Ioi_subset_Ici_self), fun t ↦ ?_⟩
  by_cases hω : Tendsto (fun n ↦ arrival ξ n ω) atTop atTop
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
    · refine ⟨(renewalCountNat ξ 0 ω : ℝ), ?_⟩
      rw [show Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]; exact tendsto_bot
    · let S : Finset ℕ :=
        (Finset.range (renewalCountNat ξ t ω + 1)).filter fun k ↦ arrival ξ k ω < t
      have h0S : 0 ∈ S := by simp [S, ht0]
      let m : ℕ := S.max' ⟨0, h0S⟩
      have hm_lt : arrival ξ m ω < t := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
      have ht_le_succ : t ≤ arrival ξ (m + 1) ω := by
        by_contra! hgt
        have hmem : m + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_renewalCountNat_iff hω).mpr hgt.le)), hgt⟩
        exact (Nat.lt_succ_self m).not_ge (S.le_max' (m + 1) hmem)
      refine ⟨(m : ℝ), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hm_lt] with s hs
      exact congrArg Nat.cast
        ((renewalCountNat_eq_iff hω).mpr ⟨hs.1.le, hs.2.trans_le ht_le_succ⟩).symm
  · exact ⟨0, tendsto_const_nhds.congr' (by filter_upwards with s; simp [hω])⟩

private def stepJumpCyclePath (u : ℝ≥0) : SkorokhodSpace ℝ :=
  ⟨fun t ↦ if u ≤ t ∧ 0 < u then (1 : ℝ) else 0, by
    by_cases hu : 0 < u
    · have hu_r : 0 < (u : ℝ) := NNReal.coe_pos.mpr hu
      have heq : (fun t : ℝ≥0 ↦ if u ≤ t ∧ 0 < u then (1 : ℝ) else 0) =
          fun t : ℝ≥0 ↦ (fun k : ℕ ↦ if 1 ≤ k then (1 : ℝ) else 0) ⌊(1 / (u : ℝ)) * (t : ℝ)⌋₊ := by
        ext t; simp only [hu, and_true, Nat.one_le_floor_iff, one_div]
        simp [← NNReal.coe_le_coe, inv_mul_eq_div, one_le_div hu_r]
      rw [heq]
      exact isCadlag_floor_mul (fun k : ℕ ↦ if 1 ≤ k then (1 : ℝ) else 0) (one_div_pos.mpr hu_r).le
    · rw [show (fun t : ℝ≥0 ↦ if u ≤ t ∧ 0 < u then (1 : ℝ) else 0) = fun _ ↦ 0 by
        ext t; simp [hu]]
      exact IsCadlag.const⟩

private lemma measurable_stepJumpCyclePath : Measurable stepJumpCyclePath := by
  refine measurable_into_skorokhodSpace fun t ↦ ?_
  change Measurable (fun u : ℝ≥0 ↦ if u ≤ t ∧ 0 < u then (1 : ℝ) else 0)
  exact Measurable.ite
    ((measurableSet_le measurable_id measurable_const).inter
      (measurableSet_lt measurable_const measurable_id))
    measurable_const measurable_const

/-- Non-degenerate intended-domain witness for `HasRegenerativeIncrements`: taking the canonical
product space $\Omega = \mathbb{N} \to \mathbb{R}_{\ge 0}$ under the i.i.d. unit-rate exponential
measure $\bigotimes_{n \in \mathbb{N}} \mathrm{nnrealExpMeasure}(1)$ and the modified counting
process $Z(t, \omega) = N(t, \omega)$ on positive-gap paths (zero otherwise), $Z$ has regenerative
increments over $\xi_n(\omega) = \omega(n)$ with finite positive mean $\mu = 1$, drift $a = 1$, and
strictly positive cycle variance $\mathrm{Var}[Z(\xi_0) - a \xi_0] = 1 > 0$. -/
theorem HasRegenerativeIncrements.exists_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (ξ : ℕ → Ω → ℝ≥0),
      HasRegenerativeIncrements Z ξ P ∧
      Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P ∧
      regenMean ξ P = 1 ∧
      regenDrift Z ξ P = 1 ∧
      0 < Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] := by
  have h_exp1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ₀ : Measure ℝ≥0 := nnrealExpMeasure 1
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_nnrealExpMeasure one_pos
  let P : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let ξ : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun n ω ↦ ω n
  have hξ_meas : ∀ n, Measurable (ξ n) := fun n ↦ measurable_pi_apply n
  have hξ_indep : iIndepFun ξ P := iIndepFun_eval_infinitePi _
  have hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) P P := fun n ↦ μ₀.identDistrib_eval_infinitePi n 0
  have hmap_coe : (nnrealExpMeasure 1).map ((↑) : ℝ≥0 → ℝ) = expMeasure 1 := by
    rw [nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_pos_expMeasure 1] with x hx using Real.coe_toNNReal x hx.le
  have hlaw_exp : ∀ n, HasLaw (fun ω ↦ (ξ n ω : ℝ)) (expMeasure 1) P := fun n ↦
    ⟨(hξ_meas n).coe_nnreal_real.aemeasurable, by
      change P.map (((↑) : ℝ≥0 → ℝ) ∘ ξ n) = expMeasure 1
      rw [← Measure.map_map measurable_coe_nnreal_real (hξ_meas n),
        Measure.infinitePi_map_eval _ n, hmap_coe]⟩
  have hae_pos_all : ∀ᵐ ω ∂P, ∀ n, 0 < ξ n ω :=
    ae_all_iff.mpr fun n ↦ (ae_pos_of_hasLaw_expMeasure (hlaw_exp n)).mono
      fun _ hω ↦ NNReal.coe_pos.mp hω
  have hae_nonexp : ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival ξ n ω) atTop atTop :=
    TauCeti.Probability.ae_tendsto_arrival_atTop hξ_indep hξ_id
      (measure_eq_zero_lt_one_of_hasLaw_expMeasure (hlaw_exp 0))
  let good : Set (ℕ → ℝ≥0) :=
    (⋂ n : ℕ, {ω | (0 : ℝ≥0) < ξ n ω}) ∩ {ω | Tendsto (fun n ↦ arrival ξ n ω) atTop atTop}
  have hgood_meas : MeasurableSet good :=
    (MeasurableSet.iInter fun n ↦ measurableSet_lt measurable_const (hξ_meas n)).inter
      (measurableSet_tendsto (atTop : Filter ℝ≥0) (measurable_arrival hξ_meas))
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ good :=
    (hae_pos_all.and hae_nonexp).mono fun _ h ↦ ⟨mem_iInter.mpr h.1, h.2⟩
  let Z : ℝ≥0 → (ℕ → ℝ≥0) → ℝ := fun t ↦ good.indicator fun ω ↦ (renewalCountNat ξ t ω : ℝ)
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω ↦ by
    by_cases hω : ω ∈ good
    · have hN0 : renewalCountNat ξ 0 ω = 0 := (renewalCountNat_eq_iff hω.2).mpr
        ⟨by simp, by simpa [arrival_succ] using mem_iInter.mp hω.1 0⟩
      simp [Z, indicator_of_mem hω, hN0]
    · simp [Z, indicator_of_notMem hω]
  have hZ_cad : ∀ ω, IsCadlag (fun t ↦ Z t ω) := fun ω ↦ by
    by_cases hω : ω ∈ good
    · simpa [Z, indicator_of_mem hω] using isCadlag_renewalCountNat_real ξ ω
    · simp [Z, indicator_of_notMem hω]
  have hZ_meas : ∀ t, Measurable (Z t) := fun t ↦
    (Measurable.of_discrete.comp (measurable_renewalCountNat hξ_meas t)).indicator hgood_meas
  have hcycle_ae : ∀ n, (fun ω ↦ (ξ n ω, regenCyclePath Z ξ hZ_cad n ω)) =ᵐ[P]
      fun ω ↦ (ξ n ω, stepJumpCyclePath (ξ n ω)) := fun n ↦ by
    filter_upwards [hgood_ae] with ω hω
    have hpos_ω : ∀ k, 0 < ξ k ω := mem_iInter.mp hω.1
    refine Prod.ext rfl (SkorokhodSpace.ext fun t ↦ ?_)
    have hZ_eq : ∀ s, Z s ω = (renewalCountNat ξ s ω : ℝ) := fun s ↦ indicator_of_mem hω _
    have hN_base : renewalCountNat ξ (arrival ξ n ω) ω = n :=
      (renewalCountNat_eq_iff hω.2).mpr ⟨le_rfl, by simpa [arrival_succ] using hpos_ω n⟩
    rw [regenCyclePath_apply, hZ_eq, hZ_eq, hN_base]
    change _ = if ξ n ω ≤ t ∧ 0 < ξ n ω then (1 : ℝ) else 0
    by_cases ht : ξ n ω ≤ t
    · have hmin : min t (ξ n ω) + arrival ξ n ω = arrival ξ (n + 1) ω := by
        rw [min_eq_right ht, arrival_succ, add_comm]
      have hN_top : renewalCountNat ξ (arrival ξ (n + 1) ω) ω = n + 1 :=
        (renewalCountNat_eq_iff hω.2).mpr ⟨le_rfl, by simpa [arrival_succ] using hpos_ω (n + 1)⟩
      rw [hmin, hN_top, ite_eq_left_iff.mpr (· ⟨ht, hpos_ω n⟩ |>.elim)]; push_cast; ring
    · have hlt : t < ξ n ω := lt_of_not_ge ht
      have hN_mid : renewalCountNat ξ (min t (ξ n ω) + arrival ξ n ω) ω = n := by
        rw [min_eq_left hlt.le]; exact (renewalCountNat_eq_iff hω.2).mpr
          ⟨le_add_self, by simpa [arrival_succ, add_comm] using add_lt_add_left hlt (arrival ξ n ω)⟩
      rw [hN_mid, sub_self, ite_eq_right_iff.mpr (ht ·.1 |>.elim)]
  have hpair_meas : Measurable (fun u : ℝ≥0 ↦ (u, stepJumpCyclePath u)) :=
    measurable_id.prodMk measurable_stepJumpCyclePath
  have hcycle_meas : ∀ n, Measurable (fun ω ↦ (ξ n ω, regenCyclePath Z ξ hZ_cad n ω)) := fun n ↦
    (hξ_meas n).prodMk <| measurable_into_skorokhodSpace fun t ↦ by
      have harr := measurable_arrival hξ_meas n
      have hrc : ∀ ω, IsRightContinuous (fun s ↦ Z s ω) := fun ω ↦ (hZ_cad ω).isRightContinuous
      exact (measurable_eval_of_isRightContinuous hZ_meas hrc
        ((measurable_const.min (hξ_meas n)).add harr)).sub
        (measurable_eval_of_isRightContinuous hZ_meas hrc harr)
  have hregen : HasRegenerativeIncrements Z ξ P :=
    { zero_eq := hZ0, cadlag := hZ_cad, measurable_Z := hZ_meas, measurable_ξ := hξ_meas
      ae_pos_ξ := hae_pos_all.mono fun _ h ↦ h 0
      iIndepFun_cycle := (hξ_indep.comp (fun _ u ↦ (u, stepJumpCyclePath u))
        fun _ ↦ hpair_meas).congr fun n ↦ (hcycle_ae n).symm
      identDistrib_cycle := fun n ↦
        (IdentDistrib.of_ae_eq (hcycle_meas n).aemeasurable (hcycle_ae n)).trans <|
          ((hξ_id n).comp hpair_meas).trans
            (IdentDistrib.of_ae_eq (hpair_meas.comp (hξ_meas 0)).aemeasurable (hcycle_ae 0).symm) }
  have hint_ξ0 : Integrable (fun ω ↦ (ξ 0 ω : ℝ)) P :=
    (hlaw_exp 0).integrable ((memLp_id_expMeasure one_pos).integrable one_le_two)
  have hmean : regenMean ξ P = 1 := by
    rw [regenMean_def, (hlaw_exp 0).integral_eq, integral_id_expMeasure one_pos, inv_one]
  have hZξ0_ae : (fun ω ↦ Z (ξ 0 ω) ω) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    hgood_ae.mono fun ω hω ↦ by
      have hN1 : renewalCountNat ξ (ξ 0 ω) ω = 1 := by
        rw [show ξ 0 ω = arrival ξ 1 ω by simp [arrival_succ]]
        exact (renewalCountNat_eq_iff hω.2).mpr
          ⟨le_rfl, by simpa [arrival_succ] using mem_iInter.mp hω.1 1⟩
      simp [Z, indicator_of_mem hω, hN1]
  have hdrift : regenDrift Z ξ P = 1 := by
    rw [regenDrift_def, hmean, div_one, integral_congr_ae hZξ0_ae, integral_const, probReal_univ,
      one_smul]
  have hvar_pos : 0 < Var[fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ); P] := by
    have hae_diff : (fun ω ↦ Z (ξ 0 ω) ω - regenDrift Z ξ P * (ξ 0 ω : ℝ)) =ᵐ[P]
        fun ω ↦ -(ξ 0 ω : ℝ) + 1 :=
      hZξ0_ae.mono fun ω (hω : Z (ξ 0 ω) ω = 1) ↦ by simp_rw [hω, hdrift]; ring
    rw [variance_congr hae_diff,
      variance_add_const (X := fun ω ↦ -(ξ 0 ω : ℝ))
        (hξ_meas 0).coe_nnreal_real.neg.aestronglyMeasurable 1,
      variance_fun_neg, (hlaw_exp 0).variance_eq, variance_id_expMeasure one_pos]
    norm_num
  exact ⟨ℕ → ℝ≥0, inferInstance, P, Z, ξ, hregen, hint_ξ0, hmean, hdrift, hvar_pos⟩

end RemarkAndWitness

end Papers.arxiv_2305_13229
