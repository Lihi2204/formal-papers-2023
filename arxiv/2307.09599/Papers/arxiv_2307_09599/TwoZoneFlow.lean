module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Two-Zone Piecewise-Smooth ODE Flow and Poincaré Displacement Estimates

This module establishes Picard–Lindelöf zone existence, differentiation of the two-zone averaged
function $F_0$, the second-order Poincaré displacement error bound, and periodic gluing for
two-zone piecewise-smooth systems
$$\dot{\rho} = G_j(\varepsilon, \theta, \rho) =
  \varepsilon F_j(\theta, \rho) + \varepsilon^2 R_j(\varepsilon, \theta, \rho)$$
on $[0, \tau] \cup [\tau, T]$ ($0 < \tau < T$), supporting Theorem 3 (`\label{aver-theo-2}`,
`main.tex:170-178`) of Abreu and Martins (`arXiv:2307.09599`). Gronwall Lipschitz dependence and
local uniqueness are proved in `Papers.«arxiv-2307.09599».TwoZoneUniqueness`.

## Main declarations

* `Papers.«arxiv-2307.09599».IsTwoZonePeriodicSol`,
  `Papers.«arxiv-2307.09599».isTwoZonePeriodicSol_def`,
  `Papers.«arxiv-2307.09599».isTwoZonePeriodicSol_iff`: $T$-periodic two-zone crossing solution
  predicate.
* `Papers.«arxiv-2307.09599».twoZone_G_norm_le`,
  `Papers.«arxiv-2307.09599».twoZone_G_lip`,
  `Papers.«arxiv-2307.09599».hasDerivAt_twoZoneAvg`,
  `Papers.«arxiv-2307.09599».exists_twoZone_of_init`,
  `Papers.«arxiv-2307.09599».poincare_error_bound`,
  `Papers.«arxiv-2307.09599».build_periodic_of_fixed`: unbundled flow, Poincaré remainder, and
  periodic-gluing lemmas for two-zone averaging.

## Source correspondence

* `main.tex`:
  - Section 2 (`\eqref{ns-aver-syst}`, `\eqref{ns-averaged-func}`, `\label{aver-theo-2}`,
    `main.tex:140-178`): two-zone system flow, averaged function $F_0$, and Poincaré return map.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_09599

/-- A continuous $T$-periodic function $\rho : \mathbb{R} \to \mathbb{R}$ is a two-zone crossing
solution of $\dot{\rho} = G_j(\varepsilon, \theta, \rho)$ on $[0, \tau] \cup [\tau, T]$ when it
satisfies the first smooth ODE on $(0, \tau)$ and the second smooth ODE on $(\tau, T)$. -/
@[expose] def IsTwoZonePeriodicSol (G₁ G₂ : ℝ → ℝ → ℝ → ℝ) (τ T ε : ℝ) (ρ : ℝ → ℝ) : Prop :=
  Continuous ρ ∧
    (∀ θ ∈ Set.Ioo (0 : ℝ) τ, HasDerivAt ρ (G₁ ε θ (ρ θ)) θ) ∧
    (∀ θ ∈ Set.Ioo τ T, HasDerivAt ρ (G₂ ε θ (ρ θ)) θ) ∧
    (∀ θ : ℝ, ρ (θ + T) = ρ θ)

theorem isTwoZonePeriodicSol_def (G₁ G₂ : ℝ → ℝ → ℝ → ℝ) (τ T ε : ℝ) (ρ : ℝ → ℝ) :
    IsTwoZonePeriodicSol G₁ G₂ τ T ε ρ =
      (Continuous ρ ∧
        (∀ θ ∈ Set.Ioo (0 : ℝ) τ, HasDerivAt ρ (G₁ ε θ (ρ θ)) θ) ∧
        (∀ θ ∈ Set.Ioo τ T, HasDerivAt ρ (G₂ ε θ (ρ θ)) θ) ∧
        (∀ θ : ℝ, ρ (θ + T) = ρ θ)) := rfl

@[simp]
theorem isTwoZonePeriodicSol_iff {G₁ G₂ : ℝ → ℝ → ℝ → ℝ} {τ T ε : ℝ} {ρ : ℝ → ℝ} :
    IsTwoZonePeriodicSol G₁ G₂ τ T ε ρ ↔
      Continuous ρ ∧
        (∀ θ ∈ Set.Ioo (0 : ℝ) τ, HasDerivAt ρ (G₁ ε θ (ρ θ)) θ) ∧
        (∀ θ ∈ Set.Ioo τ T, HasDerivAt ρ (G₂ ε θ (ρ θ)) θ) ∧
        (∀ θ : ℝ, ρ (θ + T) = ρ θ) := Iff.rfl

private def clampIcc (lo hi r : ℝ) : ℝ := max lo (min hi r)

private lemma clampIcc_mem {lo hi r : ℝ} (h : lo ≤ hi) : clampIcc lo hi r ∈ Set.Icc lo hi := by
  unfold clampIcc
  exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private lemma clampIcc_eq_self {lo hi r : ℝ} (hr : r ∈ Set.Icc lo hi) :
    clampIcc lo hi r = r := by
  unfold clampIcc
  rw [min_eq_right hr.2, max_eq_right hr.1]

private lemma abs_clampIcc_sub_le (lo hi r₁ r₂ : ℝ) :
    |clampIcc lo hi r₁ - clampIcc lo hi r₂| ≤ |r₁ - r₂| := by
  unfold clampIcc
  have h1 : |min hi r₁ - min hi r₂| ≤ |r₁ - r₂| := by
    rcases le_total hi r₁ with h₁ | h₁ <;> rcases le_total hi r₂ with h₂ | h₂
    · simp [min_eq_left h₁, min_eq_left h₂]
    · rw [min_eq_left h₁, min_eq_right h₂, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right h₁, min_eq_left h₂, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right h₁, min_eq_right h₂]
  rcases le_total lo (min hi r₁) with h₁ | h₁ <;> rcases le_total lo (min hi r₂) with h₂ | h₂
  · rw [max_eq_right h₁, max_eq_right h₂]; exact h1
  · rw [max_eq_right h₁, max_eq_left h₂, abs_of_nonneg (by linarith)]
    calc
      min hi r₁ - lo ≤ min hi r₁ - min hi r₂ := by linarith
      _ ≤ |min hi r₁ - min hi r₂| := le_abs_self _
      _ ≤ |r₁ - r₂| := h1
  · rw [max_eq_left h₁, max_eq_right h₂, abs_of_nonpos (by linarith)]
    calc
      -(lo - min hi r₂) = min hi r₂ - lo := by ring
      _ ≤ min hi r₂ - min hi r₁ := by linarith
      _ ≤ |min hi r₁ - min hi r₂| :=
          (le_abs_self (min hi r₂ - min hi r₁)).trans_eq (abs_sub_comm _ _)
      _ ≤ |r₁ - r₂| := h1
  · simp [max_eq_left h₁, max_eq_left h₂]

/-- Right-hand ODE derivative at `[a, b)` from interior differentiability and joint continuity. -/
lemma hasDerivWithinAt_Ici_of_Ioo {f : ℝ → ℝ} {v : ℝ → ℝ → ℝ} {a b lo hi : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Set.Icc a b))
    (hmem : ∀ t ∈ Set.Icc a b, f t ∈ Set.Icc lo hi)
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Set.Icc a b ×ˢ Set.Icc lo hi))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (v t (f t)) t) :
    ∀ t ∈ Set.Ico a b, HasDerivWithinAt f (v t (f t)) (Set.Ici t) t := by
  intro t ht
  by_cases hta : t = a
  · subst hta
    refine hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
      ((hcont t ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT hab) ?_
    have hcomp : ContinuousOn (fun x ↦ v x (f x)) (Set.Icc t b) :=
      hv_cont.comp (continuousOn_id.prodMk hcont) fun x hx ↦ ⟨hx, hmem x hx⟩
    have htend : Tendsto (fun x ↦ v x (f x)) (𝓝[>] t) (𝓝 (v t (f t))) :=
      (((hcomp.continuousWithinAt ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self).tendsto).mono_left
        (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hab))
    refine htend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx
    exact (hd x hx).deriv.symm
  · have ht_Ioo : t ∈ Set.Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩
    exact (hd t ht_Ioo).hasDerivWithinAt

/-- Uniform linear-in-$|\varepsilon|$ norm bound for $G = \varepsilon F + \varepsilon^2 R$. -/
lemma twoZone_G_norm_le
    {G : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ → ℝ}
    {T a δmax εdom MF MR : ℝ} (hεdom : 0 < εdom)
    (hG_eq : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      G ε θ r = ε * F θ r + ε ^ 2 * R ε θ r)
    (hF_bd : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (a - δmax) (a + δmax), |F θ r| ≤ MF)
    (hR_bd : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      |R ε θ r| ≤ MR)
    {ε θ r : ℝ} (hε : |ε| < εdom) (hθ : θ ∈ Set.Icc 0 T)
    (hr : r ∈ Set.Icc (a - δmax) (a + δmax)) :
    |G ε θ r| ≤ |ε| * (MF + εdom * MR) := by
  rw [hG_eq ε θ r hε hθ hr]
  calc
    |ε * F θ r + ε ^ 2 * R ε θ r|
      ≤ |ε * F θ r| + |ε ^ 2 * R ε θ r| := abs_add_le _ _
    _ = |ε| * |F θ r| + |ε| * (|ε| * |R ε θ r|) := by
          rw [abs_mul, abs_mul, abs_pow, sq]; ring
    _ ≤ |ε| * MF + |ε| * (εdom * MR) := by
          have h1 : |ε| * |F θ r| ≤ |ε| * MF :=
            mul_le_mul_of_nonneg_left (hF_bd θ hθ r hr) (abs_nonneg _)
          have h2 : |ε| * |R ε θ r| ≤ εdom * MR :=
            mul_le_mul hε.le (hR_bd ε θ r hε hθ hr) (abs_nonneg _) hεdom.le
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = |ε| * (MF + εdom * MR) := by ring

/-- Uniform radial Lipschitz bound for $G = \varepsilon F + \varepsilon^2 R$. -/
lemma twoZone_G_lip
    {G : ℝ → ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ → ℝ}
    {T a δmax εdom KF KR : ℝ} (hεdom : 0 < εdom) (hKF : 0 ≤ KF) (hKR : 0 ≤ KR)
    (hG_eq : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      G ε θ r = ε * F θ r + ε ^ 2 * R ε θ r)
    (hF_lip : ∀ θ ∈ Set.Icc 0 T, ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |F θ r₁ - F θ r₂| ≤ KF * |r₁ - r₂|)
    (hR_lip : ∀ ε θ, |ε| < εdom → θ ∈ Set.Icc 0 T → ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |R ε θ r₁ - R ε θ r₂| ≤ KR * |r₁ - r₂|)
    {ε θ : ℝ} (hε : |ε| < εdom) (hθ : θ ∈ Set.Icc 0 T) :
    LipschitzOnWith (Real.toNNReal (|ε| * (KF + εdom * KR))) (G ε θ)
      (Set.Icc (a - δmax) (a + δmax)) := by
  have hKG : 0 ≤ KF + εdom * KR := by positivity
  refine LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hKG),
    hG_eq ε θ r₁ hε hθ hr₁, hG_eq ε θ r₂ hε hθ hr₂]
  have hrew : (ε * F θ r₁ + ε ^ 2 * R ε θ r₁) - (ε * F θ r₂ + ε ^ 2 * R ε θ r₂) =
      ε * (F θ r₁ - F θ r₂) + ε ^ 2 * (R ε θ r₁ - R ε θ r₂) := by ring
  rw [hrew]
  calc
    |ε * (F θ r₁ - F θ r₂) + ε ^ 2 * (R ε θ r₁ - R ε θ r₂)|
      ≤ |ε| * |F θ r₁ - F θ r₂| + |ε| * (|ε| * |R ε θ r₁ - R ε θ r₂|) := by
          calc
            _ ≤ |ε * (F θ r₁ - F θ r₂)| + |ε ^ 2 * (R ε θ r₁ - R ε θ r₂)| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul, abs_pow, sq]; ring
    _ ≤ |ε| * (KF * |r₁ - r₂|) + |ε| * (εdom * (KR * |r₁ - r₂|)) := by
          have h1 : |ε| * |F θ r₁ - F θ r₂| ≤ |ε| * (KF * |r₁ - r₂|) :=
            mul_le_mul_of_nonneg_left (hF_lip θ hθ r₁ hr₁ r₂ hr₂) (abs_nonneg _)
          have h2 : |ε| * |R ε θ r₁ - R ε θ r₂| ≤ εdom * (KR * |r₁ - r₂|) :=
            mul_le_mul hε.le (hR_lip ε θ hε hθ r₁ hr₁ r₂ hr₂) (abs_nonneg _) hεdom.le
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = |ε| * (KF + εdom * KR) * |r₁ - r₂| := by ring

/-- Derivative of the two-zone averaged function $F_0$ at $a$. -/
lemma hasDerivAt_twoZoneAvg
    {F₁ F₂ dF₁ dF₂ : ℝ → ℝ → ℝ} {τ T a δmax MdF : ℝ}
    (hτ : 0 < τ) (hτT : τ < T) (hδmax : 0 < δmax)
    (hF₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F₁ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hF₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F₂ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hdF₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dF₁ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hdF₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dF₂ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hF₁_deriv : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo (a - δmax) (a + δmax),
      HasDerivAt (F₁ θ) (dF₁ θ r) r)
    (hF₂_deriv : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Ioo (a - δmax) (a + δmax),
      HasDerivAt (F₂ θ) (dF₂ θ r) r)
    (hdF₁_bd : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (a - δmax) (a + δmax), |dF₁ θ r| ≤ MdF)
    (hdF₂_bd : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (a - δmax) (a + δmax), |dF₂ θ r| ≤ MdF) :
    HasDerivAt (fun z ↦ (1 / T) * ((∫ θ in (0 : ℝ)..τ, F₁ θ z) + (∫ θ in τ..T, F₂ θ z)))
      ((1 / T) * ((∫ θ in (0 : ℝ)..τ, dF₁ θ a) + (∫ θ in τ..T, dF₂ θ a))) a := by
  have hball : Metric.ball a δmax ∈ nhds a := Metric.ball_mem_nhds a hδmax
  have ha_mem : a ∈ Set.Icc (a - δmax) (a + δmax) :=
    ⟨by linarith [hδmax], by linarith [hδmax]⟩
  have h1 : HasDerivAt (fun z ↦ ∫ θ in (0 : ℝ)..τ, F₁ θ z)
      (∫ θ in (0 : ℝ)..τ, dF₁ θ a) a := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z θ ↦ F₁ θ z) (F' := fun z θ ↦ dF₁ θ z) (x₀ := a) (a := 0) (b := τ)
      (s := Metric.ball a δmax) (bound := fun _ ↦ MdF) hball ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hball] with z hz
      rw [Real.ball_eq_Ioo] at hz
      rw [Set.uIoc_of_le hτ.le]
      exact (hF₁_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun (θ : ℝ) (hθ : θ ∈ Set.Ioc 0 τ) ↦
          ⟨⟨hθ.1.le, hθ.2.trans hτT.le⟩, ⟨hz.1.le, hz.2.le⟩⟩).aestronglyMeasurable
        measurableSet_Ioc
    · exact (hF₁_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun (θ : ℝ) (hθ : θ ∈ Set.Icc 0 τ) ↦
          ⟨⟨hθ.1, hθ.2.trans hτT.le⟩, ha_mem⟩).intervalIntegrable_of_Icc hτ.le
    · rw [Set.uIoc_of_le hτ.le]
      exact (hdF₁_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun (θ : ℝ) (hθ : θ ∈ Set.Ioc 0 τ) ↦
          ⟨⟨hθ.1.le, hθ.2.trans hτT.le⟩, ha_mem⟩).aestronglyMeasurable measurableSet_Ioc
    · refine Filter.Eventually.of_forall fun θ hθ z hz ↦ ?_
      rw [Set.uIoc_of_le hτ.le] at hθ
      rw [Real.ball_eq_Ioo] at hz
      rw [Real.norm_eq_abs]
      exact hdF₁_bd θ ⟨hθ.1.le, hθ.2.trans hτT.le⟩ z ⟨hz.1.le, hz.2.le⟩
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun θ hθ z hz ↦ ?_
      rw [Set.uIoc_of_le hτ.le] at hθ
      rw [Real.ball_eq_Ioo] at hz
      exact hF₁_deriv θ ⟨hθ.1.le, hθ.2.trans hτT.le⟩ z hz
  have h2 : HasDerivAt (fun z ↦ ∫ θ in τ..T, F₂ θ z)
      (∫ θ in τ..T, dF₂ θ a) a := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z θ ↦ F₂ θ z) (F' := fun z θ ↦ dF₂ θ z) (x₀ := a) (a := τ) (b := T)
      (s := Metric.ball a δmax) (bound := fun _ ↦ MdF) hball ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hball] with z hz
      rw [Real.ball_eq_Ioo] at hz
      rw [Set.uIoc_of_le hτT.le]
      exact (hF₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun (θ : ℝ) (hθ : θ ∈ Set.Ioc τ T) ↦
          ⟨⟨hτ.le.trans hθ.1.le, hθ.2⟩, ⟨hz.1.le, hz.2.le⟩⟩).aestronglyMeasurable
        measurableSet_Ioc
    · exact (hF₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun (θ : ℝ) (hθ : θ ∈ Set.Icc τ T) ↦
          ⟨⟨hτ.le.trans hθ.1, hθ.2⟩, ha_mem⟩).intervalIntegrable_of_Icc hτT.le
    · rw [Set.uIoc_of_le hτT.le]
      exact (hdF₂_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun (θ : ℝ) (hθ : θ ∈ Set.Ioc τ T) ↦
          ⟨⟨hτ.le.trans hθ.1.le, hθ.2⟩, ha_mem⟩).aestronglyMeasurable measurableSet_Ioc
    · refine Filter.Eventually.of_forall fun θ hθ z hz ↦ ?_
      rw [Set.uIoc_of_le hτT.le] at hθ
      rw [Real.ball_eq_Ioo] at hz
      rw [Real.norm_eq_abs]
      exact hdF₂_bd θ ⟨hτ.le.trans hθ.1.le, hθ.2⟩ z ⟨hz.1.le, hz.2.le⟩
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun θ hθ z hz ↦ ?_
      rw [Set.uIoc_of_le hτT.le] at hθ
      rw [Real.ball_eq_Ioo] at hz
      exact hF₂_deriv θ ⟨hτ.le.trans hθ.1.le, hθ.2⟩ z hz
  exact (h1.add h2).const_mul (1 / T)

private lemma exists_zone_sol {G : ℝ → ℝ → ℝ → ℝ} {T a δmax εdom CG KG : ℝ}
    (hT : 0 < T) (hδmax : 0 < δmax) (hCG : 0 ≤ CG) (hKG : 0 ≤ KG)
    (hG_cont : ∀ ε, |ε| < εdom →
      ContinuousOn (fun p : ℝ × ℝ ↦ G ε p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hG_norm : ∀ {ε θ r}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      r ∈ Set.Icc (a - δmax) (a + δmax) → |G ε θ r| ≤ |ε| * CG)
    (hG_lip : ∀ {ε θ}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      LipschitzOnWith (Real.toNNReal (|ε| * KG)) (G ε θ) (Set.Icc (a - δmax) (a + δmax)))
    {t₀ t₁ ε w : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ T)
    (hε : |ε| < εdom) (hw : w ∈ Set.Icc (a - 3 * δmax / 4) (a + 3 * δmax / 4))
    (hstep : |ε| * CG * T ≤ δmax / 4) :
    ∃ ρ : ℝ → ℝ, ρ t₀ = w ∧ ContinuousOn ρ (Set.Icc t₀ t₁) ∧
      (∀ θ ∈ Set.Ioo t₀ t₁, HasDerivAt ρ (G ε θ (ρ θ)) θ) ∧
      (∀ θ ∈ Set.Icc t₀ t₁, |ρ θ - w| ≤ |ε| * CG * T) := by
  have hlo_hi : a - δmax ≤ a + δmax := by linarith [hδmax]
  let cl := clampIcc (a - δmax) (a + δmax)
  let Gp : ℝ → ℝ → ℝ := fun θ r ↦ G ε θ (cl r)
  have hIcc : Set.Icc t₀ t₁ ⊆ Set.Icc 0 T := fun θ hθ ↦ ⟨ht₀.trans hθ.1, hθ.2.trans ht₁⟩
  have hT_nonneg : 0 ≤ T := hT.le
  let rad := Real.toNNReal (|ε| * CG * T + 1)
  have hrad_val : (rad : ℝ) = |ε| * CG * T + 1 :=
    Real.coe_toNNReal _ (by positivity)
  have hpl : IsPicardLindelof Gp ⟨t₀, ⟨le_rfl, ht₀₁⟩⟩ w
      rad 0 (Real.toNNReal (|ε| * CG)) (Real.toNNReal (|ε| * KG)) := {
    lipschitzOnWith := fun θ hθ ↦ by
      refine LipschitzOnWith.of_dist_le_mul fun r₁ _ r₂ _ ↦ ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hKG)]
      have hlip := (hG_lip hε (hIcc hθ)).dist_le_mul (cl r₁) (clampIcc_mem hlo_hi)
        (cl r₂) (clampIcc_mem hlo_hi)
      rw [Real.dist_eq, Real.dist_eq,
        Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hKG)] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left (abs_clampIcc_sub_le _ _ r₁ r₂)
        (mul_nonneg (abs_nonneg _) hKG))
    continuousOn := fun r _ ↦
      ((hG_cont ε hε).comp (continuousOn_id.prodMk continuousOn_const)
        fun θ hθ ↦ ⟨hIcc hθ, clampIcc_mem hlo_hi⟩)
    norm_le := fun θ hθ r _ ↦ by
      rw [Real.norm_eq_abs, Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hCG)]
      exact hG_norm hε (hIcc hθ) (clampIcc_mem hlo_hi)
    mul_max_le := by
      rw [sub_self, max_eq_left (sub_nonneg.mpr ht₀₁),
        Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hCG), hrad_val]
      simp only [NNReal.coe_zero, sub_zero]
      have : |ε| * CG * (t₁ - t₀) ≤ |ε| * CG * T :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (abs_nonneg _) hCG)
      linarith
  }
  have hw_mem : w ∈ Metric.closedBall w (0 : ℝ≥0) := Metric.mem_closedBall_self le_rfl
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hw_mem
  have hfix := (ODE.FunSpace.isFixedPt_next_iff hpl hw_mem).mp hα
  let ρ : ℝ → ℝ := α.compProj
  have hρ_0 : ρ t₀ = w := by
    have h0 := hfix ⟨t₀, ⟨le_rfl, ht₀₁⟩⟩
    simpa [ρ, ODE.FunSpace.compProj_val, ODE.picard_apply₀] using h0
  have hρ_pic : ∀ θ ∈ Set.Icc t₀ t₁, ρ θ = ODE.picard Gp t₀ w ρ θ := fun θ hθ ↦ by
    dsimp only [ρ, ODE.FunSpace.compProj]
    rw [Set.projIcc_of_mem ht₀₁ hθ]
    exact hfix ⟨θ, hθ⟩
  have hρ_bd : ∀ θ ∈ Set.Icc t₀ t₁, |ρ θ - w| ≤ |ε| * CG * T := by
    intro θ hθ
    rw [hρ_pic θ hθ, ODE.picard_apply, add_sub_cancel_left, ← Real.norm_eq_abs]
    calc
      ‖∫ s in t₀..θ, Gp s (ρ s)‖ ≤ (|ε| * CG) * |θ - t₀| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [Set.uIoc_of_le hθ.1] at hs
        rw [Real.norm_eq_abs]
        exact hG_norm hε ⟨ht₀.trans hs.1.le, (hs.2.trans hθ.2).trans ht₁⟩ (clampIcc_mem hlo_hi)
      _ = |ε| * CG * (θ - t₀) := by rw [abs_of_nonneg (sub_nonneg.mpr hθ.1)]
      _ ≤ |ε| * CG * T :=
        mul_le_mul_of_nonneg_left (by linarith [hθ.2]) (mul_nonneg (abs_nonneg _) hCG)
  have hρ_mem : ∀ θ ∈ Set.Icc t₀ t₁, ρ θ ∈ Set.Icc (a - δmax) (a + δmax) := by
    intro θ hθ
    have hbd := abs_le.mp (hρ_bd θ hθ)
    exact ⟨by linarith [hw.1, hbd.1, hstep], by linarith [hw.2, hbd.2, hstep]⟩
  have hρ_ball : ∀ θ ∈ Set.Icc t₀ t₁, ρ θ ∈ Metric.closedBall w (rad : ℝ) := by
    intro θ hθ
    rw [Metric.mem_closedBall, Real.dist_eq, hrad_val]
    linarith [hρ_bd θ hθ]
  have hρ_d : ∀ θ ∈ Set.Ioo t₀ t₁, HasDerivAt ρ (G ε θ (ρ θ)) θ := by
    intro θ hθ
    have hd := ODE.hasDerivWithinAt_picard_Icc ⟨le_rfl, ht₀₁⟩ hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn hρ_ball w ⟨hθ.1.le, hθ.2.le⟩
    have hd' := (hd.congr hρ_pic (hρ_pic θ ⟨hθ.1.le, hθ.2.le⟩)).hasDerivAt
      (Icc_mem_nhds hθ.1 hθ.2)
    have hgp : Gp θ (ρ θ) = G ε θ (ρ θ) := by
      dsimp only [Gp, cl]
      rw [clampIcc_eq_self (hρ_mem θ ⟨hθ.1.le, hθ.2.le⟩)]
    rwa [hgp] at hd'
  exact ⟨ρ, hρ_0, α.continuous_compProj.continuousOn, hρ_d, hρ_bd⟩

private def periodicExtend (T : ℝ) (ρ₀ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ρ₀ (θ - T * ↑⌊θ / T⌋)

private lemma periodicExtend_periodic {T : ℝ} (hT : T ≠ 0) (ρ₀ : ℝ → ℝ) (θ : ℝ) :
    periodicExtend T ρ₀ (θ + T) = periodicExtend T ρ₀ θ := by
  unfold periodicExtend
  have hdiv : (θ + T) / T = θ / T + 1 := by field_simp [hT]
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  congr 1
  ring

private lemma periodicExtend_eq_of_Ico {T : ℝ} (hT : 0 < T) (ρ₀ : ℝ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 T) : periodicExtend T ρ₀ θ = ρ₀ θ := by
  unfold periodicExtend
  have hfl : ⌊θ / T⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp [div_nonneg hθ.1 hT.le], by
    rw [Int.cast_zero, zero_add]; exact (div_lt_one hT).mpr hθ.2⟩
  rw [hfl, Int.cast_zero, mul_zero, sub_zero]

private lemma periodicExtend_continuous {T : ℝ} (hT : 0 < T) {ρ₀ : ℝ → ℝ}
    (hcont : ContinuousOn ρ₀ (Set.Icc 0 T)) (hend : ρ₀ T = ρ₀ 0) :
    Continuous (periodicExtend T ρ₀) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  let k : ℤ := ⌊θ₀ / T⌋
  have hk_le : (k : ℝ) * T ≤ θ₀ := (le_div_iff₀ hT).mp (Int.floor_le (θ₀ / T))
  have hlt_k1 : θ₀ < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (θ₀ / T))
  by_cases hleft : θ₀ = (k : ℝ) * T
  · rw [Metric.continuousAt_iff]
    intro η hη
    have hcont0 : ContinuousWithinAt ρ₀ (Set.Icc 0 T) 0 := hcont 0 ⟨le_rfl, hT.le⟩
    have hcontT : ContinuousWithinAt ρ₀ (Set.Icc 0 T) T := hcont T ⟨hT.le, le_rfl⟩
    rw [Metric.continuousWithinAt_iff] at hcont0 hcontT
    obtain ⟨δ₁, hδ₁, h0⟩ := hcont0 η hη
    obtain ⟨δ₂, hδ₂, hT_ball⟩ := hcontT η hη
    refine ⟨min (min δ₁ δ₂) (T / 2), by positivity, fun θ hθ ↦ ?_⟩
    rw [Real.dist_eq] at hθ
    have hper_eq : periodicExtend T ρ₀ θ₀ = ρ₀ 0 := by
      have h0mem : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, hT⟩
      have hshift : periodicExtend T ρ₀ θ₀ = periodicExtend T ρ₀ 0 := by
        rw [hleft, ← zero_add ((k : ℝ) * T)]
        have : ∀ n : ℤ, periodicExtend T ρ₀ (0 + (n : ℝ) * T) = periodicExtend T ρ₀ 0 := by
          intro n
          induction n using Int.induction_on with
          | zero => simp
          | succ i ih =>
              push_cast at ih ⊢
              have hrew : (0 : ℝ) + ((i : ℝ) + 1) * T = (0 + (i : ℝ) * T) + T := by ring
              rw [hrew, periodicExtend_periodic hT.ne', ih]
          | pred i ih =>
              push_cast at ih ⊢
              have hrew : (0 : ℝ) + (-(i : ℝ) - 1) * T + T = 0 + (-(i : ℝ)) * T := by ring
              rw [← periodicExtend_periodic hT.ne', hrew, ih]
        exact this k
      rw [hshift, periodicExtend_eq_of_Ico hT ρ₀ h0mem]
    rw [hper_eq]
    rcases le_or_gt θ₀ θ with hge | hlt
    · have hmem : θ - (k : ℝ) * T ∈ Set.Icc 0 T :=
        ⟨by linarith, by linarith [abs_lt.mp hθ, min_le_right (min δ₁ δ₂) (T / 2)]⟩
      have hshift : periodicExtend T ρ₀ θ = ρ₀ (θ - (k : ℝ) * T) := by
        have hfl : ⌊θ / T⌋ = k := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ hT).mpr (by linarith), (div_lt_iff₀ hT).mpr (by
            linarith [abs_lt.mp hθ, min_le_right (min δ₁ δ₂) (T / 2)])⟩
        unfold periodicExtend; rw [hfl, mul_comm]
      rw [hshift]
      refine h0 hmem ?_
      rw [Real.dist_eq, sub_zero]
      have h1 := (abs_lt.mp hθ).2
      have h2 := min_le_left (min δ₁ δ₂) (T / 2)
      have h3 := min_le_left δ₁ δ₂
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hmem : θ - ((k : ℝ) - 1) * T ∈ Set.Icc 0 T :=
        ⟨by linarith [abs_lt.mp hθ, min_le_right (min δ₁ δ₂) (T / 2)], by linarith⟩
      have hshift : periodicExtend T ρ₀ θ = ρ₀ (θ - ((k : ℝ) - 1) * T) := by
        have hfl : ⌊θ / T⌋ = k - 1 := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ hT).mpr (by
              push_cast; linarith [abs_lt.mp hθ, min_le_right (min δ₁ δ₂) (T / 2)]),
           (div_lt_iff₀ hT).mpr (by push_cast; linarith)⟩
        unfold periodicExtend; rw [hfl]; push_cast; ring_nf
      rw [hshift, ← hend]
      refine hT_ball hmem ?_
      rw [Real.dist_eq]
      have h1 := (abs_lt.mp hθ).1
      have h2 := min_le_left (min δ₁ δ₂) (T / 2)
      have h3 := min_le_right δ₁ δ₂
      have hneg : θ - ((k : ℝ) - 1) * T - T < 0 := by linarith
      rw [abs_of_neg hneg]
      linarith
  · have hgt : (k : ℝ) * T < θ₀ := lt_of_le_of_ne hk_le (Ne.symm hleft)
    have hmem₀ : θ₀ - (k : ℝ) * T ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
    have hev : ∀ᶠ θ in nhds θ₀, periodicExtend T ρ₀ θ = ρ₀ (θ - (k : ℝ) * T) := by
      filter_upwards [Ioo_mem_nhds hgt hlt_k1] with θ hθ
      have hfl : ⌊θ / T⌋ = k := Int.floor_eq_iff.mpr
        ⟨(le_div_iff₀ hT).mpr hθ.1.le, (div_lt_iff₀ hT).mpr hθ.2⟩
      unfold periodicExtend; rw [hfl, mul_comm]
    have hcont_at : ContinuousAt (fun θ ↦ ρ₀ (θ - (k : ℝ) * T)) θ₀ :=
      ContinuousAt.comp (f := fun θ ↦ θ - (k : ℝ) * T) (g := ρ₀)
        (hcont.continuousAt (Icc_mem_nhds hmem₀.1 hmem₀.2))
        (continuous_id.sub continuous_const).continuousAt
    exact hcont_at.congr_of_eventuallyEq hev

/-- Second-order error bound for the two-zone Poincaré displacement over $[0, T]$. -/
lemma poincare_error_bound
    {G₁ G₂ : ℝ → ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ → ℝ} {R₁ R₂ : ℝ → ℝ → ℝ → ℝ}
    {τ T a δmax εdom MR KF CG : ℝ}
    (hτ : 0 < τ) (hτT : τ < T) (hδmax : 0 < δmax)
    (hKF : 0 ≤ KF) (hCG : 0 ≤ CG)
    (hG₁_eq : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      G₁ ε θ r = ε * F₁ θ r + ε ^ 2 * R₁ ε θ r)
    (hG₂_eq : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      G₂ ε θ r = ε * F₂ θ r + ε ^ 2 * R₂ ε θ r)
    (hG₁_cont : ∀ ε, |ε| < εdom →
      ContinuousOn (fun p : ℝ × ℝ ↦ G₁ ε p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hG₂_cont : ∀ ε, |ε| < εdom →
      ContinuousOn (fun p : ℝ × ℝ ↦ G₂ ε p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hF₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F₁ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hF₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F₂ p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hR₁_bd : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      |R₁ ε θ r| ≤ MR)
    (hR₂_bd : ∀ ε θ r, |ε| < εdom → θ ∈ Set.Icc 0 T → r ∈ Set.Icc (a - δmax) (a + δmax) →
      |R₂ ε θ r| ≤ MR)
    (hF₁_lip : ∀ θ ∈ Set.Icc 0 T, ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |F₁ θ r₁ - F₁ θ r₂| ≤ KF * |r₁ - r₂|)
    (hF₂_lip : ∀ θ ∈ Set.Icc 0 T, ∀ r₁ ∈ Set.Icc (a - δmax) (a + δmax),
      ∀ r₂ ∈ Set.Icc (a - δmax) (a + δmax), |F₂ θ r₁ - F₂ θ r₂| ≤ KF * |r₁ - r₂|)
    {ε z : ℝ} (hε : |ε| < εdom) (hz : z ∈ Set.Icc (a - δmax / 2) (a + δmax / 2))
    (hstep : |ε| * CG * T ≤ δmax / 4)
    {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁_0 : ρ₁ 0 = z) (hρ₁_c : ContinuousOn ρ₁ (Set.Icc 0 τ))
    (hρ₁_d : ∀ θ ∈ Set.Ioo 0 τ, HasDerivAt ρ₁ (G₁ ε θ (ρ₁ θ)) θ)
    (hρ₁_bd : ∀ θ ∈ Set.Icc 0 τ, |ρ₁ θ - z| ≤ |ε| * CG * T)
    (hρ₂_τ : ρ₂ τ = ρ₁ τ) (hρ₂_c : ContinuousOn ρ₂ (Set.Icc τ T))
    (hρ₂_d : ∀ θ ∈ Set.Ioo τ T, HasDerivAt ρ₂ (G₂ ε θ (ρ₂ θ)) θ)
    (hρ₂_bd : ∀ θ ∈ Set.Icc τ T, |ρ₂ θ - ρ₁ τ| ≤ |ε| * CG * T) :
    |(ρ₂ T - z) - ε * T * ((1 / T) * ((∫ θ in (0 : ℝ)..τ, F₁ θ z) + (∫ θ in τ..T, F₂ θ z)))| ≤
      T * (2 * KF * CG * T + MR) * ε ^ 2 := by
  have hT : 0 < T := hτ.trans hτT
  have hT_nn : 0 ≤ T := hT.le
  have hz_mem : z ∈ Set.Icc (a - δmax) (a + δmax) :=
    ⟨by linarith [hz.1, hδmax], by linarith [hz.2, hδmax]⟩
  have hρ₁_mem : ∀ θ ∈ Set.Icc 0 τ, ρ₁ θ ∈ Set.Icc (a - δmax) (a + δmax) := by
    intro θ hθ; have h := abs_le.mp (hρ₁_bd θ hθ)
    exact ⟨by linarith [hz.1, h.1, hstep, hδmax], by linarith [hz.2, h.2, hstep, hδmax]⟩
  have hρ₂_z : ∀ θ ∈ Set.Icc τ T, |ρ₂ θ - z| ≤ 2 * (|ε| * CG * T) := by
    intro θ hθ
    calc
      |ρ₂ θ - z| = |(ρ₂ θ - ρ₁ τ) + (ρ₁ τ - z)| := by ring_nf
      _ ≤ |ρ₂ θ - ρ₁ τ| + |ρ₁ τ - z| := abs_add_le _ _
      _ ≤ |ε| * CG * T + |ε| * CG * T :=
          add_le_add (hρ₂_bd θ hθ) (hρ₁_bd τ ⟨hτ.le, le_rfl⟩)
      _ = 2 * (|ε| * CG * T) := by ring
  have hρ₂_mem : ∀ θ ∈ Set.Icc τ T, ρ₂ θ ∈ Set.Icc (a - δmax) (a + δmax) := by
    intro θ hθ; have h := abs_le.mp (hρ₂_z θ hθ)
    exact ⟨by linarith [hz.1, h.1, hstep], by linarith [hz.2, h.2, hstep]⟩
  have hint1_G : IntervalIntegrable (fun θ ↦ G₁ ε θ (ρ₁ θ)) volume 0 τ :=
    ((hG₁_cont ε hε).comp (continuousOn_id.prodMk hρ₁_c) fun θ hθ ↦
      ⟨⟨hθ.1, hθ.2.trans hτT.le⟩, hρ₁_mem θ hθ⟩).intervalIntegrable_of_Icc hτ.le
  have hint2_G : IntervalIntegrable (fun θ ↦ G₂ ε θ (ρ₂ θ)) volume τ T :=
    ((hG₂_cont ε hε).comp (continuousOn_id.prodMk hρ₂_c) fun θ hθ ↦
      ⟨⟨hτ.le.trans hθ.1, hθ.2⟩, hρ₂_mem θ hθ⟩).intervalIntegrable_of_Icc hτT.le
  have hint1_F : IntervalIntegrable (fun θ ↦ ε * F₁ θ z) volume 0 τ :=
    ((hF₁_cont.comp (continuousOn_id.prodMk continuousOn_const) fun θ (hθ : θ ∈ Set.Icc 0 τ) ↦
      ⟨⟨hθ.1, hθ.2.trans hτT.le⟩, hz_mem⟩).const_mul ε).intervalIntegrable_of_Icc hτ.le
  have hint2_F : IntervalIntegrable (fun θ ↦ ε * F₂ θ z) volume τ T :=
    ((hF₂_cont.comp (continuousOn_id.prodMk continuousOn_const) fun θ (hθ : θ ∈ Set.Icc τ T) ↦
      ⟨⟨hτ.le.trans hθ.1, hθ.2⟩, hz_mem⟩).const_mul ε).intervalIntegrable_of_Icc hτT.le
  have hftc1 : ρ₁ τ - z = ∫ θ in (0 : ℝ)..τ, G₁ ε θ (ρ₁ θ) := by
    rw [← hρ₁_0]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.le hρ₁_c hρ₁_d hint1_G).symm
  have hftc2 : ρ₂ T - ρ₁ τ = ∫ θ in τ..T, G₂ ε θ (ρ₂ θ) := by
    rw [← hρ₂_τ]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτT.le hρ₂_c hρ₂_d hint2_G).symm
  have hdiff1 : |(ρ₁ τ - z) - ∫ θ in (0 : ℝ)..τ, ε * F₁ θ z| ≤
      τ * (KF * CG * T + MR) * ε ^ 2 := by
    rw [hftc1, ← intervalIntegral.integral_sub hint1_G hint1_F, ← Real.norm_eq_abs]
    calc
      ‖∫ θ in (0 : ℝ)..τ, (G₁ ε θ (ρ₁ θ) - ε * F₁ θ z)‖
        ≤ ((KF * CG * T + MR) * ε ^ 2) * |τ - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
          rw [Set.uIoc_of_le hτ.le] at hθ
          have hθT : θ ∈ Set.Icc 0 T := ⟨hθ.1.le, hθ.2.trans hτT.le⟩
          have hθ1 : θ ∈ Set.Icc 0 τ := ⟨hθ.1.le, hθ.2⟩
          rw [Real.norm_eq_abs, hG₁_eq ε θ (ρ₁ θ) hε hθT (hρ₁_mem θ hθ1)]
          have hrew : (ε * F₁ θ (ρ₁ θ) + ε ^ 2 * R₁ ε θ (ρ₁ θ)) - ε * F₁ θ z =
              ε * (F₁ θ (ρ₁ θ) - F₁ θ z) + ε ^ 2 * R₁ ε θ (ρ₁ θ) := by ring
          rw [hrew]
          calc
            |ε * (F₁ θ (ρ₁ θ) - F₁ θ z) + ε ^ 2 * R₁ ε θ (ρ₁ θ)|
              ≤ |ε| * |F₁ θ (ρ₁ θ) - F₁ θ z| + |ε| ^ 2 * |R₁ ε θ (ρ₁ θ)| := by
                  calc
                    _ ≤ |ε * (F₁ θ (ρ₁ θ) - F₁ θ z)| + |ε ^ 2 * R₁ ε θ (ρ₁ θ)| :=
                      abs_add_le _ _
                    _ = _ := by rw [abs_mul, abs_mul, abs_pow]
            _ ≤ |ε| * (KF * (|ε| * CG * T)) + |ε| ^ 2 * MR := by
                  have ha := (hF₁_lip θ hθT (ρ₁ θ) (hρ₁_mem θ hθ1) z hz_mem).trans
                    (mul_le_mul_of_nonneg_left (hρ₁_bd θ hθ1) hKF)
                  have hb := hR₁_bd ε θ (ρ₁ θ) hε hθT (hρ₁_mem θ hθ1)
                  gcongr
            _ = (KF * CG * T + MR) * ε ^ 2 := by
                  have h1 : |ε| ^ 2 * (KF * CG * T) = KF * CG * T * ε ^ 2 := by
                    rw [sq_abs]; ring
                  have h2 : |ε| ^ 2 * MR = MR * ε ^ 2 := by rw [sq_abs]; ring
                  linarith [show |ε| * (KF * (|ε| * CG * T)) =
                    |ε| ^ 2 * (KF * CG * T) by ring,
                    show (KF * CG * T + MR) * ε ^ 2 =
                    KF * CG * T * ε ^ 2 + MR * ε ^ 2 by ring]
      _ = τ * (KF * CG * T + MR) * ε ^ 2 := by
          rw [sub_zero, abs_of_nonneg hτ.le]; ring
  have hdiff2 : |(ρ₂ T - ρ₁ τ) - ∫ θ in τ..T, ε * F₂ θ z| ≤
      (T - τ) * (2 * KF * CG * T + MR) * ε ^ 2 := by
    rw [hftc2, ← intervalIntegral.integral_sub hint2_G hint2_F, ← Real.norm_eq_abs]
    calc
      ‖∫ θ in τ..T, (G₂ ε θ (ρ₂ θ) - ε * F₂ θ z)‖
        ≤ ((2 * KF * CG * T + MR) * ε ^ 2) * |T - τ| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
          rw [Set.uIoc_of_le hτT.le] at hθ
          have hθT : θ ∈ Set.Icc 0 T := ⟨hτ.le.trans hθ.1.le, hθ.2⟩
          have hθ2 : θ ∈ Set.Icc τ T := ⟨hθ.1.le, hθ.2⟩
          rw [Real.norm_eq_abs, hG₂_eq ε θ (ρ₂ θ) hε hθT (hρ₂_mem θ hθ2)]
          have hrew : (ε * F₂ θ (ρ₂ θ) + ε ^ 2 * R₂ ε θ (ρ₂ θ)) - ε * F₂ θ z =
              ε * (F₂ θ (ρ₂ θ) - F₂ θ z) + ε ^ 2 * R₂ ε θ (ρ₂ θ) := by ring
          rw [hrew]
          calc
            |ε * (F₂ θ (ρ₂ θ) - F₂ θ z) + ε ^ 2 * R₂ ε θ (ρ₂ θ)|
              ≤ |ε| * |F₂ θ (ρ₂ θ) - F₂ θ z| + |ε| ^ 2 * |R₂ ε θ (ρ₂ θ)| := by
                  calc
                    _ ≤ |ε * (F₂ θ (ρ₂ θ) - F₂ θ z)| + |ε ^ 2 * R₂ ε θ (ρ₂ θ)| :=
                      abs_add_le _ _
                    _ = _ := by rw [abs_mul, abs_mul, abs_pow]
            _ ≤ |ε| * (KF * (2 * (|ε| * CG * T))) + |ε| ^ 2 * MR := by
                  have ha := (hF₂_lip θ hθT (ρ₂ θ) (hρ₂_mem θ hθ2) z hz_mem).trans
                    (mul_le_mul_of_nonneg_left (hρ₂_z θ hθ2) hKF)
                  have hb := hR₂_bd ε θ (ρ₂ θ) hε hθT (hρ₂_mem θ hθ2)
                  gcongr
            _ = (2 * KF * CG * T + MR) * ε ^ 2 := by
                  have h1 : |ε| ^ 2 * (KF * CG * T * 2) =
                      KF * CG * T * ε ^ 2 * 2 := by rw [sq_abs]; ring
                  have h2 : |ε| ^ 2 * MR = MR * ε ^ 2 := by rw [sq_abs]; ring
                  linarith [show |ε| * (KF * (2 * (|ε| * CG * T))) =
                    |ε| ^ 2 * (KF * CG * T * 2) by ring,
                    show (2 * KF * CG * T + MR) * ε ^ 2 =
                    KF * CG * T * ε ^ 2 * 2 + MR * ε ^ 2 by ring]
      _ = (T - τ) * (2 * KF * CG * T + MR) * ε ^ 2 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hτT.le)]; ring
  have hF₀_rew : ε * T * ((1 / T) * ((∫ θ in (0 : ℝ)..τ, F₁ θ z) + (∫ θ in τ..T, F₂ θ z))) =
      (∫ θ in (0 : ℝ)..τ, ε * F₁ θ z) + (∫ θ in τ..T, ε * F₂ θ z) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hTne : T ≠ 0 := hT.ne'
    field_simp [hTne]
  rw [hF₀_rew]
  calc
    |(ρ₂ T - z) - ((∫ θ in (0 : ℝ)..τ, ε * F₁ θ z) + (∫ θ in τ..T, ε * F₂ θ z))|
      = |((ρ₁ τ - z) - ∫ θ in (0 : ℝ)..τ, ε * F₁ θ z) +
          ((ρ₂ T - ρ₁ τ) - ∫ θ in τ..T, ε * F₂ θ z)| := by ring_nf
    _ ≤ |(ρ₁ τ - z) - ∫ θ in (0 : ℝ)..τ, ε * F₁ θ z| +
          |(ρ₂ T - ρ₁ τ) - ∫ θ in τ..T, ε * F₂ θ z| := abs_add_le _ _
    _ ≤ τ * (KF * CG * T + MR) * ε ^ 2 +
          (T - τ) * (2 * KF * CG * T + MR) * ε ^ 2 := add_le_add hdiff1 hdiff2
    _ ≤ τ * (2 * KF * CG * T + MR) * ε ^ 2 +
          (T - τ) * (2 * KF * CG * T + MR) * ε ^ 2 := by
          have h1 : (KF * CG * T + MR) * ε ^ 2 ≤
              (2 * KF * CG * T + MR) * ε ^ 2 := by
            have hnn : 0 ≤ KF * CG * T * ε ^ 2 := by positivity
            linarith [show (2 * KF * CG * T + MR) * ε ^ 2 =
              (KF * CG * T + MR) * ε ^ 2 + KF * CG * T * ε ^ 2 by ring]
          have h2 : τ * ((KF * CG * T + MR) * ε ^ 2) ≤
              τ * ((2 * KF * CG * T + MR) * ε ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hτ.le
          linarith [show τ * (KF * CG * T + MR) * ε ^ 2 =
              τ * ((KF * CG * T + MR) * ε ^ 2) by ring,
            show τ * (2 * KF * CG * T + MR) * ε ^ 2 =
              τ * ((2 * KF * CG * T + MR) * ε ^ 2) by ring]
    _ = T * (2 * KF * CG * T + MR) * ε ^ 2 := by ring

/-- Existence of a two-zone trajectory over $[0, \tau] \cup [\tau, T]$ starting at $z$. -/
lemma exists_twoZone_of_init
    {G₁ G₂ : ℝ → ℝ → ℝ → ℝ} {τ T a δmax εdom CG KG : ℝ}
    (hτ : 0 < τ) (hτT : τ < T) (hδmax : 0 < δmax) (hCG : 0 ≤ CG) (hKG : 0 ≤ KG)
    (hG₁_cont : ∀ ε, |ε| < εdom →
      ContinuousOn (fun p : ℝ × ℝ ↦ G₁ ε p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hG₂_cont : ∀ ε, |ε| < εdom →
      ContinuousOn (fun p : ℝ × ℝ ↦ G₂ ε p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (a - δmax) (a + δmax)))
    (hG₁_norm : ∀ {ε θ r}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      r ∈ Set.Icc (a - δmax) (a + δmax) → |G₁ ε θ r| ≤ |ε| * CG)
    (hG₂_norm : ∀ {ε θ r}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      r ∈ Set.Icc (a - δmax) (a + δmax) → |G₂ ε θ r| ≤ |ε| * CG)
    (hG₁_lip : ∀ {ε θ}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      LipschitzOnWith (Real.toNNReal (|ε| * KG)) (G₁ ε θ) (Set.Icc (a - δmax) (a + δmax)))
    (hG₂_lip : ∀ {ε θ}, |ε| < εdom → θ ∈ Set.Icc 0 T →
      LipschitzOnWith (Real.toNNReal (|ε| * KG)) (G₂ ε θ) (Set.Icc (a - δmax) (a + δmax)))
    {ε z : ℝ} (hε : |ε| < εdom) (hz : z ∈ Set.Icc (a - δmax / 2) (a + δmax / 2))
    (hstep : |ε| * CG * T ≤ δmax / 4) :
    ∃ (ρ₁ ρ₂ : ℝ → ℝ),
      ρ₁ 0 = z ∧ ContinuousOn ρ₁ (Set.Icc 0 τ) ∧
      (∀ θ ∈ Set.Ioo 0 τ, HasDerivAt ρ₁ (G₁ ε θ (ρ₁ θ)) θ) ∧
      (∀ θ ∈ Set.Icc 0 τ, |ρ₁ θ - z| ≤ |ε| * CG * T) ∧
      ρ₂ τ = ρ₁ τ ∧ ContinuousOn ρ₂ (Set.Icc τ T) ∧
      (∀ θ ∈ Set.Ioo τ T, HasDerivAt ρ₂ (G₂ ε θ (ρ₂ θ)) θ) ∧
      (∀ θ ∈ Set.Icc τ T, |ρ₂ θ - ρ₁ τ| ≤ |ε| * CG * T) := by
  have hT : 0 < T := hτ.trans hτT
  obtain ⟨ρ₁, hρ₁_0, hρ₁_c, hρ₁_d, hρ₁_bd⟩ :=
    exists_zone_sol hT hδmax hCG hKG hG₁_cont hG₁_norm hG₁_lip (w := z) le_rfl hτ.le hτT.le hε
      ⟨by linarith [hz.1, hδmax], by linarith [hz.2, hδmax]⟩ hstep
  have hw_mem : ρ₁ τ ∈ Set.Icc (a - 3 * δmax / 4) (a + 3 * δmax / 4) := by
    have h := abs_le.mp (hρ₁_bd τ ⟨hτ.le, le_rfl⟩)
    exact ⟨by linarith [hz.1, h.1, hstep], by linarith [hz.2, h.2, hstep]⟩
  obtain ⟨ρ₂, hρ₂_τ, hρ₂_c, hρ₂_d, hρ₂_bd⟩ :=
    exists_zone_sol hT hδmax hCG hKG hG₂_cont hG₂_norm hG₂_lip (w := ρ₁ τ)
      hτ.le hτT.le le_rfl hε hw_mem hstep
  exact ⟨ρ₁, ρ₂, hρ₁_0, hρ₁_c, hρ₁_d, hρ₁_bd, hρ₂_τ, hρ₂_c, hρ₂_d, hρ₂_bd⟩

/-- Gluing a closed two-zone trajectory with $\rho_2(T) = z$ into a $T$-periodic solution. -/
lemma build_periodic_of_fixed
    {G₁ G₂ : ℝ → ℝ → ℝ → ℝ} {τ T ε z CG : ℝ}
    (hτ : 0 < τ) (hτT : τ < T) (hCG : 0 ≤ CG)
    {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁_0 : ρ₁ 0 = z) (hρ₁_c : ContinuousOn ρ₁ (Set.Icc 0 τ))
    (hρ₁_d : ∀ θ ∈ Set.Ioo 0 τ, HasDerivAt ρ₁ (G₁ ε θ (ρ₁ θ)) θ)
    (hρ₁_bd : ∀ θ ∈ Set.Icc 0 τ, |ρ₁ θ - z| ≤ |ε| * CG * T)
    (hρ₂_τ : ρ₂ τ = ρ₁ τ) (hρ₂_c : ContinuousOn ρ₂ (Set.Icc τ T))
    (hρ₂_d : ∀ θ ∈ Set.Ioo τ T, HasDerivAt ρ₂ (G₂ ε θ (ρ₂ θ)) θ)
    (hρ₂_bd : ∀ θ ∈ Set.Icc τ T, |ρ₂ θ - ρ₁ τ| ≤ |ε| * CG * T)
    (hfix : ρ₂ T = z) :
    ∃ ρ : ℝ → ℝ, IsTwoZonePeriodicSol G₁ G₂ τ T ε ρ ∧
      ρ 0 = z ∧ ∀ θ : ℝ, |ρ θ - z| ≤ 2 * (|ε| * CG * T) := by
  have hT : 0 < T := hτ.trans hτT
  let ρ₀ : ℝ → ℝ := fun θ ↦ if θ ≤ τ then ρ₁ θ else ρ₂ θ
  have hρ₀_0 : ρ₀ 0 = z := by simp [ρ₀, hτ.le, hρ₁_0]
  have hρ₀_T : ρ₀ T = z := by
    have hnot : ¬ T ≤ τ := not_le.mpr hτT
    simp [ρ₀, hnot, hfix]
  have hρ₀_cont : ContinuousOn ρ₀ (Set.Icc 0 T) := by
    have h1 : ContinuousOn ρ₀ (Set.Icc 0 τ) :=
      hρ₁_c.congr fun θ hθ ↦ by simp [ρ₀, hθ.2]
    have h2 : ContinuousOn ρ₀ (Set.Icc τ T) :=
      hρ₂_c.congr fun θ hθ ↦ by
        dsimp only [ρ₀]; split_ifs with hle
        · have heq : θ = τ := le_antisymm hle hθ.1
          subst heq; exact hρ₂_τ.symm
        · rfl
    have hunion : Set.Icc 0 τ ∪ Set.Icc τ T = Set.Icc 0 T :=
      Set.Icc_union_Icc_eq_Icc hτ.le hτT.le
    rw [← hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  let ρ := periodicExtend T ρ₀
  refine ⟨ρ, ⟨periodicExtend_continuous hT hρ₀_cont (hρ₀_T.trans hρ₀_0.symm), ?_, ?_,
    periodicExtend_periodic hT.ne' ρ₀⟩, ?_, ?_⟩
  · intro θ hθ
    have hmem_Ioo : θ ∈ Set.Ioo 0 τ := hθ
    have hev : ∀ᶠ s in nhds θ, ρ s = ρ₁ s := by
      filter_upwards [Ioo_mem_nhds hmem_Ioo.1 (hmem_Ioo.2.trans hτT),
        Iio_mem_nhds hmem_Ioo.2] with s hs₁ hs₂
      dsimp only [ρ]
      rw [periodicExtend_eq_of_Ico hT ρ₀ ⟨hs₁.1.le, hs₁.2⟩]
      simp [ρ₀, hs₂.le]
    have hval : ρ θ = ρ₁ θ := by
      dsimp only [ρ]
      rw [periodicExtend_eq_of_Ico hT ρ₀ ⟨hmem_Ioo.1.le, hmem_Ioo.2.trans hτT⟩]
      simp [ρ₀, hmem_Ioo.2.le]
    rw [hval]
    exact (hρ₁_d θ hmem_Ioo).congr_of_eventuallyEq hev
  · intro θ hθ
    have hmem_Ioo : θ ∈ Set.Ioo τ T := hθ
    have hev : ∀ᶠ s in nhds θ, ρ s = ρ₂ s := by
      filter_upwards [Ioo_mem_nhds (hτ.trans hmem_Ioo.1) hmem_Ioo.2,
        Ioi_mem_nhds hmem_Ioo.1] with s hs₁ hs₂
      dsimp only [ρ]
      rw [periodicExtend_eq_of_Ico hT ρ₀ ⟨hs₁.1.le, hs₁.2⟩]
      simp [ρ₀, not_le.mpr hs₂]
    have hval : ρ θ = ρ₂ θ := by
      dsimp only [ρ]
      rw [periodicExtend_eq_of_Ico hT ρ₀ ⟨(hτ.trans hmem_Ioo.1).le, hmem_Ioo.2⟩]
      simp [ρ₀, not_le.mpr hmem_Ioo.1]
    rw [hval]
    exact (hρ₂_d θ hmem_Ioo).congr_of_eventuallyEq hev
  · dsimp only [ρ]
    rw [periodicExtend_eq_of_Ico hT ρ₀ ⟨le_rfl, hT⟩, hρ₀_0]
  · intro θ
    let s := θ - T * ↑⌊θ / T⌋
    have hs_mem : s ∈ Set.Ico 0 T := by
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ hT).mp (Int.floor_le (θ / T))
        linarith
      · have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (θ / T))
        linarith
    have hρ_eq : ρ θ = ρ₀ s := rfl
    rw [hρ_eq]
    dsimp only [ρ₀]
    split_ifs with hle
    · exact (hρ₁_bd s ⟨hs_mem.1, hle⟩).trans (by
        have hnn : 0 ≤ |ε| * CG * T := by positivity
        linarith)
    · have hgt : τ < s := lt_of_not_ge hle
      calc
        |ρ₂ s - z| = |(ρ₂ s - ρ₁ τ) + (ρ₁ τ - z)| := by ring_nf
        _ ≤ |ρ₂ s - ρ₁ τ| + |ρ₁ τ - z| := abs_add_le _ _
        _ ≤ |ε| * CG * T + |ε| * CG * T :=
            add_le_add (hρ₂_bd s ⟨hgt.le, hs_mem.2.le⟩) (hρ₁_bd τ ⟨hτ.le, le_rfl⟩)
        _ = 2 * (|ε| * CG * T) := by ring

end Papers.arxiv_2307_09599
