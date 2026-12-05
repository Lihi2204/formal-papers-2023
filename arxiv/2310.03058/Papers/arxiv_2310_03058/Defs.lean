module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Banerjee, Urvashi Verma, Satyam
   Narayan Srivastava, Rana D. Parshad, "An \"adaptive\" approach to control explosive aphid
   populations", arXiv:2310.03058 (v2), https://arxiv.org/abs/2310.03058v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Core Models and Definitions for Adaptive and Non-Autonomous Aphid Population Dynamics

This module defines the differential equations, variable carrying capacity, blow-up predicates,
adaptive switched system, non-autonomous variable-fitness system, and quasi-positivity conditions
studied in `arXiv:2310.03058v2`.

## Main declarations

* `carryingCapacity`: periodic variable carrying capacity $k(t)$ (`eq:22a`).
* `vnlmThreshold`: explicit initial-data threshold $k_{\max}(r/(a k_{\min}) + 1)$.
* `IsKindlmannClassicalSol`, `IsKindlmannSolFrom`: classical Kindlmann boom-bust ODE system
  (`eq:cl1`, `model:part2`).
* `IsVNLMSol`, `IsMaximalVNLMSol`, `IsGlobalVNLMSol`: variable carrying capacity logistic model
  (VCM, `eq:1`–`eq:22a`, `model:part1`).
* `LimsupBlowsUpAt`: finite-time blow-up predicate $\limsup_{t \nearrow T^*} |x(t)| = +\infty$.
* `IsPowerDelaySol`, `IsMaximalPowerDelaySol`: nonlinear delay differential equation
  $y'(t) = |y(t)|^p - M |y(t - \tau)|^q$ (`eq:d13`, `eq:d1`).
* `adaptiveClaimedTStar`, `vnlmSafeLowerBound`, `IsAdaptiveSol`: adaptive switched behavior model
  (`model:part1`–`model:part2`, Section 3).
* `IsWholeLineNonAutonomousSol`, `IsNonAutonomousSol`, `IsGlobalNonAutonomousSol`:
  non-autonomous variable-fitness model (`am1`, Section 4).
* `IsQuasiPositive`, `IsSystemSol`, `IsMaximalSystemSol`: $m \times m$ ODE system (`eq:class1`)
  and quasi-positivity (`lem:qp`).

## Source correspondence

* `sn-article.tex` (`arXiv:2310.03058v2`): Equations `eq:cl1`,
  `eq:1`–`eq:22a`, `eq:d13`, `eq:d1`, `model:part1`–`model:part2`, `am1`, `eq:class1`, and
  Lemma `lem:qp`.

## Formalization notes

* See `Papers/arxiv_2310_03058/README.md` (`## Formalization Notes`) for formal disproofs and
  sharp repairs of source statements in `arXiv:2310.03058v2`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2310_03058

/-! ### Variable Carrying Capacity and Thresholds -/

/-- Periodic variable carrying capacity $k(t) = (k_{\max} - k_{\min})\frac{\cos(d\pi t)+1}{2} +
k_{\min}$ (`eq:22a`). -/
@[expose] noncomputable def carryingCapacity (kmax kmin d t : ℝ) : ℝ :=
  (kmax - kmin) * ((Real.cos (d * Real.pi * t) + 1) / 2) + kmin

/-- Unfolding lemma for `carryingCapacity`. -/
theorem carryingCapacity_def (kmax kmin d t : ℝ) :
    carryingCapacity kmax kmin d t =
      (kmax - kmin) * ((Real.cos (d * Real.pi * t) + 1) / 2) + kmin := rfl

@[simp]
theorem carryingCapacity_zero (kmax kmin d : ℝ) :
    carryingCapacity kmax kmin d 0 = kmax := by
  simp [carryingCapacity_def]

/-- Upper bound $k(t) \le k_{\max}$ when $k_{\min} \le k_{\max}$. -/
theorem carryingCapacity_le_kmax {kmax kmin d t : ℝ} (hk : kmin ≤ kmax) :
    carryingCapacity kmax kmin d t ≤ kmax := by
  rw [carryingCapacity_def]
  have hcos : Real.cos (d * Real.pi * t) ≤ 1 := Real.cos_le_one _
  nlinarith

/-- Lower bound $k_{\min} \le k(t)$ when $k_{\min} \le k_{\max}$. -/
theorem kmin_le_carryingCapacity {kmax kmin d t : ℝ} (hk : kmin ≤ kmax) :
    kmin ≤ carryingCapacity kmax kmin d t := by
  rw [carryingCapacity_def]
  have hcos : -1 ≤ Real.cos (d * Real.pi * t) := Real.neg_one_le_cos _
  nlinarith

/-- Strict positivity $0 < k(t)$ when $0 < k_{\min} \le k_{\max}$. -/
theorem carryingCapacity_pos {kmax kmin d t : ℝ} (hkmin : 0 < kmin) (hk : kmin ≤ kmax) :
    0 < carryingCapacity kmax kmin d t :=
  lt_of_lt_of_le hkmin (kmin_le_carryingCapacity hk)

/-- Derivative of the variable carrying capacity $k(t)$. -/
theorem hasDerivAt_carryingCapacity (kmax kmin d t : ℝ) :
    HasDerivAt (carryingCapacity kmax kmin d)
      (-(kmax - kmin) * (d * Real.pi / 2) * Real.sin (d * Real.pi * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ d * Real.pi * s) (d * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (d * Real.pi)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (d * Real.pi * s))
      (-Real.sin (d * Real.pi * t) * (d * Real.pi)) t :=
    (Real.hasDerivAt_cos (d * Real.pi * t)).comp t h1
  have h3 : HasDerivAt (fun s : ℝ ↦ (Real.cos (d * Real.pi * s) + 1) / 2)
      ((-Real.sin (d * Real.pi * t) * (d * Real.pi)) / 2) t :=
    (h2.add_const 1).div_const 2
  have h4 : HasDerivAt (fun s : ℝ ↦ (kmax - kmin) * ((Real.cos (d * Real.pi * s) + 1) / 2) + kmin)
      ((kmax - kmin) * ((-Real.sin (d * Real.pi * t) * (d * Real.pi)) / 2)) t :=
    (h3.const_mul (kmax - kmin)).add_const kmin
  change HasDerivAt (fun s : ℝ ↦ (kmax - kmin) * ((Real.cos (d * Real.pi * s) + 1) / 2) + kmin) _ t
  convert h4 using 1
  ring

/-- The threshold $k_{\max}(r/(a k_{\min}) + 1)$ appearing in `lem:l1`, `thm:t1`, and `Lem:l12`. -/
@[expose] noncomputable def vnlmThreshold (a r kmax kmin : ℝ) : ℝ :=
  kmax * (r / (a * kmin) + 1)

/-- Unfolding lemma for `vnlmThreshold`. -/
theorem vnlmThreshold_def (a r kmax kmin : ℝ) :
    vnlmThreshold a r kmax kmin = kmax * (r / (a * kmin) + 1) := rfl

/-- Right-hand side vector field of the VCM system (`eq:1`–`eq:22a`). -/
@[expose] noncomputable def vnlmRhs (a r kmax kmin d : ℝ) (t : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (a * u.2, (r - u.1) * u.2 * (1 - u.2 / carryingCapacity kmax kmin d t))

/-- Unfolding lemma for `vnlmRhs`. -/
theorem vnlmRhs_def (a r kmax kmin d t : ℝ) (u : ℝ × ℝ) :
    vnlmRhs a r kmax kmin d t u =
      (a * u.2, (r - u.1) * u.2 * (1 - u.2 / carryingCapacity kmax kmin d t)) := rfl

@[simp]
theorem vnlmRhs_fst (a r kmax kmin d t : ℝ) (u : ℝ × ℝ) :
    (vnlmRhs a r kmax kmin d t u).1 = a * u.2 := rfl

@[simp]
theorem vnlmRhs_snd (a r kmax kmin d t : ℝ) (u : ℝ × ℝ) :
    (vnlmRhs a r kmax kmin d t u).2 =
      (r - u.1) * u.2 * (1 - u.2 / carryingCapacity kmax kmin d t) := rfl

/-! ### Classical Kindlmann Model (`eq:cl1`) -/

/-- Classical Kindlmann boom-bust solution $(h, x)$ on $[0, T)$ (`eq:cl1`). -/
def IsKindlmannClassicalSol (a r x0 : ℝ) (h x : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ h 0 = 0 ∧ x 0 = x0 ∧ ContinuousOn h (Ico 0 T) ∧ ContinuousOn x (Ico 0 T) ∧
    ∀ t ∈ Ico 0 T,
      HasDerivWithinAt h (a * x t) (Ici 0) t ∧ HasDerivWithinAt x ((r - h t) * x t) (Ici 0) t

/-- Unfolding lemma for `IsKindlmannClassicalSol`. -/
theorem isKindlmannClassicalSol_def (a r x0 : ℝ) (h x : ℝ → ℝ) (T : ℝ) :
    IsKindlmannClassicalSol a r x0 h x T ↔
      0 < T ∧ h 0 = 0 ∧ x 0 = x0 ∧ ContinuousOn h (Ico 0 T) ∧ ContinuousOn x (Ico 0 T) ∧
        ∀ t ∈ Ico 0 T,
          HasDerivWithinAt h (a * x t) (Ici 0) t ∧
            HasDerivWithinAt x ((r - h t) * x t) (Ici 0) t := Iff.rfl

/-! ### Variable Carrying Capacity Logistic Model (`eq:1`–`eq:22a`) -/

/-- Classical solution $(h, x)$ of the VCM system (`eq:1`–`eq:22a`) on $[0, T)$. -/
def IsVNLMSol (a r kmax kmin d x0 : ℝ) (h x : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ h 0 = 0 ∧ x 0 = x0 ∧ ContinuousOn h (Ico 0 T) ∧ ContinuousOn x (Ico 0 T) ∧
    ∀ t ∈ Ico 0 T,
      HasDerivWithinAt h (a * x t) (Ici 0) t ∧
        HasDerivWithinAt x
          ((r - h t) * x t * (1 - x t / carryingCapacity kmax kmin d t)) (Ici 0) t

/-- Unfolding lemma for `IsVNLMSol`. -/
theorem isVNLMSol_def (a r kmax kmin d x0 : ℝ) (h x : ℝ → ℝ) (T : ℝ) :
    IsVNLMSol a r kmax kmin d x0 h x T ↔
      0 < T ∧ h 0 = 0 ∧ x 0 = x0 ∧ ContinuousOn h (Ico 0 T) ∧ ContinuousOn x (Ico 0 T) ∧
        ∀ t ∈ Ico 0 T,
          HasDerivWithinAt h (a * x t) (Ici 0) t ∧
            HasDerivWithinAt x
              ((r - h t) * x t * (1 - x t / carryingCapacity kmax kmin d t)) (Ici 0) t := Iff.rfl

/-- Restricting a VCM solution to a shorter positive interval $[0, T_1)$. -/
theorem IsVNLMSol.mono {a r kmax kmin d x0 T₁ T₂ : ℝ} {h x : ℝ → ℝ}
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T₂) (hT₁ : 0 < T₁) (hle : T₁ ≤ T₂) :
    IsVNLMSol a r kmax kmin d x0 h x T₁ := by
  obtain ⟨_, hh0, hx0, hch, hcx, hderiv⟩ := hsol
  have hsub : Ico 0 T₁ ⊆ Ico 0 T₂ := Ico_subset_Ico_right hle
  exact ⟨hT₁, hh0, hx0, hch.mono hsub, hcx.mono hsub, fun t ht ↦ hderiv t (hsub ht)⟩

/-- Interior differentiability (`HasDerivAt`) for VCM solutions on $(0, T)$. -/
theorem IsVNLMSol.hasDerivAt_of_mem_Ioo {a r kmax kmin d x0 T t : ℝ} {h x : ℝ → ℝ}
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T) (ht : t ∈ Ioo 0 T) :
    HasDerivAt h (a * x t) t ∧
      HasDerivAt x ((r - h t) * x t * (1 - x t / carryingCapacity kmax kmin d t)) t := by
  obtain ⟨hh, hx⟩ := hsol.2.2.2.2.2 t ⟨le_of_lt ht.1, ht.2⟩
  exact ⟨hh.hasDerivAt (Ici_mem_nhds ht.1), hx.hasDerivAt (Ici_mem_nhds ht.1)⟩

/-- Maximal forward existence interval $[0, T)$ for a VCM solution. -/
def IsMaximalVNLMSol (a r kmax kmin d x0 : ℝ) (h x : ℝ → ℝ) (T : ℝ) : Prop :=
  IsVNLMSol a r kmax kmin d x0 h x T ∧
    ∀ T' h' x', IsVNLMSol a r kmax kmin d x0 h' x' T' → T' ≤ T

/-- Unfolding lemma for `IsMaximalVNLMSol`. -/
theorem isMaximalVNLMSol_def (a r kmax kmin d x0 : ℝ) (h x : ℝ → ℝ) (T : ℝ) :
    IsMaximalVNLMSol a r kmax kmin d x0 h x T ↔
      IsVNLMSol a r kmax kmin d x0 h x T ∧
        ∀ T' h' x', IsVNLMSol a r kmax kmin d x0 h' x' T' → T' ≤ T := Iff.rfl

/-- Global forward solution $(h, x)$ of the VCM system on $[0, \infty)$. -/
def IsGlobalVNLMSol (a r kmax kmin d x0 : ℝ) (h x : ℝ → ℝ) : Prop :=
  h 0 = 0 ∧ x 0 = x0 ∧ ContinuousOn h (Ici 0) ∧ ContinuousOn x (Ici 0) ∧
    ∀ t ≥ 0,
      HasDerivWithinAt h (a * x t) (Ici 0) t ∧
        HasDerivWithinAt x
          ((r - h t) * x t * (1 - x t / carryingCapacity kmax kmin d t)) (Ici 0) t

/-- Unfolding lemma for `IsGlobalVNLMSol`. -/
theorem isGlobalVNLMSol_def (a r kmax kmin d x0 : ℝ) (h x : ℝ → ℝ) :
    IsGlobalVNLMSol a r kmax kmin d x0 h x ↔
      h 0 = 0 ∧ x 0 = x0 ∧ ContinuousOn h (Ici 0) ∧ ContinuousOn x (Ici 0) ∧
        ∀ t ≥ 0,
          HasDerivWithinAt h (a * x t) (Ici 0) t ∧
            HasDerivWithinAt x
              ((r - h t) * x t * (1 - x t / carryingCapacity kmax kmin d t)) (Ici 0) t := Iff.rfl

/-- Restricting a global VCM solution to $[0, T)$ for any $T > 0$. -/
theorem IsGlobalVNLMSol.toIsVNLMSol {a r kmax kmin d x0 T : ℝ} {h x : ℝ → ℝ}
    (hglob : IsGlobalVNLMSol a r kmax kmin d x0 h x) (hT : 0 < T) :
    IsVNLMSol a r kmax kmin d x0 h x T := by
  obtain ⟨hh0, hx0, hch, hcx, hderiv⟩ := hglob
  exact ⟨hT, hh0, hx0, hch.mono Ico_subset_Ici_self, hcx.mono Ico_subset_Ici_self,
    fun t ht ↦ hderiv t ht.1⟩

/-! ### Finite-Time Blow-Up Predicate -/

/-- Finite-time blow-up $\limsup_{t \nearrow T} |x(t)| = +\infty$ (`thm:t1t`, `thm:t1`,
`Lem:l12`, `thm:t13`). -/
def LimsupBlowsUpAt (x : ℝ → ℝ) (T : ℝ) : Prop :=
  Filter.limsup (fun t ↦ ENNReal.ofReal |x t|) (nhdsWithin T (Iio T)) = ⊤

/-- Unfolding lemma for `LimsupBlowsUpAt`. -/
theorem limsupBlowsUpAt_def (x : ℝ → ℝ) (T : ℝ) :
    LimsupBlowsUpAt x T ↔
      Filter.limsup (fun t ↦ ENNReal.ofReal |x t|) (nhdsWithin T (Iio T)) = ⊤ := Iff.rfl

/-- Divergence $x(t) \to +\infty$ as $t \nearrow T$ implies `LimsupBlowsUpAt x T`. -/
theorem limsupBlowsUpAt_of_tendsto_atTop {x : ℝ → ℝ} {T : ℝ}
    (htend : Tendsto x (nhdsWithin T (Iio T)) atTop) :
    LimsupBlowsUpAt x T := by
  have habs : Tendsto (fun t ↦ ENNReal.ofReal |x t|) (nhdsWithin T (Iio T)) (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_abs_atTop_atTop.comp htend)
  exact habs.limsup_eq

/-- Uniform boundedness of $|x(t)|$ on $[0, T)$ ($T > 0$) rules out `LimsupBlowsUpAt x T`. -/
theorem not_limsupBlowsUpAt_of_bddAbove_abs {x : ℝ → ℝ} {T B : ℝ} (hT : 0 < T)
    (hbdd : ∀ t ∈ Ico 0 T, |x t| ≤ B) :
    ¬ LimsupBlowsUpAt x T := by
  rw [limsupBlowsUpAt_def]
  have hle : Filter.limsup (fun t ↦ ENNReal.ofReal |x t|) (nhdsWithin T (Iio T)) ≤
      ENNReal.ofReal B := by
    apply Filter.limsup_le_of_le (u := fun t ↦ ENNReal.ofReal |x t|)
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact ENNReal.ofReal_le_ofReal (hbdd t ⟨le_of_lt ht.1, ht.2⟩)
  intro htop
  rw [htop] at hle
  exact ENNReal.coe_ne_top (le_antisymm le_top hle)

/-! ### Delay Differential Equations (`eq:d13`, `eq:d1`) -/

/-- Solution $y$ on $[-\tau, T)$ of $y'(t) = |y(t)|^p - M |y(t - \tau)|^q$ (`eq:d13`, `eq:d1`). -/
def IsPowerDelaySol (p q M tau : ℝ) (phi y : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ (∀ θ ∈ Icc (-tau) 0, y θ = phi θ) ∧ ContinuousOn y (Ico (-tau) T) ∧
    ∀ t ∈ Ico 0 T, HasDerivWithinAt y (|y t| ^ p - M * |y (t - tau)| ^ q) (Ici 0) t

/-- Unfolding lemma for `IsPowerDelaySol`. -/
theorem isPowerDelaySol_def (p q M tau : ℝ) (phi y : ℝ → ℝ) (T : ℝ) :
    IsPowerDelaySol p q M tau phi y T ↔
      0 < T ∧ (∀ θ ∈ Icc (-tau) 0, y θ = phi θ) ∧ ContinuousOn y (Ico (-tau) T) ∧
        ∀ t ∈ Ico 0 T, HasDerivWithinAt y (|y t| ^ p - M * |y (t - tau)| ^ q) (Ici 0) t :=
  Iff.rfl

/-- Maximal forward existence interval $[0, T)$ for `IsPowerDelaySol`. -/
def IsMaximalPowerDelaySol (p q M tau : ℝ) (phi y : ℝ → ℝ) (T : ℝ) : Prop :=
  IsPowerDelaySol p q M tau phi y T ∧
    ∀ T' y', IsPowerDelaySol p q M tau phi y' T' → T' ≤ T

/-- Unfolding lemma for `IsMaximalPowerDelaySol`. -/
theorem isMaximalPowerDelaySol_def (p q M tau : ℝ) (phi y : ℝ → ℝ) (T : ℝ) :
    IsMaximalPowerDelaySol p q M tau phi y T ↔
      IsPowerDelaySol p q M tau phi y T ∧
        ∀ T' y', IsPowerDelaySol p q M tau phi y' T' → T' ≤ T := Iff.rfl

/-! ### Shifted Kindlmann (`model:part2`) and Adaptive Model (`model:part1`–`model:part2`) -/

/-- Global forward solution $(h, x)$ on $[t_0, \infty)$ of the classical Kindlmann system
$h' = a x$, $x' = (r - h) x$ starting from $(h(t_0), x(t_0)) = (h_0, x_0)$ (`model:part2`). -/
def IsKindlmannSolFrom (a r t0 h0 x0 : ℝ) (h x : ℝ → ℝ) : Prop :=
  h t0 = h0 ∧ x t0 = x0 ∧ ContinuousOn h (Ici t0) ∧ ContinuousOn x (Ici t0) ∧
    ∀ t ≥ t0,
      HasDerivWithinAt h (a * x t) (Ici t0) t ∧ HasDerivWithinAt x ((r - h t) * x t) (Ici t0) t

/-- Unfolding lemma for `IsKindlmannSolFrom`. -/
theorem isKindlmannSolFrom_def (a r t0 h0 x0 : ℝ) (h x : ℝ → ℝ) :
    IsKindlmannSolFrom a r t0 h0 x0 h x ↔
      h t0 = h0 ∧ x t0 = x0 ∧ ContinuousOn h (Ici t0) ∧ ContinuousOn x (Ici t0) ∧
        ∀ t ≥ t0,
          HasDerivWithinAt h (a * x t) (Ici t0) t ∧
            HasDerivWithinAt x ((r - h t) * x t) (Ici t0) t := Iff.rfl

/-- The lower bound $T^* = r + \sqrt{r^2 + 2 a / x_0^2}$ claimed in the Section 3 Lemma
(`sn-article.tex:629-631`). -/
@[expose] noncomputable def adaptiveClaimedTStar (a r x0 : ℝ) : ℝ :=
  r + Real.sqrt (r ^ 2 + 2 * a / x0 ^ 2)

/-- Unfolding lemma for `adaptiveClaimedTStar`. -/
theorem adaptiveClaimedTStar_def (a r x0 : ℝ) :
    adaptiveClaimedTStar a r x0 = r + Real.sqrt (r ^ 2 + 2 * a / x0 ^ 2) := rfl

/-- Valid explicit lower bound $T_{\mathrm{lb}} = r / (a \max(x_0, k_{\max}))$ strictly below
the maximal VCM existence time (`model:part1`). -/
@[expose] noncomputable def vnlmSafeLowerBound (a r kmax x0 : ℝ) : ℝ :=
  r / (a * max x0 kmax)

/-- Unfolding lemma for `vnlmSafeLowerBound`. -/
theorem vnlmSafeLowerBound_def (a r kmax x0 : ℝ) :
    vnlmSafeLowerBound a r kmax x0 = r / (a * max x0 kmax) := rfl

/-- Global continuous piecewise-$C^1$ solution $(h, x)$ on $[0, \infty)$ of the Section 3
adaptive switched behavior model (`model:part1`–`model:part2`, `sn-article.tex:607-622`):
VCM dynamics on $[0, t_{ub}]$ followed by classical Kindlmann dynamics on $[t_{ub}, \infty)$. -/
def IsAdaptiveSol (a r kmax kmin d x0 tub : ℝ) (h x : ℝ → ℝ) : Prop :=
  0 < tub ∧ h 0 = 0 ∧ x 0 = x0 ∧ ContinuousOn h (Ici 0) ∧ ContinuousOn x (Ici 0) ∧
    (∀ t ∈ Icc 0 tub,
      HasDerivWithinAt h (a * x t) (Icc 0 tub) t ∧
        HasDerivWithinAt x
          ((r - h t) * x t * (1 - x t / carryingCapacity kmax kmin d t)) (Icc 0 tub) t) ∧
    (∀ t ≥ tub,
      HasDerivWithinAt h (a * x t) (Ici tub) t ∧
        HasDerivWithinAt x ((r - h t) * x t) (Ici tub) t)

/-- Unfolding lemma for `IsAdaptiveSol`. -/
theorem isAdaptiveSol_def (a r kmax kmin d x0 tub : ℝ) (h x : ℝ → ℝ) :
    IsAdaptiveSol a r kmax kmin d x0 tub h x ↔
      0 < tub ∧ h 0 = 0 ∧ x 0 = x0 ∧ ContinuousOn h (Ici 0) ∧ ContinuousOn x (Ici 0) ∧
        (∀ t ∈ Icc 0 tub,
          HasDerivWithinAt h (a * x t) (Icc 0 tub) t ∧
            HasDerivWithinAt x
              ((r - h t) * x t * (1 - x t / carryingCapacity kmax kmin d t)) (Icc 0 tub) t) ∧
        (∀ t ≥ tub,
          HasDerivWithinAt h (a * x t) (Ici tub) t ∧
            HasDerivWithinAt x ((r - h t) * x t) (Ici tub) t) := Iff.rfl

/-! ### Non-Autonomous Variable Fitness Model (`am1`, Section 4) -/

/-- Continuously differentiable whole-line solution $(h, x)$ on $\mathbb{R}$ of the non-autonomous
system (`am1`, `sn-article.tex:687-701`). -/
def IsWholeLineNonAutonomousSol (a r : ℝ → ℝ) (h x : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ContDiff ℝ 1 x ∧
    ∀ t : ℝ, HasDerivAt h (a t * x t) t ∧ HasDerivAt x ((r t - h t) * x t) t

/-- Unfolding lemma for `IsWholeLineNonAutonomousSol`. -/
theorem isWholeLineNonAutonomousSol_def (a r : ℝ → ℝ) (h x : ℝ → ℝ) :
    IsWholeLineNonAutonomousSol a r h x ↔
      ContDiff ℝ 1 h ∧ ContDiff ℝ 1 x ∧
        ∀ t : ℝ, HasDerivAt h (a t * x t) t ∧ HasDerivAt x ((r t - h t) * x t) t := Iff.rfl

/-- Classical forward solution $(h, x)$ on $[0, T)$ of the non-autonomous system (`am1`). -/
def IsNonAutonomousSol (a r : ℝ → ℝ) (h0 x0 : ℝ) (h x : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ h 0 = h0 ∧ x 0 = x0 ∧ ContinuousOn h (Ico 0 T) ∧ ContinuousOn x (Ico 0 T) ∧
    ∀ t ∈ Ico 0 T,
      HasDerivWithinAt h (a t * x t) (Ici 0) t ∧
        HasDerivWithinAt x ((r t - h t) * x t) (Ici 0) t

/-- Unfolding lemma for `IsNonAutonomousSol`. -/
theorem isNonAutonomousSol_def (a r : ℝ → ℝ) (h0 x0 : ℝ) (h x : ℝ → ℝ) (T : ℝ) :
    IsNonAutonomousSol a r h0 x0 h x T ↔
      0 < T ∧ h 0 = h0 ∧ x 0 = x0 ∧ ContinuousOn h (Ico 0 T) ∧ ContinuousOn x (Ico 0 T) ∧
        ∀ t ∈ Ico 0 T,
          HasDerivWithinAt h (a t * x t) (Ici 0) t ∧
            HasDerivWithinAt x ((r t - h t) * x t) (Ici 0) t := Iff.rfl

/-- Global forward classical solution $(h, x)$ on $[0, \infty)$ of the non-autonomous system
(`am1`, `sn-article.tex:687-693`). -/
def IsGlobalNonAutonomousSol (a r : ℝ → ℝ) (h0 x0 : ℝ) (h x : ℝ → ℝ) : Prop :=
  h 0 = h0 ∧ x 0 = x0 ∧ ContinuousOn h (Ici 0) ∧ ContinuousOn x (Ici 0) ∧
    ∀ t ≥ 0,
      HasDerivWithinAt h (a t * x t) (Ici 0) t ∧
        HasDerivWithinAt x ((r t - h t) * x t) (Ici 0) t

/-- Unfolding lemma for `IsGlobalNonAutonomousSol`. -/
theorem isGlobalNonAutonomousSol_def (a r : ℝ → ℝ) (h0 x0 : ℝ) (h x : ℝ → ℝ) :
    IsGlobalNonAutonomousSol a r h0 x0 h x ↔
      h 0 = h0 ∧ x 0 = x0 ∧ ContinuousOn h (Ici 0) ∧ ContinuousOn x (Ici 0) ∧
        ∀ t ≥ 0,
          HasDerivWithinAt h (a t * x t) (Ici 0) t ∧
            HasDerivWithinAt x ((r t - h t) * x t) (Ici 0) t := Iff.rfl

/-- Restricting a global non-autonomous solution to $[0, T)$ for any $T > 0$. -/
theorem IsGlobalNonAutonomousSol.toIsNonAutonomousSol {a r : ℝ → ℝ} {h0 x0 T : ℝ} {h x : ℝ → ℝ}
    (hglob : IsGlobalNonAutonomousSol a r h0 x0 h x) (hT : 0 < T) :
    IsNonAutonomousSol a r h0 x0 h x T := by
  obtain ⟨hh0, hx0, hch, hcx, hderiv⟩ := hglob
  exact ⟨hT, hh0, hx0, hch.mono Ico_subset_Ici_self, hcx.mono Ico_subset_Ici_self,
    fun t ht ↦ hderiv t ht.1⟩

/-- Interior differentiability (`HasDerivAt`) for global non-autonomous solutions on
$(0, \infty)$. -/
theorem IsGlobalNonAutonomousSol.hasDerivAt_of_pos {a r : ℝ → ℝ} {h0 x0 t : ℝ} {h x : ℝ → ℝ}
    (hglob : IsGlobalNonAutonomousSol a r h0 x0 h x) (ht : 0 < t) :
    HasDerivAt h (a t * x t) t ∧ HasDerivAt x ((r t - h t) * x t) t := by
  obtain ⟨hh, hx⟩ := hglob.2.2.2.2 t (le_of_lt ht)
  exact ⟨hh.hasDerivAt (Ici_mem_nhds ht), hx.hasDerivAt (Ici_mem_nhds ht)⟩

/-! ### Appendix $m \times m$ ODE Systems and Quasi-Positivity (`eq:class1`, `lem:qp`) -/

/-- Quasi-positivity of a vector field $f : \mathbb{R}^m \to \mathbb{R}^m$ (`lem:qp`). -/
def IsQuasiPositive {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ i : Fin m, ∀ z : Fin m → ℝ, (∀ j : Fin m, 0 ≤ z j) → z i = 0 → 0 ≤ f z i

/-- Unfolding lemma for `IsQuasiPositive`. -/
theorem isQuasiPositive_def {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) :
    IsQuasiPositive f ↔
      ∀ i : Fin m, ∀ z : Fin m → ℝ, (∀ j : Fin m, 0 ≤ z j) → z i = 0 → 0 ≤ f z i := Iff.rfl

/-- Classical solution $X : [0, T) \to \mathbb{R}^m$ of the autonomous $m \times m$ ODE system
(`eq:class1`). -/
def IsSystemSol {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) (X0 : Fin m → ℝ)
    (X : ℝ → Fin m → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ X 0 = X0 ∧ ContinuousOn X (Ico 0 T) ∧
    ∀ t ∈ Ico 0 T, HasDerivWithinAt X (f (X t)) (Ici 0) t

/-- Unfolding lemma for `IsSystemSol`. -/
theorem isSystemSol_def {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) (X0 : Fin m → ℝ)
    (X : ℝ → Fin m → ℝ) (T : ℝ) :
    IsSystemSol f X0 X T ↔
      0 < T ∧ X 0 = X0 ∧ ContinuousOn X (Ico 0 T) ∧
        ∀ t ∈ Ico 0 T, HasDerivWithinAt X (f (X t)) (Ici 0) t := Iff.rfl

/-- Maximal forward existence interval $[0, T)$ for `IsSystemSol`. -/
def IsMaximalSystemSol {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) (X0 : Fin m → ℝ)
    (X : ℝ → Fin m → ℝ) (T : ℝ) : Prop :=
  IsSystemSol f X0 X T ∧ ∀ T' X', IsSystemSol f X0 X' T' → T' ≤ T

/-- Unfolding lemma for `IsMaximalSystemSol`. -/
theorem isMaximalSystemSol_def {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) (X0 : Fin m → ℝ)
    (X : ℝ → Fin m → ℝ) (T : ℝ) :
    IsMaximalSystemSol f X0 X T ↔
      IsSystemSol f X0 X T ∧ ∀ T' X', IsSystemSol f X0 X' T' → T' ≤ T := Iff.rfl

end Papers.arxiv_2310_03058
