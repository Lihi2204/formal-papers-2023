module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Xinyu Zhou, Yang Li, Liangxin
   Qian, "Optimizing Utility-Energy Efficiency for the Metaverse over Wireless Networks under
   Physical Layer Security", arXiv:2303.04683 (v1), https://arxiv.org/abs/2303.04683. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2303_04683.GeneralizedConvexity

import PaperLib.Analysis.Convex.PerspectiveRecession
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model, UEE Problem Formulation, and Joint Concavity / Pseudoconcavity

This module formalizes Section 3 and Section 4.2 of `arXiv:2303.04683v1`:

1. **System Model and Physical-Layer Security Metrics (§3.1)**:
   - `FDMANetwork`, `FDMANetwork.IsWellFormed`: network parameters for $N$ legitimate Metaverse
     users under frequency-division multiple access (FDMA) and physical-layer security.
   - `FDMANetwork.transmissionRate` ($r_n(p_n, B_n)$, Eq. 1),
     `FDMANetwork.secrecyRate` ($r_{n,\mathrm{s}}(p_n, B_n)$, Eq. 2),
     `FDMANetwork.intervalUtility` ($\mathcal{U}_n^{[t, t+\Delta t]}$),
     `FDMANetwork.intervalEnergy` ($\mathcal{E}_n^{[t, t+\Delta t]}$), and
     `FDMANetwork.userUEE` ($\varphi_n(p_n, B_n)$, Eq. 3).
   - `FDMANetwork.intervalUtility_div_intervalEnergy` and `FDMANetwork.userUEE_of_utilityFun_id`.
2. **Weighted Sum-UEE Optimization Problem $\mathbb{P}_1$ and Conditions (§3.2)**:
   - `FDMANetwork.weightedSumUEE`, `FDMANetwork.IsFeasibleP1`, `FDMANetwork.feasibleSetP1`,
     `FDMANetwork.IsGlobalOptP1`.
   - `FDMANetwork.Condition1`, Remark 1,
     Remark 2, and Remark 3.
   - Epigraph problem $\mathbb{P}_2$ and parametric problem
     $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ core carriers.
3. **Utility Conditions, Joint Concavity, and Joint Pseudoconcavity (§4.2)**:
   - `FDMANetwork.Condition2`.
   - Lemma 5: joint concavity of $r_n(p_n, B_n)$ in $(p_n, B_n)$ and
     convexity of `FDMANetwork.feasibleSetP1`.
   - Lemma 6: joint concavity of $f_n(r_{n,\mathrm{s}}(p_n, B_n))$ and
     joint pseudoconcavity of $\varphi_n(p_n, B_n)$ in $(p_n, B_n)$.

## Main declarations

* `Papers.arxiv_2303_04683.FDMANetwork`
* `Papers.arxiv_2303_04683.FDMANetwork.transmissionRate`
* `Papers.arxiv_2303_04683.FDMANetwork.secrecyRate`
* `Papers.arxiv_2303_04683.FDMANetwork.userUEE`
* `Papers.arxiv_2303_04683.FDMANetwork.Condition1`
* `Papers.arxiv_2303_04683.FDMANetwork.Condition2`
* `Papers.arxiv_2303_04683.FDMANetwork.concaveOn_transmissionRate`
* `Papers.arxiv_2303_04683.FDMANetwork.convex_feasibleSetP1`
* `Papers.arxiv_2303_04683.FDMANetwork.concaveOn_utility_secrecyRate`
* `Papers.arxiv_2303_04683.FDMANetwork.isPseudoconcaveOn_userUEE`

## Source correspondence

* Section 3.1, Eqs. (1)–(3):
  `FDMANetwork.transmissionRate`, `FDMANetwork.secrecyRate`, `FDMANetwork.intervalUtility`,
  `FDMANetwork.intervalEnergy`, `FDMANetwork.userUEE`.
* Section 3.2, Eq. (4):
  `FDMANetwork.weightedSumUEE`, `FDMANetwork.IsFeasibleP1`, `FDMANetwork.IsGlobalOptP1`.
* Condition 1 and Remarks 1–3: `FDMANetwork.Condition1`,
  `FDMANetwork.secrecyRate_nonneg_of_condition1`,
  `FDMANetwork.condition1_of_eavesdropRate_eq_zero`,
  `FDMANetwork.bandwidth_pos_of_rate_ge_minRate`, `FDMANetwork.power_pos_of_rate_ge_minRate`.
* Section 4.2, Condition 2, Lemma 5, and
  Lemma 6: `FDMANetwork.Condition2`,
  `FDMANetwork.concaveOn_transmissionRate`, `FDMANetwork.concaveOn_utility_secrecyRate`,
  `FDMANetwork.isPseudoconcaveOn_userUEE`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_04683

/-! ### 1. System Model and Metrics (§3.1) -/

/-- An `N`-user frequency-division multiple access (FDMA) wireless network serving the Metaverse
under physical-layer security (Section 3.1). -/
@[ext]
structure FDMANetwork (N : ℕ) where
  /-- Total available FDMA bandwidth $B_{\mathrm{total}}$. -/
  bTotal : ℝ
  /-- Channel gain $g_n$ between legitimate user $U_n$ and the base station. -/
  channelGain : Fin N → ℝ
  /-- Gaussian noise power spectral density $\sigma_n^2$ of user $U_n$. -/
  noisePSD : Fin N → ℝ
  /-- Eavesdropping rate $r_{n,\mathrm{e}}$ of eavesdropper $E_n$. -/
  eavesdropRate : Fin N → ℝ
  /-- Minimum required transmission rate $r_n^{\min}$ of legitimate user $U_n$. -/
  minRate : Fin N → ℝ
  /-- Constant circuit power consumption $p_n^{\mathrm{cir}}$ of user $U_n$. -/
  circuitPower : Fin N → ℝ
  /-- Priority weight $c_n$ of user $U_n$ in the weighted sum-UEE objective. -/
  priorityWeight : Fin N → ℝ
  /-- Perceptual utility rate function $f_n : \mathbb{R} \to \mathbb{R}$ of user $U_n$. -/
  utilityFun : Fin N → ℝ → ℝ

namespace FDMANetwork

variable {N : ℕ}

/-- Standing physical positivity conditions on the network: positive total bandwidth
$B_{\mathrm{total}} > 0$, positive channel gains $g_n > 0$, positive noise power spectral
densities $\sigma_n^2 > 0$, positive circuit powers $p_n^{\mathrm{cir}} > 0$, and positive
priority weights $c_n > 0$ (Section 3). -/
structure IsWellFormed (sys : FDMANetwork N) : Prop where
  /-- The total bandwidth is strictly positive: $B_{\mathrm{total}} > 0$. -/
  bTotal_pos : 0 < sys.bTotal
  /-- Every user's channel gain is strictly positive: $g_n > 0$. -/
  channelGain_pos : ∀ n : Fin N, 0 < sys.channelGain n
  /-- Every user's noise power spectral density is strictly positive: $\sigma_n^2 > 0$. -/
  noisePSD_pos : ∀ n : Fin N, 0 < sys.noisePSD n
  /-- Every user's circuit power is strictly positive: $p_n^{\mathrm{cir}} > 0$. -/
  circuitPower_pos : ∀ n : Fin N, 0 < sys.circuitPower n
  /-- Every user's priority weight is strictly positive: $c_n > 0$. -/
  priorityWeight_pos : ∀ n : Fin N, 0 < sys.priorityWeight n

/-- Shannon transmission rate $r_n(p_n, B_n) = B_n \log_2(1 + \frac{g_n p_n}{\sigma_n^2 B_n})$ of
legitimate user $U_n$ (Eq. 1). -/
def transmissionRate (sys : FDMANetwork N) (n : Fin N) (p B : ℝ) : ℝ :=
  B * Real.logb 2 (1 + sys.channelGain n * p / (sys.noisePSD n * B))

theorem transmissionRate_def (sys : FDMANetwork N) (n : Fin N) (p B : ℝ) :
    sys.transmissionRate n p B =
      B * Real.logb 2 (1 + sys.channelGain n * p / (sys.noisePSD n * B)) :=
  rfl

/-- Secrecy rate $r_{n,\mathrm{s}}(p_n, B_n) := r_n(p_n, B_n) - r_{n,\mathrm{e}}$ of legitimate
user $U_n$ against eavesdropper $E_n$ (Eq. 2). -/
def secrecyRate (sys : FDMANetwork N) (n : Fin N) (p B : ℝ) : ℝ :=
  sys.transmissionRate n p B - sys.eavesdropRate n

theorem secrecyRate_def (sys : FDMANetwork N) (n : Fin N) (p B : ℝ) :
    sys.secrecyRate n p B = sys.transmissionRate n p B - sys.eavesdropRate n :=
  rfl

/-- Utility $\mathcal{U}_n^{[t, t+\Delta t]} := f_n(r_{n,\mathrm{s}}(p_n, B_n)) \Delta t$ of user
$U_n$ over a time interval of duration $\Delta t$ (Section 3.1). -/
def intervalUtility (sys : FDMANetwork N) (n : Fin N) (p B dt : ℝ) : ℝ :=
  sys.utilityFun n (sys.secrecyRate n p B) * dt

theorem intervalUtility_def (sys : FDMANetwork N) (n : Fin N) (p B dt : ℝ) :
    sys.intervalUtility n p B dt = sys.utilityFun n (sys.secrecyRate n p B) * dt :=
  rfl

/-- Energy consumption $\mathcal{E}_n^{[t, t+\Delta t]} := (p_n + p_n^{\mathrm{cir}}) \Delta t$ of
user $U_n$ over a time interval of duration $\Delta t$ (Section 3.1). -/
def intervalEnergy (sys : FDMANetwork N) (n : Fin N) (p dt : ℝ) : ℝ :=
  (p + sys.circuitPower n) * dt

theorem intervalEnergy_def (sys : FDMANetwork N) (n : Fin N) (p dt : ℝ) :
    sys.intervalEnergy n p dt = (p + sys.circuitPower n) * dt :=
  rfl

/-- Utility-energy efficiency (UEE)
$\varphi_n(p_n, B_n) := \frac{f_n(r_{n,\mathrm{s}}(p_n, B_n))}{p_n + p_n^{\mathrm{cir}}}$ of user
$U_n$ under physical-layer security (Eq. 3). -/
def userUEE (sys : FDMANetwork N) (n : Fin N) (p B : ℝ) : ℝ :=
  sys.utilityFun n (sys.secrecyRate n p B) / (p + sys.circuitPower n)

theorem userUEE_def (sys : FDMANetwork N) (n : Fin N) (p B : ℝ) :
    sys.userUEE n p B = sys.utilityFun n (sys.secrecyRate n p B) / (p + sys.circuitPower n) :=
  rfl

/-- Expanded form of $\varphi_n(p_n, B_n)$ in terms of $r_n(p_n, B_n) - r_{n,\mathrm{e}}$
(second equality in Eq. 3). -/
theorem userUEE_eq_div_sub (sys : FDMANetwork N) (n : Fin N) (p B : ℝ) :
    sys.userUEE n p B =
      sys.utilityFun n (sys.transmissionRate n p B - sys.eavesdropRate n) /
        (p + sys.circuitPower n) :=
  rfl

/-- The utility-energy efficiency $\varphi_n(p_n, B_n)$ equals the ratio
$\mathcal{U}_n^{[t, t+\Delta t]} / \mathcal{E}_n^{[t, t+\Delta t]}$ for any nonzero interval
duration $\Delta t \ne 0$ (Eq. 3). -/
theorem intervalUtility_div_intervalEnergy (sys : FDMANetwork N) (n : Fin N) (p B : ℝ)
    {dt : ℝ} (hdt : dt ≠ 0) :
    sys.intervalUtility n p B dt / sys.intervalEnergy n p dt = sys.userUEE n p B := by
  simp only [intervalUtility_def, intervalEnergy_def, userUEE_def]
  exact mul_div_mul_right _ _ hdt

/-- When $f_n$ is the identity function $f_n(x) = x$, $\varphi_n(p_n, B_n)$ reduces to the
traditional secrecy energy efficiency $\frac{r_{n,\mathrm{s}}(p_n, B_n)}{p_n + p_n^{\mathrm{cir}}}$
(Section 3.1, line 690). -/
theorem userUEE_of_utilityFun_id (sys : FDMANetwork N) (n : Fin N)
    (hid : sys.utilityFun n = id) (p B : ℝ) :
    sys.userUEE n p B = sys.secrecyRate n p B / (p + sys.circuitPower n) := by
  simp [userUEE_def, hid]

/-- Weighted user utility $F_n(p_n, B_n) := c_n f_n(r_{n,\mathrm{s}}(p_n, B_n))$
(Eq. 8). -/
def weightedUtility (sys : FDMANetwork N) (n : Fin N) (p B : ℝ) : ℝ :=
  sys.priorityWeight n * sys.utilityFun n (sys.secrecyRate n p B)

theorem weightedUtility_def (sys : FDMANetwork N) (n : Fin N) (p B : ℝ) :
    sys.weightedUtility n p B =
      sys.priorityWeight n * sys.utilityFun n (sys.secrecyRate n p B) :=
  rfl

/-- Weighted user UEE $c_n \varphi_n(p_n, B_n)$ equals
$\frac{F_n(p_n, B_n)}{p_n + p_n^{\mathrm{cir}}}$. -/
theorem priorityWeight_mul_userUEE (sys : FDMANetwork N) (n : Fin N) (p B : ℝ) :
    sys.priorityWeight n * sys.userUEE n p B =
      sys.weightedUtility n p B / (p + sys.circuitPower n) := by
  simp only [userUEE_def, weightedUtility_def, mul_div_assoc]

/-! ### 2. Problem $\mathbb{P}_1$, Condition 1, and Remarks 1–3 (§3.2) -/

/-- Weighted sum of all users' utility-energy efficiency
$\sum_{n \in \mathcal{N}} c_n \varphi_n(p_n, B_n)$, the objective function of Problem
$\mathbb{P}_1$ (Eq. 4). -/
def weightedSumUEE (sys : FDMANetwork N) (p B : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, sys.priorityWeight n * sys.userUEE n (p n) (B n)

theorem weightedSumUEE_def (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.weightedSumUEE p B = ∑ n : Fin N, sys.priorityWeight n * sys.userUEE n (p n) (B n) :=
  rfl

/-- Condition 1: for all $n \in \mathcal{N}$,
$r_n^{\min} \ge r_{n,\mathrm{e}}$, $r_n^{\min} > 0$, and $r_{n,\mathrm{e}} \ge 0$. -/
def Condition1 (sys : FDMANetwork N) : Prop :=
  ∀ n : Fin N, sys.eavesdropRate n ≤ sys.minRate n ∧ 0 < sys.minRate n ∧ 0 ≤ sys.eavesdropRate n

theorem condition1_def (sys : FDMANetwork N) :
    sys.Condition1 =
      (∀ n : Fin N,
        sys.eavesdropRate n ≤ sys.minRate n ∧ 0 < sys.minRate n ∧ 0 ≤ sys.eavesdropRate n) :=
  rfl

@[simp, grind =]
theorem condition1_iff (sys : FDMANetwork N) :
    sys.Condition1 ↔
      ∀ n : Fin N,
        sys.eavesdropRate n ≤ sys.minRate n ∧ 0 < sys.minRate n ∧ 0 ≤ sys.eavesdropRate n :=
  Iff.rfl

/-- Remark 1: Condition 1 together with the minimum rate constraint
$r_n(p_n, B_n) \ge r_n^{\min}$ (Eq. 4b) ensures $r_n(p_n, B_n) \ge r_{n,\mathrm{e}}$ and hence
non-negative secrecy rate $r_{n,\mathrm{s}}(p_n, B_n) \ge 0$. -/
theorem secrecyRate_nonneg_of_condition1 (sys : FDMANetwork N) (hcond : sys.Condition1)
    (n : Fin N) {p B : ℝ} (hrate : sys.minRate n ≤ sys.transmissionRate n p B) :
    sys.eavesdropRate n ≤ sys.transmissionRate n p B ∧ 0 ≤ sys.secrecyRate n p B := by
  have h1 : sys.eavesdropRate n ≤ sys.transmissionRate n p B := (hcond n).1.trans hrate
  exact ⟨h1, sub_nonneg.mpr h1⟩

/-- Remark 2: Condition 1 covers the special case without physical-layer
security where $r_{n,\mathrm{e}} = 0$ and $r_n^{\min} > 0$ for all $n \in \mathcal{N}$. -/
theorem condition1_of_eavesdropRate_eq_zero (sys : FDMANetwork N)
    (he : ∀ n : Fin N, sys.eavesdropRate n = 0)
    (hmin : ∀ n : Fin N, 0 < sys.minRate n) :
    sys.Condition1 := by
  intro n
  rw [he n]
  exact ⟨(hmin n).le, hmin n, le_rfl⟩

/-- Remark 3: enforcing $r_n^{\min} > 0$ in Condition 1 together with
$r_n(p_n, B_n) \ge r_n^{\min}$ (on non-negative bandwidth $B_n \ge 0$) guarantees that every user
is allocated strictly positive bandwidth $B_n > 0$. -/
theorem bandwidth_pos_of_rate_ge_minRate (sys : FDMANetwork N) (hcond : sys.Condition1)
    (n : Fin N) {p B : ℝ} (hB : 0 ≤ B)
    (hrate : sys.minRate n ≤ sys.transmissionRate n p B) :
    0 < B := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · simp only [transmissionRate_def, zero_mul] at hrate
    linarith [(hcond n).2.1]
  · exact hBpos

/-- Remark 3: enforcing $r_n^{\min} > 0$ in Condition 1 together with
$r_n(p_n, B_n) \ge r_n^{\min}$ on $p_n \ge 0$ guarantees strictly positive transmission power
$p_n > 0$. -/
theorem power_pos_of_rate_ge_minRate (sys : FDMANetwork N)
    (hcond : sys.Condition1) (n : Fin N) {p B : ℝ} (hp : 0 ≤ p)
    (hrate : sys.minRate n ≤ sys.transmissionRate n p B) :
    0 < p := by
  rcases eq_or_lt_of_le hp with rfl | hppos
  · simp only [transmissionRate_def, mul_zero, zero_div, add_zero, Real.logb_one,
      mul_zero] at hrate
    linarith [(hcond n).2.1]
  · exact hppos

/-- Feasibility of a power-bandwidth allocation $(\bm{p}, \bm{B})$ for Problem $\mathbb{P}_1$
(Eqs. 4a and 4b): non-negative powers,
strictly positive bandwidths, total bandwidth at most $B_{\mathrm{total}}$, and individual
transmission rates at least $r_n^{\min}$. -/
def IsFeasibleP1 (sys : FDMANetwork N) (p B : Fin N → ℝ) : Prop :=
  (∀ n : Fin N, 0 ≤ p n) ∧
    (∀ n : Fin N, 0 < B n) ∧
    (∑ n : Fin N, B n ≤ sys.bTotal) ∧
    (∀ n : Fin N, sys.minRate n ≤ sys.transmissionRate n (p n) (B n))

theorem isFeasibleP1_def (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.IsFeasibleP1 p B =
      ((∀ n : Fin N, 0 ≤ p n) ∧
        (∀ n : Fin N, 0 < B n) ∧
        (∑ n : Fin N, B n ≤ sys.bTotal) ∧
        (∀ n : Fin N, sys.minRate n ≤ sys.transmissionRate n (p n) (B n))) :=
  rfl

@[simp, grind =]
theorem isFeasibleP1_iff (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.IsFeasibleP1 p B ↔
      (∀ n : Fin N, 0 ≤ p n) ∧
        (∀ n : Fin N, 0 < B n) ∧
        (∑ n : Fin N, B n ≤ sys.bTotal) ∧
        (∀ n : Fin N, sys.minRate n ≤ sys.transmissionRate n (p n) (B n)) :=
  Iff.rfl

/-- The feasible set of Problem $\mathbb{P}_1$ as a subset of
$(\mathrm{Fin}\ N \to \mathbb{R}) \times (\mathrm{Fin}\ N \to \mathbb{R})$. -/
def feasibleSetP1 (sys : FDMANetwork N) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {x | sys.IsFeasibleP1 x.1 x.2}

theorem feasibleSetP1_def (sys : FDMANetwork N) :
    sys.feasibleSetP1 = {x | sys.IsFeasibleP1 x.1 x.2} :=
  rfl

/-- Global optimality of $(\bm{p}^*, \bm{B}^*)$ for Problem $\mathbb{P}_1$. -/
def IsGlobalOptP1 (sys : FDMANetwork N) (p B : Fin N → ℝ) : Prop :=
  sys.IsFeasibleP1 p B ∧
    ∀ p' B' : Fin N → ℝ, sys.IsFeasibleP1 p' B' →
      sys.weightedSumUEE p' B' ≤ sys.weightedSumUEE p B

theorem isGlobalOptP1_def (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.IsGlobalOptP1 p B =
      (sys.IsFeasibleP1 p B ∧
        ∀ p' B' : Fin N → ℝ, sys.IsFeasibleP1 p' B' →
          sys.weightedSumUEE p' B' ≤ sys.weightedSumUEE p B) :=
  rfl

@[simp, grind =]
theorem isGlobalOptP1_iff (sys : FDMANetwork N) (p B : Fin N → ℝ) :
    sys.IsGlobalOptP1 p B ↔
      sys.IsFeasibleP1 p B ∧
        ∀ p' B' : Fin N → ℝ, sys.IsFeasibleP1 p' B' →
          sys.weightedSumUEE p' B' ≤ sys.weightedSumUEE p B :=
  Iff.rfl

/-- Feasibility of $(\bm{p}, \bm{B}, \bm{\beta})$ for the epigraph Problem $\mathbb{P}_2$
(Eqs. 7a and 7b). -/
def IsFeasibleP2 (sys : FDMANetwork N) (p B β : Fin N → ℝ) : Prop :=
  sys.IsFeasibleP1 p B ∧
    ∀ n : Fin N, 0 ≤ sys.weightedUtility n (p n) (B n) - β n * (p n + sys.circuitPower n)

theorem isFeasibleP2_def (sys : FDMANetwork N) (p B β : Fin N → ℝ) :
    sys.IsFeasibleP2 p B β =
      (sys.IsFeasibleP1 p B ∧
        ∀ n : Fin N, 0 ≤ sys.weightedUtility n (p n) (B n) - β n * (p n + sys.circuitPower n)) :=
  rfl

@[simp, grind =]
theorem isFeasibleP2_iff (sys : FDMANetwork N) (p B β : Fin N → ℝ) :
    sys.IsFeasibleP2 p B β ↔
      sys.IsFeasibleP1 p B ∧
        ∀ n : Fin N, 0 ≤ sys.weightedUtility n (p n) (B n) - β n * (p n + sys.circuitPower n) :=
  Iff.rfl

/-- Objective function $\sum_{n \in \mathcal{N}} \beta_n$ of Problem $\mathbb{P}_2$ (Eq. 7). -/
def objP2 (β : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, β n

theorem objP2_def (β : Fin N → ℝ) :
    objP2 β = ∑ n : Fin N, β n :=
  rfl

/-- Global optimality of $(\bm{p}^*, \bm{B}^*, \bm{\beta}^*)$ for Problem $\mathbb{P}_2$. -/
def IsGlobalOptP2 (sys : FDMANetwork N) (p B β : Fin N → ℝ) : Prop :=
  sys.IsFeasibleP2 p B β ∧
    ∀ p' B' β' : Fin N → ℝ, sys.IsFeasibleP2 p' B' β' →
      objP2 β' ≤ objP2 β

theorem isGlobalOptP2_def (sys : FDMANetwork N) (p B β : Fin N → ℝ) :
    sys.IsGlobalOptP2 p B β =
      (sys.IsFeasibleP2 p B β ∧
        ∀ p' B' β' : Fin N → ℝ, sys.IsFeasibleP2 p' B' β' →
          objP2 β' ≤ objP2 β) :=
  rfl

@[simp, grind =]
theorem isGlobalOptP2_iff (sys : FDMANetwork N) (p B β : Fin N → ℝ) :
    sys.IsGlobalOptP2 p B β ↔
      sys.IsFeasibleP2 p B β ∧
        ∀ p' B' β' : Fin N → ℝ, sys.IsFeasibleP2 p' B' β' →
          objP2 β' ≤ objP2 β :=
  Iff.rfl

/-- Parametric summand $\mathcal{F}_n(p_n, B_n \mid \beta_n, \nu_n) :=
\nu_n (F_n(p_n, B_n) - \beta_n (p_n + p_n^{\mathrm{cir}}))$ of Problem
$\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ (Eq. 16). -/
def parametricTermP3 (sys : FDMANetwork N) (n : Fin N) (βn νn p B : ℝ) : ℝ :=
  νn * (sys.weightedUtility n p B - βn * (p + sys.circuitPower n))

theorem parametricTermP3_def (sys : FDMANetwork N) (n : Fin N) (βn νn p B : ℝ) :
    sys.parametricTermP3 n βn νn p B =
      νn * (sys.weightedUtility n p B - βn * (p + sys.circuitPower n)) :=
  rfl

/-- Objective function $\sum_{n \in \mathcal{N}} \mathcal{F}_n(p_n, B_n \mid \beta_n, \nu_n)$ of
Problem $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ (Eq. 15). -/
def objP3 (sys : FDMANetwork N) (β ν p B : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, sys.parametricTermP3 n (β n) (ν n) (p n) (B n)

theorem objP3_def (sys : FDMANetwork N) (β ν p B : Fin N → ℝ) :
    sys.objP3 β ν p B = ∑ n : Fin N, sys.parametricTermP3 n (β n) (ν n) (p n) (B n) :=
  rfl

/-- Global optimality of $(\bm{p}^{\#}, \bm{B}^{\#})$ for Problem
$\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ (Eq. 15). -/
def IsGlobalOptP3 (sys : FDMANetwork N) (β ν p B : Fin N → ℝ) : Prop :=
  sys.IsFeasibleP1 p B ∧
    ∀ p' B' : Fin N → ℝ, sys.IsFeasibleP1 p' B' →
      sys.objP3 β ν p' B' ≤ sys.objP3 β ν p B

theorem isGlobalOptP3_def (sys : FDMANetwork N) (β ν p B : Fin N → ℝ) :
    sys.IsGlobalOptP3 β ν p B =
      (sys.IsFeasibleP1 p B ∧
        ∀ p' B' : Fin N → ℝ, sys.IsFeasibleP1 p' B' →
          sys.objP3 β ν p' B' ≤ sys.objP3 β ν p B) :=
  rfl

@[simp, grind =]
theorem isGlobalOptP3_iff (sys : FDMANetwork N) (β ν p B : Fin N → ℝ) :
    sys.IsGlobalOptP3 β ν p B ↔
      sys.IsFeasibleP1 p B ∧
        ∀ p' B' : Fin N → ℝ, sys.IsFeasibleP1 p' B' →
          sys.objP3 β ν p' B' ≤ sys.objP3 β ν p B :=
  Iff.rfl

end FDMANetwork

/-! ### 3. Conditions on $f_n$, Joint Concavity of $r_n$, and Joint Pseudoconcavity (§4.2) -/

/-- Strict positivity of $\log_2(1 + x) - \frac{x}{(1 + x) \ln 2}$ for all $x > 0$
(Footnote 6 in Appendix B.1, line 3037, and Appendix C.2, line 3722). -/
theorem logb_two_one_add_sub_div_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.logb 2 (1 + x) - x / ((1 + x) * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1x : 0 < 1 + x := by linarith
  have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr h1x
  have hinv_ne : (1 + x)⁻¹ ≠ 1 := by
    intro h
    have : 1 + x = 1 := inv_eq_one.mp h
    linarith
  have hlt := Real.log_lt_sub_one_of_pos hinv_pos hinv_ne
  rw [Real.log_inv] at hlt
  have hlog_gt : x / (1 + x) < Real.log (1 + x) := by
    have hsub : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      field_simp [h1x.ne']
      ring
    linarith
  rw [Real.logb, sub_pos]
  have hdiv := div_lt_div_of_pos_right hlog_gt hlog2
  rwa [div_div] at hdiv

namespace FDMANetwork

variable {N : ℕ}

/-- Condition 2 (`\label{fconcave}`, Section 4.2): for every user $n \in \mathcal{N}$, the utility
function $f_n$ is concave on $(0, \infty)$, strictly increasing, and twice differentiable on
$(0, \infty)$, with $f_n'(x) > 0$ and $f_n''(x) \le 0$ for all $x > 0$. -/
structure Condition2 (sys : FDMANetwork N) : Prop where
  /-- $f_n$ is concave on $(0, \infty)$. -/
  concaveOn_Ioi : ∀ n : Fin N, ConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n)
  /-- $f_n$ is differentiable on $(0, \infty)$. -/
  differentiableOn_Ioi : ∀ n : Fin N, ∀ x > 0, DifferentiableAt ℝ (sys.utilityFun n) x
  /-- $f_n'$ is differentiable on $(0, \infty)$ (i.e. $f_n$ is twice differentiable for $x > 0$). -/
  second_differentiableOn_Ioi :
    ∀ n : Fin N, ∀ x > 0, DifferentiableAt ℝ (deriv (sys.utilityFun n)) x
  /-- $f_n'(x) > 0$ for all $x > 0$ ($f_n$ is strictly increasing on $(0, \infty)$). -/
  deriv_pos : ∀ n : Fin N, ∀ x > 0, 0 < deriv (sys.utilityFun n) x
  /-- $f_n''(x) \le 0$ for all $x > 0$ ($f_n$ has diminishing marginal returns on $(0, \infty)$). -/
  deriv2_nonpos : ∀ n : Fin N, ∀ x > 0, deriv (deriv (sys.utilityFun n)) x ≤ 0

/-- Under `Condition2`, each utility function $f_n$ is strictly increasing on $(0, \infty)$. -/
theorem Condition2.strictMonoOn_Ioi {sys : FDMANetwork N} (hcond2 : sys.Condition2)
    (n : Fin N) : StrictMonoOn (sys.utilityFun n) (Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun x hx ↦ ?_
  · intro x hx
    exact (hcond2.differentiableOn_Ioi n x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    exact hcond2.deriv_pos n x hx

/-- Under `Condition2`, each utility function $f_n$ is monotone on $(0, \infty)$. -/
theorem Condition2.monotoneOn_Ioi {sys : FDMANetwork N} (hcond2 : sys.Condition2)
    (n : Fin N) : MonotoneOn (sys.utilityFun n) (Ioi (0 : ℝ)) :=
  (hcond2.strictMonoOn_Ioi n).monotoneOn

/-- Under `Condition2`, the first derivative $f_n'$ is antitone (non-increasing) on
$(0, \infty)$. -/
theorem Condition2.antitoneOn_deriv_Ioi {sys : FDMANetwork N} (hcond2 : sys.Condition2)
    (n : Fin N) : AntitoneOn (deriv (sys.utilityFun n)) (Ioi (0 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ fun x hx ↦ ?_
  · intro x hx
    exact (hcond2.second_differentiableOn_Ioi n x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hcond2.second_differentiableOn_Ioi n x hx).differentiableWithinAt
  · rw [interior_Ioi] at hx
    exact hcond2.deriv2_nonpos n x hx

/-- Under `Condition2` and `StrictConcaveOn ℝ (Ioi 0) (sys.utilityFun n)`, the marginal utility
$f_n'$ is strictly decreasing on $(0, \infty)$. -/
theorem Condition2.strictAntiOn_deriv_Ioi {sys : FDMANetwork N} (hcond2 : sys.Condition2)
    {n : Fin N} (hstrict : StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n)) :
    StrictAntiOn (deriv (sys.utilityFun n)) (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  have hmid_mem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Ioi (0 : ℝ) := by
    simp only [mem_Ioi, smul_eq_mul] at hx hy ⊢
    linarith
  have hstrict_mid := hstrict.2 hx hy hxy.ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  set m : ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hgrad_x := concaveOn_le_add_fderiv (hcond2.concaveOn_Ioi n) hx hmid_mem
    (hcond2.differentiableOn_Ioi n x hx)
  have hgrad_y := concaveOn_le_add_fderiv (hcond2.concaveOn_Ioi n) hy hmid_mem
    (hcond2.differentiableOn_Ioi n y hy)
  rw [fderiv_eq_smul_deriv, smul_eq_mul] at hgrad_x hgrad_y
  simp only [m, smul_eq_mul] at hstrict_mid hgrad_x hgrad_y
  have hdiff_pos : 0 < y - x := sub_pos.mpr hxy
  nlinarith

/-- Concavity of the univariate function $x \mapsto \log_2(1 + c x)$ on $[0, \infty)$ for
$c > 0$. -/
private lemma concaveOn_logb_one_add_mul {c : ℝ} (hc : 0 < c) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ Real.logb 2 (1 + c * x)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : ConcaveOn ℝ (Ioi (0 : ℝ)) Real.log := strictConcaveOn_log_Ioi.concaveOn
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [mem_Ici] at hx hy
  have hx1 : 1 + c * x ∈ Ioi (0 : ℝ) := by
    simp only [mem_Ioi]
    positivity
  have hy1 : 1 + c * y ∈ Ioi (0 : ℝ) := by
    simp only [mem_Ioi]
    positivity
  have hcomb : a • (1 + c * x) + b • (1 + c * y) = 1 + c * (a • x + b • y) := by
    simp only [smul_eq_mul]
    linear_combination hab
  have hineq := hlog.2 hx1 hy1 ha hb hab
  rw [hcomb] at hineq
  simp only [Real.logb, smul_eq_mul] at hineq ⊢
  have hdiv := div_le_div_of_nonneg_right hineq hlog2_pos.le
  have hsplit : (a * Real.log (1 + c * x) + b * Real.log (1 + c * y)) / Real.log 2 =
      a * (Real.log (1 + c * x) / Real.log 2) + b * (Real.log (1 + c * y) / Real.log 2) := by
    ring
  linarith

/-- Lemma 5 (Lemma 1 of Zhou et al. [16], Section 4.2):
the Shannon transmission rate $r_n(p_n, B_n) = B_n \log_2(1 + \frac{g_n p_n}{\sigma_n^2 B_n})$ is
jointly concave with respect to $(p_n, B_n)$ on
$\{(p, B) \in \mathbb{R}^2 \mid 0 \le p \land 0 < B\}$. -/
theorem concaveOn_transmissionRate (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) :
    ConcaveOn ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2}
      (fun z : ℝ × ℝ ↦ sys.transmissionRate n z.1 z.2) := by
  set c : ℝ := sys.channelGain n / sys.noisePSD n
  have hc : 0 < c := div_pos (hwf.channelGain_pos n) (hwf.noisePSD_pos n)
  let φ : ℝ → ℝ := fun x ↦ -Real.logb 2 (1 + c * x)
  have hφ_conv : ConvexOn ℝ (Ici (0 : ℝ)) φ :=
    neg_convexOn_iff.mpr (concaveOn_logb_one_add_mul hc)
  have hpersp := TauCeti.convexOn_realPerspective hφ_conv
  have hdom_eq : {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Ici (0 : ℝ)} =
      {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2} := by
    ext ⟨p, B⟩
    simp only [mem_ofPred_eq, smul_eq_mul, mem_Ici]
    constructor
    · rintro ⟨hB, hdiv⟩
      refine ⟨?_, hB⟩
      have hmul := mul_nonneg hB.le hdiv
      rwa [mul_inv_cancel_left₀ hB.ne'] at hmul
    · rintro ⟨hp, hB⟩
      exact ⟨hB, mul_nonneg (inv_nonneg.mpr hB.le) hp⟩
  rw [hdom_eq] at hpersp
  have hconc_neg : ConcaveOn ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2}
      (fun z : ℝ × ℝ ↦ -TauCeti.realPerspective φ z) :=
    hpersp.neg
  refine hconc_neg.congr fun ⟨p, B⟩ ⟨_, hB⟩ ↦ ?_
  dsimp only
  rw [TauCeti.realPerspective_of_pos φ hB]
  simp only [φ, c, transmissionRate_def, smul_eq_mul]
  have hfrac : (sys.channelGain n / sys.noisePSD n) * (B⁻¹ * p) =
      sys.channelGain n * p / (sys.noisePSD n * B) := by
    ring
  rw [hfrac]
  ring

/-- Convexity of the Problem $\mathbb{P}_1$ feasible set `sys.feasibleSetP1` (Footnote 3 and
Footnote 4, Section 4, line 1055). -/
theorem convex_feasibleSetP1 (sys : FDMANetwork N) (hwf : sys.IsWellFormed) :
    Convex ℝ sys.feasibleSetP1 := by
  rintro ⟨p₁, B₁⟩ ⟨hp₁, hB₁, hsum₁, hr₁⟩ ⟨p₂, B₂⟩ ⟨hp₂, hB₂, hsum₂, hr₂⟩ a b ha hb hab
  refine ⟨fun n ↦ add_nonneg (mul_nonneg ha (hp₁ n)) (mul_nonneg hb (hp₂ n)),
    fun n ↦ ?_, ?_, fun n ↦ ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [Prod.snd_add, Prod.smul_mk, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hB₂ n
    · simp only [Prod.snd_add, Prod.smul_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hB₁ n)) (mul_nonneg hb (hB₂ n).le)
  · simp only [Prod.snd_add, Prod.smul_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ n, B₁ n + b * ∑ n, B₂ n
        ≤ a * sys.bTotal + b * sys.bTotal :=
          add_le_add (mul_le_mul_of_nonneg_left hsum₁ ha) (mul_le_mul_of_nonneg_left hsum₂ hb)
      _ = sys.bTotal := by linear_combination sys.bTotal * hab
  · have hr_conc := sys.concaveOn_transmissionRate hwf n
    have hineq := hr_conc.2 (x := (p₁ n, B₁ n)) ⟨hp₁ n, hB₁ n⟩
      (y := (p₂ n, B₂ n)) ⟨hp₂ n, hB₂ n⟩ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hineq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc sys.minRate n
        = a * sys.minRate n + b * sys.minRate n := by
            calc sys.minRate n = 1 * sys.minRate n := (one_mul _).symm
              _ = (a + b) * sys.minRate n := by rw [hab]
              _ = a * sys.minRate n + b * sys.minRate n := by ring
      _ ≤ a * sys.transmissionRate n (p₁ n) (B₁ n) + b * sys.transmissionRate n (p₂ n) (B₂ n) :=
          add_le_add (mul_le_mul_of_nonneg_left (hr₁ n) ha) (mul_le_mul_of_nonneg_left (hr₂ n) hb)
      _ ≤ sys.transmissionRate n (a * p₁ n + b * p₂ n) (a * B₁ n + b * B₂ n) := hineq

/-- The secrecy rate $r_{n,\mathrm{s}}(p_n, B_n) = r_n(p_n, B_n) - r_{n,\mathrm{e}}$ is jointly
concave with respect to $(p_n, B_n)$ on $\{(p, B) \in \mathbb{R}^2 \mid 0 \le p \land 0 < B\}$. -/
theorem concaveOn_secrecyRate (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) :
    ConcaveOn ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2}
      (fun z : ℝ × ℝ ↦ sys.secrecyRate n z.1 z.2) := by
  have hr := sys.concaveOn_transmissionRate hwf n
  have hconst : ConcaveOn ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2}
      (fun _ : ℝ × ℝ ↦ -sys.eavesdropRate n) :=
    concaveOn_const (-sys.eavesdropRate n) hr.1
  refine (hr.add hconst).congr fun z _ ↦ ?_
  simp [secrecyRate_def, sub_eq_add_neg]

/-- The positive secrecy-rate domain
$\{(p, B) \in \mathbb{R}^2 \mid 0 \le p \land 0 < B \land 0 < r_{n,\mathrm{s}}(p, B)\}$ is
convex. -/
theorem convex_posSecrecyDomain (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) :
    Convex ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 < sys.secrecyRate n z.1 z.2} := by
  have hconc := sys.concaveOn_secrecyRate hwf n
  intro z₁ ⟨hp₁, hB₁, hr₁⟩ z₂ ⟨hp₂, hB₂, hr₂⟩ a b ha hb hab
  have hmem := hconc.1 ⟨hp₁, hB₁⟩ ⟨hp₂, hB₂⟩ ha hb hab
  refine ⟨hmem.1, hmem.2, ?_⟩
  have hineq := hconc.2 ⟨hp₁, hB₁⟩ ⟨hp₂, hB₂⟩ ha hb hab
  simp only [smul_eq_mul] at hineq
  have hpos : 0 < a * sys.secrecyRate n z₁.1 z₁.2 + b * sys.secrecyRate n z₂.1 z₂.2 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hr₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hr₁) (mul_nonneg hb hr₂.le)
  exact hpos.trans_le hineq

/-- Lemma 6, part 1 (`\label{lemma:fn_concave}`, Section 4.2): under Condition 2, the composite
utility $f_n(r_{n,\mathrm{s}}(p_n, B_n))$ is jointly concave with respect to $p_n$ and $B_n$ on the
positive secrecy-rate domain
$\{(p, B) \in \mathbb{R}^2 \mid 0 \le p \land 0 < B \land 0 < r_{n,\mathrm{s}}(p, B)\}$. -/
theorem concaveOn_utility_secrecyRate (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) :
    ConcaveOn ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 < sys.secrecyRate n z.1 z.2}
      (fun z : ℝ × ℝ ↦ sys.utilityFun n (sys.secrecyRate n z.1 z.2)) := by
  let D : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 < sys.secrecyRate n z.1 z.2}
  have hD_conv : Convex ℝ D := sys.convex_posSecrecyDomain hwf n
  have hrs_conc : ConcaveOn ℝ D (fun z : ℝ × ℝ ↦ sys.secrecyRate n z.1 z.2) :=
    (sys.concaveOn_secrecyRate hwf n).subset (fun z hz ↦ ⟨hz.1, hz.2.1⟩) hD_conv
  have hf_conc : ConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n) := hcond2.concaveOn_Ioi n
  have hf_mono : MonotoneOn (sys.utilityFun n) (Ioi (0 : ℝ)) := hcond2.monotoneOn_Ioi n
  refine ⟨hD_conv, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  have hz_mem : a • z₁ + b • z₂ ∈ D := hD_conv hz₁ hz₂ ha hb hab
  have hrs_ineq := hrs_conc.2 hz₁ hz₂ ha hb hab
  have hcomb_pos : a • sys.secrecyRate n z₁.1 z₁.2 + b • sys.secrecyRate n z₂.1 z₂.2 ∈
      Ioi (0 : ℝ) :=
    (convex_Ioi (0 : ℝ)) hz₁.2.2 hz₂.2.2 ha hb hab
  calc a • sys.utilityFun n (sys.secrecyRate n z₁.1 z₁.2) +
        b • sys.utilityFun n (sys.secrecyRate n z₂.1 z₂.2)
      ≤ sys.utilityFun n (a • sys.secrecyRate n z₁.1 z₁.2 + b • sys.secrecyRate n z₂.1 z₂.2) :=
        hf_conc.2 hz₁.2.2 hz₂.2.2 ha hb hab
    _ ≤ sys.utilityFun n (sys.secrecyRate n (a • z₁ + b • z₂).1 (a • z₁ + b • z₂).2) :=
        hf_mono hcomb_pos hz_mem.2.2 hrs_ineq

/-- Differentiability of a quotient `x ↦ u x / d x` on a real normed space when `d x ≠ 0`. -/
private lemma differentiableAt_fun_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u d : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hd : DifferentiableAt ℝ d x)
    (h0 : d x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ u y / d y) x := by
  simpa only [div_eq_mul_inv] using hu.fun_mul (hd.fun_inv h0)

/-- General ratio pseudoconcavity theorem (Cambini–Martein p. 245, cited in the proof of Lemma 6,
line 1041): on a convex set $S \subseteq E$, if the numerator $u : E \to \mathbb{R}$ is concave and
differentiable and the denominator $d : E \to \mathbb{R}$ is positive and differentiable, and
either $d$ is affine on $S$ or ($d$ is convex on $S$ and $u \ge 0$ on $S$), then
$x \mapsto u(x) / d(x)$ is pseudoconcave on $S$. -/
theorem isPseudoconcaveOn_div_of_concaveOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {u d : E → ℝ} (hu_conc : ConcaveOn ℝ S u)
    (hu_diff : ∀ x ∈ S, DifferentiableAt ℝ u x)
    (hd_pos : ∀ x ∈ S, 0 < d x) (hd_diff : ∀ x ∈ S, DifferentiableAt ℝ d x)
    (hcase : (∀ x ∈ S, ∀ y ∈ S, fderiv ℝ d x (y - x) = d y - d x) ∨
      (ConvexOn ℝ S d ∧ ∀ x ∈ S, 0 ≤ u x)) :
    IsPseudoconcaveOn S (fun x ↦ u x / d x) := by
  refine ⟨hu_conc.1, fun x₁ hx₁ x₂ hx₂ hlt ↦ ?_⟩
  have hd₁ : 0 < d x₁ := hd_pos x₁ hx₁
  have hd₂ : 0 < d x₂ := hd_pos x₂ hx₂
  have hu_grad : u x₂ - u x₁ ≤ fderiv ℝ u x₁ (x₂ - x₁) := by
    have h := concaveOn_le_add_fderiv hu_conc hx₁ hx₂ (hu_diff x₁ hx₁)
    linarith
  have hfd_div : fderiv ℝ (fun x ↦ u x / d x) x₁ (x₂ - x₁) =
      (fderiv ℝ u x₁ (x₂ - x₁) * d x₁ - u x₁ * fderiv ℝ d x₁ (x₂ - x₁)) / (d x₁) ^ 2 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x₁ + t • (x₂ - x₁)) (x₂ - x₁) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (x₂ - x₁) |>.const_add x₁
    have hdiv_diff : DifferentiableAt ℝ (fun x ↦ u x / d x) x₁ :=
      differentiableAt_fun_div_real (hu_diff x₁ hx₁) (hd_diff x₁ hx₁) hd₁.ne'
    have hq1 : HasDerivAt (fun t : ℝ ↦ u (x₁ + t • (x₂ - x₁)) / d (x₁ + t • (x₂ - x₁)))
        (fderiv ℝ (fun x ↦ u x / d x) x₁ (x₂ - x₁)) 0 := by
      have hf0 : HasFDerivAt (fun x ↦ u x / d x) (fderiv ℝ (fun x ↦ u x / d x) x₁)
          (x₁ + (0 : ℝ) • (x₂ - x₁)) := by
        simpa using hdiv_diff.hasFDerivAt
      exact hf0.comp_hasDerivAt 0 hline
    have hu0 : HasDerivAt (fun t : ℝ ↦ u (x₁ + t • (x₂ - x₁)))
        (fderiv ℝ u x₁ (x₂ - x₁)) 0 := by
      have hf0 : HasFDerivAt u (fderiv ℝ u x₁) (x₁ + (0 : ℝ) • (x₂ - x₁)) := by
        simpa using (hu_diff x₁ hx₁).hasFDerivAt
      exact hf0.comp_hasDerivAt 0 hline
    have hd0 : HasDerivAt (fun t : ℝ ↦ d (x₁ + t • (x₂ - x₁)))
        (fderiv ℝ d x₁ (x₂ - x₁)) 0 := by
      have hf0 : HasFDerivAt d (fderiv ℝ d x₁) (x₁ + (0 : ℝ) • (x₂ - x₁)) := by
        simpa using (hd_diff x₁ hx₁).hasFDerivAt
      exact hf0.comp_hasDerivAt 0 hline
    have hq2 := hu0.fun_div hd0 (by simpa using hd₁.ne')
    simp only [zero_smul, add_zero] at hq2
    exact hq1.unique hq2
  rw [hfd_div]
  have hcross_pos : 0 < u x₂ * d x₁ - u x₁ * d x₂ := by
    have h := (div_lt_div_iff₀ hd₁ hd₂).mp hlt
    linarith
  have hnum_pos : 0 < fderiv ℝ u x₁ (x₂ - x₁) * d x₁ - u x₁ * fderiv ℝ d x₁ (x₂ - x₁) := by
    rcases hcase with haff | ⟨hd_conv, hu_nonneg⟩
    · rw [haff x₁ hx₁ x₂ hx₂]
      nlinarith [hu_grad, hd₁, hcross_pos]
    · have hd_grad : fderiv ℝ d x₁ (x₂ - x₁) ≤ d x₂ - d x₁ := by
        have h := convexOn_add_fderiv_le hd_conv hx₁ hx₂ (hd_diff x₁ hx₁)
        linarith
      have hu₁ : 0 ≤ u x₁ := hu_nonneg x₁ hx₁
      nlinarith [hu_grad, hd_grad, hd₁, hu₁, hcross_pos]
  exact div_pos hnum_pos (sq_pos_of_pos hd₁)

/-- Explicit Fréchet derivative of `(p, B) ↦ r_n(p, B)` at any point with $0 \le p$ and $0 < B$
(Appendix B.1 Eqs. A.7a–A.7b, Appendix C.2, and Appendix D). -/
theorem hasFDerivAt_transmissionRate (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {p B : ℝ} (hp : 0 ≤ p) (hB : 0 < B) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ sys.transmissionRate n w.1 w.2)
      ((sys.channelGain n /
          (sys.noisePSD n * (1 + sys.channelGain n * p / (sys.noisePSD n * B)) * Real.log 2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.logb 2 (1 + sys.channelGain n * p / (sys.noisePSD n * B)) -
          (sys.channelGain n * p / (sys.noisePSD n * B)) /
            ((1 + sys.channelGain n * p / (sys.noisePSD n * B)) * Real.log 2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p, B) := by
  have hg := hwf.channelGain_pos n
  have hσ := hwf.noisePSD_pos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set ϑ : ℝ := sys.channelGain n * p / (sys.noisePSD n * B)
  have hϑ_nonneg : 0 ≤ ϑ := by positivity
  have h1ϑ : 0 < 1 + ϑ := by linarith
  have hden_ne : sys.noisePSD n * B ≠ 0 := mul_ne_zero hσ.ne' hB.ne'
  have hquot : HasFDerivAt (fun w : ℝ × ℝ ↦ sys.channelGain n * w.1 / (sys.noisePSD n * w.2))
      ((sys.channelGain n / (sys.noisePSD n * B)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (sys.channelGain n * p / (sys.noisePSD n * B ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p, B) := by
    have hf_num : HasFDerivAt (fun w : ℝ × ℝ ↦ sys.channelGain n * w.1)
        (sys.channelGain n • ContinuousLinearMap.fst ℝ ℝ ℝ) (p, B) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (sys.channelGain n)
    have hf_den : HasFDerivAt (fun w : ℝ × ℝ ↦ sys.noisePSD n * w.2)
        (sys.noisePSD n • ContinuousLinearMap.snd ℝ ℝ ℝ) (p, B) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (sys.noisePSD n)
    have hf_inv : HasFDerivAt (fun w : ℝ × ℝ ↦ (sys.noisePSD n * w.2)⁻¹)
        ((-((sys.noisePSD n * B) ^ 2)⁻¹) •
          (sys.noisePSD n • ContinuousLinearMap.snd ℝ ℝ ℝ)) (p, B) :=
      (hasDerivAt_inv hden_ne).comp_hasFDerivAt (p, B) hf_den
    have hmul := hf_num.mul hf_inv
    have hfn_eq :
        ((fun w : ℝ × ℝ ↦ sys.channelGain n * w.1) *
          fun w : ℝ × ℝ ↦ (sys.noisePSD n * w.2)⁻¹) =
          (fun w : ℝ × ℝ ↦ sys.channelGain n * w.1 / (sys.noisePSD n * w.2)) := by
      ext w
      exact (div_eq_mul_inv _ _).symm
    rw [hfn_eq] at hmul
    refine hmul.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    field_simp [hσ.ne', hB.ne']
    ring
  have hlog : HasFDerivAt
      (fun w : ℝ × ℝ ↦ Real.log (1 + sys.channelGain n * w.1 / (sys.noisePSD n * w.2)))
      ((1 + ϑ)⁻¹ •
        ((sys.channelGain n / (sys.noisePSD n * B)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (sys.channelGain n * p / (sys.noisePSD n * B ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (p, B) := by
    simpa only [ϑ] using (hquot.const_add (1 : ℝ)).log h1ϑ.ne'
  have hlogb : HasFDerivAt
      (fun w : ℝ × ℝ ↦ Real.logb 2 (1 + sys.channelGain n * w.1 / (sys.noisePSD n * w.2)))
      ((Real.log 2)⁻¹ • ((1 + ϑ)⁻¹ •
        ((sys.channelGain n / (sys.noisePSD n * B)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (sys.channelGain n * p / (sys.noisePSD n * B ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)))
      (p, B) := by
    simpa only [Real.logb, div_eq_inv_mul] using hlog.const_mul (Real.log 2)⁻¹
  have hprod := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul hlogb
  have hfun :
      (Prod.snd * fun w : ℝ × ℝ ↦
          Real.logb 2 (1 + sys.channelGain n * w.1 / (sys.noisePSD n * w.2))) =
        (fun w : ℝ × ℝ ↦ sys.transmissionRate n w.1 w.2) :=
    rfl
  rw [hfun] at hprod
  refine hprod.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, ϑ]
  field_simp [hg.ne', hσ.ne', hB.ne', hlog2.ne', h1ϑ.ne']
  ring

/-- Differentiability of $(p, B) \mapsto r_n(p, B)$ at any point $(p, B)$ with $0 \le p$ and
$0 < B$. -/
theorem differentiableAt_transmissionRate (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {z : ℝ × ℝ} (hp : 0 ≤ z.1) (hB : 0 < z.2) :
    DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ sys.transmissionRate n w.1 w.2) z :=
  (sys.hasFDerivAt_transmissionRate hwf n hp hB).differentiableAt

/-- Differentiability of $(p, B) \mapsto f_n(r_{n,\mathrm{s}}(p, B))$ at any point $(p, B)$ with
$0 \le p$, $0 < B$, and $0 < r_{n,\mathrm{s}}(p, B)$. -/
theorem differentiableAt_utility_secrecyRate (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) {z : ℝ × ℝ} (hp : 0 ≤ z.1) (hB : 0 < z.2)
    (hrs : 0 < sys.secrecyRate n z.1 z.2) :
    DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ sys.utilityFun n (sys.secrecyRate n w.1 w.2)) z := by
  have hrs_diff : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ sys.secrecyRate n w.1 w.2) z :=
    (sys.differentiableAt_transmissionRate hwf n hp hB).sub (differentiableAt_const _)
  exact (hcond2.differentiableOn_Ioi n _ hrs).comp z hrs_diff

/-- Lemma 6, part 2 (`\label{lemma:fn_concave}`, Section 4.2): under Condition 2, each user's
utility-energy efficiency
$\varphi_n(p_n, B_n) = \frac{f_n(r_{n,\mathrm{s}}(p_n, B_n))}{p_n + p_n^{\mathrm{cir}}}$
is jointly pseudoconcave with respect to $(p_n, B_n)$ on the positive secrecy-rate domain
$\{(p, B) \in \mathbb{R}^2 \mid 0 \le p \land 0 < B \land 0 < r_{n,\mathrm{s}}(p, B)\}$. -/
theorem isPseudoconcaveOn_userUEE (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) :
    IsPseudoconcaveOn {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 < sys.secrecyRate n z.1 z.2}
      (fun z : ℝ × ℝ ↦ sys.userUEE n z.1 z.2) := by
  let D : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 < z.2 ∧ 0 < sys.secrecyRate n z.1 z.2}
  have hu_conc : ConcaveOn ℝ D
      (fun z : ℝ × ℝ ↦ sys.utilityFun n (sys.secrecyRate n z.1 z.2)) :=
    sys.concaveOn_utility_secrecyRate hwf hcond2 n
  have hu_diff : ∀ z ∈ D, DifferentiableAt ℝ
      (fun w : ℝ × ℝ ↦ sys.utilityFun n (sys.secrecyRate n w.1 w.2)) z :=
    fun z hz ↦ sys.differentiableAt_utility_secrecyRate hwf hcond2 n hz.1 hz.2.1 hz.2.2
  have hd_pos : ∀ z ∈ D, 0 < z.1 + sys.circuitPower n := fun z hz ↦
    add_pos_of_nonneg_of_pos hz.1 (hwf.circuitPower_pos n)
  have hd_hasFDeriv : ∀ z : ℝ × ℝ,
      HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 + sys.circuitPower n)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) z := fun z ↦ by
    simpa using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add_const (sys.circuitPower n)
  have hd_diff : ∀ z ∈ D, DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ w.1 + sys.circuitPower n) z :=
    fun z _ ↦ (hd_hasFDeriv z).differentiableAt
  have haff : ∀ x ∈ D, ∀ y ∈ D,
      fderiv ℝ (fun w : ℝ × ℝ ↦ w.1 + sys.circuitPower n) x (y - x) =
        (y.1 + sys.circuitPower n) - (x.1 + sys.circuitPower n) := by
    intro x _ y _
    rw [(hd_hasFDeriv x).fderiv]
    simp only [ContinuousLinearMap.coe_fst', Prod.fst_sub]
    ring
  exact isPseudoconcaveOn_div_of_concaveOn hu_conc hu_diff hd_pos hd_diff (Or.inl haff)

end FDMANetwork

end Papers.arxiv_2303_04683
