module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "Rigorous estimates for the quasi-steady
state approximation of the Michaelis--Menten reaction mechanism at low enzyme concentrations",
arXiv:2305.12602 (staged 2023-05-21), https://arxiv.org/abs/2305.12602. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.MassAction
public import PaperLib.Analysis.ODE.NonlinearComparison
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Michaelis--Menten QSSA Definitions, ODE Solutions, and Global Existence

Canonical definitions, mass-action embedding, global forward existence and uniqueness, and
qualitative bounds for the irreversible Michaelis--Menten enzyme-substrate system
`\eqref{eqmmirrev}` and the reduced Michaelis--Menten equation `\eqref{classmmeq}` on genuine
real ODE trajectories.

## Main declarations

- Kinetic constants and dimensionless parameters: `Papers.arxiv_2305_12602.Kinetics`,
  `Kinetics.km`, `Kinetics.ks`, `Kinetics.vanSlyke`, `Kinetics.vInfty`, `Kinetics.epsBH`,
  `Kinetics.epsRS`, `Kinetics.epsSSl`, `Kinetics.epsMM`, `Kinetics.tSSl`, `Kinetics.cTilde`,
  `Kinetics.cStar`, `Kinetics.deltaStar`, `Kinetics.epsL`, `Kinetics.epsW`, `Kinetics.epsOpt`,
  `Kinetics.specificity`, `Kinetics.normSpecificity`, `Kinetics.etaFactor`.
- Manifold, isoclines, and ODE trajectories: `Kinetics.qssManifold`, `Kinetics.isocline`,
  `Kinetics.IsMMSolution`, `Kinetics.isMMSolution_def`, `Kinetics.IsReducedMMSolFrom`,
  `Kinetics.isReducedMMSolFrom_def`, `Kinetics.lambertReducedSol`,
  `Kinetics.isReducedMMSolFrom_lambertReducedSol`, `Kinetics.existsUnique_mmSolution`.
- Mass-action network compatibility and concrete benchmark witness: `Kinetics.irrevNetwork`,
  `Kinetics.irrevNetwork_embed_hasDerivAt`, `Kinetics.benchmarkKinetics`,
  `Kinetics.benchmarkKinetics_valid`.

## Source correspondence

- `sm_6_-_preprint.tex` (staged `2023-05-21`):
  - §1 (`\eqref{eqmmirrev}`, `\eqref{classmmeq}`, `\eqref{classsmeq}`), §2.1 (`\eqref{bhparam}`,
    `\eqref{rsparam}`, `\eqref{sslparam}`, `\eqref{cspparam}`), §2.2 (`\eqref{gdeltadef}`,
    `\eqref{deltastardef}`), §3 (`\eqref{ctildemmlow}`), §3.2 (`\eqref{SSltime}`,
    `\eqref{tupsteppoint5}`), §3.3 (`\eqref{KSdef}`, `\eqref{penultisp}`, `\eqref{epslwdef}`,
    `\eqref{optimalguess}`, `\eqref{Ef}`), §4, Appendix Tables 1–3.

## Formalization Notes

None for the definitions in this module.
-/

@[expose] public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2305_12602

/-! ### 1. Kinetic Parameters and Dimensionless Constants -/

/-- Kinetic and initial-concentration parameters `(s₀, e₀, k₁, k_{-1}, k₂)` for the
irreversible Michaelis--Menten reaction mechanism (`s₀, e₀, k₁, k_{-1}, k₂ > 0`). -/
@[ext]
structure Kinetics where
  /-- Initial substrate concentration `s₀ > 0`. -/
  s0 : ℝ
  /-- Initial (total) enzyme concentration `e₀ > 0`. -/
  e0 : ℝ
  /-- Substrate binding rate `k₁ > 0`. -/
  k1 : ℝ
  /-- Complex dissociation rate `k_{-1} > 0`. -/
  km1 : ℝ
  /-- Catalytic turnover rate `k₂ > 0`. -/
  k2 : ℝ
  /-- Positivity of `s₀`. -/
  hs0 : 0 < s0
  /-- Positivity of `e₀`. -/
  he0 : 0 < e0
  /-- Positivity of `k₁`. -/
  hk1 : 0 < k1
  /-- Positivity of `k_{-1}`. -/
  hkm1 : 0 < km1
  /-- Positivity of `k₂`. -/
  hk2 : 0 < k2

namespace Kinetics

section Constants

variable (p : Kinetics)

/-- Michaelis constant `K_M = (k_{-1} + k₂) / k₁`. -/
def km : ℝ := (p.km1 + p.k2) / p.k1
theorem km_def : p.km = (p.km1 + p.k2) / p.k1 := rfl
@[simp] theorem km_pos : 0 < p.km := div_pos (add_pos p.hkm1 p.hk2) p.hk1

/-- Dissociation constant `K_S = k_{-1} / k₁`. -/
def ks : ℝ := p.km1 / p.k1
theorem ks_def : p.ks = p.km1 / p.k1 := rfl
@[simp] theorem ks_pos : 0 < p.ks := div_pos p.hkm1 p.hk1

/-- Van Slyke--Cullen constant `K = k₂ / k₁`. -/
def vanSlyke : ℝ := p.k2 / p.k1
theorem vanSlyke_def : p.vanSlyke = p.k2 / p.k1 := rfl
@[simp] theorem vanSlyke_pos : 0 < p.vanSlyke := div_pos p.hk2 p.hk1

theorem ks_add_vanSlyke : p.ks + p.vanSlyke = p.km := by
  rw [ks_def, vanSlyke_def, km_def, ← add_div]

theorem ks_lt_km : p.ks < p.km := by
  rw [← p.ks_add_vanSlyke]; linarith [p.vanSlyke_pos]

theorem k1_mul_km : p.k1 * p.km = p.km1 + p.k2 := by
  rw [km_def]; exact mul_div_cancel₀ _ p.hk1.ne'

theorem k1_mul_ks : p.k1 * p.ks = p.km1 := by
  rw [ks_def]; exact mul_div_cancel₀ _ p.hk1.ne'

/-- Limiting rate `v_∞ = k₂ e₀`. -/
def vInfty : ℝ := p.k2 * p.e0
theorem vInfty_def : p.vInfty = p.k2 * p.e0 := rfl
@[simp] theorem vInfty_pos : 0 < p.vInfty := mul_pos p.hk2 p.he0

/-- Briggs--Haldane parameter `ε_{BH} = e₀ / s₀`. -/
def epsBH : ℝ := p.e0 / p.s0
theorem epsBH_def : p.epsBH = p.e0 / p.s0 := rfl
@[simp] theorem epsBH_pos : 0 < p.epsBH := div_pos p.he0 p.hs0

/-- Reich--Selkov parameter `ε_{RS} = k₁ e₀ / (k_{-1} + k₂) = e₀ / K_M`. -/
def epsRS : ℝ := p.e0 / p.km
theorem epsRS_def : p.epsRS = p.e0 / p.km := rfl
@[simp] theorem epsRS_pos : 0 < p.epsRS := div_pos p.he0 p.km_pos

theorem epsRS_eq_rate : p.epsRS = p.k1 * p.e0 / (p.km1 + p.k2) := by
  rw [epsRS_def, km_def, div_div_eq_mul_div, mul_comm p.e0 p.k1]

/-- Segel--Slemrod small parameter `ε_{SSl} = e₀ / (K_M + s₀)`. -/
def epsSSl : ℝ := p.e0 / (p.km + p.s0)
theorem epsSSl_def : p.epsSSl = p.e0 / (p.km + p.s0) := rfl
@[simp] theorem epsSSl_pos : 0 < p.epsSSl := div_pos p.he0 (add_pos p.km_pos p.hs0)

theorem epsSSl_eq_rate : p.epsSSl = p.k1 * p.e0 / (p.km1 + p.k2 + p.k1 * p.s0) := by
  rw [epsSSl_def, km_def]
  field_simp [p.hk1.ne']

theorem epsSSl_lt_epsRS : p.epsSSl < p.epsRS :=
  div_lt_div_of_pos_left p.he0 p.km_pos (lt_add_of_pos_right _ p.hs0)

theorem epsSSl_lt_epsBH : p.epsSSl < p.epsBH :=
  div_lt_div_of_pos_left p.he0 p.hs0 (lt_add_of_pos_left _ p.km_pos)

/-- Local timescale ratio parameter `ε_{MM} = k₁ k₂ e₀ / (k_{-1} + k₂)²`. -/
def epsMM : ℝ := p.k1 * p.k2 * p.e0 / (p.km1 + p.k2) ^ 2
theorem epsMM_def : p.epsMM = p.k1 * p.k2 * p.e0 / (p.km1 + p.k2) ^ 2 := rfl
@[simp] theorem epsMM_pos : 0 < p.epsMM :=
  div_pos (mul_pos (mul_pos p.hk1 p.hk2) p.he0) (sq_pos_of_pos (add_pos p.hkm1 p.hk2))

theorem epsMM_eq_epsRS_mul : p.epsMM = p.epsRS * (p.k2 / (p.km1 + p.k2)) := by
  rw [epsMM_def, epsRS_eq_rate]
  field_simp [(add_pos p.hkm1 p.hk2).ne']

theorem epsMM_lt_epsRS : p.epsMM < p.epsRS := by
  rw [epsMM_eq_epsRS_mul]
  have hlt : p.k2 / (p.km1 + p.k2) < 1 :=
    (div_lt_one (add_pos p.hkm1 p.hk2)).mpr (by linarith [p.hkm1])
  exact mul_lt_of_lt_one_right p.epsRS_pos hlt

/-- Segel--Slemrod fast timescale `t_{SSl} = (k₁ (K_M + s₀))⁻¹`. -/
def tSSl : ℝ := (p.k1 * (p.km + p.s0))⁻¹
theorem tSSl_def : p.tSSl = (p.k1 * (p.km + p.s0))⁻¹ := rfl
@[simp] theorem tSSl_pos : 0 < p.tSSl :=
  inv_pos.mpr (mul_pos p.hk1 (add_pos p.km_pos p.hs0))

theorem tSSl_eq_rate : p.tSSl = (p.km1 + p.k2 + p.k1 * p.s0)⁻¹ := by
  rw [tSSl_def, mul_add, p.k1_mul_km]

/-- Upper concentration bound `\widetilde c = e₀ s₀ / (K_M + s₀) = ε_{SSl} s₀`. -/
def cTilde : ℝ := p.e0 * p.s0 / (p.km + p.s0)
theorem cTilde_def : p.cTilde = p.e0 * p.s0 / (p.km + p.s0) := rfl
@[simp] theorem cTilde_pos : 0 < p.cTilde :=
  div_pos (mul_pos p.he0 p.hs0) (add_pos p.km_pos p.hs0)

theorem cTilde_eq_epsSSl_mul : p.cTilde = p.epsSSl * p.s0 := by
  rw [cTilde_def, epsSSl_def, div_mul_eq_mul_div]

theorem cTilde_lt_e0 : p.cTilde < p.e0 := by
  rw [cTilde_eq_epsSSl_mul]
  have hlt : p.s0 / (p.km + p.s0) < 1 :=
    (div_lt_one (add_pos p.km_pos p.hs0)).mpr (by linarith [p.km_pos])
  calc p.epsSSl * p.s0 = p.e0 * (p.s0 / (p.km + p.s0)) := by rw [epsSSl_def]; ring
    _ < p.e0 * 1 := mul_lt_mul_of_pos_left hlt p.he0
    _ = p.e0 := mul_one p.e0

/-- Auxiliary ratio `C(q) = q⁻¹ (k_{-1} + k₂ + q k₁ s₀)² / (k₂ (k_{-1} + k₂))`. -/
def cRatio (q : ℝ) : ℝ :=
  q⁻¹ * (p.km1 + p.k2 + q * p.k1 * p.s0) ^ 2 / (p.k2 * (p.km1 + p.k2))
theorem cRatio_def (q : ℝ) :
    p.cRatio q = q⁻¹ * (p.km1 + p.k2 + q * p.k1 * p.s0) ^ 2 / (p.k2 * (p.km1 + p.k2)) := rfl

/-- Reference constant `C^* = C(1) = k₁ (K_M + s₀)² / (k₂ K_M)`. -/
def cStar : ℝ := p.k1 * (p.km + p.s0) ^ 2 / (p.k2 * p.km)
theorem cStar_def : p.cStar = p.k1 * (p.km + p.s0) ^ 2 / (p.k2 * p.km) := rfl

theorem cStar_eq_cRatio_one : p.cStar = p.cRatio 1 := by
  rw [cStar_def, cRatio_def, km_def]
  field_simp [p.hk1.ne', p.hk2.ne', (add_pos p.hkm1 p.hk2).ne']

theorem one_lt_cStar : 1 < p.cStar := by
  rw [cStar_def, one_lt_div (mul_pos p.hk2 p.km_pos)]
  have h1 : p.k2 < p.k1 * p.km := by rw [p.k1_mul_km]; linarith [p.hkm1]
  have h2 : p.km ^ 2 < (p.km + p.s0) ^ 2 := by nlinarith [p.km_pos, p.hs0]
  have h3 : p.k1 * p.km * p.km < p.k1 * (p.km + p.s0) ^ 2 := by
    calc p.k1 * p.km * p.km = p.k1 * p.km ^ 2 := by ring
      _ < p.k1 * (p.km + p.s0) ^ 2 := mul_lt_mul_of_pos_left h2 p.hk1
  nlinarith [p.km_pos]

theorem cStar_pos : 0 < p.cStar := zero_lt_one.trans p.one_lt_cStar

theorem one_div_lt_cRatio {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 / q < p.cRatio q ∧ p.cRatio q < p.cStar / q := by
  have hkm2 : 0 < p.km1 + p.k2 := add_pos p.hkm1 p.hk2
  have hden : 0 < p.k2 * (p.km1 + p.k2) := mul_pos p.hk2 hkm2
  have hleft : p.k2 * (p.km1 + p.k2) < (p.km1 + p.k2 + q * p.k1 * p.s0) ^ 2 := by
    have hqks : 0 < q * p.k1 * p.s0 := mul_pos (mul_pos hq0 p.hk1) p.hs0
    nlinarith [p.hkm1, p.hk2]
  have hright : (p.km1 + p.k2 + q * p.k1 * p.s0) ^ 2 < (p.km1 + p.k2 + p.k1 * p.s0) ^ 2 := by
    have h1 : q * p.k1 * p.s0 < p.k1 * p.s0 := by
      calc q * p.k1 * p.s0 = q * (p.k1 * p.s0) := by ring
        _ < 1 * (p.k1 * p.s0) := mul_lt_mul_of_pos_right hq1 (mul_pos p.hk1 p.hs0)
        _ = p.k1 * p.s0 := one_mul _
    nlinarith [p.hkm1, p.hk2, mul_pos (mul_pos hq0 p.hk1) p.hs0]
  refine ⟨?_, ?_⟩
  · rw [one_div, cRatio_def, lt_div_iff₀ hden]
    exact mul_lt_mul_of_pos_left hleft (inv_pos.mpr hq0)
  · rw [cStar_eq_cRatio_one, cRatio_def, cRatio_def, inv_one, one_mul, one_mul]
    rw [div_div, div_lt_div_iff₀ hden (mul_pos hden hq0)]
    calc q⁻¹ * (p.km1 + p.k2 + q * p.k1 * p.s0) ^ 2 * (p.k2 * (p.km1 + p.k2) * q)
        = (p.km1 + p.k2 + q * p.k1 * p.s0) ^ 2 * (p.k2 * (p.km1 + p.k2)) := by
            field_simp [hq0.ne']
      _ < (p.km1 + p.k2 + p.k1 * p.s0) ^ 2 * (p.k2 * (p.km1 + p.k2)) :=
            mul_lt_mul_of_pos_right hright hden

/-- QSS manifold `g(s) = e₀ s / (K_M + s)`. -/
def qssManifold (s : ℝ) : ℝ := p.e0 * s / (p.km + s)
theorem qssManifold_def (s : ℝ) : p.qssManifold s = p.e0 * s / (p.km + s) := rfl

theorem qssManifold_eq_rate (s : ℝ) :
    p.qssManifold s = p.k1 * p.e0 * s / (p.km1 + p.k2 + p.k1 * s) := by
  rw [qssManifold_def, km_def]
  field_simp [p.hk1.ne']

@[simp] theorem qssManifold_zero : p.qssManifold 0 = 0 := by simp [qssManifold_def]
theorem qssManifold_s0 : p.qssManifold p.s0 = p.cTilde := rfl

theorem qssManifold_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ p.qssManifold s :=
  div_nonneg (mul_nonneg p.he0.le hs) (by linarith [p.km_pos])

theorem qssManifold_pos {s : ℝ} (hs : 0 < s) : 0 < p.qssManifold s :=
  div_pos (mul_pos p.he0 hs) (add_pos p.km_pos hs)

theorem qssManifold_lt_e0 {s : ℝ} (hs : 0 ≤ s) : p.qssManifold s < p.e0 := by
  rw [qssManifold_def, div_lt_iff₀ (by linarith [p.km_pos])]
  nlinarith [p.he0, p.km_pos]

theorem hasDerivAt_qssManifold {s : ℝ} (hs : -p.km < s) :
    HasDerivAt p.qssManifold (p.km * p.e0 / (p.km + s) ^ 2) s := by
  have hden : p.km + s ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x ↦ p.e0 * x) p.e0 s :=
    ((hasDerivAt_id' s).const_mul p.e0).congr_deriv (mul_one p.e0)
  have h2 : HasDerivAt (fun x ↦ p.km + x) 1 s := (hasDerivAt_id' s).const_add p.km
  refine (h1.div h2 hden).congr_deriv ?_
  ring

theorem strictMonoOn_qssManifold : StrictMonoOn p.qssManifold (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact fun s hs ↦ (p.hasDerivAt_qssManifold
      (by linarith [p.km_pos, show 0 ≤ s from hs])).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs0 : 0 < s := hs
    rw [(p.hasDerivAt_qssManifold (by linarith [p.km_pos])).deriv]
    exact div_pos (mul_pos p.km_pos p.he0) (sq_pos_of_pos (by linarith [p.km_pos]))

/-- Derivative `g'(s) = K_M e₀ / (K_M + s)²` bound on `[0, s₀]`. -/
theorem deriv_qssManifold_le {s : ℝ} (hs : 0 ≤ s) :
    p.km * p.e0 / (p.km + s) ^ 2 ≤ p.e0 / p.km := by
  have hden : 0 < (p.km + s) ^ 2 := sq_pos_of_pos (by linarith [p.km_pos])
  rw [div_le_div_iff₀ hden p.km_pos]
  have hsq : p.km ^ 2 ≤ (p.km + s) ^ 2 := by nlinarith [p.km_pos]
  nlinarith [p.he0]

/-- Isocline family `g_δ(s) = k₁ e₀ s / ((1 - δ) k₂ + k_{-1} + k₁ s)`. -/
def isocline (delta s : ℝ) : ℝ :=
  p.k1 * p.e0 * s / ((1 - delta) * p.k2 + p.km1 + p.k1 * s)
theorem isocline_def (delta s : ℝ) :
    p.isocline delta s = p.k1 * p.e0 * s / ((1 - delta) * p.k2 + p.km1 + p.k1 * s) := rfl

@[simp] theorem isocline_zero (s : ℝ) : p.isocline 0 s = p.qssManifold s := by
  rw [isocline_def, qssManifold_eq_rate]; ring_nf

@[simp] theorem isocline_zero_arg (delta : ℝ) : p.isocline delta 0 = 0 := by
  simp [isocline_def]

theorem isocline_one (s : ℝ) : p.isocline 1 s = p.e0 * s / (p.ks + s) := by
  rw [isocline_def, ks_def]
  have heq : (1 - 1 : ℝ) * p.k2 + p.km1 + p.k1 * s = p.km1 + p.k1 * s := by ring
  rw [heq]
  field_simp [p.hk1.ne']

theorem isocline_denom_pos {delta s : ℝ} (hdelta : delta ≤ 1) (hs : 0 ≤ s) :
    0 < (1 - delta) * p.k2 + p.km1 + p.k1 * s := by
  have h1 : 0 ≤ (1 - delta) * p.k2 := mul_nonneg (sub_nonneg.mpr hdelta) p.hk2.le
  have h2 : 0 ≤ p.k1 * s := mul_nonneg p.hk1.le hs
  linarith [p.hkm1]

theorem isocline_mono_delta {d1 d2 s : ℝ} (hd12 : d1 ≤ d2) (hd2 : d2 ≤ 1) (hs : 0 ≤ s) :
    p.isocline d1 s ≤ p.isocline d2 s := by
  rw [isocline_def, isocline_def]
  have hden2 : 0 < (1 - d2) * p.k2 + p.km1 + p.k1 * s := p.isocline_denom_pos hd2 hs
  refine div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg p.hk1.le p.he0.le) hs) hden2 ?_
  nlinarith [p.hk2]

theorem isocline_lt_e0 {delta s : ℝ} (hdelta : delta ≤ 1) (hs : 0 ≤ s) :
    p.isocline delta s < p.e0 := by
  rw [isocline_def, div_lt_iff₀ (p.isocline_denom_pos hdelta hs)]
  have h1 : 0 ≤ (1 - delta) * p.k2 := mul_nonneg (sub_nonneg.mpr hdelta) p.hk2.le
  nlinarith [p.he0, p.hkm1]

/-- Critical isocline threshold
`δ^* = k₁ / (2 k₂) * (K_M + e₀) * (1 - √(1 - 4 k₂ e₀ / (k₁ (K_M + e₀)²)))`. -/
def deltaStar : ℝ :=
  p.k1 / (2 * p.k2) * (p.km + p.e0) *
    (1 - Real.sqrt (1 - 4 * p.k2 * p.e0 / (p.k1 * (p.km + p.e0) ^ 2)))
theorem deltaStar_def :
    p.deltaStar = p.k1 / (2 * p.k2) * (p.km + p.e0) *
      (1 - Real.sqrt (1 - 4 * p.k2 * p.e0 / (p.k1 * (p.km + p.e0) ^ 2))) := rfl

private theorem deltaStar_radicand_bounds :
    (p.km - p.e0) ^ 2 / (p.km + p.e0) ^ 2 <
      1 - 4 * p.k2 * p.e0 / (p.k1 * (p.km + p.e0) ^ 2) ∧
    1 - 4 * p.k2 * p.e0 / (p.k1 * (p.km + p.e0) ^ 2) < 1 := by
  have hkme : 0 < p.km + p.e0 := add_pos p.km_pos p.he0
  have hkm2 : p.k2 / p.k1 < p.km := by rw [km_def, add_div]; linarith [div_pos p.hkm1 p.hk1]
  have h4 : 4 * p.k2 * p.e0 / (p.k1 * (p.km + p.e0) ^ 2) <
      4 * p.km * p.e0 / (p.km + p.e0) ^ 2 := by
    have heq : 4 * p.k2 * p.e0 / (p.k1 * (p.km + p.e0) ^ 2) =
        4 * (p.k2 / p.k1) * p.e0 / (p.km + p.e0) ^ 2 := by
      field_simp [p.hk1.ne', hkme.ne']
    rw [heq]
    exact div_lt_div_of_pos_right (by nlinarith [p.he0, hkm2]) (sq_pos_of_pos hkme)
  refine ⟨?_, ?_⟩
  · have hid : (p.km - p.e0) ^ 2 / (p.km + p.e0) ^ 2 = 1 - 4 * p.km * p.e0 / (p.km + p.e0) ^ 2 := by
      field_simp [hkme.ne']; ring
    linarith
  · have hpos : 0 < 4 * p.k2 * p.e0 / (p.k1 * (p.km + p.e0) ^ 2) :=
      div_pos (mul_pos (mul_pos (by norm_num) p.hk2) p.he0) (mul_pos p.hk1 (sq_pos_of_pos hkme))
    linarith

theorem deltaStar_radicand_pos :
    0 < 1 - 4 * p.k2 * p.e0 / (p.k1 * (p.km + p.e0) ^ 2) :=
  lt_of_le_of_lt (div_nonneg (sq_nonneg _) (sq_nonneg _)) p.deltaStar_radicand_bounds.1

theorem deltaStar_pos : 0 < p.deltaStar := by
  rw [deltaStar_def]
  have h1 : Real.sqrt (1 - 4 * p.k2 * p.e0 / (p.k1 * (p.km + p.e0) ^ 2)) < 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt p.deltaStar_radicand_pos.le p.deltaStar_radicand_bounds.2
  have hpre : 0 < p.k1 / (2 * p.k2) * (p.km + p.e0) :=
    mul_pos (div_pos p.hk1 (by linarith [p.hk2])) (add_pos p.km_pos p.he0)
  exact mul_pos hpre (sub_pos.mpr h1)

/-- Quadratic equation satisfied by `δ^*`:
`k₂ / k₁ * (δ^*)² - (K_M + e₀) * δ^* + e₀ = 0`. -/
theorem deltaStar_quad_eq :
    (p.k2 / p.k1) * p.deltaStar ^ 2 - (p.km + p.e0) * p.deltaStar + p.e0 = 0 := by
  set r : ℝ := 1 - 4 * p.k2 * p.e0 / (p.k1 * (p.km + p.e0) ^ 2)
  have hr : 0 < r := p.deltaStar_radicand_pos
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  rw [deltaStar_def]
  change (p.k2 / p.k1) * (p.k1 / (2 * p.k2) * (p.km + p.e0) * (1 - Real.sqrt r)) ^ 2 -
    (p.km + p.e0) * (p.k1 / (2 * p.k2) * (p.km + p.e0) * (1 - Real.sqrt r)) + p.e0 = 0
  have hkme : p.km + p.e0 ≠ 0 := (add_pos p.km_pos p.he0).ne'
  have heq : (p.k2 / p.k1) * (p.k1 / (2 * p.k2) * (p.km + p.e0) * (1 - Real.sqrt r)) ^ 2 -
      (p.km + p.e0) * (p.k1 / (2 * p.k2) * (p.km + p.e0) * (1 - Real.sqrt r)) + p.e0 =
      p.k1 * (p.km + p.e0) ^ 2 / (4 * p.k2) * (Real.sqrt r ^ 2 - r) := by
    dsimp only [r]
    field_simp [p.hk1.ne', p.hk2.ne', hkme]
    ring
  rw [heq, hsq, sub_self, mul_zero]

theorem deltaStar_lt_one : p.deltaStar < 1 := by
  set a : ℝ := p.k2 / p.k1
  set b : ℝ := p.km + p.e0
  set r : ℝ := 1 - 4 * p.k2 * p.e0 / (p.k1 * (p.km + p.e0) ^ 2)
  have ha : 0 < a := div_pos p.hk2 p.hk1
  have hb : 0 < b := add_pos p.km_pos p.he0
  have hr : 0 < r := p.deltaStar_radicand_pos
  have hdelta_eq : p.deltaStar = (b - b * Real.sqrt r) / (2 * a) := by
    rw [deltaStar_def]
    change p.k1 / (2 * p.k2) * b * (1 - Real.sqrt r) = (b - b * Real.sqrt r) / (2 * a)
    dsimp only [a]
    field_simp [p.hk1.ne', p.hk2.ne']
  rw [hdelta_eq, div_lt_one (by linarith)]
  have hgoal : b - 2 * a < b * Real.sqrt r := by
    by_cases hle : b - 2 * a ≤ 0
    · exact lt_of_le_of_lt hle (mul_pos hb (Real.sqrt_pos.mpr hr))
    · have hpos : 0 < b - 2 * a := lt_of_not_ge hle
      have hsq_lt : (b - 2 * a) ^ 2 < (b * Real.sqrt r) ^ 2 := by
        have hkme : p.km + p.e0 ≠ 0 := hb.ne'
        have hid1 : (b * Real.sqrt r) ^ 2 = b ^ 2 - 4 * a * p.e0 := by
          rw [mul_pow, Real.sq_sqrt hr.le]
          dsimp only [a, b, r]
          field_simp [p.hk1.ne', hkme]
        have hid2 : (b ^ 2 - 4 * a * p.e0) - (b - 2 * a) ^ 2 = 4 * a * p.ks := by
          have hk : b - a - p.e0 = p.ks := by
            dsimp only [a, b]
            rw [← p.ks_add_vanSlyke, vanSlyke_def]
            ring
          rw [show (b ^ 2 - 4 * a * p.e0) - (b - 2 * a) ^ 2 = 4 * a * (b - a - p.e0) by ring, hk]
        linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) ha) p.ks_pos]
      have hsqrt_lt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      rwa [Real.sqrt_sq hpos.le, Real.sqrt_sq (mul_pos hb (Real.sqrt_pos.mpr hr)).le] at hsqrt_lt
  linarith

theorem deltaStar_quadratic_nonpos {delta : ℝ} (hd1 : p.deltaStar ≤ delta) (hd2 : delta ≤ 1) :
    (p.k2 / p.k1) * delta ^ 2 - (p.km + p.e0) * delta + p.e0 ≤ 0 := by
  set a : ℝ := p.k2 / p.k1
  have hP1 : a * 1 ^ 2 - (p.km + p.e0) * 1 + p.e0 < 0 := by
    have hk : p.k2 / p.k1 - p.km = -p.ks := by
      rw [← p.ks_add_vanSlyke, vanSlyke_def]; ring
    dsimp only [a]; linarith [p.ks_pos]
  have hPd : a * p.deltaStar ^ 2 - (p.km + p.e0) * p.deltaStar + p.e0 = 0 := p.deltaStar_quad_eq
  have ha : 0 < a := div_pos p.hk2 p.hk1
  by_cases h1 : delta = 1
  · subst h1; exact hP1.le
  · have hlt : delta < 1 := lt_of_le_of_ne hd2 h1
    have ht1 : 0 ≤ delta - p.deltaStar := sub_nonneg.mpr hd1
    have ht2 : 0 < 1 - p.deltaStar := sub_pos.mpr p.deltaStar_lt_one
    set t : ℝ := (delta - p.deltaStar) / (1 - p.deltaStar)
    have ht0 : 0 ≤ t := div_nonneg ht1 ht2.le
    have htle : t ≤ 1 := (div_le_one ht2).mpr (by linarith)
    have hdelta_eq : delta = (1 - t) * p.deltaStar + t * 1 := by
      dsimp only [t]; field_simp [ht2.ne']; ring
    have hconvex : a * delta ^ 2 - (p.km + p.e0) * delta + p.e0 =
        (1 - t) * (a * p.deltaStar ^ 2 - (p.km + p.e0) * p.deltaStar + p.e0) +
        t * (a * 1 ^ 2 - (p.km + p.e0) * 1 + p.e0) - a * t * (1 - t) * (1 - p.deltaStar) ^ 2 := by
      rw [hdelta_eq]; ring
    rw [hconvex, hPd, mul_zero, zero_add]
    have hterm1 : t * (a * 1 ^ 2 - (p.km + p.e0) * 1 + p.e0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht0 hP1.le
    have hterm2 : 0 ≤ a * t * (1 - t) * (1 - p.deltaStar) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg ha.le ht0) (sub_nonneg.mpr htle)) (sq_nonneg _)
    linarith

/-- Linear-inequality error parameter `ε_L = ε_{RS} (K_M + s₀)(K_S + s₀) / K_M²`. -/
def epsL : ℝ := p.epsRS * ((p.km + p.s0) * (p.ks + p.s0) / p.km ^ 2)
theorem epsL_def : p.epsL = p.epsRS * ((p.km + p.s0) * (p.ks + p.s0) / p.km ^ 2) := rfl
@[simp] theorem epsL_pos : 0 < p.epsL :=
  mul_pos p.epsRS_pos
    (div_pos (mul_pos (add_pos p.km_pos p.hs0) (add_pos p.ks_pos p.hs0)) (sq_pos_of_pos p.km_pos))

theorem epsL_eq_rate :
    p.epsL = p.k1 * p.e0 / (p.km1 + p.k2) *
      ((p.km1 + p.k2 + p.k1 * p.s0) * (p.km1 + p.k1 * p.s0) / (p.km1 + p.k2) ^ 2) := by
  rw [epsL_def, epsRS_eq_rate, km_def, ks_def]
  field_simp [p.hk1.ne']

/-- Lambert-W error parameter `ε_W = exp(s₀ / K_M - 1) · δ^* / (1 - δ^*)`. -/
def epsW : ℝ := Real.exp (p.s0 / p.km - 1) * (p.deltaStar / (1 - p.deltaStar))
theorem epsW_def :
    p.epsW = Real.exp (p.s0 / p.km - 1) * (p.deltaStar / (1 - p.deltaStar)) := rfl
@[simp] theorem epsW_pos : 0 < p.epsW :=
  mul_pos (Real.exp_pos _) (div_pos p.deltaStar_pos (sub_pos.mpr p.deltaStar_lt_one))

/-- Conjectured optimal error parameter `ε_{opt} = ((K_S + s₀)/(K_M + s₀)) ε_{SSl}`. -/
def epsOpt : ℝ := (p.ks + p.s0) / (p.km + p.s0) * p.epsSSl
theorem epsOpt_def : p.epsOpt = (p.ks + p.s0) / (p.km + p.s0) * p.epsSSl := rfl
@[simp] theorem epsOpt_pos : 0 < p.epsOpt :=
  mul_pos (div_pos (add_pos p.ks_pos p.hs0) (add_pos p.km_pos p.hs0)) p.epsSSl_pos

theorem epsOpt_lt_epsSSl : p.epsOpt < p.epsSSl := by
  rw [epsOpt_def]
  have hlt : (p.ks + p.s0) / (p.km + p.s0) < 1 :=
    (div_lt_one (add_pos p.km_pos p.hs0)).mpr (by linarith [p.ks_lt_km])
  exact mul_lt_of_lt_one_left p.epsSSl_pos hlt

/-- Specificity constant `Θ = k₂ / K_M ≤ k₁`. -/
def specificity : ℝ := p.k2 / p.km
theorem specificity_def : p.specificity = p.k2 / p.km := rfl

theorem specificity_lt_k1 : p.specificity < p.k1 := by
  rw [specificity_def, km_def, div_div_eq_mul_div, div_lt_iff₀ (add_pos p.hkm1 p.hk2)]
  nlinarith [p.hk1, p.hkm1]

/-- Normalized specificity constant `\bar{Θ} = Θ / k₁`. -/
def normSpecificity : ℝ := p.specificity / p.k1
theorem normSpecificity_def : p.normSpecificity = p.specificity / p.k1 := rfl

/-- Dimensionless factor `η = (K_S + s₀) / (K_M + s₀)`. -/
def etaFactor : ℝ := (p.ks + p.s0) / (p.km + p.s0)
theorem etaFactor_def : p.etaFactor = (p.ks + p.s0) / (p.km + p.s0) := rfl

theorem etaFactor_eq_normSpecificity :
    p.etaFactor = (1 + p.s0 / p.km - p.normSpecificity) / (1 + p.s0 / p.km) := by
  have hk : p.ks = p.km - p.k2 / p.k1 := by
    rw [← p.ks_add_vanSlyke, vanSlyke_def]; ring
  have hden : 1 + p.s0 / p.km = (p.km + p.s0) / p.km := by
    field_simp [p.km_pos.ne']
  rw [etaFactor_def, normSpecificity_def, specificity_def, hk, hden]
  field_simp [p.km_pos.ne', p.hk1.ne', (add_pos p.km_pos p.hs0).ne']
  ring

end Constants

/-! ### 2. Michaelis--Menten Vector Field, Mass-Action Embedding, and ODE Solutions -/

section Solutions

variable (p : Kinetics)

/-- Right-hand side of the substrate ODE `\dot s = -k₁ e₀ s + (k₁ s + k_{-1}) c`. -/
def mmDriftS (s c : ℝ) : ℝ := -p.k1 * p.e0 * s + (p.k1 * s + p.km1) * c
theorem mmDriftS_def (s c : ℝ) : p.mmDriftS s c = -p.k1 * p.e0 * s + (p.k1 * s + p.km1) * c := rfl

/-- Right-hand side of the complex ODE `\dot c = k₁ e₀ s - (k₁ s + k_{-1} + k₂) c`. -/
def mmDriftC (s c : ℝ) : ℝ := p.k1 * p.e0 * s - (p.k1 * s + p.km1 + p.k2) * c
theorem mmDriftC_def (s c : ℝ) :
    p.mmDriftC s c = p.k1 * p.e0 * s - (p.k1 * s + p.km1 + p.k2) * c := rfl

/-- Planar vector field `(s, c) ↦ (\dot s, \dot c)` of the irreversible Michaelis--Menten ODE. -/
def mmVecField (x : ℝ × ℝ) : ℝ × ℝ := (p.mmDriftS x.1 x.2, p.mmDriftC x.1 x.2)
theorem mmVecField_def (x : ℝ × ℝ) :
    p.mmVecField x = (p.mmDriftS x.1 x.2, p.mmDriftC x.1 x.2) := rfl

theorem mmDriftC_eq_qssManifold {s : ℝ} (hs : -p.km < s) (c : ℝ) :
    p.mmDriftC s c = -(p.km1 + p.k2 + p.k1 * s) * (c - p.qssManifold s) := by
  rw [mmDriftC_def, qssManifold_eq_rate]
  have hden : p.km1 + p.k2 + p.k1 * s ≠ 0 := by
    have : 0 < p.km1 + p.k2 + p.k1 * s := by
      have hk := p.k1_mul_km
      nlinarith [p.hk1]
    exact this.ne'
  field_simp [hden]
  ring

/-- Right-hand side of the reduced Michaelis--Menten equation
`\dot z = -v_∞ z / (K_M + z) = -k₁ k₂ e₀ z / (k_{-1} + k₂ + k₁ z)`. -/
def reducedDrift (z : ℝ) : ℝ := -p.vInfty * z / (p.km + z)
theorem reducedDrift_def (z : ℝ) : p.reducedDrift z = -p.vInfty * z / (p.km + z) := rfl

theorem reducedDrift_eq_rate (z : ℝ) :
    p.reducedDrift z = -(p.k1 * p.k2 * p.e0 * z) / (p.km1 + p.k2 + p.k1 * z) := by
  rw [reducedDrift_def, vInfty_def, km_def]
  field_simp [p.hk1.ne']

theorem mmDriftS_qssManifold {s : ℝ} (hs : -p.km < s) :
    p.mmDriftS s (p.qssManifold s) = p.reducedDrift s := by
  rw [mmDriftS_def, qssManifold_def, reducedDrift_def, vInfty_def]
  have hden : p.km + s ≠ 0 := by linarith
  have hk := p.k1_mul_km
  field_simp [hden]
  have hid : p.e0 * s * (-(p.k1 * (p.km + s)) + (p.k1 * s + p.km1)) = -(p.e0 * s * p.k2) := by
    linear_combination -p.e0 * s * hk
  linarith

theorem mmDriftS_eq_isocline {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    p.mmDriftS s c = (p.km1 + p.k1 * s) * (c - p.isocline 1 s) := by
  rw [mmDriftS_def, isocline_def]
  have heq : (1 - 1 : ℝ) * p.k2 + p.km1 + p.k1 * s = p.km1 + p.k1 * s := by ring
  have hden : (p.km1 + p.k1 * s) ≠ 0 :=
    (add_pos_of_pos_of_nonneg p.hkm1 (mul_nonneg p.hk1.le hs)).ne'
  rw [heq]
  field_simp [hden]
  ring

theorem mmDriftS_add_mmDriftC (s c : ℝ) : p.mmDriftS s c + p.mmDriftC s c = -p.k2 * c := by
  rw [mmDriftS_def, mmDriftC_def]; ring

/-- Mass-action network embedding of the irreversible Michaelis--Menten system via
`ODE.michaelisMentenNetwork` with `km₂ = 0`. -/
def irrevNetwork : ODE.MassActionNetwork (Fin 4) (Fin 3) (Fin 4) ℝ :=
  ODE.michaelisMentenNetwork p.k1 p.km1 p.k2 0
theorem irrevNetwork_def :
    p.irrevNetwork = ODE.michaelisMentenNetwork p.k1 p.km1 p.k2 0 := rfl

theorem irrevNetwork_hasNonnegRates : p.irrevNetwork.HasNonnegRates := fun j ↦ by
  fin_cases j
  · exact p.hk1.le
  · exact p.hkm1.le
  · exact p.hk2.le
  · exact le_rfl

/-- Predicate expressing that `(s, c)` is a global forward solution of the irreversible
Michaelis--Menten ODE on `[0, ∞)` with initial value `(s₀, 0)` and
nonnegative concentrations `(s(t) ≥ 0, c(t) ≥ 0)`. -/
def IsMMSolution (s c : ℝ → ℝ) : Prop :=
  s 0 = p.s0 ∧ c 0 = 0 ∧
  ∀ t ∈ Ici (0 : ℝ),
    0 ≤ s t ∧ 0 ≤ c t ∧
    HasDerivWithinAt s (p.mmDriftS (s t) (c t)) (Ici 0) t ∧
    HasDerivWithinAt c (p.mmDriftC (s t) (c t)) (Ici 0) t

theorem isMMSolution_def (s c : ℝ → ℝ) :
    p.IsMMSolution s c =
      (s 0 = p.s0 ∧ c 0 = 0 ∧
      ∀ t ∈ Ici (0 : ℝ),
        0 ≤ s t ∧ 0 ≤ c t ∧
        HasDerivWithinAt s (p.mmDriftS (s t) (c t)) (Ici 0) t ∧
        HasDerivWithinAt c (p.mmDriftC (s t) (c t)) (Ici 0) t) := rfl

section IsMMSolutionAPI

variable {p : Kinetics}

theorem IsMMSolution.s_zero {s c : ℝ → ℝ} (h : p.IsMMSolution s c) : s 0 = p.s0 := h.1
theorem IsMMSolution.c_zero {s c : ℝ → ℝ} (h : p.IsMMSolution s c) : c 0 = 0 := h.2.1
theorem IsMMSolution.s_nonneg {s c : ℝ → ℝ} (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ s t := (h.2.2 t ht).1
theorem IsMMSolution.c_nonneg {s c : ℝ → ℝ} (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ c t := (h.2.2 t ht).2.1
theorem IsMMSolution.hasDerivWithinAt_s {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt s (p.mmDriftS (s t) (c t)) (Ici 0) t :=
  (h.2.2 t ht).2.2.1
theorem IsMMSolution.hasDerivWithinAt_c {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt c (p.mmDriftC (s t) (c t)) (Ici 0) t :=
  (h.2.2 t ht).2.2.2

theorem IsMMSolution.hasDerivAt_s {s c : ℝ → ℝ} (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 < t) :
    HasDerivAt s (p.mmDriftS (s t) (c t)) t :=
  (h.hasDerivWithinAt_s ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsMMSolution.hasDerivAt_c {s c : ℝ → ℝ} (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 < t) :
    HasDerivAt c (p.mmDriftC (s t) (c t)) t :=
  (h.hasDerivWithinAt_c ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsMMSolution.continuousOn_s {s c : ℝ → ℝ} (h : p.IsMMSolution s c) :
    ContinuousOn s (Ici 0) :=
  fun _ ht ↦ (h.hasDerivWithinAt_s ht).continuousWithinAt

theorem IsMMSolution.continuousOn_c {s c : ℝ → ℝ} (h : p.IsMMSolution s c) :
    ContinuousOn c (Ici 0) :=
  fun _ ht ↦ (h.hasDerivWithinAt_c ht).continuousWithinAt

theorem IsMMSolution.hasDerivWithinAt_sum {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ s r + c r) (-p.k2 * c t) (Ici 0) t :=
  ((h.hasDerivWithinAt_s ht).add (h.hasDerivWithinAt_c ht)).congr_deriv
    (p.mmDriftS_add_mmDriftC (s t) (c t))

theorem IsMMSolution.s_add_c_le_s0 {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {t : ℝ} (ht : 0 ≤ t) : s t + c t ≤ p.s0 := by
  have hanti : AntitoneOn (fun r ↦ s r + c r) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (h.continuousOn_s.add h.continuousOn_c) (f' := fun r ↦ -p.k2 * c r) ?_ ?_
    · intro r hr
      rw [interior_Ici] at hr
      exact ((h.hasDerivWithinAt_sum hr.le).hasDerivAt (Ici_mem_nhds hr)).hasDerivWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.hk2.le) (h.c_nonneg hr.le)
  have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simpa only [h.s_zero, h.c_zero, add_zero] using hle

theorem IsMMSolution.s_le_s0 {s c : ℝ → ℝ} (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    s t ≤ p.s0 := by
  linarith [h.s_add_c_le_s0 ht, h.c_nonneg ht]

theorem IsMMSolution.c_le_e0 {s c : ℝ → ℝ} (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    c t ≤ p.e0 := by
  have hbd : ∀ r ∈ Ici (0 : ℝ), p.e0 < c r → p.mmDriftC (s r) (c r) ≤ 0 := by
    intro r hr hcr
    rw [p.mmDriftC_def]
    have hs : 0 ≤ s r := h.s_nonneg hr
    have hid : p.k1 * p.e0 * s r - (p.k1 * s r + p.km1 + p.k2) * c r =
        p.k1 * s r * (p.e0 - c r) - (p.km1 + p.k2) * c r := by ring
    rw [hid]
    have h1 : p.k1 * s r * (p.e0 - c r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.hk1.le hs) (sub_nonpos.mpr hcr.le)
    have h2 : 0 ≤ (p.km1 + p.k2) * c r :=
      mul_nonneg (add_pos p.hkm1 p.hk2).le (lt_trans p.he0 hcr).le
    linarith
  exact ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici h.continuousOn_c
    (fun r hr ↦ (h.hasDerivWithinAt_c hr).mono (Ici_subset_Ici.mpr hr))
    (by rw [h.c_zero]; exact p.he0.le) hbd t ht

theorem IsMMSolution.c_lt_e0 {s c : ℝ → ℝ} (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    c t < p.e0 := by
  refine ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici (fun r hr ↦ h.hasDerivWithinAt_c hr)
    (by rw [h.c_zero]; exact p.he0) ?_ t ht
  intro r hr hcr
  rw [p.mmDriftC_def]
  have hs : 0 ≤ s r := h.s_nonneg hr
  have h1 : p.k1 * p.e0 * s r ≤ p.k1 * c r * s r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcr p.hk1.le) hs
  have h2 : 0 < (p.km1 + p.k2) * c r := mul_pos (add_pos p.hkm1 p.hk2) (lt_of_lt_of_le p.he0 hcr)
  linarith

theorem IsMMSolution.c_le_cTilde {s c : ℝ → ℝ} (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    c t ≤ p.cTilde := by
  refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici h.continuousOn_c
    (fun r hr ↦ (h.hasDerivWithinAt_c hr).mono (Ici_subset_Ici.mpr hr))
    (by rw [h.c_zero]; exact p.cTilde_pos.le) ?_ t ht
  intro r hr hcr
  have hs0 : 0 ≤ s r := h.s_nonneg hr
  have hs_le : s r ≤ p.s0 := h.s_le_s0 hr
  have hg : p.qssManifold (s r) ≤ p.cTilde := by
    rw [← p.qssManifold_s0]
    exact p.strictMonoOn_qssManifold.monotoneOn hs0 p.hs0.le hs_le
  rw [p.mmDriftC_eq_qssManifold (by linarith [p.km_pos])]
  have hpos : 0 < p.km1 + p.k2 + p.k1 * s r := by linarith [p.hkm1, p.hk2, mul_nonneg p.hk1.le hs0]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (by linarith)

theorem IsMMSolution.s_pos {s c : ℝ → ℝ} (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    0 < s t := by
  by_contra hle
  push Not at hle
  have hs0 : s t = 0 := le_antisymm hle (h.s_nonneg ht)
  have hsub : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
  have hcont : ContinuousOn s (Icc 0 t) := h.continuousOn_s.mono hsub
  have hd : ∀ r ∈ Ioo 0 t, HasDerivAt s (p.mmDriftS (s r) (c r)) r := fun r hr ↦
    h.hasDerivAt_s hr.1
  have hineq : ∀ r ∈ Ioo 0 t, 0 ≤ p.mmDriftS (s r) (c r) + (p.k1 * p.e0) * s r := by
    intro r hr
    rw [p.mmDriftS_def]
    have hc : 0 ≤ c r := h.c_nonneg hr.1.le
    have hs : 0 ≤ s r := h.s_nonneg hr.1.le
    have hprod : 0 ≤ (p.k1 * s r + p.km1) * c r :=
      mul_nonneg (by linarith [mul_nonneg p.hk1.le hs, p.hkm1]) hc
    linarith
  have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg
    (q := fun _ ↦ p.k1 * p.e0) ht hcont continuousOn_const intervalIntegrable_const hd hineq
  have hpos_exp : 0 < p.s0 * Real.exp (-(∫ _ in (0 : ℝ)..t, p.k1 * p.e0)) :=
    mul_pos p.hs0 (Real.exp_pos _)
  rw [h.s_zero, hs0] at hlow
  linarith

theorem IsMMSolution.s_mem_Ioc {s c : ℝ → ℝ} (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    s t ∈ Ioc 0 p.s0 := ⟨h.s_pos ht, h.s_le_s0 ht⟩

end IsMMSolutionAPI

private lemma contDiff_mmVecField : ContDiff ℝ 1 p.mmVecField := by
  have h1 : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ p.mmDriftS x.1 x.2) := by
    dsimp only [mmDriftS]
    fun_prop
  have h2 : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ p.mmDriftC x.1 x.2) := by
    dsimp only [mmDriftC]
    fun_prop
  exact h1.prodMk h2

theorem IsMMSolution.eqOn_of_isMMSolution {p : Kinetics} {s₁ c₁ s₂ c₂ : ℝ → ℝ}
    (h1 : p.IsMMSolution s₁ c₁) (h2 : p.IsMMSolution s₂ c₂) :
    EqOn s₁ s₂ (Ici 0) ∧ EqOn c₁ c₂ (Ici 0) := by
  have heq := ODE.eqOn_Ici_of_contDiffOn_open (E := ℝ × ℝ) isOpen_univ
    p.contDiff_mmVecField.contDiffOn
    (γ₁ := fun t ↦ (s₁ t, c₁ t)) (γ₂ := fun t ↦ (s₂ t, c₂ t))
    (fun t ht ↦ ⟨mem_univ _, (h1.hasDerivWithinAt_s ht).prodMk (h1.hasDerivWithinAt_c ht)⟩)
    (fun t ht ↦ ⟨mem_univ _, (h2.hasDerivWithinAt_s ht).prodMk (h2.hasDerivWithinAt_c ht)⟩)
    (Prod.ext (h1.s_zero.trans h2.s_zero.symm) (h1.c_zero.trans h2.c_zero.symm))
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

theorem IsMMSolution.irrevNetwork_embed_hasDerivAt {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 < t) :
    let e := fun r ↦ p.e0 - c r
    let prod := fun r ↦ p.s0 - s r - c r
    let x : ℝ → Fin 4 → ℝ := fun r ↦ ![e r, s r, c r, prod r]
    HasDerivAt x (p.irrevNetwork.massActionDrift (x t)) t := by
  intro e prod x
  rw [hasDerivAt_pi]
  have hs := h.hasDerivAt_s ht
  have hc := h.hasDerivAt_c ht
  have he : HasDerivAt e (-p.mmDriftC (s t) (c t)) t :=
    ((hasDerivAt_const t p.e0).sub hc).congr_deriv (by ring)
  have hp : HasDerivAt prod (-p.mmDriftS (s t) (c t) - p.mmDriftC (s t) (c t)) t :=
    (((hasDerivAt_const t p.s0).sub hs).sub hc).congr_deriv (by ring)
  have hdrift : p.irrevNetwork.massActionDrift (x t) =
      ![(p.km1 + p.k2) * c t - p.k1 * e t * s t,
        -p.k1 * e t * s t + p.km1 * c t,
        p.k1 * e t * s t - (p.km1 + p.k2) * c t,
        p.k2 * c t] := by
    rw [irrevNetwork_def, ODE.massActionDrift_michaelisMentenNetwork]
    ext i; fin_cases i <;> simp [x, e, prod]
  rw [hdrift]
  intro i
  fin_cases i
  · exact he.congr_deriv (by simp [mmDriftC_def, e]; ring)
  · exact hs.congr_deriv (by simp [mmDriftS_def, e]; ring)
  · exact hc.congr_deriv (by simp [mmDriftC_def, e]; ring)
  · exact hp.congr_deriv (by simp [mmDriftS_def, mmDriftC_def]; ring)

/-- Existence and uniqueness of the global forward Michaelis--Menten solution `(s, c)` starting
at `(s₀, 0)` on `[0, ∞)`. -/
theorem existsUnique_mmSolution :
    ∃ (s c : ℝ → ℝ), p.IsMMSolution s c ∧
      ∀ s' c', p.IsMMSolution s' c' → EqOn s' s (Ici 0) ∧ EqOn c' c (Ici 0) := by
  let K : Set (ℝ × ℝ) := Icc 0 p.s0 ×ˢ Icc 0 p.e0
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have htrap : ∀ (T : ℝ) (γ : ℝ → ℝ × ℝ), 0 < T → γ 0 = (p.s0, 0) →
      (∀ t ∈ Ico 0 T, γ t ∈ univ ∧ HasDerivWithinAt γ (p.mmVecField (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ hT hγ0 hγ
    let s : ℝ → ℝ := fun t ↦ (γ t).1
    let c : ℝ → ℝ := fun t ↦ (γ t).2
    have hcont_γ : ContinuousOn γ (Ico 0 T) :=
      fun t ht ↦ ((hγ t ht).2.continuousWithinAt).mono Ico_subset_Ici_self
    have hcont_s : ContinuousOn s (Ico 0 T) := continuous_fst.comp_continuousOn hcont_γ
    have hcont_c : ContinuousOn c (Ico 0 T) := continuous_snd.comp_continuousOn hcont_γ
    have hs_zero : s 0 = p.s0 := congrArg Prod.fst hγ0
    have hc_zero : c 0 = 0 := congrArg Prod.snd hγ0
    have hK_mem : ∀ t ∈ Ico 0 T, γ t ∈ K := by
      intro t ht
      let x : ℝ → Fin 4 → ℝ := fun r ↦ ![p.e0 - c r, s r, c r, p.s0 - s r - c r]
      have hx_cont : ContinuousOn x (Icc 0 t) := by
        have hsub : Icc 0 t ⊆ Ico 0 T := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
        rw [continuousOn_pi]
        intro i; fin_cases i
        · exact continuousOn_const.sub (hcont_c.mono hsub)
        · exact hcont_s.mono hsub
        · exact hcont_c.mono hsub
        · exact (continuousOn_const.sub (hcont_s.mono hsub)).sub (hcont_c.mono hsub)
      have hx_deriv : ∀ r ∈ Ioo 0 t, HasDerivAt x (p.irrevNetwork.massActionDrift (x r)) r := by
        intro r hr
        have hr_Ico : r ∈ Ico 0 T := ⟨hr.1.le, hr.2.trans ht.2⟩
        have hγr : HasDerivAt γ (p.mmVecField (γ r)) r :=
          ((hγ r hr_Ico).2.mono Ico_subset_Ici_self).hasDerivAt
            (Ico_mem_nhds hr.1 (hr.2.trans ht.2))
        have hrs : HasDerivAt s (p.mmDriftS (s r) (c r)) r :=
          hγr.hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp [mmVecField_def, s, c])
        have hrc : HasDerivAt c (p.mmDriftC (s r) (c r)) r :=
          hγr.hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp [mmVecField_def, s, c])
        have hre : HasDerivAt (fun u ↦ p.e0 - c u) (-p.mmDriftC (s r) (c r)) r :=
          ((hasDerivAt_const r p.e0).sub hrc).congr_deriv (by ring)
        have hrp : HasDerivAt (fun u ↦ p.s0 - s u - c u)
            (-p.mmDriftS (s r) (c r) - p.mmDriftC (s r) (c r)) r :=
          (((hasDerivAt_const r p.s0).sub hrs).sub hrc).congr_deriv (by ring)
        rw [hasDerivAt_pi]
        have hdrift : p.irrevNetwork.massActionDrift (x r) =
            ![(p.km1 + p.k2) * c r - p.k1 * (p.e0 - c r) * s r,
              -p.k1 * (p.e0 - c r) * s r + p.km1 * c r,
              p.k1 * (p.e0 - c r) * s r - (p.km1 + p.k2) * c r,
              p.k2 * c r] := by
          rw [irrevNetwork_def, ODE.massActionDrift_michaelisMentenNetwork]
          ext i; fin_cases i <;> simp [x]
        rw [hdrift]
        intro i; fin_cases i
        · exact hre.congr_deriv (by simp [mmDriftC_def]; ring)
        · exact hrs.congr_deriv (by simp [mmDriftS_def]; ring)
        · exact hrc.congr_deriv (by simp [mmDriftC_def]; ring)
        · exact hrp.congr_deriv (by simp [mmDriftS_def, mmDriftC_def]; ring)
      have hx0 : ∀ i, 0 ≤ x 0 i := fun i ↦ by
        fin_cases i <;> simp [x, hs_zero, hc_zero, p.he0.le, p.hs0.le]
      have hnn := p.irrevNetwork.nonneg_along_trajectory_of_hasDerivAt p.irrevNetwork_hasNonnegRates
        hx_cont hx_deriv hx0 t ⟨ht.1, le_rfl⟩
      have h0 := hnn 0
      have h1 := hnn 1
      have h2 := hnn 2
      have h3 := hnn 3
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
    exact hK_mem
  obtain ⟨γ, hγ0, hγ_sol, hγ_uniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    (E := ℝ × ℝ) isOpen_univ p.contDiff_mmVecField.contDiffOn (mem_univ (p.s0, 0))
    hK (subset_univ K) htrap
  let s : ℝ → ℝ := fun t ↦ (γ t).1
  let c : ℝ → ℝ := fun t ↦ (γ t).2
  have hsol : p.IsMMSolution s c := by
    refine ⟨congrArg Prod.fst hγ0, congrArg Prod.snd hγ0, fun t ht ↦ ?_⟩
    obtain ⟨_, hmemK, hd⟩ := hγ_sol t ht
    refine ⟨hmemK.1.1, hmemK.2.1,
      (hd.hasFDerivAt.fst.hasDerivAt.hasDerivWithinAt).congr_deriv (by simp [mmVecField_def, s, c]),
      (hd.hasFDerivAt.snd.hasDerivAt.hasDerivWithinAt).congr_deriv (by simp [mmVecField_def, s, c])⟩
  refine ⟨s, c, hsol, fun s' c' h' ↦ h'.eqOn_of_isMMSolution hsol⟩

/-! ### 3. Reduced Michaelis--Menten Equation and Lambert $W$ Closed Form -/

/-- Predicate expressing that `z` solves the reduced Michaelis--Menten ODE
on `[t₀, ∞)` with initial value `z(t₀) = z₀` and `z(t) > 0` for all `t ≥ t₀`. -/
def IsReducedMMSolFrom (t0 z0 : ℝ) (z : ℝ → ℝ) : Prop :=
  z t0 = z0 ∧ ∀ t ∈ Ici t0, 0 < z t ∧ HasDerivWithinAt z (p.reducedDrift (z t)) (Ici t0) t

theorem isReducedMMSolFrom_def (t0 z0 : ℝ) (z : ℝ → ℝ) :
    p.IsReducedMMSolFrom t0 z0 z =
      (z t0 = z0 ∧ ∀ t ∈ Ici t0, 0 < z t ∧ HasDerivWithinAt z (p.reducedDrift (z t)) (Ici t0) t) :=
  rfl

section IsReducedMMSolFromAPI

variable {p : Kinetics}

theorem IsReducedMMSolFrom.init {t0 z0 : ℝ} {z : ℝ → ℝ} (h : p.IsReducedMMSolFrom t0 z0 z) :
    z t0 = z0 := h.1

theorem IsReducedMMSolFrom.pos {t0 z0 : ℝ} {z : ℝ → ℝ} (h : p.IsReducedMMSolFrom t0 z0 z)
    {t : ℝ} (ht : t0 ≤ t) : 0 < z t := (h.2 t ht).1

theorem IsReducedMMSolFrom.hasDerivWithinAt {t0 z0 : ℝ} {z : ℝ → ℝ}
    (h : p.IsReducedMMSolFrom t0 z0 z) {t : ℝ} (ht : t0 ≤ t) :
    HasDerivWithinAt z (p.reducedDrift (z t)) (Ici t0) t := (h.2 t ht).2

theorem IsReducedMMSolFrom.hasDerivAt {t0 z0 : ℝ} {z : ℝ → ℝ}
    (h : p.IsReducedMMSolFrom t0 z0 z) {t : ℝ} (ht : t0 < t) :
    HasDerivAt z (p.reducedDrift (z t)) t :=
  (h.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsReducedMMSolFrom.continuousOn {t0 z0 : ℝ} {z : ℝ → ℝ}
    (h : p.IsReducedMMSolFrom t0 z0 z) : ContinuousOn z (Ici t0) :=
  fun _ ht ↦ (h.hasDerivWithinAt ht).continuousWithinAt

theorem IsReducedMMSolFrom.strictAntiOn {t0 z0 : ℝ} {z : ℝ → ℝ}
    (h : p.IsReducedMMSolFrom t0 z0 z) : StrictAntiOn z (Ici t0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici t0) h.continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(h.hasDerivAt ht).deriv, reducedDrift_def]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr p.vInfty_pos) (h.pos ht.le))
    (add_pos p.km_pos (h.pos ht.le))

theorem IsReducedMMSolFrom.le_init {t0 z0 : ℝ} {z : ℝ → ℝ} (h : p.IsReducedMMSolFrom t0 z0 z)
    {t : ℝ} (ht : t0 ≤ t) : z t ≤ z0 := by
  rw [← h.init]
  exact h.strictAntiOn.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

end IsReducedMMSolFromAPI

private lemma contDiffOn_reducedDrift :
    ContDiffOn ℝ 1 p.reducedDrift (Ioi (-p.km)) := by
  have hnum : ContDiffOn ℝ 1 (fun z : ℝ ↦ -p.vInfty * z) (Ioi (-p.km)) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hden : ContDiffOn ℝ 1 (fun z : ℝ ↦ p.km + z) (Ioi (-p.km)) :=
    (contDiff_const.add contDiff_id).contDiffOn
  exact hnum.div hden fun z hz ↦ by linarith [mem_Ioi.mp hz]

theorem IsReducedMMSolFrom.eqOn {p : Kinetics} {t0 z0 : ℝ} {z1 z2 : ℝ → ℝ}
    (h1 : p.IsReducedMMSolFrom t0 z0 z1) (h2 : p.IsReducedMMSolFrom t0 z0 z2) :
    EqOn z1 z2 (Ici t0) := by
  have h1s : ∀ r ∈ Ici (0 : ℝ), z1 (t0 + r) ∈ Ioi (-p.km) ∧
      HasDerivWithinAt (fun u ↦ z1 (t0 + u)) (p.reducedDrift (z1 (t0 + r))) (Ici 0) r := by
    intro r hr
    have hr0 : 0 ≤ r := hr
    have htr : t0 ≤ t0 + r := le_add_of_nonneg_right hr0
    refine ⟨mem_Ioi.mpr (by linarith [p.km_pos, h1.pos htr]), ?_⟩
    have hshift : MapsTo (fun u ↦ t0 + u) (Ici 0) (Ici t0) :=
      fun u hu ↦ mem_Ici.mpr (le_add_of_nonneg_right hu)
    have hcomp := (h1.hasDerivWithinAt htr).comp r
      ((hasDerivAt_id' r).const_add t0).hasDerivWithinAt hshift
    exact (hcomp.congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl
  have h2s : ∀ r ∈ Ici (0 : ℝ), z2 (t0 + r) ∈ Ioi (-p.km) ∧
      HasDerivWithinAt (fun u ↦ z2 (t0 + u)) (p.reducedDrift (z2 (t0 + r))) (Ici 0) r := by
    intro r hr
    have hr0 : 0 ≤ r := hr
    have htr : t0 ≤ t0 + r := le_add_of_nonneg_right hr0
    refine ⟨mem_Ioi.mpr (by linarith [p.km_pos, h2.pos htr]), ?_⟩
    have hshift : MapsTo (fun u ↦ t0 + u) (Ici 0) (Ici t0) :=
      fun u hu ↦ mem_Ici.mpr (le_add_of_nonneg_right hu)
    have hcomp := (h2.hasDerivWithinAt htr).comp r
      ((hasDerivAt_id' r).const_add t0).hasDerivWithinAt hshift
    exact (hcomp.congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl
  have heq := ODE.eqOn_Ici_of_contDiffOn_open isOpen_Ioi p.contDiffOn_reducedDrift h1s h2s
    (by simp [h1.init, h2.init])
  intro t ht
  have ht0 : t - t0 ∈ Ici (0 : ℝ) := sub_nonneg.mpr ht
  simpa only [add_sub_cancel] using heq ht0

/-- Explicit Schnell--Mendoza / Lambert $W$ solution of the reduced Michaelis--Menten equation
starting from `(t₀, z₀)` with rate scaling `α` (typically `α = 1`, or `α = 1 - δ` for upper
barriers): `z(t) = K_M W₀((z₀ / K_M) exp(z₀ / K_M) exp(-α k₂ e₀ (t - t₀) / K_M))`. -/
def lambertReducedSol (alpha t0 z0 t : ℝ) : ℝ :=
  p.km * Real.lambertW ((z0 / p.km) * Real.exp (z0 / p.km) *
    Real.exp (-(alpha * p.k2 * p.e0 * (t - t0) / p.km)))

theorem lambertReducedSol_def (alpha t0 z0 t : ℝ) :
    p.lambertReducedSol alpha t0 z0 t =
      p.km * Real.lambertW ((z0 / p.km) * Real.exp (z0 / p.km) *
        Real.exp (-(alpha * p.k2 * p.e0 * (t - t0) / p.km))) := rfl

@[simp] theorem lambertReducedSol_init {z0 : ℝ} (hz0 : 0 ≤ z0) (alpha t0 : ℝ) :
    p.lambertReducedSol alpha t0 z0 t0 = z0 := by
  rw [lambertReducedSol_def, sub_self, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
  have hw : -1 ≤ z0 / p.km := by linarith [div_nonneg hz0 p.km_pos.le]
  rw [Real.lambertW_mul_exp_self hw]
  exact mul_div_cancel₀ z0 p.km_pos.ne'

theorem lambertReducedSol_pos {z0 : ℝ} (hz0 : 0 < z0) (alpha t0 t : ℝ) :
    0 < p.lambertReducedSol alpha t0 z0 t := by
  rw [lambertReducedSol_def]
  have harg : 0 < (z0 / p.km) * Real.exp (z0 / p.km) *
      Real.exp (-(alpha * p.k2 * p.e0 * (t - t0) / p.km)) :=
    mul_pos (mul_pos (div_pos hz0 p.km_pos) (Real.exp_pos _)) (Real.exp_pos _)
  exact mul_pos p.km_pos (Real.lambertW_pos harg)

theorem hasDerivAt_lambertReducedSol {z0 : ℝ} (hz0 : 0 < z0) (alpha t0 t : ℝ) :
    HasDerivAt (p.lambertReducedSol alpha t0 z0)
      (-(alpha * p.k2 * p.e0 * p.lambertReducedSol alpha t0 z0 t) /
        (p.km + p.lambertReducedSol alpha t0 z0 t)) t := by
  set u : ℝ → ℝ := fun r ↦ (z0 / p.km) * Real.exp (z0 / p.km) *
    Real.exp (-(alpha * p.k2 * p.e0 * (r - t0) / p.km))
  have hu_pos : 0 < u t :=
    mul_pos (mul_pos (div_pos hz0 p.km_pos) (Real.exp_pos _)) (Real.exp_pos _)
  have hneg_exp : -Real.exp (-1) < u t := lt_trans (neg_lt_zero.mpr (Real.exp_pos _)) hu_pos
  have hW_deriv : HasDerivAt Real.lambertW
      (Real.lambertW (u t) / (u t * (1 + Real.lambertW (u t)))) (u t) :=
    Real.hasDerivAt_lambertW_of_ne_zero hneg_exp hu_pos.ne'
  have hlin : HasDerivAt (fun r ↦ -(alpha * p.k2 * p.e0 * (r - t0) / p.km))
      (-(alpha * p.k2 * p.e0 / p.km)) t := by
    have h1 : HasDerivAt (fun r ↦ r - t0) 1 t := (hasDerivAt_id' t).sub_const t0
    have h2 := h1.const_mul (-(alpha * p.k2 * p.e0 / p.km))
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by ring)).congr_deriv (by ring)
  have hu_deriv : HasDerivAt u (u t * -(alpha * p.k2 * p.e0 / p.km)) t := by
    have he := hlin.exp.const_mul ((z0 / p.km) * Real.exp (z0 / p.km))
    exact (he.congr_of_eventuallyEq (f := u) (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [u]; ring)
  have hcomp := (hW_deriv.comp t hu_deriv).const_mul p.km
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hW_pos : 0 < Real.lambertW (u t) := Real.lambertW_pos hu_pos
  have h1W : 1 + Real.lambertW (u t) ≠ 0 := by linarith
  have hden : p.km + p.km * Real.lambertW (u t) ≠ 0 := by
    nlinarith [p.km_pos]
  change p.km * (Real.lambertW (u t) / (u t * (1 + Real.lambertW (u t))) *
      (u t * -(alpha * p.k2 * p.e0 / p.km))) =
    -(alpha * p.k2 * p.e0 * (p.km * Real.lambertW (u t))) /
      (p.km + p.km * Real.lambertW (u t))
  field_simp [hu_pos.ne', h1W, p.km_pos.ne', hden]

theorem isReducedMMSolFrom_lambertReducedSol {z0 : ℝ} (hz0 : 0 < z0) (t0 : ℝ) :
    p.IsReducedMMSolFrom t0 z0 (p.lambertReducedSol 1 t0 z0) := by
  refine ⟨p.lambertReducedSol_init hz0.le 1 t0, fun t _ ↦
    ⟨p.lambertReducedSol_pos hz0 1 t0 t, ?_⟩⟩
  have hd := p.hasDerivAt_lambertReducedSol hz0 1 t0 t
  refine hd.hasDerivWithinAt.congr_deriv ?_
  rw [reducedDrift_def, vInfty_def]
  ring

theorem existsUnique_reducedMMSolFrom {t0 z0 : ℝ} (hz0 : 0 < z0) :
    ∃ z : ℝ → ℝ, p.IsReducedMMSolFrom t0 z0 z ∧
      ∀ z', p.IsReducedMMSolFrom t0 z0 z' → EqOn z' z (Ici t0) :=
  ⟨p.lambertReducedSol 1 t0 z0, p.isReducedMMSolFrom_lambertReducedSol hz0 t0,
    fun _ hz' ↦ hz'.eqOn (p.isReducedMMSolFrom_lambertReducedSol hz0 t0)⟩

/-! ### 4. Intended-Domain Non-Vacuity Benchmark Witness (`sm_fig1`) -/

/-- Concrete benchmark kinetics `(s₀, e₀, k₁, k_{-1}, k₂) = (100, 5, 1, 10, 10)` for
intended-domain non-vacuity checks. -/
def benchmarkKinetics : Kinetics where
  s0 := 100
  e0 := 5
  k1 := 1
  km1 := 10
  k2 := 10
  hs0 := by norm_num
  he0 := by norm_num
  hk1 := by norm_num
  hkm1 := by norm_num
  hk2 := by norm_num

theorem benchmarkKinetics_valid :
    benchmarkKinetics.km = 20 ∧
    benchmarkKinetics.ks = 10 ∧
    benchmarkKinetics.epsSSl = 1 / 24 ∧
    benchmarkKinetics.epsRS = 1 / 4 ∧
    benchmarkKinetics.epsMM = 1 / 8 ∧
    benchmarkKinetics.cTilde = 25 / 6 ∧
    ∃ s c : ℝ → ℝ, benchmarkKinetics.IsMMSolution s c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [benchmarkKinetics, km_def]
  · norm_num [benchmarkKinetics, ks_def]
  · norm_num [benchmarkKinetics, epsSSl_def, km_def]
  · norm_num [benchmarkKinetics, epsRS_def, km_def]
  · norm_num [benchmarkKinetics, epsMM_def]
  · norm_num [benchmarkKinetics, cTilde_def, km_def]
  · obtain ⟨s, c, hsol, -⟩ := benchmarkKinetics.existsUnique_mmSolution
    exact ⟨s, c, hsol⟩

end Solutions

end Kinetics

end Papers.arxiv_2305_12602


