module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Xidong Mu, Jian Chen, "Simultaneous Wireless Information and Power Transfer in Near-Field
   Communications", arXiv:2305.03775 (v1), https://arxiv.org/abs/2305.03775. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SeparableHermitianSDP
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Near-Field SWIPT Channel, Signal Model, and Optimization Formulations

Core carriers, physical-layer quantities, and optimization problem formulations for hybrid
analog-digital simultaneous wireless information and power transfer (SWIPT) in near-field
spherical-wave communications:
1. Uniform linear array (ULA) geometry, spherical-wave propagation distances, Rayleigh distance,
   LoS array response vectors, and Saleh–Valenzuela multi-path channels.
2. Hybrid analog-digital baseband signal model, unit-modulus phase-shifter constraint, achievable
   information decoding (ID) rates, harvested radio-frequency (RF) power at energy harvesters
   (EHs), and joint transmit power minimization `(P1)`.
3. Fixed-analog-precoder problem `(P1.1)`, rank-one semidefinite matrix reformulation `(P1.2)` and
   its semidefinite relaxation (SDR), and the canonical `Optimization.SeparableHermitianSDP`
   representation of the no-dedicated-energy-beam problem `(P1.3)` together with its dual `(P1.4)`.

## Main declarations

- `Papers.arxiv_2305_03775.{wavelength,rayleighDist,ulaOffset,ulaPoint,polarPoint,antennaDist}`
- `Papers.arxiv_2305_03775.{antennaDist_eq_norm,arrayResponse,losChannel,nlosChannelID}`
- `Papers.arxiv_2305_03775.{idChannel,ehChannel,HasFreeSpaceGain,IsInNearField}`
- `Papers.arxiv_2305_03775.{IsUnitModulus,txSignal,rxSignal}`
- `Papers.arxiv_2305_03775.{beamPower,txPower,linkGainSq,sinrID,achievableRate,harvestedPower}`
- `Papers.arxiv_2305_03775.{IsFeasibleP1,IsOptimalP1,IsFeasibleP11,IsOptimalP11}`
- `Papers.arxiv_2305_03775.{analogGram,effVec,effMat,sinrThresh}`
- `Papers.arxiv_2305_03775.{objP12,qosMarginP12,ehPowerP12,IsFeasibleP12Relaxed}`
- `Papers.arxiv_2305_03775.{IsOptimalP12Relaxed,IsFeasibleP12,IsOptimalP12}`
- `Papers.arxiv_2305_03775.{sdpP13,IsFeasibleP13,IsOptimalP13}`
- `Papers.arxiv_2305_03775.{dualObjP14,dualSlackP14,IsFeasibleP14,IsOptimalP14}`

## Source correspondence

Corresponds to `NF_SWIPT.tex` (`arXiv:2305.03775v1`):
- Section II: Rayleigh distance, ULA spherical-wave geometry and channel Eqs. (1)–(5),
  hybrid signal model and rate/power Eqs. (6)–(11), and joint problem `(P1)` Eqs. (12a)–(12d).
- Section III: fixed-analog problem `(P1.1)` Eqs. (13a)–(13c), matrix problem `(P1.2)`
  Eqs. (14a)–(14e), separable SDP `(P1.3)` Eqs. (18a)–(20), and dual `(P1.4)` Eqs. (21a)–(21c).
-/

public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2305_03775

/-! ### Section II-A: Near-Field Spherical-Wave ULA Channel Geometry -/

section ChannelModel

/-- Carrier wavelength $\lambda = c / f$ associated with frequency `f` and wave speed `c`. -/
noncomputable def wavelength (f c : ℝ) : ℝ := c / f

lemma wavelength_def (f c : ℝ) : wavelength f c = c / f := by rfl

/-- Rayleigh boundary distance $d_{\mathrm{R}} = 2 D^2 / \lambda$ for array aperture `D`. -/
noncomputable def rayleighDist (D f c : ℝ) : ℝ := 2 * D ^ 2 / wavelength f c

lemma rayleighDist_def (D f c : ℝ) : rayleighDist D f c = 2 * D ^ 2 / wavelength f c := by rfl

/-- Predicate asserting that radial distance `r` lies strictly in the radiative near-field region
`0 < r < rayleighDist D f c`. -/
def IsInNearField (D f c r : ℝ) : Prop := 0 < r ∧ r < rayleighDist D f c

lemma isInNearField_def (D f c r : ℝ) :
    IsInNearField D f c r = (0 < r ∧ r < rayleighDist D f c) := by rfl

@[simp, grind =] lemma isInNearField_iff {D f c r : ℝ} :
    IsInNearField D f c r ↔ 0 < r ∧ r < rayleighDist D f c := by rfl

/-- Normalized coordinate offset $\tilde{m} = M / 2 - (m + 1) + d / 2$ of the `(m + 1)`-th ULA
element along the y-axis (`m : Fin M` is `0`-indexed). -/
noncomputable def ulaOffset (M : ℕ) (d : ℝ) (m : Fin M) : ℝ :=
  (M : ℝ) / 2 - ((m.1 : ℝ) + 1) + d / 2

lemma ulaOffset_def (M : ℕ) (d : ℝ) (m : Fin M) :
    ulaOffset M d m = (M : ℝ) / 2 - ((m.1 : ℝ) + 1) + d / 2 := by rfl

/-- Planar Euclidean position $\mathbf{s}_m = (0, \tilde{m} d) \in \mathbb{R}^2$ of the `m`-th ULA
element. -/
noncomputable def ulaPoint (M : ℕ) (d : ℝ) (m : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, ulaOffset M d m * d]

lemma ulaPoint_def (M : ℕ) (d : ℝ) (m : Fin M) :
    ulaPoint M d m = WithLp.toLp 2 ![0, ulaOffset M d m * d] := by rfl

@[simp] lemma ulaPoint_zero (M : ℕ) (d : ℝ) (m : Fin M) : (ulaPoint M d m).ofLp 0 = 0 := by rfl

@[simp] lemma ulaPoint_one (M : ℕ) (d : ℝ) (m : Fin M) :
    (ulaPoint M d m).ofLp 1 = ulaOffset M d m * d := by rfl

/-- Planar Euclidean position $\mathbf{r} = (r \cos \theta, r \sin \theta) \in \mathbb{R}^2$ at
polar distance `r` and azimuth angle `θ`. -/
noncomputable def polarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

lemma polarPoint_def (r θ : ℝ) :
    polarPoint r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by rfl

@[simp] lemma polarPoint_zero (r θ : ℝ) : (polarPoint r θ).ofLp 0 = r * Real.cos θ := by rfl

@[simp] lemma polarPoint_one (r θ : ℝ) : (polarPoint r θ).ofLp 1 = r * Real.sin θ := by rfl

/-- Propagation distance $\sqrt{r^2 + (\tilde{m} d)^2 - 2 (\tilde{m} d) r \sin \theta}$ between
the `m`-th ULA element and planar point `(r cos θ, r sin θ)`. -/
noncomputable def antennaDist (M : ℕ) (d r θ : ℝ) (m : Fin M) : ℝ :=
  √(r ^ 2 + (ulaOffset M d m * d) ^ 2 - 2 * (ulaOffset M d m * d) * r * Real.sin θ)

lemma antennaDist_def (M : ℕ) (d r θ : ℝ) (m : Fin M) :
    antennaDist M d r θ m =
      √(r ^ 2 + (ulaOffset M d m * d) ^ 2 - 2 * (ulaOffset M d m * d) * r * Real.sin θ) := by rfl

/-- The spherical-wave distance formula `antennaDist` equals the Euclidean distance
`‖polarPoint r θ - ulaPoint M d m‖` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem antennaDist_eq_norm (M : ℕ) (d r θ : ℝ) (m : Fin M) :
    ‖polarPoint r θ - ulaPoint M d m‖ = antennaDist M d r θ m := by
  rw [EuclideanSpace.norm_eq, antennaDist_def]
  congr 1
  rw [Fin.sum_univ_two]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, polarPoint_zero, ulaPoint_zero, sub_zero,
    polarPoint_one, ulaPoint_one, Real.norm_eq_abs, sq_abs]
  have hsc : r ^ 2 * Real.cos θ ^ 2 + r ^ 2 * Real.sin θ ^ 2 = r ^ 2 := by
    rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  linarith [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ - ulaOffset M d m * d) ^ 2 =
      (r ^ 2 * Real.cos θ ^ 2 + r ^ 2 * Real.sin θ ^ 2) + (ulaOffset M d m * d) ^ 2 -
        2 * (ulaOffset M d m * d) * r * Real.sin θ by ring]

/-- Endfire simplification at $\sin \theta = 1$ when $r \ge \tilde{m} d$. -/
theorem antennaDist_of_sin_eq_one {M : ℕ} {d r θ : ℝ} {m : Fin M}
    (hsin : Real.sin θ = 1) (hle : ulaOffset M d m * d ≤ r) :
    antennaDist M d r θ m = r - ulaOffset M d m * d := by
  rw [antennaDist_def, hsin, mul_one,
    show r ^ 2 + (ulaOffset M d m * d) ^ 2 - 2 * (ulaOffset M d m * d) * r =
      (r - ulaOffset M d m * d) ^ 2 by ring,
    Real.sqrt_sq (sub_nonneg.mpr hle)]

/-- Endfire simplification at $\sin \theta = -1$ when $r + \tilde{m} d \ge 0$. -/
theorem antennaDist_of_sin_eq_neg_one {M : ℕ} {d r θ : ℝ} {m : Fin M}
    (hsin : Real.sin θ = -1) (hle : 0 ≤ r + ulaOffset M d m * d) :
    antennaDist M d r θ m = r + ulaOffset M d m * d := by
  rw [antennaDist_def, hsin,
    show r ^ 2 + (ulaOffset M d m * d) ^ 2 - 2 * (ulaOffset M d m * d) * r * (-1) =
      (r + ulaOffset M d m * d) ^ 2 by ring,
    Real.sqrt_sq hle]

/-- Near-field spherical-wave array response vector
$\mathbf{a}(r, \theta)_m = \exp(-i \frac{2 \pi f}{c} (d_m - r))$. -/
noncomputable def arrayResponse (M : ℕ) (d f c r θ : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (-Complex.I * ((2 * Real.pi * f / c * (antennaDist M d r θ m - r) : ℝ) : ℂ))

lemma arrayResponse_def (M : ℕ) (d f c r θ : ℝ) :
    arrayResponse M d f c r θ = fun m ↦
      Complex.exp (-Complex.I * ((2 * Real.pi * f / c * (antennaDist M d r θ m - r) : ℝ) : ℂ)) := by
  rfl

lemma arrayResponse_apply (M : ℕ) (d f c r θ : ℝ) (m : Fin M) :
    arrayResponse M d f c r θ m =
      Complex.exp (-Complex.I * ((2 * Real.pi * f / c * (antennaDist M d r θ m - r) : ℝ) : ℂ)) := by
  rfl

/-- Every entry of the spherical-wave array response vector has unit complex modulus. -/
@[simp] theorem norm_arrayResponse_apply (M : ℕ) (d f c r θ : ℝ) (m : Fin M) :
    ‖arrayResponse M d f c r θ m‖ = 1 := by
  rw [arrayResponse_apply,
    show -Complex.I * ((2 * Real.pi * f / c * (antennaDist M d r θ m - r) : ℝ) : ℂ) =
      ((-2 * Real.pi * f / c * (antennaDist M d r θ m - r) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Free-space complex path-loss magnitude relation $|g| = c / (4 \pi f r)$. -/
def HasFreeSpaceGain (f c r : ℝ) (g : ℂ) : Prop :=
  ‖g‖ = c / (4 * Real.pi * f * r)

lemma hasFreeSpaceGain_def (f c r : ℝ) (g : ℂ) :
    HasFreeSpaceGain f c r g = (‖g‖ = c / (4 * Real.pi * f * r)) := by rfl

@[simp, grind =] lemma hasFreeSpaceGain_iff {f c r : ℝ} {g : ℂ} :
    HasFreeSpaceGain f c r g ↔ ‖g‖ = c / (4 * Real.pi * f * r) := by rfl

/-- Line-of-sight (LoS) near-field channel vector
$\mathbf{h}^{\mathrm{LoS}} = g \mathbf{a}(r, \theta)$. -/
noncomputable def losChannel (M : ℕ) (d f c r θ : ℝ) (g : ℂ) : Fin M → ℂ :=
  g • arrayResponse M d f c r θ

lemma losChannel_def (M : ℕ) (d f c r θ : ℝ) (g : ℂ) :
    losChannel M d f c r θ g = g • arrayResponse M d f c r θ := by rfl

@[simp, grind =] lemma losChannel_apply (M : ℕ) (d f c r θ : ℝ) (g : ℂ) (m : Fin M) :
    losChannel M d f c r θ g m = g * arrayResponse M d f c r θ m := by rfl

/-- Saleh–Valenzuela non-line-of-sight (NLoS) channel sum
$\sum_{c=1}^{C} g_c \mathbf{a}(d_c, \theta_c)$ for an information decoding user. -/
noncomputable def nlosChannelID (M C : ℕ) (d f c : ℝ) (rClust θClust : Fin C → ℝ)
    (gClust : Fin C → ℂ) : Fin M → ℂ :=
  ∑ cl : Fin C, gClust cl • arrayResponse M d f c (rClust cl) (θClust cl)

lemma nlosChannelID_def (M C : ℕ) (d f c : ℝ) (rClust θClust : Fin C → ℝ) (gClust : Fin C → ℂ) :
    nlosChannelID M C d f c rClust θClust gClust =
      ∑ cl : Fin C, gClust cl • arrayResponse M d f c (rClust cl) (θClust cl) := by rfl

@[simp, grind =] lemma nlosChannelID_apply (M C : ℕ) (d f c : ℝ) (rClust θClust : Fin C → ℝ)
    (gClust : Fin C → ℂ) (m : Fin M) :
    nlosChannelID M C d f c rClust θClust gClust m =
      ∑ cl : Fin C, gClust cl * arrayResponse M d f c (rClust cl) (θClust cl) m := by
  simp [nlosChannelID_def]

/-- Multi-path near-field ID channel $\mathbf{h}_{\mathrm{ID}} = \mathbf{h}^{\mathrm{LoS}} +
\mathbf{h}^{\mathrm{NLoS}}$. -/
noncomputable def idChannel (M C : ℕ) (d f c r θ : ℝ) (g : ℂ)
    (rClust θClust : Fin C → ℝ) (gClust : Fin C → ℂ) : Fin M → ℂ :=
  losChannel M d f c r θ g + nlosChannelID M C d f c rClust θClust gClust

lemma idChannel_def (M C : ℕ) (d f c r θ : ℝ) (g : ℂ)
    (rClust θClust : Fin C → ℝ) (gClust : Fin C → ℂ) :
    idChannel M C d f c r θ g rClust θClust gClust =
      losChannel M d f c r θ g + nlosChannelID M C d f c rClust θClust gClust := by rfl

@[simp, grind =] lemma idChannel_apply (M C : ℕ) (d f c r θ : ℝ) (g : ℂ)
    (rClust θClust : Fin C → ℝ) (gClust : Fin C → ℂ) (m : Fin M) :
    idChannel M C d f c r θ g rClust θClust gClust m =
      g * arrayResponse M d f c r θ m +
        ∑ cl : Fin C, gClust cl * arrayResponse M d f c (rClust cl) (θClust cl) m := by
  simp [idChannel_def]

/-- Multi-path near-field EH channel
$g \mathbf{b}(r, \theta) + \sqrt{1 / C} \sum_{c=1}^{C} g_c \mathbf{a}(d_c, \theta_c)$. -/
noncomputable def ehChannel (M C : ℕ) (d f c r θ : ℝ) (g : ℂ)
    (rClust θClust : Fin C → ℝ) (gClust : Fin C → ℂ) : Fin M → ℂ :=
  losChannel M d f c r θ g +
    ((√(1 / (C : ℝ)) : ℝ) : ℂ) • nlosChannelID M C d f c rClust θClust gClust

lemma ehChannel_def (M C : ℕ) (d f c r θ : ℝ) (g : ℂ)
    (rClust θClust : Fin C → ℝ) (gClust : Fin C → ℂ) :
    ehChannel M C d f c r θ g rClust θClust gClust =
      losChannel M d f c r θ g +
        ((√(1 / (C : ℝ)) : ℝ) : ℂ) • nlosChannelID M C d f c rClust θClust gClust := by rfl

@[simp, grind =] lemma ehChannel_apply (M C : ℕ) (d f c r θ : ℝ) (g : ℂ)
    (rClust θClust : Fin C → ℝ) (gClust : Fin C → ℂ) (m : Fin M) :
    ehChannel M C d f c r θ g rClust θClust gClust m =
      g * arrayResponse M d f c r θ m +
        ((√(1 / (C : ℝ)) : ℝ) : ℂ) *
          ∑ cl : Fin C, gClust cl * arrayResponse M d f c (rClust cl) (θClust cl) m := by
  simp [ehChannel_def]

end ChannelModel

/-! ### Section II-B & II-C: Hybrid SWIPT Signal Model and Joint Problem `(P1)` -/

section SignalAndP1

/-- Entrywise unit-modulus constraint $|\mathbf{P}_{i, j}| = 1$ on an analog precoder matrix. -/
def IsUnitModulus {m n : Type*} (P : Matrix m n ℂ) : Prop :=
  ∀ (i : m) (j : n), ‖P i j‖ = 1

lemma isUnitModulus_def {m n : Type*} (P : Matrix m n ℂ) :
    IsUnitModulus P = ∀ (i : m) (j : n), ‖P i j‖ = 1 := by rfl

@[simp, grind =] lemma isUnitModulus_iff {m n : Type*} {P : Matrix m n ℂ} :
    IsUnitModulus P ↔ ∀ (i : m) (j : n), ‖P i j‖ = 1 := by rfl

/-- Transmitted antenna-domain baseband signal combining information and energy beams. -/
def txSignal {M M_RF K Lbar : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ)
    (sID : Fin K → ℂ) (sEH : ℂ) : Fin M → ℂ :=
  (∑ k : Fin K, sID k • (P *ᵥ w k)) + ∑ l : Fin Lbar, sEH • (P *ᵥ v l)

lemma txSignal_def {M M_RF K Lbar : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ)
    (sID : Fin K → ℂ) (sEH : ℂ) :
    txSignal P w v sID sEH =
      (∑ k : Fin K, sID k • (P *ᵥ w k)) + ∑ l : Fin Lbar, sEH • (P *ᵥ v l) := by rfl

/-- Received complex baseband scalar $y = \mathbf{h}^H \mathbf{x} + n$ at an ID or EH receiver. -/
def rxSignal {M : ℕ} (h x : Fin M → ℂ) (noise : ℂ) : ℂ :=
  (star h ⬝ᵥ x) + noise

lemma rxSignal_def {M : ℕ} (h x : Fin M → ℂ) (noise : ℂ) :
    rxSignal h x noise = (star h ⬝ᵥ x) + noise := by rfl

/-- Euclidean `L²` radiated power $\|\mathbf{P} \mathbf{u}\|_2^2$ of a digital beamformer `u`. -/
noncomputable def beamPower {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (u : Fin M_RF → ℂ) : ℝ :=
  ‖WithLp.toLp 2 (P *ᵥ u)‖ ^ 2

lemma beamPower_def {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) (u : Fin M_RF → ℂ) :
    beamPower P u = ‖WithLp.toLp 2 (P *ᵥ u)‖ ^ 2 := by rfl

/-- Total BS transmit power across all `K` information beams and `Lbar` energy beams. -/
noncomputable def txPower {M M_RF K Lbar : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ) : ℝ :=
  (∑ k : Fin K, beamPower P (w k)) + ∑ l : Fin Lbar, beamPower P (v l)

lemma txPower_def {M M_RF K Lbar : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ) :
    txPower P w v = (∑ k : Fin K, beamPower P (w k)) + ∑ l : Fin Lbar, beamPower P (v l) := by rfl

@[simp] lemma txPower_zero_energy {M M_RF K : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (w : Fin K → Fin M_RF → ℂ) (v : Fin 0 → Fin M_RF → ℂ) :
    txPower P w v = ∑ k : Fin K, beamPower P (w k) := by
  simp [txPower_def]

/-- Effective squared link gain $|\mathbf{h}^H \mathbf{P} \mathbf{u}|^2$. -/
noncomputable def linkGainSq {M M_RF : ℕ} (h : Fin M → ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (u : Fin M_RF → ℂ) : ℝ :=
  Complex.normSq (star h ⬝ᵥ (P *ᵥ u))

lemma linkGainSq_def {M M_RF : ℕ} (h : Fin M → ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (u : Fin M_RF → ℂ) :
    linkGainSq h P u = Complex.normSq (star h ⬝ᵥ (P *ᵥ u)) := by rfl

/-- Signal-to-interference-plus-noise ratio (SINR) at information decoder `k`. -/
noncomputable def sinrID {M M_RF K Lbar : ℕ} (hID : Fin K → Fin M → ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (w : Fin K → Fin M_RF → ℂ)
    (v : Fin Lbar → Fin M_RF → ℂ) (σSq : ℝ) (k : Fin K) : ℝ :=
  linkGainSq (hID k) P (w k) /
    ((∑ i ∈ Finset.univ.erase k, linkGainSq (hID k) P (w i)) +
      (∑ l : Fin Lbar, linkGainSq (hID k) P (v l)) + σSq)

lemma sinrID_def {M M_RF K Lbar : ℕ} (hID : Fin K → Fin M → ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (w : Fin K → Fin M_RF → ℂ)
    (v : Fin Lbar → Fin M_RF → ℂ) (σSq : ℝ) (k : Fin K) :
    sinrID hID P w v σSq k =
      linkGainSq (hID k) P (w k) /
        ((∑ i ∈ Finset.univ.erase k, linkGainSq (hID k) P (w i)) +
          (∑ l : Fin Lbar, linkGainSq (hID k) P (v l)) + σSq) := by rfl

/-- Achievable communication rate $C_k = \log_2(1 + \mathrm{SINR}_k)$ at information decoder `k`. -/
noncomputable def achievableRate {M M_RF K Lbar : ℕ} (hID : Fin K → Fin M → ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (w : Fin K → Fin M_RF → ℂ)
    (v : Fin Lbar → Fin M_RF → ℂ) (σSq : ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + sinrID hID P w v σSq k)

lemma achievableRate_def {M M_RF K Lbar : ℕ} (hID : Fin K → Fin M → ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (w : Fin K → Fin M_RF → ℂ)
    (v : Fin Lbar → Fin M_RF → ℂ) (σSq : ℝ) (k : Fin K) :
    achievableRate hID P w v σSq k = Real.logb 2 (1 + sinrID hID P w v σSq k) := by rfl

/-- Harvested RF power at energy harvester `l` with conversion efficiency `η`. -/
noncomputable def harvestedPower {M M_RF K Lbar L : ℕ} (hEH : Fin L → Fin M → ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (w : Fin K → Fin M_RF → ℂ)
    (v : Fin Lbar → Fin M_RF → ℂ) (η : ℝ) (l : Fin L) : ℝ :=
  η * ((∑ k : Fin K, linkGainSq (hEH l) P (w k)) + ∑ m : Fin Lbar, linkGainSq (hEH l) P (v m))

lemma harvestedPower_def {M M_RF K Lbar L : ℕ} (hEH : Fin L → Fin M → ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (w : Fin K → Fin M_RF → ℂ)
    (v : Fin Lbar → Fin M_RF → ℂ) (η : ℝ) (l : Fin L) :
    harvestedPower hEH P w v η l =
      η * ((∑ k : Fin K, linkGainSq (hEH l) P (w k)) +
        ∑ m : Fin Lbar, linkGainSq (hEH l) P (v m)) := by rfl

/-- Feasibility for the fixed-analog-precoder problem `(P1.1)` with `Lbar` dedicated energy
beams. -/
def IsFeasibleP11 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (Lbar : ℕ) (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ) : Prop :=
  (∀ k : Fin K, Cbar k ≤ achievableRate hID P w v σSq k) ∧
    (∀ l : Fin L, Qbar l ≤ harvestedPower hEH P w v η l)

lemma isFeasibleP11_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (Lbar : ℕ) (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ) :
    IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar w v =
      ((∀ k : Fin K, Cbar k ≤ achievableRate hID P w v σSq k) ∧
        (∀ l : Fin L, Qbar l ≤ harvestedPower hEH P w v η l)) := by rfl

@[simp, grind =] lemma isFeasibleP11_iff {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ}
    {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ}
    {P : Matrix (Fin M) (Fin M_RF) ℂ} {Lbar : ℕ} {w : Fin K → Fin M_RF → ℂ}
    {v : Fin Lbar → Fin M_RF → ℂ} :
    IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar w v ↔
      (∀ k : Fin K, Cbar k ≤ achievableRate hID P w v σSq k) ∧
        (∀ l : Fin L, Qbar l ≤ harvestedPower hEH P w v η l) := by rfl

/-- Global optimality for the fixed-analog-precoder problem `(P1.1)` across all dedicated
energy-beam counts `Lbar' : ℕ` and digital beamformers `(w', v')`. -/
def IsOptimalP11 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (Lbar : ℕ) (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ) : Prop :=
  IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar w v ∧
    ∀ (Lbar' : ℕ) (w' : Fin K → Fin M_RF → ℂ) (v' : Fin Lbar' → Fin M_RF → ℂ),
      IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar' w' v' →
        txPower P w v ≤ txPower P w' v'

lemma isOptimalP11_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (Lbar : ℕ) (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ) :
    IsOptimalP11 hID hEH σSq η Cbar Qbar P Lbar w v =
      (IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar w v ∧
        ∀ (Lbar' : ℕ) (w' : Fin K → Fin M_RF → ℂ) (v' : Fin Lbar' → Fin M_RF → ℂ),
          IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar' w' v' →
            txPower P w v ≤ txPower P w' v') := by rfl

@[simp, grind =] lemma isOptimalP11_iff {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ}
    {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ}
    {P : Matrix (Fin M) (Fin M_RF) ℂ} {Lbar : ℕ} {w : Fin K → Fin M_RF → ℂ}
    {v : Fin Lbar → Fin M_RF → ℂ} :
    IsOptimalP11 hID hEH σSq η Cbar Qbar P Lbar w v ↔
      IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar w v ∧
        ∀ (Lbar' : ℕ) (w' : Fin K → Fin M_RF → ℂ) (v' : Fin Lbar' → Fin M_RF → ℂ),
          IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar' w' v' →
            txPower P w v ≤ txPower P w' v' := by rfl

/-- Feasibility for the joint hybrid beamforming problem `(P1)` (rate, harvested power, and
unit-modulus analog precoder constraints). -/
def IsFeasibleP1 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ)
    (Lbar : ℕ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ) : Prop :=
  IsUnitModulus P ∧ IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar w v

lemma isFeasibleP1_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ)
    (Lbar : ℕ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ) :
    IsFeasibleP1 hID hEH σSq η Cbar Qbar Lbar P w v =
      (IsUnitModulus P ∧ IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar w v) := by rfl

@[simp, grind =] lemma isFeasibleP1_iff {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ}
    {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ}
    {Lbar : ℕ} {P : Matrix (Fin M) (Fin M_RF) ℂ}
    {w : Fin K → Fin M_RF → ℂ} {v : Fin Lbar → Fin M_RF → ℂ} :
    IsFeasibleP1 hID hEH σSq η Cbar Qbar Lbar P w v ↔
      IsUnitModulus P ∧ IsFeasibleP11 hID hEH σSq η Cbar Qbar P Lbar w v := by rfl

/-- Global optimality for the joint hybrid beamforming problem `(P1)`. -/
def IsOptimalP1 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ)
    (Lbar : ℕ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ) : Prop :=
  IsFeasibleP1 hID hEH σSq η Cbar Qbar Lbar P w v ∧
    ∀ (Lbar' : ℕ) (P' : Matrix (Fin M) (Fin M_RF) ℂ)
      (w' : Fin K → Fin M_RF → ℂ) (v' : Fin Lbar' → Fin M_RF → ℂ),
      IsFeasibleP1 hID hEH σSq η Cbar Qbar Lbar' P' w' v' →
        txPower P w v ≤ txPower P' w' v'

lemma isOptimalP1_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ)
    (Lbar : ℕ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ) :
    IsOptimalP1 hID hEH σSq η Cbar Qbar Lbar P w v =
      (IsFeasibleP1 hID hEH σSq η Cbar Qbar Lbar P w v ∧
        ∀ (Lbar' : ℕ) (P' : Matrix (Fin M) (Fin M_RF) ℂ)
          (w' : Fin K → Fin M_RF → ℂ) (v' : Fin Lbar' → Fin M_RF → ℂ),
          IsFeasibleP1 hID hEH σSq η Cbar Qbar Lbar' P' w' v' →
            txPower P w v ≤ txPower P' w' v') := by rfl

@[simp, grind =] lemma isOptimalP1_iff {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ}
    {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ}
    {Lbar : ℕ} {P : Matrix (Fin M) (Fin M_RF) ℂ}
    {w : Fin K → Fin M_RF → ℂ} {v : Fin Lbar → Fin M_RF → ℂ} :
    IsOptimalP1 hID hEH σSq η Cbar Qbar Lbar P w v ↔
      IsFeasibleP1 hID hEH σSq η Cbar Qbar Lbar P w v ∧
        ∀ (Lbar' : ℕ) (P' : Matrix (Fin M) (Fin M_RF) ℂ)
          (w' : Fin K → Fin M_RF → ℂ) (v' : Fin Lbar' → Fin M_RF → ℂ),
          IsFeasibleP1 hID hEH σSq η Cbar Qbar Lbar' P' w' v' →
            txPower P w v ≤ txPower P' w' v' := by rfl

end SignalAndP1

/-! ### Section III-B: Matrix Reformulation `(P1.2)`, Separable SDP `(P1.3)`, and Dual `(P1.4)` -/

section MatrixSDPFormulations

/-- Analog Gram matrix $\bar{\mathbf{P}}^{\mathrm{g}} = \mathbf{P}^H \mathbf{P}$. -/
def analogGram {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) :
    Matrix (Fin M_RF) (Fin M_RF) ℂ :=
  Pᴴ * P

lemma analogGram_def {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) :
    analogGram P = Pᴴ * P := by rfl

/-- Effective baseband channel vector $\bar{\mathbf{h}} = \mathbf{P}^H \mathbf{h}$. -/
def effVec {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) (h : Fin M → ℂ) : Fin M_RF → ℂ :=
  Pᴴ *ᵥ h

lemma effVec_def {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) (h : Fin M → ℂ) :
    effVec P h = Pᴴ *ᵥ h := by rfl

@[simp, grind =] lemma effVec_apply {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (h : Fin M → ℂ) (j : Fin M_RF) :
    effVec P h j = (Pᴴ *ᵥ h) j := by rfl

/-- Rank-one effective channel matrix $\bar{\mathbf{H}} = \bar{\mathbf{h}} \bar{\mathbf{h}}^H$. -/
def effMat {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) (h : Fin M → ℂ) :
    Matrix (Fin M_RF) (Fin M_RF) ℂ :=
  Matrix.vecMulVec (effVec P h) (star (effVec P h))

lemma effMat_def {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) (h : Fin M → ℂ) :
    effMat P h = Matrix.vecMulVec (effVec P h) (star (effVec P h)) := by rfl

/-- Analog Gram matrix `analogGram P` is always positive semidefinite. -/
theorem posSemidef_analogGram {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) :
    (analogGram P).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self P

/-- Analog Gram matrix `analogGram P` is Hermitian. -/
theorem isHermitian_analogGram {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) :
    (analogGram P).IsHermitian :=
  (posSemidef_analogGram P).isHermitian

/-- Effective channel matrix `effMat P h` is always positive semidefinite. -/
theorem posSemidef_effMat {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) (h : Fin M → ℂ) :
    (effMat P h).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (effVec P h)

/-- Effective channel matrix `effMat P h` is Hermitian. -/
theorem isHermitian_effMat {M M_RF : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ) (h : Fin M → ℂ) :
    (effMat P h).IsHermitian :=
  (posSemidef_effMat P h).isHermitian

/-- Minimum SINR threshold $\bar{\gamma} = 2^{\bar{C}} - 1$ corresponding to rate target `cBar`. -/
noncomputable def sinrThresh (cBar : ℝ) : ℝ := (2 : ℝ) ^ cBar - 1

lemma sinrThresh_def (cBar : ℝ) : sinrThresh cBar = (2 : ℝ) ^ cBar - 1 := by rfl

/-- Strictly positive rate targets yield strictly positive SINR thresholds. -/
theorem sinrThresh_pos {cBar : ℝ} (hc : 0 < cBar) : 0 < sinrThresh cBar :=
  sub_pos.mpr (Real.one_lt_rpow (by norm_num) hc)

/-- Objective of matrix problem `(P1.2)` summing information and dedicated-energy trace powers. -/
noncomputable def objP12 {M M_RF K : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) : ℝ :=
  (∑ k : Fin K, Matrix.hermTraceInner (analogGram P) (W k)) +
    Matrix.hermTraceInner (analogGram P) V

lemma objP12_def {M M_RF K : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) :
    objP12 P W V =
      (∑ k : Fin K, Matrix.hermTraceInner (analogGram P) (W k)) +
        Matrix.hermTraceInner (analogGram P) V := by rfl

@[simp] lemma objP12_zero_energy {M M_RF K : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) :
    objP12 P W 0 = ∑ k : Fin K, Matrix.hermTraceInner (analogGram P) (W k) := by
  simp [objP12_def]

/-- Left-hand side of the linear SINR quality-of-service constraint in `(P1.2)` at user `k`. -/
noncomputable def qosMarginP12 {M M_RF K : ℕ} (hID : Fin K → Fin M → ℂ) (Cbar : Fin K → ℝ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) (k : Fin K) : ℝ :=
  Matrix.hermTraceInner (effMat P (hID k)) (W k) / sinrThresh (Cbar k) -
    (∑ i ∈ Finset.univ.erase k, Matrix.hermTraceInner (effMat P (hID k)) (W i)) -
    Matrix.hermTraceInner (effMat P (hID k)) V

lemma qosMarginP12_def {M M_RF K : ℕ} (hID : Fin K → Fin M → ℂ) (Cbar : Fin K → ℝ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) (k : Fin K) :
    qosMarginP12 hID Cbar P W V k =
      Matrix.hermTraceInner (effMat P (hID k)) (W k) / sinrThresh (Cbar k) -
        (∑ i ∈ Finset.univ.erase k, Matrix.hermTraceInner (effMat P (hID k)) (W i)) -
        Matrix.hermTraceInner (effMat P (hID k)) V := by rfl

/-- Left-hand side of the harvested RF power constraint in `(P1.2)` at energy harvester `l`. -/
noncomputable def ehPowerP12 {M M_RF K L : ℕ} (hEH : Fin L → Fin M → ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) (l : Fin L) : ℝ :=
  (∑ k : Fin K, Matrix.hermTraceInner (effMat P (hEH l)) (W k)) +
    Matrix.hermTraceInner (effMat P (hEH l)) V

lemma ehPowerP12_def {M M_RF K L : ℕ} (hEH : Fin L → Fin M → ℂ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) (l : Fin L) :
    ehPowerP12 hEH P W V l =
      (∑ k : Fin K, Matrix.hermTraceInner (effMat P (hEH l)) (W k)) +
        Matrix.hermTraceInner (effMat P (hEH l)) V := by rfl

/-- Feasibility for the rank-relaxed SDR of `(P1.2)` (dropping `rank (W k) = 1`). -/
def IsFeasibleP12Relaxed {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) : Prop :=
  (∀ k : Fin K, (W k).PosSemidef) ∧ V.PosSemidef ∧
    (∀ k : Fin K, σSq ≤ qosMarginP12 hID Cbar P W V k) ∧
    (∀ l : Fin L, Qbar l / η ≤ ehPowerP12 hEH P W V l)

lemma isFeasibleP12Relaxed_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ)
    (hEH : Fin L → Fin M → ℂ) (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) :
    IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W V =
      ((∀ k : Fin K, (W k).PosSemidef) ∧ V.PosSemidef ∧
        (∀ k : Fin K, σSq ≤ qosMarginP12 hID Cbar P W V k) ∧
        (∀ l : Fin L, Qbar l / η ≤ ehPowerP12 hEH P W V l)) := by rfl

@[simp, grind =] lemma isFeasibleP12Relaxed_iff {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ}
    {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ}
    {P : Matrix (Fin M) (Fin M_RF) ℂ} {W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    {V : Matrix (Fin M_RF) (Fin M_RF) ℂ} :
    IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W V ↔
      (∀ k : Fin K, (W k).PosSemidef) ∧ V.PosSemidef ∧
        (∀ k : Fin K, σSq ≤ qosMarginP12 hID Cbar P W V k) ∧
        (∀ l : Fin L, Qbar l / η ≤ ehPowerP12 hEH P W V l) := by rfl

/-- Global optimality for the rank-relaxed SDR of `(P1.2)`. -/
def IsOptimalP12Relaxed {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) : Prop :=
  IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W V ∧
    ∀ (W' : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V' : Matrix (Fin M_RF) (Fin M_RF) ℂ),
      IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W' V' → objP12 P W V ≤ objP12 P W' V'

lemma isOptimalP12Relaxed_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ)
    (hEH : Fin L → Fin M → ℂ) (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ)
    (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) :
    IsOptimalP12Relaxed hID hEH σSq η Cbar Qbar P W V =
      (IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W V ∧
        ∀ (W' : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V' : Matrix (Fin M_RF) (Fin M_RF) ℂ),
          IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W' V' →
            objP12 P W V ≤ objP12 P W' V') := by rfl

@[simp, grind =] lemma isOptimalP12Relaxed_iff {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ}
    {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ}
    {P : Matrix (Fin M) (Fin M_RF) ℂ} {W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    {V : Matrix (Fin M_RF) (Fin M_RF) ℂ} :
    IsOptimalP12Relaxed hID hEH σSq η Cbar Qbar P W V ↔
      IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W V ∧
        ∀ (W' : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V' : Matrix (Fin M_RF) (Fin M_RF) ℂ),
          IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W' V' →
            objP12 P W V ≤ objP12 P W' V' := by rfl

/-- Feasibility for the unrelaxed rank-one matrix problem `(P1.2)` (`rank (W k) = 1`). -/
def IsFeasibleP12 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) : Prop :=
  IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W V ∧ ∀ k : Fin K, (W k).rank = 1

lemma isFeasibleP12_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) :
    IsFeasibleP12 hID hEH σSq η Cbar Qbar P W V =
      (IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W V ∧ ∀ k : Fin K, (W k).rank = 1) := by rfl

@[simp, grind =] lemma isFeasibleP12_iff {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ}
    {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ}
    {P : Matrix (Fin M) (Fin M_RF) ℂ} {W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    {V : Matrix (Fin M_RF) (Fin M_RF) ℂ} :
    IsFeasibleP12 hID hEH σSq η Cbar Qbar P W V ↔
      IsFeasibleP12Relaxed hID hEH σSq η Cbar Qbar P W V ∧ ∀ k : Fin K, (W k).rank = 1 := by rfl

/-- Global optimality for the unrelaxed rank-one matrix problem `(P1.2)`. -/
def IsOptimalP12 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) : Prop :=
  IsFeasibleP12 hID hEH σSq η Cbar Qbar P W V ∧
    ∀ (W' : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V' : Matrix (Fin M_RF) (Fin M_RF) ℂ),
      IsFeasibleP12 hID hEH σSq η Cbar Qbar P W' V' → objP12 P W V ≤ objP12 P W' V'

lemma isOptimalP12_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V : Matrix (Fin M_RF) (Fin M_RF) ℂ) :
    IsOptimalP12 hID hEH σSq η Cbar Qbar P W V =
      (IsFeasibleP12 hID hEH σSq η Cbar Qbar P W V ∧
        ∀ (W' : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V' : Matrix (Fin M_RF) (Fin M_RF) ℂ),
          IsFeasibleP12 hID hEH σSq η Cbar Qbar P W' V' → objP12 P W V ≤ objP12 P W' V') := by rfl

@[simp, grind =] lemma isOptimalP12_iff {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ}
    {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ}
    {P : Matrix (Fin M) (Fin M_RF) ℂ} {W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ}
    {V : Matrix (Fin M_RF) (Fin M_RF) ℂ} :
    IsOptimalP12 hID hEH σSq η Cbar Qbar P W V ↔
      IsFeasibleP12 hID hEH σSq η Cbar Qbar P W V ∧
        ∀ (W' : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) (V' : Matrix (Fin M_RF) (Fin M_RF) ℂ),
          IsFeasibleP12 hID hEH σSq η Cbar Qbar P W' V' → objP12 P W V ≤ objP12 P W' V' := by rfl

/-- Piecewise Hermitian constraint matrix $\bar{\mathbf{A}}_{m, k}$ of the no-energy-beam separable
SDP `(P1.3)` over `m : Fin K ⊕ Fin L` and `k : Fin K`. -/
noncomputable def constraintMatP13 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ)
    (hEH : Fin L → Fin M → ℂ) (Cbar : Fin K → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (m : Fin K ⊕ Fin L) (k : Fin K) : Matrix (Fin M_RF) (Fin M_RF) ℂ :=
  match m with
  | Sum.inl n =>
      if k = n then (sinrThresh (Cbar n))⁻¹ • effMat P (hID n) else -effMat P (hID n)
  | Sum.inr l => effMat P (hEH l)

@[simp] lemma constraintMatP13_inl {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ)
    (hEH : Fin L → Fin M → ℂ) (Cbar : Fin K → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (n k : Fin K) :
    constraintMatP13 hID hEH Cbar P (Sum.inl n) k =
      if k = n then (sinrThresh (Cbar n))⁻¹ • effMat P (hID n) else -effMat P (hID n) := by rfl

@[simp] lemma constraintMatP13_inr {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ)
    (hEH : Fin L → Fin M → ℂ) (Cbar : Fin K → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (l : Fin L) (k : Fin K) :
    constraintMatP13 hID hEH Cbar P (Sum.inr l) k = effMat P (hEH l) := by rfl

/-- Right-hand side threshold $\bar{a}_m$ of `(P1.3)` over `m : Fin K ⊕ Fin L`. -/
noncomputable def rhsP13 {K L : ℕ} (σSq η : ℝ) (Qbar : Fin L → ℝ) (m : Fin K ⊕ Fin L) : ℝ :=
  match m with
  | Sum.inl _ => σSq
  | Sum.inr l => Qbar l / η

@[simp] lemma rhsP13_inl {K L : ℕ} (σSq η : ℝ) (Qbar : Fin L → ℝ) (n : Fin K) :
    rhsP13 (L := L) σSq η Qbar (Sum.inl n) = σSq := by rfl

@[simp] lemma rhsP13_inr {K L : ℕ} (σSq η : ℝ) (Qbar : Fin L → ℝ) (l : Fin L) :
    rhsP13 (K := K) σSq η Qbar (Sum.inr l) = Qbar l / η := by rfl

/-- Canonical `Optimization.SeparableHermitianSDP` representation of the rank-relaxed
no-dedicated-energy-beam problem `(P1.3)` and its conic dual `(P1.4)`. -/
noncomputable def sdpP13 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ) :
    Optimization.SeparableHermitianSDP (Fin K) (Fin K ⊕ Fin L) (fun _ ↦ Fin M_RF) where
  cost := fun _ ↦ analogGram P
  constraint := constraintMatP13 hID hEH Cbar P
  rhs := rhsP13 σSq η Qbar

@[simp] lemma sdpP13_cost {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (k : Fin K) :
    (sdpP13 hID hEH σSq η Cbar Qbar P).cost k = analogGram P := by rfl

@[simp] lemma sdpP13_constraint {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ)
    (hEH : Fin L → Fin M → ℂ) (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (m : Fin K ⊕ Fin L) (k : Fin K) :
    (sdpP13 hID hEH σSq η Cbar Qbar P).constraint m k = constraintMatP13 hID hEH Cbar P m k := by
  rfl

@[simp] lemma sdpP13_rhs {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (m : Fin K ⊕ Fin L) :
    (sdpP13 hID hEH σSq η Cbar Qbar P).rhs m = rhsP13 σSq η Qbar m := by rfl

/-- Every cost and constraint matrix of `sdpP13` is Hermitian. -/
theorem isHermitian_sdpP13 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ) :
    (sdpP13 hID hEH σSq η Cbar Qbar P).IsHermitian := by
  rw [Optimization.SeparableHermitianSDP.isHermitian_iff]
  refine ⟨fun _ ↦ isHermitian_analogGram P, fun m k ↦ ?_⟩
  cases m with
  | inl n =>
      simp only [sdpP13_constraint, constraintMatP13_inl]
      split_ifs
      · ext i j
        have hH := congrFun (congrFun (isHermitian_effMat P (hID n)) i) j
        simpa [Matrix.conjTranspose_apply, Complex.real_smul] using
          congrArg (fun z : ℂ ↦ (((sinrThresh (Cbar n))⁻¹ : ℝ) : ℂ) * z) hH
      · exact (isHermitian_effMat P (hID n)).neg
  | inr l =>
      simpa [sdpP13_constraint, constraintMatP13_inr] using isHermitian_effMat P (hEH l)

/-- Primal feasibility of `W` for `(P1.3)` coincides with `(sdpP13 ...).IsPrimalFeasible W`. -/
def IsFeasibleP13 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) : Prop :=
  (sdpP13 hID hEH σSq η Cbar Qbar P).IsPrimalFeasible W

lemma isFeasibleP13_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) :
    IsFeasibleP13 hID hEH σSq η Cbar Qbar P W =
      (sdpP13 hID hEH σSq η Cbar Qbar P).IsPrimalFeasible W := by rfl

@[simp, grind =] lemma isFeasibleP13_iff {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ}
    {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ}
    {P : Matrix (Fin M) (Fin M_RF) ℂ} {W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ} :
    IsFeasibleP13 hID hEH σSq η Cbar Qbar P W ↔
      (sdpP13 hID hEH σSq η Cbar Qbar P).IsPrimalFeasible W := by rfl

/-- Primal optimality of `W` for `(P1.3)` coincides with `(sdpP13 ...).IsPrimalOptimal W`. -/
def IsOptimalP13 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) : Prop :=
  (sdpP13 hID hEH σSq η Cbar Qbar P).IsPrimalOptimal W

lemma isOptimalP13_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ) :
    IsOptimalP13 hID hEH σSq η Cbar Qbar P W =
      (sdpP13 hID hEH σSq η Cbar Qbar P).IsPrimalOptimal W := by rfl

@[simp, grind =] lemma isOptimalP13_iff {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ}
    {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ}
    {P : Matrix (Fin M) (Fin M_RF) ℂ} {W : Fin K → Matrix (Fin M_RF) (Fin M_RF) ℂ} :
    IsOptimalP13 hID hEH σSq η Cbar Qbar P W ↔
      (sdpP13 hID hEH σSq η Cbar Qbar P).IsPrimalOptimal W := by rfl

/-- Dual objective $\sum_m y_m \bar{a}_m$ of `(P1.4)`. -/
noncomputable def dualObjP14 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (y : Fin K ⊕ Fin L → ℝ) : ℝ :=
  (sdpP13 hID hEH σSq η Cbar Qbar P).dualObjective y

lemma dualObjP14_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (y : Fin K ⊕ Fin L → ℝ) :
    dualObjP14 hID hEH σSq η Cbar Qbar P y =
      (sdpP13 hID hEH σSq η Cbar Qbar P).dualObjective y := by rfl

/-- Dual slack matrix $\bar{\mathbf{P}}^{\mathrm{g}} - \sum_m y_m \bar{\mathbf{A}}_{m, k}$ of
`(P1.4)`. -/
noncomputable def dualSlackP14 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ)
    (hEH : Fin L → Fin M → ℂ) (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ)
    (P : Matrix (Fin M) (Fin M_RF) ℂ) (y : Fin K ⊕ Fin L → ℝ) (k : Fin K) :
    Matrix (Fin M_RF) (Fin M_RF) ℂ :=
  (sdpP13 hID hEH σSq η Cbar Qbar P).dualSlack y k

lemma dualSlackP14_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (y : Fin K ⊕ Fin L → ℝ) (k : Fin K) :
    dualSlackP14 hID hEH σSq η Cbar Qbar P y k =
      (sdpP13 hID hEH σSq η Cbar Qbar P).dualSlack y k := by rfl

/-- Dual feasibility of `y` for `(P1.4)` (nonnegative multipliers and PSD dual slacks). -/
def IsFeasibleP14 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (y : Fin K ⊕ Fin L → ℝ) : Prop :=
  (sdpP13 hID hEH σSq η Cbar Qbar P).IsDualFeasible y

lemma isFeasibleP14_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (y : Fin K ⊕ Fin L → ℝ) :
    IsFeasibleP14 hID hEH σSq η Cbar Qbar P y =
      (sdpP13 hID hEH σSq η Cbar Qbar P).IsDualFeasible y := by rfl

@[simp, grind =] lemma isFeasibleP14_iff {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ}
    {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ}
    {P : Matrix (Fin M) (Fin M_RF) ℂ} {y : Fin K ⊕ Fin L → ℝ} :
    IsFeasibleP14 hID hEH σSq η Cbar Qbar P y ↔
      (sdpP13 hID hEH σSq η Cbar Qbar P).IsDualFeasible y := by rfl

/-- Dual optimality of `y` for `(P1.4)`. -/
def IsOptimalP14 {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (y : Fin K ⊕ Fin L → ℝ) : Prop :=
  (sdpP13 hID hEH σSq η Cbar Qbar P).IsDualOptimal y

lemma isOptimalP14_def {M M_RF K L : ℕ} (hID : Fin K → Fin M → ℂ) (hEH : Fin L → Fin M → ℂ)
    (σSq η : ℝ) (Cbar : Fin K → ℝ) (Qbar : Fin L → ℝ) (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (y : Fin K ⊕ Fin L → ℝ) :
    IsOptimalP14 hID hEH σSq η Cbar Qbar P y =
      (sdpP13 hID hEH σSq η Cbar Qbar P).IsDualOptimal y := by rfl

@[simp, grind =] lemma isOptimalP14_iff {M M_RF K L : ℕ} {hID : Fin K → Fin M → ℂ}
    {hEH : Fin L → Fin M → ℂ} {σSq η : ℝ} {Cbar : Fin K → ℝ} {Qbar : Fin L → ℝ}
    {P : Matrix (Fin M) (Fin M_RF) ℂ} {y : Fin K ⊕ Fin L → ℝ} :
    IsOptimalP14 hID hEH σSq η Cbar Qbar P y ↔
      (sdpP13 hID hEH σSq η Cbar Qbar P).IsDualOptimal y := by rfl

end MatrixSDPFormulations

end Papers.arxiv_2305_03775
