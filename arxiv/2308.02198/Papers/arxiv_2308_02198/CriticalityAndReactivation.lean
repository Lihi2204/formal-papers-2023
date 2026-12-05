module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Franceschini, Claudia Zoccarato,
   Selena Baldan, Matteo Frigo, Massimiliano Ferronato, Carlo Janna, Giovanni Isotton, Pietro
   Teatini, "Unexpected fault activation due to underground gas storage in produced reservoirs.
   Part I: Mathematical model and mechanisms", arXiv:2308.02198,
   https://arxiv.org/abs/2308.02198. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02198.ContactKinematics
public import Papers.arxiv_2308_02198.SlipWeakening

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fault Criticality Index, Rotliegend Stress Regime, and Stress-Reversal Reactivation

Formalization under standard Lean axioms of the fault criticality index, the 3D conceptual
Rotliegend stratigraphic and fault-orientation model, and the plastic shear stress redistribution
mechanism responsible for unexpected fault reactivation during cushion gas injection (CGI) and
underground gas storage (UGS) in `arXiv:2308.02198`:

1. **Fault criticality index $\chi$ (`03_NumRes.tex` Eq. (24))**:
   `Papers.arxiv_2308_02198.criticalityIndex` and
   `Papers.arxiv_2308_02198.coulombCriticalityIndex`, unit-interval enclosure $\chi \in [0, 1]$
   under Coulomb's yield bound (`Papers.arxiv_2308_02198.criticalityIndex_mem_Icc`),
   exact characterizations of $\chi = 0$ (safest zero-shear state) and $\chi = 1$ (plastic sliding
   threshold, `Papers.arxiv_2308_02198.criticalityIndex_eq_one_of_isCoulombFriction_of_ne_zero`),
   and strict amplification under slip weakening
   (`Papers.arxiv_2308_02198.criticalityIndex_slipWeakening_lt`).
2. **Stratigraphic formation elastic parameters (`03_NumRes.tex` Table 1)**:
   `Papers.arxiv_2308_02198.StratigraphicLayer` with densities, Young moduli, Poisson ratios,
   Lamé shear moduli (`Papers.arxiv_2308_02198.layerShearModulus`), and Lamé first parameters
   (`Papers.arxiv_2308_02198.layerLameFirstParam`), proving positivity across all five formations
   and stiffness contrast between the Upper Rotliegend reservoir and the Zechstein salt caprock.
3. **Undisturbed lithostatic stress regime and fault orientation analysis (`03_NumRes.tex`
   Sections 3.1, 3.3, and 4.2)**:
   `Papers.arxiv_2308_02198.principalStressTensor`, Rotliegend principal effective stresses at
   $z = -2100$ m, vertical faults F3 and F4/F5 versus $\pm 10^\circ$-dipping faults F1/F2
   (`Papers.arxiv_2308_02198.dippingFaultNormal`), proof that vertical faults F4/F5 carry higher
   initial normal compression than F3 (`|σ_H| > |σ_h|`) with zero initial shear ($\chi = 0$),
   proof that inclined faults F1/F2 carry strictly positive initial shear traction due to dip, and
   reflection-symmetry vanishing of shear traction and criticality $\chi = 0$ on central fault F3
   across all loading steps
   (`Papers.arxiv_2308_02198.criticalityIndex_faultF3_eq_zero_of_reflectX_antisymm`).
4. **Plastic stress redistribution and shear-reversal reactivation mechanism (`03_NumRes.tex`
   Section 4.2–4.3)**:
   return-mapping shear truncation `Papers.arxiv_2308_02198.plasticTruncate`, irreversible
   plastic shear relaxation during primary production (PP), mid-CGI zero-shear crossing
   (`Papers.arxiv_2308_02198.mid_cgi_shear_zero`), opposite-sign shear stress reversal at full
   pressure recovery to $p_i$ (`Papers.arxiv_2308_02198.cgi_shear_sign_reversal`), and
   unexpected reactivation at undisturbed pore pressure
   (`Papers.arxiv_2308_02198.unexpected_cgi_reactivation` and
   `Papers.arxiv_2308_02198.unexpected_cgi_reactivation_slipWeakening`).

## Main declarations

- `Papers.arxiv_2308_02198.criticalityIndex`,
  `Papers.arxiv_2308_02198.coulombCriticalityIndex`,
  `Papers.arxiv_2308_02198.criticalityIndex_mem_Icc`,
  `Papers.arxiv_2308_02198.criticalityIndex_eq_zero_iff`,
  `Papers.arxiv_2308_02198.criticalityIndex_eq_one_iff`,
  `Papers.arxiv_2308_02198.criticalityIndex_eq_one_of_isCoulombFriction_of_ne_zero`,
  `Papers.arxiv_2308_02198.criticalityIndex_slipWeakening_lt`.
- `Papers.arxiv_2308_02198.StratigraphicLayer`,
  `Papers.arxiv_2308_02198.layerDensity`, `Papers.arxiv_2308_02198.layerYoungModulus`,
  `Papers.arxiv_2308_02198.layerPoissonRatio`, `Papers.arxiv_2308_02198.layerShearModulus`,
  `Papers.arxiv_2308_02198.layerLameFirstParam`,
  `Papers.arxiv_2308_02198.reservoirRotliegend_softer_than_caprock`.
- `Papers.arxiv_2308_02198.principalStressTensor`,
  `Papers.arxiv_2308_02198.faultF3Normal`, `Papers.arxiv_2308_02198.faultF4Normal`,
  `Papers.arxiv_2308_02198.dippingFaultNormal`,
  `Papers.arxiv_2308_02198.rotliegend_faultF4_more_compressed_than_faultF3`,
  `Papers.arxiv_2308_02198.rotliegend_dippingFault_initial_shear_pos`,
  `Papers.arxiv_2308_02198.criticalityIndex_faultF3_eq_zero_of_reflectX_antisymm`.
- `Papers.arxiv_2308_02198.plasticTruncate`,
  `Papers.arxiv_2308_02198.mid_cgi_shear_zero`,
  `Papers.arxiv_2308_02198.cgi_shear_sign_reversal`,
  `Papers.arxiv_2308_02198.unexpected_cgi_reactivation`,
  `Papers.arxiv_2308_02198.unexpected_cgi_reactivation_slipWeakening`.

## Source correspondence

- `03_NumRes.tex`, Sections 3 and 4 (lines 1–408):
  - Fault system geometry F1–F5 (lines 34–55): `Papers.arxiv_2308_02198.faultF3Normal`,
    `Papers.arxiv_2308_02198.faultF4Normal`, `Papers.arxiv_2308_02198.dippingFaultNormal`.
  - Criticality index `\label{eq:chi}` (lines 76–83, 176–183):
    `Papers.arxiv_2308_02198.criticalityIndex`,
    `Papers.arxiv_2308_02198.coulombCriticalityIndex`,
    `Papers.arxiv_2308_02198.criticalityIndex_mem_Icc`,
    `Papers.arxiv_2308_02198.criticalityIndex_eq_one_of_isCoulombFriction_of_ne_zero`.
  - Formation parameters `\label{tab:params}` (lines 127–141):
    `Papers.arxiv_2308_02198.StratigraphicLayer`,
    `Papers.arxiv_2308_02198.layerShearModulus`, `Papers.arxiv_2308_02198.layerLameFirstParam`,
    `Papers.arxiv_2308_02198.reservoirRotliegend_softer_than_caprock`.
  - Initial principal effective stress regime (lines 149–169, 318):
    `Papers.arxiv_2308_02198.principalStressTensor`,
    `Papers.arxiv_2308_02198.rotliegend_faultF4_more_compressed_than_faultF3`,
    `Papers.arxiv_2308_02198.rotliegend_dippingFault_initial_shear_pos`.
  - Central fault F3 symmetry invariance (line 248):
    `Papers.arxiv_2308_02198.criticalityIndex_faultF3_eq_zero_of_reflectX_antisymm`.
  - Stress-reversal reactivation mechanism in PP, CGI, and UGS (lines 290–338, 376–407):
    `Papers.arxiv_2308_02198.plasticTruncate`,
    `Papers.arxiv_2308_02198.mid_cgi_shear_zero`,
    `Papers.arxiv_2308_02198.cgi_shear_sign_reversal`,
    `Papers.arxiv_2308_02198.unexpected_cgi_reactivation`,
    `Papers.arxiv_2308_02198.unexpected_cgi_reactivation_slipWeakening`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_02198

noncomputable section

open Matrix
open scoped InnerProductSpace

/-! ### 1. Fault Criticality Index -/

section CriticalityIndex

variable {d : ℕ}

/-- Fault criticality index $\chi = \|\vec{t}_T\|_2 / \tau_{\max}$ (`03_NumRes.tex` Eq. (24),
lines 77–80). -/
def criticalityIndex (tT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) : ℝ :=
  ‖tT‖ / τMax

theorem criticalityIndex_def (tT : EuclideanSpace ℝ (Fin d)) (τMax : ℝ) :
    criticalityIndex tT τMax = ‖tT‖ / τMax := rfl

/-- Coulomb criticality index $\chi = \|\vec{t}_T\|_2 / (c - t_N \tan\varphi)$ in terms of
cohesion $c$, normal traction $t_N$, friction angle $\varphi$, and tangential traction $\vec{t}_T$.
-/
def coulombCriticalityIndex (c tN φ : ℝ) (tT : EuclideanSpace ℝ (Fin d)) : ℝ :=
  criticalityIndex tT (coulombYield c tN φ)

theorem coulombCriticalityIndex_def (c tN φ : ℝ) (tT : EuclideanSpace ℝ (Fin d)) :
    coulombCriticalityIndex c tN φ tT = criticalityIndex tT (coulombYield c tN φ) := rfl

@[simp, grind =]
theorem criticalityIndex_zero_left (τMax : ℝ) :
    criticalityIndex (0 : EuclideanSpace ℝ (Fin d)) τMax = 0 := by
  simp [criticalityIndex_def]

@[simp, grind =]
theorem criticalityIndex_zero_right (tT : EuclideanSpace ℝ (Fin d)) :
    criticalityIndex tT 0 = 0 := by
  simp [criticalityIndex_def]

/-- Nonnegativity of `criticalityIndex tT τMax` whenever `0 ≤ τMax`. -/
theorem criticalityIndex_nonneg (tT : EuclideanSpace ℝ (Fin d)) {τMax : ℝ} (hτ : 0 ≤ τMax) :
    0 ≤ criticalityIndex tT τMax :=
  div_nonneg (norm_nonneg tT) hτ

/-- Upper bound `criticalityIndex tT τMax ≤ 1` under Coulomb's yield inequality `‖tT‖ ≤ τMax`
when `0 < τMax`. -/
theorem criticalityIndex_le_one {tT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (hτ : 0 < τMax) (hyield : ‖tT‖ ≤ τMax) :
    criticalityIndex tT τMax ≤ 1 :=
  (div_le_one hτ).mpr hyield

/-- Unit-interval enclosure $\chi \in [0, 1]$ (`03_NumRes.tex` line 82) for any admissible shear
traction $\|t_T\|_2 \le \tau_{\max}$ with $\tau_{\max} > 0$. -/
theorem criticalityIndex_mem_Icc {tT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (hτ : 0 < τMax) (hyield : ‖tT‖ ≤ τMax) :
    criticalityIndex tT τMax ∈ Set.Icc 0 1 :=
  ⟨criticalityIndex_nonneg tT hτ.le, criticalityIndex_le_one hτ hyield⟩

/-- Safest-condition characterization (`03_NumRes.tex` lines 82–83): for $\tau_{\max} \ne 0$,
$\chi = 0$ if and only if tangential shear traction vanishes ($\vec{t}_T = 0$). -/
theorem criticalityIndex_eq_zero_iff (tT : EuclideanSpace ℝ (Fin d)) {τMax : ℝ} (hτ : τMax ≠ 0) :
    criticalityIndex tT τMax = 0 ↔ tT = 0 := by
  rw [criticalityIndex_def, div_eq_zero_iff, norm_eq_zero]
  exact or_iff_left hτ

/-- Plastic-sliding threshold characterization (`03_NumRes.tex` lines 82–83): for
$\tau_{\max} \ne 0$, $\chi = 1$ if and only if $\|\vec{t}_T\|_2 = \tau_{\max}$. -/
theorem criticalityIndex_eq_one_iff (tT : EuclideanSpace ℝ (Fin d)) {τMax : ℝ} (hτ : τMax ≠ 0) :
    criticalityIndex tT τMax = 1 ↔ ‖tT‖ = τMax :=
  div_eq_one_iff_eq hτ

/-- Active sliding requires $\chi = 1$ (`03_NumRes.tex` line 180): if $\tau_{\max} > 0$,
$\Delta \vec{g}_T \ne 0$, and `IsCoulombFriction tT dgT τMax`, then $\chi = 1$. -/
theorem criticalityIndex_eq_one_of_isCoulombFriction_of_ne_zero
    {tT dgT : EuclideanSpace ℝ (Fin d)} {τMax : ℝ}
    (hτ : 0 < τMax) (hdg : dgT ≠ 0) (hCoul : IsCoulombFriction tT dgT τMax) :
    criticalityIndex tT τMax = 1 :=
  (criticalityIndex_eq_one_iff tT hτ.ne').mpr (norm_eq_of_isCoulombFriction_of_ne_zero hdg hCoul)

/-- Weakening monotonicity: reducing shear strength from $\tau_{\max,s}$ to $\tau_{\max,d} > 0$
never decreases the criticality index $\chi$. -/
theorem criticalityIndex_slipWeakening_le (tT : EuclideanSpace ℝ (Fin d))
    {τMaxD τMaxS : ℝ} (hD : 0 < τMaxD) (hle : τMaxD ≤ τMaxS) :
    criticalityIndex tT τMaxS ≤ criticalityIndex tT τMaxD :=
  div_le_div_of_nonneg_left (norm_nonneg tT) hD hle

/-- Strict criticality amplification under slip weakening: for nonzero shear traction
$\vec{t}_T \ne 0$, strictly reducing shear strength $0 < \tau_{\max,d} < \tau_{\max,s}$ strictly
increases $\chi$. -/
theorem criticalityIndex_slipWeakening_lt {tT : EuclideanSpace ℝ (Fin d)} (htT : tT ≠ 0)
    {τMaxD τMaxS : ℝ} (hD : 0 < τMaxD) (hlt : τMaxD < τMaxS) :
    criticalityIndex tT τMaxS < criticalityIndex tT τMaxD :=
  div_lt_div_of_pos_left (norm_pos_iff.mpr htT) hD hlt

end CriticalityIndex

/-! ### 2. Stratigraphic Formation Parameters (`03_NumRes.tex` Table 1) -/

section StratigraphicParameters

/-- Five stratigraphic layers of the 3D Rotliegend UGS conceptual model (`03_NumRes.tex` Table
1, lines 127–141). -/
inductive StratigraphicLayer : Type
  | overburden
  | upperZechsteinSalt
  | lowerZechsteinSalt
  | reservoirRotliegend
  | underburden
  deriving DecidableEq, Repr

/-- Bulk mass density $\rho$ [$\mathrm{kg/m^3}$] of each stratigraphic layer (`Table 1`). -/
def layerDensity : StratigraphicLayer → ℝ
  | .overburden => 2200
  | .upperZechsteinSalt => 2100
  | .lowerZechsteinSalt => 2100
  | .reservoirRotliegend => 2400
  | .underburden => 2600

/-- Young's modulus $E$ [GPa] of each stratigraphic layer (`Table 1`). -/
def layerYoungModulus : StratigraphicLayer → ℝ
  | .overburden => 10
  | .upperZechsteinSalt => 35
  | .lowerZechsteinSalt => 20
  | .reservoirRotliegend => 11
  | .underburden => 30

/-- Poisson's ratio $\nu$ [-] of each stratigraphic layer (`Table 1`). -/
def layerPoissonRatio : StratigraphicLayer → ℝ
  | .overburden => 1 / 4
  | .upperZechsteinSalt => 3 / 10
  | .lowerZechsteinSalt => 3 / 10
  | .reservoirRotliegend => 3 / 20
  | .underburden => 1 / 5

/-- Lamé shear modulus $\mu_s = E / (2 (1 + \nu))$ [GPa] of each stratigraphic layer via
`Elasticity.shearModulus`. -/
def layerShearModulus (l : StratigraphicLayer) : ℝ :=
  Elasticity.shearModulus (layerYoungModulus l) (layerPoissonRatio l)

/-- Lamé first parameter $\lambda = E \nu / ((1 + \nu) (1 - 2 \nu))$ [GPa] of each stratigraphic
layer via `Elasticity.lameFirstParam`. -/
def layerLameFirstParam (l : StratigraphicLayer) : ℝ :=
  Elasticity.lameFirstParam (layerYoungModulus l) (layerPoissonRatio l)

/-- Every stratigraphic layer has strictly positive bulk density. -/
theorem layerDensity_pos (l : StratigraphicLayer) : 0 < layerDensity l := by
  cases l <;> norm_num [layerDensity]

/-- Every stratigraphic layer has strictly positive Young's modulus. -/
theorem layerYoungModulus_pos (l : StratigraphicLayer) : 0 < layerYoungModulus l := by
  cases l <;> norm_num [layerYoungModulus]

/-- Every stratigraphic layer has Poisson's ratio $\nu \in (0, 1/2)$. -/
theorem layerPoissonRatio_mem_Ioo (l : StratigraphicLayer) :
    layerPoissonRatio l ∈ Set.Ioo 0 (1 / 2) := by
  cases l <;> constructor <;> norm_num [layerPoissonRatio]

/-- Every stratigraphic layer has strictly positive Lamé shear modulus $\mu_s > 0$. -/
theorem layerShearModulus_pos (l : StratigraphicLayer) : 0 < layerShearModulus l :=
  Elasticity.shearModulus_pos (layerYoungModulus_pos l)
    (by linarith [(layerPoissonRatio_mem_Ioo l).1])

/-- Every stratigraphic layer has strictly positive Lamé first parameter $\lambda > 0$. -/
theorem layerLameFirstParam_pos (l : StratigraphicLayer) : 0 < layerLameFirstParam l :=
  Elasticity.lameFirstParam_pos (layerYoungModulus_pos l)
    (layerPoissonRatio_mem_Ioo l).1 (layerPoissonRatio_mem_Ioo l).2

/-- Reservoir-to-caprock stiffness contrast (`Table 1`): the Upper Rotliegend reservoir
($E = 11$ GPa) is strictly softer than both Upper Zechstein Salt ($E = 35$ GPa) and Lower
Zechstein Salt ($E = 20$ GPa). -/
theorem reservoirRotliegend_softer_than_caprock :
    layerYoungModulus .reservoirRotliegend < layerYoungModulus .upperZechsteinSalt ∧
      layerYoungModulus .reservoirRotliegend < layerYoungModulus .lowerZechsteinSalt := by
  constructor <;> norm_num [layerYoungModulus]

end StratigraphicParameters

/-! ### 3. Undisturbed Lithostatic Principal Stress Regime and Fault Orientation Analysis -/

section LithostaticStressAndFaults

/-- Principal effective stress tensor $\sigma = \mathrm{diag}(\sigma_h, \sigma_H, \sigma_v)$
aligned with the Cartesian axes $x, y, z$ (`03_NumRes.tex` lines 156–159). -/
def principalStressTensor (σh σH σv : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![σh, σH, σv]

theorem principalStressTensor_def (σh σH σv : ℝ) :
    principalStressTensor σh σH σv = Matrix.diagonal ![σh, σH, σv] := rfl

/-- Initial vertical effective stress $\sigma_v = -25.4$ MPa at reservoir average depth
$z = -2100$ m (`03_NumRes.tex` line 159). -/
def rotliegendSigmaV : ℝ := -127 / 5

/-- Initial minimum horizontal effective stress $\sigma_h = -18.8$ MPa at $z = -2100$ m
(`03_NumRes.tex` line 160). -/
def rotliegendSigmaHMin : ℝ := -94 / 5

/-- Initial maximum horizontal effective stress $\sigma_H = -21.1$ MPa at $z = -2100$ m
(`03_NumRes.tex` line 160). -/
def rotliegendSigmaHMax : ℝ := -211 / 10

/-- Fault cohesion $c = 2$ MPa in both simulation scenarios (`03_NumRes.tex` line 168). -/
def rotliegendCohesion : ℝ := 2

/-- Unit normal $\vec{n}_{F3} = e_x$ to the vertical central fault F3 (`03_NumRes.tex` lines 35,
99–101). -/
def faultF3Normal : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- Unit normal $\vec{n}_{F4} = e_y$ to the vertical lateral faults F4 and F5 (`03_NumRes.tex`
lines 34, 99–100, 151–152). -/
def faultF4Normal : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

/-- Unit normal $\vec{n}(\theta) = (\cos\theta, 0, \sin\theta)$ to the bounding faults F1 and F2
parallel to the $y$-axis and inclined by dip angle $\theta$ with respect to the vertical $z$-axis
(`03_NumRes.tex` lines 36–38, $\theta = \pm 10^\circ$). -/
def dippingFaultNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ, 0, Real.sin θ]

theorem norm_faultF3Normal : ‖faultF3Normal‖ = 1 := by
  simp [faultF3Normal, EuclideanSpace.single]

theorem norm_faultF4Normal : ‖faultF4Normal‖ = 1 := by
  simp [faultF4Normal, EuclideanSpace.single]

/-- `dippingFaultNormal θ` is a unit vector for every dip angle $\theta \in \mathbb{R}$. -/
theorem norm_dippingFaultNormal (θ : ℝ) : ‖dippingFaultNormal θ‖ = 1 := by
  have hsq : ‖dippingFaultNormal θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [dippingFaultNormal]
  nlinarith [norm_nonneg (dippingFaultNormal θ)]

/-- Traction vector $\sigma \vec{n}_{F3} = \sigma_h e_x$ on central fault F3. -/
theorem toEuclideanLin_principalStress_faultF3 (σh σH σv : ℝ) :
    Matrix.toEuclideanLin (principalStressTensor σh σH σv) faultF3Normal = σh • faultF3Normal := by
  ext i
  change ((principalStressTensor σh σH σv).mulVec
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) i = _
  fin_cases i <;> simp [principalStressTensor, Matrix.mulVec, dotProduct,
    faultF3Normal, EuclideanSpace.single]

/-- Traction vector $\sigma \vec{n}_{F4} = \sigma_H e_y$ on lateral faults F4 and F5. -/
theorem toEuclideanLin_principalStress_faultF4 (σh σH σv : ℝ) :
    Matrix.toEuclideanLin (principalStressTensor σh σH σv) faultF4Normal = σH • faultF4Normal := by
  ext i
  change ((principalStressTensor σh σH σv).mulVec
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) i = _
  fin_cases i <;> simp [principalStressTensor, Matrix.mulVec, dotProduct,
    faultF4Normal, EuclideanSpace.single]

/-- Initial normal traction on vertical fault F3 equals $\sigma_h$. -/
@[simp]
theorem normalComp_principalStress_faultF3 (σh σH σv : ℝ) :
    normalComp faultF3Normal
      (Matrix.toEuclideanLin (principalStressTensor σh σH σv) faultF3Normal) = σh := by
  rw [toEuclideanLin_principalStress_faultF3, normalComp_smul,
    normalComp_self_of_norm_eq_one norm_faultF3Normal, mul_one]

/-- Initial normal traction on vertical faults F4 and F5 equals $\sigma_H$. -/
@[simp]
theorem normalComp_principalStress_faultF4 (σh σH σv : ℝ) :
    normalComp faultF4Normal
      (Matrix.toEuclideanLin (principalStressTensor σh σH σv) faultF4Normal) = σH := by
  rw [toEuclideanLin_principalStress_faultF4, normalComp_smul,
    normalComp_self_of_norm_eq_one norm_faultF4Normal, mul_one]

/-- Initial tangential shear traction on vertical fault F3 vanishes identically. -/
@[simp]
theorem tangentialComp_principalStress_faultF3 (σh σH σv : ℝ) :
    tangentialComp faultF3Normal
      (Matrix.toEuclideanLin (principalStressTensor σh σH σv) faultF3Normal) = 0 := by
  rw [toEuclideanLin_principalStress_faultF3, tangentialComp_smul_normal norm_faultF3Normal]

/-- Initial tangential shear traction on vertical faults F4 and F5 vanishes identically. -/
@[simp]
theorem tangentialComp_principalStress_faultF4 (σh σH σv : ℝ) :
    tangentialComp faultF4Normal
      (Matrix.toEuclideanLin (principalStressTensor σh σH σv) faultF4Normal) = 0 := by
  rw [toEuclideanLin_principalStress_faultF4, tangentialComp_smul_normal norm_faultF4Normal]

/-- Initial criticality index $\chi$ on vertical faults F3, F4, and F5 is identically zero. -/
theorem criticalityIndex_principalStress_faultF3_and_F4 (σh σH σv τMax : ℝ) :
    criticalityIndex
      (tangentialComp faultF3Normal
        (Matrix.toEuclideanLin (principalStressTensor σh σH σv) faultF3Normal)) τMax = 0 ∧
    criticalityIndex
      (tangentialComp faultF4Normal
        (Matrix.toEuclideanLin (principalStressTensor σh σH σv) faultF4Normal)) τMax = 0 := by
  simp

/-- Faults F4 and F5 carry strictly higher initial compressive normal stress than fault F3
(`03_NumRes.tex` Fig. 7 caption, lines 151–152: "Faults F4 and F5 are more loaded because of
their orthogonality to $\sigma_H$"). -/
theorem rotliegend_faultF4_more_compressed_than_faultF3 :
    |normalComp faultF3Normal
      (Matrix.toEuclideanLin
        (principalStressTensor rotliegendSigmaHMin rotliegendSigmaHMax rotliegendSigmaV)
        faultF3Normal)| <
    |normalComp faultF4Normal
      (Matrix.toEuclideanLin
        (principalStressTensor rotliegendSigmaHMin rotliegendSigmaHMax rotliegendSigmaV)
        faultF4Normal)| := by
  rw [normalComp_principalStress_faultF3, normalComp_principalStress_faultF4,
    rotliegendSigmaHMin, rotliegendSigmaHMax]
  norm_num

/-- Initial normal traction on inclined fault $\vec{n}(\theta) = (\cos\theta, 0, \sin\theta)$
equals $\sigma_h \cos^2\theta + \sigma_v \sin^2\theta$. -/
theorem normalComp_principalStress_dippingFault (σh σH σv θ : ℝ) :
    normalComp (dippingFaultNormal θ)
      (Matrix.toEuclideanLin (principalStressTensor σh σH σv) (dippingFaultNormal θ)) =
      σh * Real.cos θ ^ 2 + σv * Real.sin θ ^ 2 := by
  rw [normalComp_def, PiLp.inner_apply, Fin.sum_univ_three]
  simp [dippingFaultNormal, principalStressTensor, Matrix.toEuclideanLin,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Initial tangential shear traction vector on inclined fault
$\vec{n}(\theta) = (\cos\theta, 0, \sin\theta)$. -/
theorem tangentialComp_principalStress_dippingFault (σh σH σv θ : ℝ) :
    tangentialComp (dippingFaultNormal θ)
      (Matrix.toEuclideanLin (principalStressTensor σh σH σv) (dippingFaultNormal θ)) =
      WithLp.toLp 2
        ![(σh - σv) * Real.cos θ * Real.sin θ ^ 2, 0,
          (σv - σh) * Real.cos θ ^ 2 * Real.sin θ] := by
  ext i
  rw [tangentialComp_def, normalComp_principalStress_dippingFault]
  change ((principalStressTensor σh σH σv).mulVec (dippingFaultNormal θ).ofLp) i -
    (σh * Real.cos θ ^ 2 + σv * Real.sin θ ^ 2) * (dippingFaultNormal θ) i = _
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  fin_cases i <;>
    simp [dippingFaultNormal, principalStressTensor, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · linear_combination -(σh * Real.cos θ) * hcs
  · linear_combination -(σv * Real.sin θ) * hcs

/-- Euclidean norm of the initial shear traction on an inclined fault with dip $\theta$:
$\|\vec{t}_T\|_2 = |\sigma_v - \sigma_h| \, |\sin\theta \cos\theta|$. -/
theorem norm_tangentialComp_principalStress_dippingFault (σh σH σv θ : ℝ) :
    ‖tangentialComp (dippingFaultNormal θ)
      (Matrix.toEuclideanLin (principalStressTensor σh σH σv) (dippingFaultNormal θ))‖ =
      |σv - σh| * |Real.sin θ * Real.cos θ| := by
  have hsq :
      ‖tangentialComp (dippingFaultNormal θ)
        (Matrix.toEuclideanLin (principalStressTensor σh σH σv) (dippingFaultNormal θ))‖ ^ 2 =
        (|σv - σh| * |Real.sin θ * Real.cos θ|) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, tangentialComp_principalStress_dippingFault,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, RCLike.inner_apply, conj_trivial]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [mul_pow, sq_abs, sq_abs]
    linear_combination ((σv - σh) ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2) * hcs
  have hrhs : 0 ≤ |σv - σh| * |Real.sin θ * Real.cos θ| :=
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith [norm_nonneg (tangentialComp (dippingFaultNormal θ)
    (Matrix.toEuclideanLin (principalStressTensor σh σH σv) (dippingFaultNormal θ)))]

/-- Nonzero initial shear stress due to fault dip (`03_NumRes.tex` line 318: "The initial shear
stress differs from the null value because of the fault dip"): on fault F1 ($\theta = \pi / 18 =
10^\circ$) under the undisturbed Rotliegend stress regime, initial tangential shear traction and
criticality index are strictly positive (in contrast to $\chi = 0$ on vertical faults F3–F5). -/
theorem rotliegend_dippingFault_initial_shear_pos :
    0 < ‖tangentialComp (dippingFaultNormal (Real.pi / 18))
      (Matrix.toEuclideanLin
        (principalStressTensor rotliegendSigmaHMin rotliegendSigmaHMax rotliegendSigmaV)
        (dippingFaultNormal (Real.pi / 18)))‖ ∧
    0 < criticalityIndex
      (tangentialComp (dippingFaultNormal (Real.pi / 18))
        (Matrix.toEuclideanLin
          (principalStressTensor rotliegendSigmaHMin rotliegendSigmaHMax rotliegendSigmaV)
          (dippingFaultNormal (Real.pi / 18))))
      (coulombYield rotliegendCohesion
        (normalComp (dippingFaultNormal (Real.pi / 18))
          (Matrix.toEuclideanLin
            (principalStressTensor rotliegendSigmaHMin rotliegendSigmaHMax rotliegendSigmaV)
            (dippingFaultNormal (Real.pi / 18))))
        rotliegendPhiS) := by
  have hnorm_eq := norm_tangentialComp_principalStress_dippingFault
    rotliegendSigmaHMin rotliegendSigmaHMax rotliegendSigmaV (Real.pi / 18)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_pos : 0 < Real.pi / 18 := by linarith
  have hθ_lt : Real.pi / 18 < Real.pi / 2 := by linarith
  have hsin : 0 < Real.sin (Real.pi / 18) := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
  have hcos : 0 < Real.cos (Real.pi / 18) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hdiff : |rotliegendSigmaV - rotliegendSigmaHMin| = 33 / 5 := by
    rw [rotliegendSigmaV, rotliegendSigmaHMin]; norm_num
  have hnorm_pos : 0 < ‖tangentialComp (dippingFaultNormal (Real.pi / 18))
      (Matrix.toEuclideanLin
        (principalStressTensor rotliegendSigmaHMin rotliegendSigmaHMax rotliegendSigmaV)
        (dippingFaultNormal (Real.pi / 18)))‖ := by
    rw [hnorm_eq, hdiff]
    exact mul_pos (by norm_num) (abs_pos.mpr (mul_pos hsin hcos).ne')
  refine ⟨hnorm_pos, div_pos hnorm_pos ?_⟩
  refine coulombYield_pos (by norm_num [rotliegendCohesion]) ?_
    ⟨by rw [rotliegendPhiS_def]; linarith, by rw [rotliegendPhiS_def]; linarith⟩
  rw [normalComp_principalStress_dippingFault, rotliegendSigmaHMin, rotliegendSigmaV]
  nlinarith [sq_nonneg (Real.cos (Real.pi / 18)), sq_nonneg (Real.sin (Real.pi / 18)),
    Real.cos_sq_add_sin_sq (Real.pi / 18)]

/-- Reflection across the vertical symmetry plane $x = 0$ containing central fault F3. -/
def reflectX (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-v 0, v 1, v 2]

/-- Reflection symmetry invariance on central fault F3 (`03_NumRes.tex` line 248): whenever
reflection symmetry of the domain and compartment loading forces the traction vector $\vec{t}$ on F3
to satisfy `reflectX t = -t` (so its $y$- and $z$-components vanish), the tangential shear traction
and criticality index $\chi$ on F3 vanish identically at every loading step. -/
theorem criticalityIndex_faultF3_eq_zero_of_reflectX_antisymm
    {t : EuclideanSpace ℝ (Fin 3)} (hsymm : reflectX t = -t) (τMax : ℝ) :
    tangentialComp faultF3Normal t = 0 ∧
      criticalityIndex (tangentialComp faultF3Normal t) τMax = 0 := by
  have ht0 : tangentialComp faultF3Normal t = 0 := by
    ext i
    have h1 : (reflectX t) 1 = (-t) 1 := congrArg (fun w ↦ w 1) hsymm
    have h2 : (reflectX t) 2 = (-t) 2 := congrArg (fun w ↦ w 2) hsymm
    simp only [reflectX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, PiLp.neg_apply] at h1 h2
    rw [tangentialComp_def, normalComp_def, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [faultF3Normal, EuclideanSpace.single] <;> linarith
  exact ⟨ht0, by rw [ht0, criticalityIndex_zero_left]⟩

end LithostaticStressAndFaults

/-! ### 4. Plastic Stress Redistribution and Unexpected CGI/UGS Reactivation -/

section StressReversalMechanism

/-- One-dimensional Coulomb return-mapping shear truncation
$\mathrm{proj}_{[-\tau_{\max}, \tau_{\max}]}(\tau_{\mathrm{trial}})
= \max(-\tau_{\max}, \min(\tau_{\max}, \tau_{\mathrm{trial}}))$. -/
def plasticTruncate (τMax τTrial : ℝ) : ℝ :=
  max (-τMax) (min τMax τTrial)

theorem plasticTruncate_def (τMax τTrial : ℝ) :
    plasticTruncate τMax τTrial = max (-τMax) (min τMax τTrial) := rfl

/-- When trial shear stress exceeds the positive yield bound
($\tau_{\max} < \tau_{\mathrm{trial}}$), return mapping caps the equilibrated shear stress at
$+\tau_{\max}$. -/
theorem plasticTruncate_of_lt {τMax τTrial : ℝ} (hτ : 0 ≤ τMax) (hlt : τMax < τTrial) :
    plasticTruncate τMax τTrial = τMax := by
  rw [plasticTruncate_def, min_eq_left hlt.le, max_eq_right (by linarith)]

/-- When trial shear stress falls below $-\tau_{\max}$ ($\tau_{\mathrm{trial}} < -\tau_{\max}$),
return mapping caps the equilibrated shear stress at $-\tau_{\max}$. -/
theorem plasticTruncate_of_lt_neg {τMax τTrial : ℝ} (hτ : 0 ≤ τMax) (hlt : τTrial < -τMax) :
    plasticTruncate τMax τTrial = -τMax := by
  rw [plasticTruncate_def, min_eq_right (by linarith), max_eq_left hlt.le]

/-- Mid-CGI zero-shear crossing (`03_NumRes.tex` line 326, loading step 11): when half of the
primary-production pressure depletion is recovered
($\Delta \tau = -\frac{1}{2}\Delta \tau_{\mathrm{PP}}$) on an element that started at $\tau_0 = 0$
and reached $|\Delta \tau_{\mathrm{PP}}| = 2 \tau_{\max,\mathrm{PP}}$, the shear stress passes
through zero. -/
theorem mid_cgi_shear_zero {τMaxPP ΔτPP : ℝ} (hτ : 0 ≤ τMaxPP)
    (hmag : ΔτPP = 2 * τMaxPP ∨ ΔτPP = -(2 * τMaxPP)) :
    plasticTruncate τMaxPP (0 + ΔτPP) + (-(1 / 2 : ℝ)) * ΔτPP = 0 := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · rcases hmag with rfl | rfl <;> simp [plasticTruncate_def]
  · rcases hmag with rfl | rfl
    · rw [zero_add, plasticTruncate_of_lt hpos.le (by linarith)]; ring
    · rw [zero_add, plasticTruncate_of_lt_neg hpos.le (by linarith)]; ring

/-- Shear-stress sign reversal at the end of cushion gas injection (`03_NumRes.tex` lines 329–331,
loading step 12): if primary production drives trial shear stress
$\tau_0 + \Delta \tau_{\mathrm{PP}}$ beyond yield
($\tau_{\max,\mathrm{PP}} + |\tau_0| < |\tau_0 + \Delta \tau_{\mathrm{PP}}|$), then restoring
pore pressure to $p_i$ (elastic recovery $-\Delta \tau_{\mathrm{PP}}$) reverses the sign of the
shear traction on the fault ($\tau_{\mathrm{PP}} \cdot \tau_{\mathrm{CGI}} < 0$). -/
theorem cgi_shear_sign_reversal {τ0 ΔτPP τMaxPP : ℝ} (hτ : 0 < τMaxPP)
    (hyield : τMaxPP + |τ0| < |τ0 + ΔτPP|) :
    let τPP := plasticTruncate τMaxPP (τ0 + ΔτPP)
    let τCGI := τPP + (-ΔτPP)
    τPP * τCGI < 0 := by
  dsimp only
  have habs0 : 0 ≤ |τ0| := abs_nonneg τ0
  have hneg_abs : -|τ0| ≤ τ0 := neg_abs_le τ0
  have hle_abs : τ0 ≤ |τ0| := le_abs_self τ0
  set a : ℝ := |τ0|
  rcases le_or_gt 0 (τ0 + ΔτPP) with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg] at hyield
    have hgt : τMaxPP < τ0 + ΔτPP := by linarith
    rw [plasticTruncate_of_lt hτ.le hgt]
    have hcgi_neg : τMaxPP + -ΔτPP < 0 := by linarith
    exact mul_neg_of_pos_of_neg hτ hcgi_neg
  · rw [abs_of_neg hneg] at hyield
    have hlt : τ0 + ΔτPP < -τMaxPP := by linarith
    rw [plasticTruncate_of_lt_neg hτ.le hlt]
    have hcgi_pos : 0 < -τMaxPP + -ΔτPP := by linarith
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hτ) hcgi_pos

/-- Unexpected fault reactivation at undisturbed initial pore pressure (`03_NumRes.tex` lines
332–338 & 388–396): when primary production exceeds yield with
$|\tau_0 + \Delta \tau_{\mathrm{PP}}| \ge \tau_{\max,\mathrm{PP}} + \tau_{\max,\mathrm{CGI}} +
|\tau_0|$, full pressure recovery back to $p_i$ (elastic increment $-\Delta \tau_{\mathrm{PP}}$)
drives the reverse shear stress to reach or exceed the yield threshold $\tau_{\max,\mathrm{CGI}}$
even though pore pressure never exceeds $p_i$. -/
theorem unexpected_cgi_reactivation {τ0 ΔτPP τMaxPP τMaxCGI : ℝ}
    (hτPP : 0 ≤ τMaxPP) (hτCGI : 0 ≤ τMaxCGI)
    (hreach : τMaxPP + τMaxCGI + |τ0| ≤ |τ0 + ΔτPP|) :
    τMaxCGI ≤ |plasticTruncate τMaxPP (τ0 + ΔτPP) + (-ΔτPP)| := by
  have habs0 := abs_nonneg τ0
  have hneg_abs := neg_abs_le τ0
  have hle_abs := le_abs_self τ0
  rcases le_or_gt 0 (τ0 + ΔτPP) with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg] at hreach
    rcases eq_or_lt_of_le (show τMaxPP ≤ τ0 + ΔτPP by linarith) with heq | hlt
    · have h0 : τ0 = 0 := abs_nonpos_iff.mp (by linarith)
      have hcgi0 : τMaxCGI = 0 := by linarith
      rw [hcgi0]
      exact abs_nonneg _
    · rw [plasticTruncate_of_lt hτPP hlt]
      have hsub : τMaxCGI ≤ -(τMaxPP + -ΔτPP) := by linarith
      exact hsub.trans (neg_le_abs _)
  · rw [abs_of_neg hneg] at hreach
    rcases eq_or_lt_of_le (show τ0 + ΔτPP ≤ -τMaxPP by linarith) with heq | hlt
    · have h0 : τ0 = 0 := abs_nonpos_iff.mp (by linarith)
      have hcgi0 : τMaxCGI = 0 := by linarith
      rw [hcgi0]
      exact abs_nonneg _
    · rw [plasticTruncate_of_lt_neg hτPP hlt]
      have hsub : τMaxCGI ≤ -τMaxPP + -ΔτPP := by linarith
      exact hsub.trans (le_abs_self _)

/-- Slip-weakening reactivation advantage (`03_NumRes.tex` Section 4.3, lines 380–396): whenever
slip during primary production reduces the post-PP friction angle from $\varphi_s$ to $\varphi_d$
($0 \le \varphi_d < \varphi_s < \pi / 2$) under compressive normal traction $t_{N,0} < 0$, the
CGI yield strength $\tau_{\max,d} = c - t_{N,0} \tan\varphi_d$ is strictly lower than the static
strength $\tau_{\max,s} = c - t_{N,0} \tan\varphi_s$, strictly lowering the elastic loading
threshold required for unexpected reactivation at $p = p_i$. -/
theorem unexpected_cgi_reactivation_slipWeakening
    {c tN0 φd φs : ℝ} (hc : 0 ≤ c) (htN0 : tN0 < 0)
    (hφd : 0 ≤ φd) (hφds : φd < φs) (hφs : φs < Real.pi / 2) :
    coulombYield c tN0 φd < coulombYield c tN0 φs ∧
      0 ≤ coulombYield c tN0 φd := by
  have hsub : Set.Ico (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun x hx ↦ ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have htan_lt : Real.tan φd < Real.tan φs :=
    (Real.strictMonoOn_tan.mono hsub) ⟨hφd, hφds.trans hφs⟩ ⟨hφd.trans hφds.le, hφs⟩ hφds
  refine ⟨?_, coulombYield_nonneg hc htN0.le ⟨hφd, hφds.trans hφs⟩⟩
  rw [coulombYield_def, coulombYield_def]
  nlinarith

end StressReversalMechanism

end

end Papers.arxiv_2308_02198
