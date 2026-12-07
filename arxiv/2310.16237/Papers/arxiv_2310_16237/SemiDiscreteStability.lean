module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, Kenneth Duru, David Lee,
   "An Entropy Stable Discontinuous Galerkin Method for the Spherical Thermal Shallow Water
   Equations", arXiv:2310.16237, https://arxiv.org/abs/2310.16237, DOI:
   https://doi.org/10.1137/24m1638938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16237.SemiDiscreteScheme
public import Mathlib.Analysis.Convex.Function

import Papers.arxiv_2310_16237.ContinuousThermodynamics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-!
# Semi-Discrete Conservation, Entropy/Energy Stability, and SSP-RK3

Formalization of discrete mass, mass-weighted buoyancy, buoyancy-variance entropy, total energy,
and total absolute vorticity functionals, all semi-discrete conservation and dissipation identities
(instantaneous and along classical trajectories), fully discrete Shu–Osher SSP-RK3 entropy
stability on the positive-depth cone, and compatible buoyancy advection and forward
uniform-buoyancy preservation for `arXiv:2310.16237v3`, proved under standard Lean axioms.

## Source correspondence

- Section 4.1 (Theorem 4.1, Eqs. (66)–(70)): `elemDiscreteMass`, `globalDiscreteMass`,
  `elemDiscreteBuoyancy`, `globalDiscreteBuoyancy`, `semiDiscrete_mass_and_buoyancy_rate_zero`,
  `semiDiscrete_mass_and_buoyancy_conservation`.
- Section 4.2 and Section 5 (Theorem 4.2, Eqs. (71)–(75), SSP-RK3): `elemDiscreteEntropy`,
  `globalDiscreteEntropy`, `unscaledGlobalDiscreteEntropy`, `semiDiscrete_entropy_rate_eq`,
  `semiDiscrete_entropy_stable`, `semiDiscrete_entropy_conservation`,
  `semiDiscrete_upwind_entropy_stable`, `convexOn_globalDiscreteEntropy`, `sspRK3Step`,
  `sspRK3_globalDiscreteEntropy_le`.
- Section 4.3 (Theorem 4.3, Eqs. (76)–(83)): `elemDiscreteEnergy`, `globalDiscreteEnergy`,
  `semiDiscrete_energy_rate_eq`, `semiDiscrete_energy_stable`, `semiDiscrete_energy_conservation`,
  `semiDiscrete_rusanov_energy_stable`, `semiDiscrete_trajectory_rusanov_energy_stable`.
- Section 4.4 (Theorem 4.4, Eq. (84)): `globalDiscreteVorticity`,
  `semiDiscrete_total_vorticity_eq`, `semiDiscrete_vorticity_conservation`.
- Section 4.5 (Theorem 4.5, Eq. (85)): `semiDiscrete_compatible_buoyancy_advection`,
  `semiDiscrete_const_buoyancy_preserved`.
-/

public section

namespace Papers.arxiv_2310_16237

open scoped Matrix Topology
open NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts

private theorem bdryTrace_eq' {α : Type*} {p : ℕ} {Elem : Type*}
    (f : Elem → Fin (p + 1) → Fin (p + 1) → α) (e : Elem × Fin 4) (j : Fin (p + 1)) :
    bdryTrace f e j = f e.1 (bdryRefIdx p e.2 j).1 (bdryRefIdx p e.2 j).2 := rfl
private theorem elemBdryTrace_eq' {α : Type*} {p : ℕ}
    (f : Fin (p + 1) → Fin (p + 1) → α) (s : Fin 4) (j : Fin (p + 1)) :
    elemBdryTrace f s j = f (bdryRefIdx p s j).1 (bdryRefIdx p s j).2 := rfl
private theorem contraComp1_eq' {p : ℕ} (M : CurvilinearDGMesh p) (w : NodalVecArray M)
    (m : M.Elem) (i j : Fin (p + 1)) : contraComp1 M w m i j = w m i j ⬝ᵥ nodalContra1 M m i j :=
  rfl
private theorem contraComp2_eq' {p : ℕ} (M : CurvilinearDGMesh p) (w : NodalVecArray M)
    (m : M.Elem) (i j : Fin (p + 1)) : contraComp2 M w m i j = w m i j ⬝ᵥ nodalContra2 M m i j :=
  rfl
private theorem bdryMetricFactor_nonneg {p : ℕ} (M : CurvilinearDGMesh p)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) : 0 ≤ bdryMetricFactor M e j := by
  rcases e with ⟨m, s⟩; rw [bdryMetricFactor_def]; fin_cases s <;> exact Real.sqrt_nonneg _
private theorem elemBdryScalar_add {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (a b : Fin 4 → Fin (p + 1) → ℝ) : elemBdryScalar M m a + elemBdryScalar M m b =
      elemBdryScalar M m (fun s j ↦ a s j + b s j) := by
  simp only [elemBdryScalar_def, ← Finset.sum_add_distrib, ← mul_add]
private theorem elemBdryScalar_sub {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (a b : Fin 4 → Fin (p + 1) → ℝ) : elemBdryScalar M m a - elemBdryScalar M m b =
      elemBdryScalar M m (fun s j ↦ a s j - b s j) := by
  simp only [elemBdryScalar_def, ← Finset.sum_sub_distrib, ← mul_sub]
private theorem elemBdryScalar_mul {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem) (c : ℝ)
    (a : Fin 4 → Fin (p + 1) → ℝ) :
    c * elemBdryScalar M m a = elemBdryScalar M m (fun s j ↦ c * a s j) := by
  simp only [elemBdryScalar_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem elemBdryScalar_congr {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    {a b : Fin 4 → Fin (p + 1) → ℝ} (h : ∀ s j, a s j = b s j) :
    elemBdryScalar M m a = elemBdryScalar M m b := by
  simp only [elemBdryScalar_def]; exact Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [h s j]

/-! ### 1. Discrete Functionals, Instantaneous Rates, and Trajectory Derivative Bridges -/

section DiscreteFunctionals
variable {p : ℕ} (M : CurvilinearDGMesh p)

/-- Elemental discrete mass $\mathcal{M}^m = \langle 1, h \rangle_{\Omega^m}$. -/
noncomputable def elemDiscreteMass (h : NodalScalarArray M) (m : M.Elem) : ℝ :=
  elemScalarInner M m (fun _ _ ↦ 1) (h m)
/-- Global discrete mass $\mathcal{M} = \sum_m \mathcal{M}^m$. -/
noncomputable def globalDiscreteMass (h : NodalScalarArray M) : ℝ :=
  ∑ m : M.Elem, elemDiscreteMass M h m
/-- Instantaneous global discrete mass rate $\dot{\mathcal{M}} = \langle 1, h_t \rangle_\Omega$. -/
noncomputable def discreteMassRate (hDot : NodalScalarArray M) : ℝ :=
  globalScalarInner M (fun _ _ _ ↦ 1) hDot
/-- Elemental discrete mass-weighted buoyancy $\mathcal{B}^m = \langle 1, hb \rangle_{\Omega^m}$. -/
noncomputable def elemDiscreteBuoyancy (hb : NodalScalarArray M) (m : M.Elem) : ℝ :=
  elemScalarInner M m (fun _ _ ↦ 1) (hb m)
/-- Global discrete mass-weighted buoyancy $\mathcal{B} = \sum_m \mathcal{B}^m$. -/
noncomputable def globalDiscreteBuoyancy (hb : NodalScalarArray M) : ℝ :=
  ∑ m : M.Elem, elemDiscreteBuoyancy M hb m
/-- Instantaneous global mass-weighted buoyancy rate $\dot{\mathcal{B}} = \langle 1, (hb)_t
\rangle_\Omega$. -/
noncomputable def discreteBuoyancyRate (hbDot : NodalScalarArray M) : ℝ :=
  globalScalarInner M (fun _ _ _ ↦ 1) hbDot
/-- Elemental discrete buoyancy-variance entropy
$\mathcal{Z}^m = \langle \frac{1}{2}(hb)^2 / h \rangle_{\Omega^m}$. -/
noncomputable def elemDiscreteEntropy (h hb : NodalScalarArray M) (m : M.Elem) : ℝ :=
  elemScalarInner M m (fun _ _ ↦ 1) (fun i j ↦ (hb m i j) ^ 2 / (2 * h m i j))
/-- Global discrete buoyancy-variance entropy $\mathcal{Z} = \sum_m \mathcal{Z}^m$. -/
noncomputable def globalDiscreteEntropy (h hb : NodalScalarArray M) : ℝ :=
  ∑ m : M.Elem, elemDiscreteEntropy M h hb m
/-- Unscaled global discrete buoyancy variance $2\mathcal{Z}$. -/
noncomputable def unscaledGlobalDiscreteEntropy (h hb : NodalScalarArray M) : ℝ :=
  2 * globalDiscreteEntropy M h hb
/-- Elemental instantaneous discrete entropy rate
$\dot{\mathcal{Z}}^m = -\langle \frac{1}{2}b^2, h_t \rangle_{\Omega^m} +
\langle b, (hb)_t \rangle_{\Omega^m}$. -/
noncomputable def elemDiscreteEntropyRate (h hb hDot hbDot : NodalScalarArray M) (m : M.Elem) :
    ℝ :=
  -elemScalarInner M m (fun i j ↦ (1 / 2 : ℝ) * (nodalBuoyancy h hb m i j) ^ 2) (hDot m) +
    elemScalarInner M m (nodalBuoyancy h hb m) (hbDot m)
/-- Global instantaneous discrete entropy rate $\dot{\mathcal{Z}} = \sum_m \dot{\mathcal{Z}}^m$. -/
noncomputable def discreteEntropyRate (h hb hDot hbDot : NodalScalarArray M) : ℝ :=
  ∑ m : M.Elem, elemDiscreteEntropyRate M h hb hDot hbDot m
/-- Elemental discrete total energy
$\mathcal{E}^m = \langle \frac{1}{2}h|\mathbf{u}|^2 + \frac{1}{2}h(hb) \rangle_{\Omega^m}$. -/
noncomputable def elemDiscreteEnergy (u : NodalVecArray M) (h hb : NodalScalarArray M)
    (m : M.Elem) : ℝ :=
  elemScalarInner M m (fun _ _ ↦ 1)
    (fun i j ↦ (1 / 2 : ℝ) * h m i j * (u m i j ⬝ᵥ u m i j) + (1 / 2 : ℝ) * h m i j * hb m i j)
/-- Global discrete total energy $\mathcal{E} = \sum_m \mathcal{E}^m$. -/
noncomputable def globalDiscreteEnergy (u : NodalVecArray M) (h hb : NodalScalarArray M) : ℝ :=
  ∑ m : M.Elem, elemDiscreteEnergy M u h hb m
/-- Elemental instantaneous discrete energy rate
$\dot{\mathcal{E}}^m = \langle \mathbf{F}, \mathbf{u}_t \rangle_{\Omega^m} +
\langle G, h_t \rangle_{\Omega^m} + \langle \frac{1}{2}h, (hb)_t \rangle_{\Omega^m}$. -/
noncomputable def elemDiscreteEnergyRate (u : NodalVecArray M) (h hb : NodalScalarArray M)
    (uDot : NodalVecArray M) (hDot hbDot : NodalScalarArray M) (m : M.Elem) : ℝ :=
  elemVecInner M m (nodalMassFlux u h m) (uDot m) +
    elemScalarInner M m (nodalPotential u hb m) (hDot m) +
    elemScalarInner M m (fun i j ↦ (1 / 2 : ℝ) * h m i j) (hbDot m)
/-- Global instantaneous discrete energy rate $\dot{\mathcal{E}} = \sum_m \dot{\mathcal{E}}^m$. -/
noncomputable def discreteEnergyRate (u : NodalVecArray M) (h hb : NodalScalarArray M)
    (uDot : NodalVecArray M) (hDot hbDot : NodalScalarArray M) : ℝ :=
  ∑ m : M.Elem, elemDiscreteEnergyRate M u h hb uDot hDot hbDot m
/-- Definitional expansion of `elemDiscreteEnergyRate`. -/
theorem elemDiscreteEnergyRate_def (u : NodalVecArray M) (h hb : NodalScalarArray M)
    (uDot : NodalVecArray M) (hDot hbDot : NodalScalarArray M) (m : M.Elem) :
    elemDiscreteEnergyRate M u h hb uDot hDot hbDot m =
      elemVecInner M m (nodalMassFlux u h m) (uDot m) +
        elemScalarInner M m (nodalPotential u hb m) (hDot m) +
        elemScalarInner M m (fun i j ↦ (1 / 2 : ℝ) * h m i j) (hbDot m) := by rfl
/-- Definitional expansion of `discreteEnergyRate`. -/
theorem discreteEnergyRate_def (u : NodalVecArray M) (h hb : NodalScalarArray M)
    (uDot : NodalVecArray M) (hDot hbDot : NodalScalarArray M) :
    discreteEnergyRate M u h hb uDot hDot hbDot =
      ∑ m : M.Elem, elemDiscreteEnergyRate M u h hb uDot hDot hbDot m := by rfl
/-- Global discrete total absolute vorticity $\mathcal{W} = \langle 1, \omega \rangle_\Omega$. -/
noncomputable def globalDiscreteVorticity (ω : NodalScalarArray M) : ℝ :=
  globalScalarInner M (fun _ _ _ ↦ 1) ω

private theorem hasDerivAt_elemScalarInner_one (m : M.Elem)
    {g : ℝ → Fin (p + 1) → Fin (p + 1) → ℝ} {g' : Fin (p + 1) → Fin (p + 1) → ℝ} {t : ℝ}
    (hg : ∀ i j, HasDerivAt (fun s ↦ g s i j) (g' i j) t) :
    HasDerivAt (fun s ↦ elemScalarInner M m (fun _ _ ↦ 1) (g s))
      (elemScalarInner M m (fun _ _ ↦ 1) g') t := by
  simp only [elemScalarInner_def, one_mul]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hg i j).const_mul _

/-- Time-derivative bridge for `globalDiscreteMass`. -/
theorem hasDerivAt_globalDiscreteMass {h : ℝ → NodalScalarArray M} {hDot : NodalScalarArray M}
    {t : ℝ} (hh : ∀ m i j, HasDerivAt (fun s ↦ h s m i j) (hDot m i j) t) :
    HasDerivAt (fun s ↦ globalDiscreteMass M (h s)) (discreteMassRate M hDot) t := by
  simp only [globalDiscreteMass, elemDiscreteMass, discreteMassRate, globalScalarInner_def]
  exact HasDerivAt.fun_sum fun m _ ↦ hasDerivAt_elemScalarInner_one M m (hh m)

/-- Time-derivative bridge for `globalDiscreteBuoyancy`. -/
theorem hasDerivAt_globalDiscreteBuoyancy {hb : ℝ → NodalScalarArray M}
    {hbDot : NodalScalarArray M} {t : ℝ}
    (hhb : ∀ m i j, HasDerivAt (fun s ↦ hb s m i j) (hbDot m i j) t) :
    HasDerivAt (fun s ↦ globalDiscreteBuoyancy M (hb s)) (discreteBuoyancyRate M hbDot) t := by
  simp only [globalDiscreteBuoyancy, elemDiscreteBuoyancy, discreteBuoyancyRate,
    globalScalarInner_def]
  exact HasDerivAt.fun_sum fun m _ ↦ hasDerivAt_elemScalarInner_one M m (hhb m)

/-- Time-derivative bridge for `globalDiscreteEntropy` on positive nodal depth. -/
theorem hasDerivAt_globalDiscreteEntropy {h hb : ℝ → NodalScalarArray M}
    {hDot hbDot : NodalScalarArray M} {t : ℝ} (hpos : ∀ m i j, 0 < h t m i j)
    (hh : ∀ m i j, HasDerivAt (fun s ↦ h s m i j) (hDot m i j) t)
    (hhb : ∀ m i j, HasDerivAt (fun s ↦ hb s m i j) (hbDot m i j) t) :
    HasDerivAt (fun s ↦ globalDiscreteEntropy M (h s) (hb s))
      (discreteEntropyRate M (h t) (hb t) hDot hbDot) t := by
  simp only [globalDiscreteEntropy, elemDiscreteEntropy, discreteEntropyRate]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  have hpt : ∀ i j, HasDerivAt (fun s ↦ (hb s m i j) ^ 2 / (2 * h s m i j))
      (-(1 / 2 : ℝ) * (nodalBuoyancy (h t) (hb t) m i j) ^ 2 * hDot m i j +
        nodalBuoyancy (h t) (hb t) m i j * hbDot m i j) t := fun i j ↦ by
    have hne := (hpos m i j).ne'
    have hfn : (fun s ↦ (hb s m i j) ^ 2 / (2 * h s m i j)) =
        fun s ↦ (1 / 2 : ℝ) * ((hb s m i j) ^ 2 * (h s m i j)⁻¹) := by ext s; ring
    rw [hfn]
    have hd := (((hhb m i j).fun_pow 2).fun_mul ((hh m i j).fun_inv hne)).const_mul (1 / 2 : ℝ)
    convert hd using 1; rw [nodalBuoyancy_def]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hne]; ring
  have hsum := hasDerivAt_elemScalarInner_one M m hpt
  have hrhs : elemScalarInner M m (fun _ _ ↦ 1) (fun i j ↦ -(1 / 2 : ℝ) *
      (nodalBuoyancy (h t) (hb t) m i j) ^ 2 * hDot m i j +
      nodalBuoyancy (h t) (hb t) m i j * hbDot m i j) =
      elemDiscreteEntropyRate M (h t) (hb t) hDot hbDot m := by
    simp only [elemDiscreteEntropyRate, elemScalarInner_def, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rwa [hrhs] at hsum

/-- Time-derivative bridge for `globalDiscreteEnergy`. -/
theorem hasDerivAt_globalDiscreteEnergy {u : ℝ → NodalVecArray M} {h hb : ℝ → NodalScalarArray M}
    {uDot : NodalVecArray M} {hDot hbDot : NodalScalarArray M} {t : ℝ}
    (hu : ∀ m i j, HasDerivAt (fun s ↦ u s m i j) (uDot m i j) t)
    (hh : ∀ m i j, HasDerivAt (fun s ↦ h s m i j) (hDot m i j) t)
    (hhb : ∀ m i j, HasDerivAt (fun s ↦ hb s m i j) (hbDot m i j) t) :
    HasDerivAt (fun s ↦ globalDiscreteEnergy M (u s) (h s) (hb s))
      (discreteEnergyRate M (u t) (h t) (hb t) uDot hDot hbDot) t := by
  simp only [globalDiscreteEnergy, elemDiscreteEnergy, discreteEnergyRate]
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  have hpt : ∀ i j, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * h s m i j * (u s m i j ⬝ᵥ u s m i j) +
      (1 / 2 : ℝ) * h s m i j * hb s m i j)
      ((nodalMassFlux (u t) (h t) m i j ⬝ᵥ uDot m i j) +
        nodalPotential (u t) (hb t) m i j * hDot m i j +
        (1 / 2 : ℝ) * h t m i j * hbDot m i j) t := fun i j ↦ by
    have huk : ∀ k : Fin 3, HasDerivAt (fun s ↦ u s m i j k) (uDot m i j k) t := fun k ↦
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k).hasFDerivAt
        |>.comp_hasDerivAt t (hu m i j)
    have husq : HasDerivAt (fun s ↦ u s m i j ⬝ᵥ u s m i j)
        (∑ k : Fin 3, (uDot m i j k * u t m i j k + u t m i j k * uDot m i j k)) t := by
      simp only [dotProduct]; exact HasDerivAt.fun_sum fun k _ ↦ (huk k).fun_mul (huk k)
    have hd := (((hh m i j).const_mul (1 / 2 : ℝ)).fun_mul husq).fun_add
      (((hh m i j).const_mul (1 / 2 : ℝ)).fun_mul (hhb m i j))
    convert hd using 1
    simp only [nodalMassFlux_def, nodalPotential_def, dotProduct, Fin.sum_univ_three,
      Pi.smul_apply, smul_eq_mul]; ring
  have hsum := hasDerivAt_elemScalarInner_one M m hpt
  have hrhs : elemScalarInner M m (fun _ _ ↦ 1) (fun i j ↦
      (nodalMassFlux (u t) (h t) m i j ⬝ᵥ uDot m i j) +
      nodalPotential (u t) (hb t) m i j * hDot m i j + (1 / 2 : ℝ) * h t m i j * hbDot m i j) =
      elemDiscreteEnergyRate M (u t) (h t) (hb t) uDot hDot hbDot m := by
    simp only [elemDiscreteEnergyRate, elemVecInner_def, elemScalarInner_def,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rwa [hrhs] at hsum

end DiscreteFunctionals

/-! ### 2. Semi-Discrete Conservation of Mass and Mass-Weighted Buoyancy -/

section MassAndBuoyancy
variable {p : ℕ} (M : CurvilinearDGMesh p)

private theorem bN_smul_FN_eq_BN {uN : NodalVecArray M} {hN hbN : NodalScalarArray M}
    (hh : ∀ m i j, 0 < hN m i j) (m : M.Elem) (i j : Fin (p + 1)) :
    nodalBuoyancy hN hbN m i j • nodalMassFlux uN hN m i j = nodalBuoyancyFlux uN hbN m i j := by
  rw [nodalBuoyancy_def, nodalMassFlux_def, nodalBuoyancyFlux_def, smul_smul,
    div_mul_cancel₀ _ (hh m i j).ne']

/-- **Instantaneous conservation of discrete mass and mass-weighted buoyancy**: for $p \ge 1$,
positive nodal depth, and seam-invariant $\beta$, $\dot{\mathcal{M}} = 0$ and
$\dot{\mathcal{B}} = 0$. -/
theorem semiDiscrete_mass_and_buoyancy_rate_zero (hp : 1 ≤ p)
    {αFlux βFlux : IfaceScalarArray M} (hβ : ∀ e j, βFlux (M.seam e) (M.nodeMap e j) = βFlux e j)
    {f : NodalScalarArray M} {u : dgVectorSpace M} {h hb : dgScalarSpace M}
    {uDot : dgVectorSpace M} {hDot hbDot : dgScalarSpace M}
    (hh : ∀ m i j, 0 < nodalScalar M h m i j)
    (hsd : IsSemiDiscreteTimeDeriv M αFlux βFlux f u h hb uDot hDot hbDot) :
    discreteMassRate M (nodalScalar M hDot) = 0 ∧
      discreteBuoyancyRate M (nodalScalar M hbDot) = 0 := by
  rcases hsd with ⟨_, hmass, hbuoy⟩
  let oneS : dgScalarSpace M := ⟨fun _ _ ↦ 1, const_mem_dgScalarSpace M 1⟩
  let uN := nodalVec M u; let hN := nodalScalar M h; let hbN := nodalScalar M hb
  let bN := nodalBuoyancy hN hbN; let FN := nodalMassFlux uN hN; let BN := nodalBuoyancyFlux uN hbN
  refine ⟨?_, ?_⟩
  · have hm : ∀ m, elemScalarInner M m (fun _ _ ↦ 1) (nodalScalar M hDot m) =
        -elemBdryScalar M m (fun s j ↦ numFluxF M FN (m, s) j ⬝ᵥ bdryConormal M (m, s) j) := by
      intro m; have h1 := hmass m oneS
      have h1n : nodalScalar M oneS m = fun _ _ ↦ 1 := by ext i j; rfl
      rw [h1n] at h1
      have hsbp := element_sbp_nodal hp M m (fun _ _ _ ↦ (1 : ℝ)) FN
      have hg0 : elemVecInner M m (discreteGrad M (fun _ _ _ ↦ (1 : ℝ)) m) (FN m) = 0 := by
        simp [elemVecInner_def, discreteGrad_const_eq_zero]
      rw [hg0, add_zero, elemBdryInner_def] at hsbp
      have hbd : elemBdryScalar M m (fun s j ↦ elemBdryTrace (fun _ _ ↦ (1 : ℝ)) s j *
            ((numFluxF M FN (m, s) j - elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j)) =
          elemBdryScalar M m (fun s j ↦ numFluxF M FN (m, s) j ⬝ᵥ bdryConormal M (m, s) j) -
          elemBdryScalar M m (fun s j ↦ elemBdryTrace (FN m) s j ⬝ᵥ bdryConormal M (m, s) j) := by
        rw [elemBdryScalar_sub]
        exact elemBdryScalar_congr M m fun _ _ ↦ by rw [elemBdryTrace_eq', one_mul, sub_dotProduct]
      have htr : elemBdryScalar M m (fun s j ↦
          elemBdryTrace (fun i j ↦ (1 : ℝ) • FN m i j) s j ⬝ᵥ bdryConormal M (m, s) j) =
          elemBdryScalar M m (fun s j ↦ elemBdryTrace (FN m) s j ⬝ᵥ bdryConormal M (m, s) j) :=
        elemBdryScalar_congr M m fun _ _ ↦ by simp only [elemBdryTrace_eq', one_smul]
      linear_combination h1 - hsbp - hbd - htr
    rw [discreteMassRate, globalScalarInner_def]; simp_rw [hm]
    rw [Finset.sum_neg_distrib,
      sum_elemBdryScalar_singleValued_conormal_eq_zero M (numFluxF M FN) (numFluxF_seam M FN),
      neg_zero]
  · have hb_el : ∀ m, elemScalarInner M m (fun _ _ ↦ 1) (nodalScalar M hbDot m) =
        -elemBdryScalar M m
          (fun s j ↦ numFluxB M βFlux bN FN (m, s) j ⬝ᵥ bdryConormal M (m, s) j) := by
      intro m; have h1 := hbuoy m oneS
      have h1n : nodalScalar M oneS m = fun _ _ ↦ 1 := by ext i j; rfl
      rw [h1n] at h1
      have hsbp1 := element_sbp_nodal hp M m bN FN
      have hsbp2 := element_sbp_nodal hp M m (fun _ _ _ ↦ (1 : ℝ)) BN
      have hg0 : elemVecInner M m (discreteGrad M (fun _ _ _ ↦ (1 : ℝ)) m) (BN m) = 0 := by
        simp [elemVecInner_def, discreteGrad_const_eq_zero]
      rw [hg0, add_zero, elemBdryInner_def] at hsbp2
      have hbF : elemBdryInner M m (fun i j ↦ bN m i j • FN m i j) =
          elemBdryScalar M m (fun s j ↦ elemBdryTrace (BN m) s j ⬝ᵥ bdryConormal M (m, s) j) :=
        elemBdryScalar_congr M m fun _ _ ↦ by
          rw [elemBdryTrace_eq', bN_smul_FN_eq_BN M (hh : ∀ m i j, 0 < hN m i j)]; rfl
      have htr : elemBdryScalar M m (fun s j ↦
          elemBdryTrace (fun i j ↦ (1 : ℝ) • BN m i j) s j ⬝ᵥ bdryConormal M (m, s) j) =
          elemBdryScalar M m (fun s j ↦ elemBdryTrace (BN m) s j ⬝ᵥ bdryConormal M (m, s) j) :=
        elemBdryScalar_congr M m fun _ _ ↦ by simp only [elemBdryTrace_eq', one_smul]
      have hvol : elemScalarInner M m (fun _ _ ↦ 1) (fun i j ↦ (1 / 2 : ℝ) *
          (bN m i j * discreteDiv M FN m i j + (FN m i j ⬝ᵥ discreteGrad M bN m i j) +
            discreteDiv M BN m i j)) =
          (1 / 2 : ℝ) * (elemScalarInner M m (bN m) (discreteDiv M FN m) +
            elemVecInner M m (discreteGrad M bN m) (FN m) +
            elemScalarInner M m (fun _ _ ↦ 1) (discreteDiv M BN m)) := by
        simp only [elemScalarInner_def, elemVecInner_def, mul_add, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [dotProduct_comm]; ring
      have hbd : elemBdryScalar M m (fun s j ↦ elemBdryTrace (fun _ _ ↦ (1 : ℝ)) s j *
            ((numFluxB M βFlux bN FN (m, s) j - elemBdryTrace (BN m) s j) ⬝ᵥ
              bdryConormal M (m, s) j)) =
          elemBdryScalar M m
            (fun s j ↦ numFluxB M βFlux bN FN (m, s) j ⬝ᵥ bdryConormal M (m, s) j) -
          elemBdryScalar M m (fun s j ↦ elemBdryTrace (BN m) s j ⬝ᵥ bdryConormal M (m, s) j) := by
        rw [elemBdryScalar_sub]
        exact elemBdryScalar_congr M m fun _ _ ↦ by rw [elemBdryTrace_eq', one_mul, sub_dotProduct]
      linear_combination h1 - hvol - (1 / 2 : ℝ) * hsbp1 - (1 / 2 : ℝ) * hsbp2 -
        (1 / 2 : ℝ) * hbF - (1 / 2 : ℝ) * htr - hbd
    rw [discreteBuoyancyRate, globalScalarInner_def]; simp_rw [hb_el]
    rw [Finset.sum_neg_distrib, sum_elemBdryScalar_singleValued_conormal_eq_zero M
      (numFluxB M βFlux bN FN) (numFluxB_seam M hβ bN FN), neg_zero]

/-- **Trajectory conservation of discrete mass and mass-weighted buoyancy** along any
`IsSemiDiscreteTRSWSolution`. -/
theorem semiDiscrete_mass_and_buoyancy_conservation (hp : 1 ≤ p)
    {J : Set ℝ} {αFlux βFlux : ℝ → IfaceScalarArray M}
    (hβ : ∀ t ∈ J, ∀ e j, βFlux t (M.seam e) (M.nodeMap e j) = βFlux t e j)
    {f : ℝ → NodalScalarArray M} {u : ℝ → dgVectorSpace M} {h hb : ℝ → dgScalarSpace M}
    (hsol : IsSemiDiscreteTRSWSolution M αFlux βFlux f J u h hb) {t : ℝ} (ht : t ∈ J) :
    deriv (fun s ↦ globalDiscreteMass M (nodalScalar M (h s))) t = 0 ∧
      deriv (fun s ↦ globalDiscreteBuoyancy M (nodalScalar M (hb s))) t = 0 := by
  obtain ⟨hh_pos, uDot, hDot, hbDot, _, hh_d, hhb_d, hsd⟩ := hsol t ht
  obtain ⟨hm0, hb0⟩ := semiDiscrete_mass_and_buoyancy_rate_zero M hp (hβ t ht) hh_pos hsd
  exact ⟨(hasDerivAt_globalDiscreteMass M hh_d).deriv.trans hm0,
    (hasDerivAt_globalDiscreteBuoyancy M hhb_d).deriv.trans hb0⟩

end MassAndBuoyancy

/-! ### 3. Semi-Discrete Entropy Balance, Stability, Conservation, and SSP-RK3 -/

section EntropyAndSSPRK3
variable {p : ℕ} (M : CurvilinearDGMesh p)

/-- **Exact semi-discrete interface jump identity for global entropy**: for $p \ge 1$, positive
nodal depth, and seam-invariant $\beta$,
$\dot{\mathcal{Z}} = -\sum_{e \in \mathcal{E}^+} \sum_j \omega_j |\mathbf{g}_\perp|\,
\beta\,[\![b]\!]^2\,(\{\!\{\mathbf{F}\!\}\}\cdot\mathbf{n}^+)$. -/
theorem semiDiscrete_entropy_rate_eq (hp : 1 ≤ p)
    {αFlux βFlux : IfaceScalarArray M} (hβ : ∀ e j, βFlux (M.seam e) (M.nodeMap e j) = βFlux e j)
    {f : NodalScalarArray M} {u : dgVectorSpace M} {h hb : dgScalarSpace M}
    {uDot : dgVectorSpace M} {hDot hbDot : dgScalarSpace M}
    (hh : ∀ m i j, 0 < nodalScalar M h m i j)
    (hsd : IsSemiDiscreteTimeDeriv M αFlux βFlux f u h hb uDot hDot hbDot) :
    let uN := nodalVec M u; let hN := nodalScalar M h; let hbN := nodalScalar M hb
    let bN := nodalBuoyancy hN hbN; let FN := nodalMassFlux uN hN
    discreteEntropyRate M hN hbN (nodalScalar M hDot) (nodalScalar M hbDot) =
      -∑ e ∈ Finset.univ.filter (fun e : M.Elem × Fin 4 ↦ M.isPlusSide e = true),
        ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M e j *
          (βFlux e j * (ifaceJump M bN e j) ^ 2 * (ifaceAvg M FN e j ⬝ᵥ plusConormal M e j)) := by
  rcases hsd with ⟨_, hmass, hbuoy⟩
  let uN := nodalVec M u; let hN := nodalScalar M h; let hbN := nodalScalar M hb
  let bN := nodalBuoyancy hN hbN; let FN := nodalMassFlux uN hN; let BN := nodalBuoyancyFlux uN hbN
  let qFlux : M.Elem × Fin 4 → Fin (p + 1) → (Fin 3 → ℝ) := fun e j ↦
    (-bdryTrace bN e j) • numFluxB M βFlux bN FN e j +
      ((1 / 2 : ℝ) * (bdryTrace bN e j) ^ 2) • numFluxF M FN e j
  have hel : ∀ m, elemDiscreteEntropyRate M hN hbN (nodalScalar M hDot) (nodalScalar M hbDot) m =
      elemBdryScalar M m (fun s j ↦ qFlux (m, s) j ⬝ᵥ bdryConormal M (m, s) j) := by
    intro m
    let ϕb2 := (dgScalarNodalEquiv M).symm (fun m' i j ↦ (1 / 2 : ℝ) * (bN m' i j) ^ 2)
    let ψb := (dgScalarNodalEquiv M).symm bN
    have hm_eq := hmass m ϕb2; have hb_eq := hbuoy m ψb
    rw [nodalScalar_dgScalarNodalEquiv_symm] at hm_eq hb_eq
    have hsbp := element_sbp_nodal hp M m bN BN
    have hvol : -elemScalarInner M m (fun i j ↦ (1 / 2 : ℝ) * (bN m i j) ^ 2)
          (discreteDiv M FN m) +
        elemScalarInner M m (bN m) (fun i j ↦ (1 / 2 : ℝ) * (bN m i j * discreteDiv M FN m i j +
          (FN m i j ⬝ᵥ discreteGrad M bN m i j) + discreteDiv M BN m i j)) =
        (1 / 2 : ℝ) * (elemScalarInner M m (bN m) (discreteDiv M BN m) +
          elemVecInner M m (discreteGrad M bN m) (BN m)) := by
      simp only [elemScalarInner_def, elemVecInner_def, mul_add, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hbF : bN m i j * (FN m i j ⬝ᵥ discreteGrad M bN m i j) =
          discreteGrad M bN m i j ⬝ᵥ BN m i j := by
        dsimp only [bN, FN, BN]; rw [dotProduct_comm, ← smul_eq_mul, ← dotProduct_smul,
          bN_smul_FN_eq_BN M hh m i j]
      linear_combination (1 / 2 : ℝ) *
        (gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j) * hbF
    have hbd_comb : -(1 / 2 : ℝ) * elemBdryInner M m (fun i j ↦ bN m i j • BN m i j) +
        elemBdryScalar M m (fun s j ↦ elemBdryTrace (fun i j ↦ (1 / 2 : ℝ) * (bN m i j) ^ 2) s j *
          ((numFluxF M FN (m, s) j - elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j)) -
        elemBdryScalar M m (fun s j ↦ elemBdryTrace (bN m) s j *
          ((numFluxB M βFlux bN FN (m, s) j - elemBdryTrace (BN m) s j) ⬝ᵥ
            bdryConormal M (m, s) j)) =
        elemBdryScalar M m (fun s j ↦ qFlux (m, s) j ⬝ᵥ bdryConormal M (m, s) j) := by
      rw [elemBdryInner_def, elemBdryScalar_mul, elemBdryScalar_add, elemBdryScalar_sub]
      refine elemBdryScalar_congr M m fun s j ↦ ?_
      have hbBN : elemBdryTrace (BN m) s j = elemBdryTrace (bN m) s j • elemBdryTrace (FN m) s j :=
        (bN_smul_FN_eq_BN M (hh : ∀ m i j, 0 < hN m i j) m _ _).symm
      dsimp only [qFlux]; simp only [bdryTrace_eq', elemBdryTrace_eq'] at hbBN ⊢
      rw [hbBN]; simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    change -elemScalarInner M m (fun i j ↦ (1 / 2 : ℝ) * (bN m i j) ^ 2) (nodalScalar M hDot m) +
      elemScalarInner M m (bN m) (nodalScalar M hbDot m) = _
    linear_combination -hm_eq + hb_eq - hvol - (1 / 2 : ℝ) * hsbp + hbd_comb
  change ∑ m, elemDiscreteEntropyRate M hN hbN (nodalScalar M hDot) (nodalScalar M hbDot) m = _
  simp_rw [hel]; rw [sum_elemBdryScalar_conormal_eq_plus_jump M qFlux, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he_plus : M.isPlusSide e = true := (Finset.mem_filter.mp he).2
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb_p := (plusTrace_of_isPlusSide M bN he_plus j).symm
  have hb_m := (minusTrace_of_isPlusSide M bN he_plus j).symm
  have hn_p := (plusConormal_of_isPlusSide M he_plus j).symm
  have hB_s := numFluxB_seam M hβ bN FN e j; have hF_s := numFluxF_seam M FN e j
  dsimp only [qFlux]
  rw [hb_p, hb_m, hB_s, hF_s, hn_p, numFluxB_def, numFluxF_def, numFluxBuoyancy_def, ifaceAvg_def,
    ifaceJump_def, avg_def, jump_def, jump_def]
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, neg_smul, neg_dotProduct,
    smul_eq_mul]; ring

/-- **Semi-discrete entropy stability**: $\dot{\mathcal{Z}} \le 0$ whenever
$\beta\,(\{\!\{\mathbf{F}\!\}\}\cdot\mathbf{n}^+) \ge 0$ at every interface node. -/
theorem semiDiscrete_entropy_stable (hp : 1 ≤ p)
    {αFlux βFlux : IfaceScalarArray M} (hβ : ∀ e j, βFlux (M.seam e) (M.nodeMap e j) = βFlux e j)
    {f : NodalScalarArray M} {u : dgVectorSpace M} {h hb : dgScalarSpace M}
    {uDot : dgVectorSpace M} {hDot hbDot : dgScalarSpace M}
    (hh : ∀ m i j, 0 < nodalScalar M h m i j)
    (hsd : IsSemiDiscreteTimeDeriv M αFlux βFlux f u h hb uDot hDot hbDot)
    (hsign : ∀ e j, 0 ≤ βFlux e j *
      (ifaceAvg M (nodalMassFlux (nodalVec M u) (nodalScalar M h)) e j ⬝ᵥ plusConormal M e j)) :
    discreteEntropyRate M (nodalScalar M h) (nodalScalar M hb)
      (nodalScalar M hDot) (nodalScalar M hbDot) ≤ 0 := by
  rw [semiDiscrete_entropy_rate_eq M hp hβ hh hsd, neg_nonpos]
  refine Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hw := mul_nonneg (gllRefWeights_pos hp j).le (bdryMetricFactor_nonneg M e j)
  have hprod := mul_nonneg (sq_nonneg
    (ifaceJump M (nodalBuoyancy (nodalScalar M h) (nodalScalar M hb)) e j)) (hsign e j)
  have hrew : gllRefWeights p j * bdryMetricFactor M e j * (βFlux e j *
      (ifaceJump M (nodalBuoyancy (nodalScalar M h) (nodalScalar M hb)) e j) ^ 2 *
      (ifaceAvg M (nodalMassFlux (nodalVec M u) (nodalScalar M h)) e j ⬝ᵥ plusConormal M e j)) =
      (gllRefWeights p j * bdryMetricFactor M e j) *
      ((ifaceJump M (nodalBuoyancy (nodalScalar M h) (nodalScalar M hb)) e j) ^ 2 *
        (βFlux e j * (ifaceAvg M (nodalMassFlux (nodalVec M u) (nodalScalar M h)) e j ⬝ᵥ
          plusConormal M e j))) := by ring
  rw [hrew]; exact mul_nonneg hw hprod

/-- **Semi-discrete entropy conservation** for centered buoyancy flux $\beta = 0$. -/
theorem semiDiscrete_entropy_conservation (hp : 1 ≤ p) {αFlux : IfaceScalarArray M}
    {f : NodalScalarArray M} {u : dgVectorSpace M} {h hb : dgScalarSpace M}
    {uDot : dgVectorSpace M} {hDot hbDot : dgScalarSpace M}
    (hh : ∀ m i j, 0 < nodalScalar M h m i j)
    (hsd : IsSemiDiscreteTimeDeriv M αFlux (conservativeBeta M) f u h hb uDot hDot hbDot) :
    discreteEntropyRate M (nodalScalar M h) (nodalScalar M hb)
      (nodalScalar M hDot) (nodalScalar M hbDot) = 0 := by
  rw [semiDiscrete_entropy_rate_eq M hp (fun _ _ ↦ by simp) hh hsd]; simp [conservativeBeta_apply]

/-- **Trajectory entropy conservation** for $\beta = 0$ along any `IsSemiDiscreteTRSWSolution`. -/
theorem semiDiscrete_trajectory_entropy_conservation (hp : 1 ≤ p)
    {J : Set ℝ} {αFlux : ℝ → IfaceScalarArray M} {f : ℝ → NodalScalarArray M}
    {u : ℝ → dgVectorSpace M} {h hb : ℝ → dgScalarSpace M}
    (hsol : IsSemiDiscreteTRSWSolution M αFlux (fun _ ↦ conservativeBeta M) f J u h hb)
    {t : ℝ} (ht : t ∈ J) :
    deriv (fun s ↦ globalDiscreteEntropy M (nodalScalar M (h s)) (nodalScalar M (hb s))) t = 0 := by
  obtain ⟨hh_pos, uDot, hDot, hbDot, _, hh_d, hhb_d, hsd⟩ := hsol t ht
  exact (hasDerivAt_globalDiscreteEntropy M hh_pos hh_d hhb_d).deriv.trans
    (semiDiscrete_entropy_conservation M hp hh_pos hsd)

/-- **Exact upwind entropy dissipation**: with `upwindBeta`,
$\dot{\mathcal{Z}} = -\frac{1}{2}\sum_{e \in \mathcal{E}^+} \sum_j \omega_j |\mathbf{g}_\perp|\,
[\![b]\!]^2\,|\{\!\{\mathbf{F}\!\}\}\cdot\mathbf{n}^-| \le 0$. -/
theorem semiDiscrete_upwind_entropy_stable (hp : 1 ≤ p) {αFlux : IfaceScalarArray M}
    {f : NodalScalarArray M} {u : dgVectorSpace M} {h hb : dgScalarSpace M}
    {uDot : dgVectorSpace M} {hDot hbDot : dgScalarSpace M}
    (hh : ∀ m i j, 0 < nodalScalar M h m i j)
    (hsd : IsSemiDiscreteTimeDeriv M αFlux
      (upwindBeta M (nodalMassFlux (nodalVec M u) (nodalScalar M h))) f u h hb uDot hDot hbDot) :
    let FN := nodalMassFlux (nodalVec M u) (nodalScalar M h)
    let bN := nodalBuoyancy (nodalScalar M h) (nodalScalar M hb)
    discreteEntropyRate M (nodalScalar M h) (nodalScalar M hb)
        (nodalScalar M hDot) (nodalScalar M hbDot) =
      -(1 / 2 : ℝ) * ∑ e ∈ Finset.univ.filter (fun e : M.Elem × Fin 4 ↦ M.isPlusSide e = true),
        ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M e j *
          ((ifaceJump M bN e j) ^ 2 * |ifaceAvg M FN e j ⬝ᵥ minusConormal M e j|) ∧
    discreteEntropyRate M (nodalScalar M h) (nodalScalar M hb)
      (nodalScalar M hDot) (nodalScalar M hbDot) ≤ 0 := by
  let FN := nodalMassFlux (nodalVec M u) (nodalScalar M h)
  let bN := nodalBuoyancy (nodalScalar M h) (nodalScalar M hb)
  have heq : discreteEntropyRate M (nodalScalar M h) (nodalScalar M hb)
      (nodalScalar M hDot) (nodalScalar M hbDot) =
      -(1 / 2 : ℝ) * ∑ e ∈ Finset.univ.filter (fun e : M.Elem × Fin 4 ↦ M.isPlusSide e = true),
        ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M e j *
          ((ifaceJump M bN e j) ^ 2 * |ifaceAvg M FN e j ⬝ᵥ minusConormal M e j|) := by
    rw [semiDiscrete_entropy_rate_eq M hp (upwindBeta_seam M FN) hh hsd, neg_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hup := upwindBeta_mul_plusConormal M FN e j
    linear_combination gllRefWeights p j * bdryMetricFactor M e j * (ifaceJump M bN e j) ^ 2 * hup
  refine ⟨heq, ?_⟩; rw [heq]; refine mul_nonpos_of_nonpos_of_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (mul_nonneg (gllRefWeights_pos hp j).le (bdryMetricFactor_nonneg M e j))
    (mul_nonneg (sq_nonneg _) (abs_nonneg _))

/-- **Trajectory upwind entropy stability** along any `IsSemiDiscreteTRSWSolution` with
state-dependent `upwindBeta`. -/
theorem semiDiscrete_trajectory_upwind_entropy_stable (hp : 1 ≤ p)
    {J : Set ℝ} {αFlux : ℝ → IfaceScalarArray M} {f : ℝ → NodalScalarArray M}
    {u : ℝ → dgVectorSpace M} {h hb : ℝ → dgScalarSpace M}
    (hsol : IsSemiDiscreteTRSWSolution M αFlux
      (fun s ↦ upwindBeta M (nodalMassFlux (nodalVec M (u s)) (nodalScalar M (h s)))) f J u h hb)
    {t : ℝ} (ht : t ∈ J) :
    deriv (fun s ↦ globalDiscreteEntropy M (nodalScalar M (h s)) (nodalScalar M (hb s))) t ≤ 0 := by
  obtain ⟨hh_pos, uDot, hDot, hbDot, _, hh_d, hhb_d, hsd⟩ := hsol t ht
  rw [(hasDerivAt_globalDiscreteEntropy M hh_pos hh_d hhb_d).deriv]
  exact (semiDiscrete_upwind_entropy_stable M hp hh_pos hsd).2

/-- **Convexity of `globalDiscreteEntropy`** on the positive-depth cone in $V \times S \times S$. -/
theorem convexOn_globalDiscreteEntropy (hp : 1 ≤ p) :
    ConvexOn ℝ {q : dgVectorSpace M × dgScalarSpace M × dgScalarSpace M |
        ∀ m i j, 0 < nodalScalar M q.2.1 m i j}
      (fun q ↦ globalDiscreteEntropy M (nodalScalar M q.2.1) (nodalScalar M q.2.2)) := by
  refine ⟨fun x hx y hy a b ha hb hab m i j ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · change 0 < a * nodalScalar M x.2.1 m i j + b * nodalScalar M y.2.1 m i j
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa [zero_mul, one_mul, zero_add] using hy m i j
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx m i j)) (mul_nonneg hb (hy m i j).le)
  · simp only [globalDiscreteEntropy, elemDiscreteEntropy, elemScalarInner_def, one_mul,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hw := (gllQuadratureWeight_pos hp M m i j).le
    have hconv := convexOn_prognosticEntropy.2 (show ![nodalScalar M x.2.1 m i j,
        nodalScalar M x.2.2 m i j] ∈ {p : Fin 2 → ℝ | 0 < p 0} from hx m i j)
      (show ![nodalScalar M y.2.1 m i j, nodalScalar M y.2.2 m i j] ∈ {p : Fin 2 → ℝ | 0 < p 0}
        from hy m i j) ha hb hab
    have hlhs : prognosticEntropy (a • ![nodalScalar M x.2.1 m i j, nodalScalar M x.2.2 m i j] +
        b • ![nodalScalar M y.2.1 m i j, nodalScalar M y.2.2 m i j]) =
        (nodalScalar M (a • x + b • y).2.2 m i j) ^ 2 /
          (2 * nodalScalar M (a • x + b • y).2.1 m i j) := by simp [prognosticEntropy_def]
    rw [hlhs] at hconv
    simp only [prognosticEntropy_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul] at hconv
    linarith [mul_le_mul_of_nonneg_left hconv hw]

/-- Three-stage third-order Shu–Osher strong-stability-preserving Runge–Kutta (`SSP-RK3`) step. -/
noncomputable def sspRK3Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E → E) (dt : ℝ) (q0 : E) : E :=
  let q1 := q0 + dt • L q0
  let q2 := (3 / 4 : ℝ) • q0 + (1 / 4 : ℝ) • (q1 + dt • L q1)
  (1 / 3 : ℝ) • q0 + (2 / 3 : ℝ) • (q2 + dt • L q2)

/-- **Fully discrete SSP-RK3 positive-depth preservation and entropy stability**: whenever forward
Euler steps preserve positive nodal depth and do not increase `globalDiscreteEntropy`, so does
`sspRK3Step`. -/
theorem sspRK3_globalDiscreteEntropy_le (hp : 1 ≤ p)
    (L : (dgVectorSpace M × dgScalarSpace M × dgScalarSpace M) →
      (dgVectorSpace M × dgScalarSpace M × dgScalarSpace M))
    (dt : ℝ) (q0 : dgVectorSpace M × dgScalarSpace M × dgScalarSpace M)
    (hq0 : ∀ m i j, 0 < nodalScalar M q0.2.1 m i j)
    (hFE_pos : ∀ q, (∀ m i j, 0 < nodalScalar M q.2.1 m i j) →
      ∀ m i j, 0 < nodalScalar M (q + dt • L q).2.1 m i j)
    (hFE_ent : ∀ q, (∀ m i j, 0 < nodalScalar M q.2.1 m i j) →
      globalDiscreteEntropy M (nodalScalar M (q + dt • L q).2.1)
        (nodalScalar M (q + dt • L q).2.2) ≤
      globalDiscreteEntropy M (nodalScalar M q.2.1) (nodalScalar M q.2.2)) :
    (∀ m i j, 0 < nodalScalar M (sspRK3Step L dt q0).2.1 m i j) ∧
      globalDiscreteEntropy M (nodalScalar M (sspRK3Step L dt q0).2.1)
        (nodalScalar M (sspRK3Step L dt q0).2.2) ≤
      globalDiscreteEntropy M (nodalScalar M q0.2.1) (nodalScalar M q0.2.2) := by
  have hC := convexOn_globalDiscreteEntropy M hp
  let q1 := q0 + dt • L q0; have hq1 := hFE_pos q0 hq0; have hZ1 := hFE_ent q0 hq0
  let q1' := q1 + dt • L q1; have hq1' := hFE_pos q1 hq1; have hZ1' := (hFE_ent q1 hq1).trans hZ1
  let q2 := (3 / 4 : ℝ) • q0 + (1 / 4 : ℝ) • q1'
  have hq2 := hC.1 hq0 hq1' (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)
  have hZ2 : globalDiscreteEntropy M (nodalScalar M q2.2.1) (nodalScalar M q2.2.2) ≤
      globalDiscreteEntropy M (nodalScalar M q0.2.1) (nodalScalar M q0.2.2) := by
    have hc := hC.2 hq0 hq1' (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)
    simp only [smul_eq_mul] at hc; linarith
  let q2' := q2 + dt • L q2; have hq2' := hFE_pos q2 hq2; have hZ2' := (hFE_ent q2 hq2).trans hZ2
  have hq3 : ∀ m i j, 0 < nodalScalar M (sspRK3Step L dt q0).2.1 m i j :=
    hC.1 hq0 hq2' (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  refine ⟨hq3, ?_⟩
  have hc := hC.2 hq0 hq2' (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num)
  simp only [smul_eq_mul] at hc; exact hc.trans (by linarith)

end EntropyAndSSPRK3

/-! ### 4. Semi-Discrete Energy Decomposition, Stability, and Conservation -/

section EnergyBalance
variable {p : ℕ} (M : CurvilinearDGMesh p)

/-- Elemental kinetic-internal energy exchange rate $\dot{\mathcal{E}}_K^m$. -/
noncomputable def elemEnergyRateKinInt (βFlux : IfaceScalarArray M) (uN : NodalVecArray M)
    (hN hbN : NodalScalarArray M) (m : M.Elem) : ℝ :=
  let bN := nodalBuoyancy hN hbN; let FN := nodalMassFlux uN hN; let BN := nodalBuoyancyFlux uN hbN
  show ℝ from -elemVecInner M m (fun i j ↦ (1 / 4 : ℝ) • FN m i j)
      (fun i j ↦ bN m i j • discreteGrad M hN m i j + discreteGrad M hbN m i j -
        hN m i j • discreteGrad M bN m i j) -
    elemScalarInner M m (fun i j ↦ (1 / 4 : ℝ) * hN m i j)
      (fun i j ↦ bN m i j * discreteDiv M FN m i j + (FN m i j ⬝ᵥ discreteGrad M bN m i j) +
        discreteDiv M BN m i j) -
    (1 / 2 : ℝ) * elemBdryScalar M m (fun s j ↦
      (elemBdryTrace (hN m) s j • (numFluxB M βFlux bN FN (m, s) j - elemBdryTrace (BN m) s j) +
        (numFluxBuoyancy M βFlux bN (m, s) j * (ifaceAvg M hN (m, s) j -
          elemBdryTrace (hN m) s j)) • elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j)
/-- Global kinetic-internal energy exchange rate $\dot{\mathcal{E}}_K$. -/
noncomputable def globalEnergyRateKinInt (βFlux : IfaceScalarArray M) (uN : NodalVecArray M)
    (hN hbN : NodalScalarArray M) : ℝ :=
  ∑ m : M.Elem, elemEnergyRateKinInt M βFlux uN hN hbN m
/-- Elemental Coriolis energy generation rate $\dot{\mathcal{E}}_C^m$. -/
noncomputable def elemEnergyRateCoriolis (ωN : NodalScalarArray M) (uN : NodalVecArray M)
    (hN : NodalScalarArray M) (m : M.Elem) : ℝ :=
  -elemVecInner M m (nodalMassFlux uN hN m)
    (fun i j ↦ ωN m i j • crossProduct (nodalSurfNormal M m i j) (uN m i j))
/-- Global Coriolis energy generation rate $\dot{\mathcal{E}}_C$. -/
noncomputable def globalEnergyRateCoriolis (ωN : NodalScalarArray M) (uN : NodalVecArray M)
    (hN : NodalScalarArray M) : ℝ :=
  ∑ m : M.Elem, elemEnergyRateCoriolis M ωN uN hN m
/-- Elemental kinetic-potential energy exchange rate $\dot{\mathcal{E}}_P^m$. -/
noncomputable def elemEnergyRateKinPot (αFlux : IfaceScalarArray M) (uN : NodalVecArray M)
    (hN hbN : NodalScalarArray M) (m : M.Elem) : ℝ :=
  let FN := nodalMassFlux uN hN; let GN := nodalPotential uN hbN
  show ℝ from -elemVecInner M m (FN m) (discreteGrad M GN m) -
    elemScalarInner M m (GN m) (discreteDiv M FN m) -
    elemBdryScalar M m (fun s j ↦
      (elemBdryTrace (GN m) s j • (numFluxF M FN (m, s) j - elemBdryTrace (FN m) s j) +
        (numFluxG M αFlux GN FN (m, s) j - elemBdryTrace (GN m) s j) •
          elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j)
/-- Global kinetic-potential energy exchange rate $\dot{\mathcal{E}}_P$. -/
noncomputable def globalEnergyRateKinPot (αFlux : IfaceScalarArray M) (uN : NodalVecArray M)
    (hN hbN : NodalScalarArray M) : ℝ :=
  ∑ m : M.Elem, elemEnergyRateKinPot M αFlux uN hN hbN m

private theorem massFlux_mem_tangent (u : dgVectorSpace M) (hN : NodalScalarArray M) :
    nodalMassFlux (nodalVec M u) hN ∈ nodalTangentSubmodule M := fun m i j ↦ by
  rw [nodalMassFlux_def, smul_dotProduct, nodalVec_dot_nodalSurfNormal M u m i j, smul_zero]

/-- **Exact three-part semi-discrete energy decomposition and interface jump identity**:
$\dot{\mathcal{E}} = \dot{\mathcal{E}}_K + \dot{\mathcal{E}}_C + \dot{\mathcal{E}}_P$ with
$\dot{\mathcal{E}}_C = 0$, $\dot{\mathcal{E}}_K = 0$, and
$\dot{\mathcal{E}}_P = -\sum_{e \in \mathcal{E}^+} \sum_j \omega_j |\mathbf{g}_\perp|\,
\alpha\,([\![\mathbf{F}]\!]\cdot\mathbf{n}^+)^2$. -/
theorem semiDiscrete_energy_rate_eq (hp : 1 ≤ p)
    {αFlux βFlux : IfaceScalarArray M}
    (hα : ∀ e j, αFlux (M.seam e) (M.nodeMap e j) = αFlux e j)
    (hβ : ∀ e j, βFlux (M.seam e) (M.nodeMap e j) = βFlux e j)
    {f : NodalScalarArray M} {u : dgVectorSpace M} {h hb : dgScalarSpace M}
    {uDot : dgVectorSpace M} {hDot hbDot : dgScalarSpace M}
    (hh : ∀ m i j, 0 < nodalScalar M h m i j)
    (hsd : IsSemiDiscreteTimeDeriv M αFlux βFlux f u h hb uDot hDot hbDot) :
    let uN := nodalVec M u; let hN := nodalScalar M h; let hbN := nodalScalar M hb
    let FN := nodalMassFlux uN hN; let ωN := nodalScalar M (discreteVorticity M f u)
    discreteEnergyRate M uN hN hbN (nodalVec M uDot) (nodalScalar M hDot) (nodalScalar M hbDot) =
        globalEnergyRateKinInt M βFlux uN hN hbN + globalEnergyRateCoriolis M ωN uN hN +
          globalEnergyRateKinPot M αFlux uN hN hbN ∧
      globalEnergyRateCoriolis M ωN uN hN = 0 ∧
      globalEnergyRateKinInt M βFlux uN hN hbN = 0 ∧
      globalEnergyRateKinPot M αFlux uN hN hbN =
        -∑ e ∈ Finset.univ.filter (fun e : M.Elem × Fin 4 ↦ M.isPlusSide e = true),
          ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M e j *
            (αFlux e j * (ifaceJump M FN e j ⬝ᵥ plusConormal M e j) ^ 2) ∧
      discreteEnergyRate M uN hN hbN (nodalVec M uDot) (nodalScalar M hDot) (nodalScalar M hbDot) =
        -∑ e ∈ Finset.univ.filter (fun e : M.Elem × Fin 4 ↦ M.isPlusSide e = true),
          ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M e j *
            (αFlux e j * (ifaceJump M FN e j ⬝ᵥ plusConormal M e j) ^ 2) := by
  rcases hsd with ⟨⟨ω, hω, hvel⟩, hmass, hbuoy⟩
  have hω_eq : ω = discreteVorticity M f u := (existsUnique_isDiscreteVorticity M hp f u).unique hω
    (isDiscreteVorticity_discreteVorticity M hp f u)
  subst hω_eq
  let uN := nodalVec M u; let hN := nodalScalar M h; let hbN := nodalScalar M hb
  let bN := nodalBuoyancy hN hbN; let FN := nodalMassFlux uN hN
  let BN := nodalBuoyancyFlux uN hbN; let GN := nodalPotential uN hbN
  let ωN := nodalScalar M (discreteVorticity M f u)
  have hsplit : discreteEnergyRate M uN hN hbN (nodalVec M uDot) (nodalScalar M hDot)
        (nodalScalar M hbDot) = globalEnergyRateKinInt M βFlux uN hN hbN +
        globalEnergyRateCoriolis M ωN uN hN + globalEnergyRateKinPot M αFlux uN hN hbN := by
    simp only [discreteEnergyRate, globalEnergyRateKinInt, globalEnergyRateCoriolis,
      globalEnergyRateKinPot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let wF := (dgVectorNodalEquiv M).symm ⟨FN, massFlux_mem_tangent M u hN⟩
    let ϕG := (dgScalarNodalEquiv M).symm GN
    let ψh := (dgScalarNodalEquiv M).symm (fun m' i j ↦ (1 / 2 : ℝ) * hN m' i j)
    have hv := hvel m wF; have hm_eq := hmass m ϕG; have hb_eq := hbuoy m ψh
    rw [nodalVec_dgVectorNodalEquiv_symm] at hv
    rw [nodalScalar_dgScalarNodalEquiv_symm] at hm_eq hb_eq
    have hv_vol : elemVecInner M m (FN m) (fun i j ↦ ωN m i j • crossProduct
        (nodalSurfNormal M m i j) (uN m i j) + discreteGrad M GN m i j +
        (1 / 4 : ℝ) • (bN m i j • discreteGrad M hN m i j + discreteGrad M hbN m i j -
          hN m i j • discreteGrad M bN m i j)) =
        elemVecInner M m (FN m)
          (fun i j ↦ ωN m i j • crossProduct (nodalSurfNormal M m i j) (uN m i j)) +
        elemVecInner M m (FN m) (discreteGrad M GN m) +
        elemVecInner M m (fun i j ↦ (1 / 4 : ℝ) • FN m i j)
          (fun i j ↦ bN m i j • discreteGrad M hN m i j + discreteGrad M hbN m i j -
            hN m i j • discreteGrad M bN m i j) := by
      simp only [elemVecInner_def, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hb_vol : elemScalarInner M m (fun i j ↦ (1 / 2 : ℝ) * hN m i j) (fun i j ↦
        (1 / 2 : ℝ) * (bN m i j * discreteDiv M FN m i j +
          (FN m i j ⬝ᵥ discreteGrad M bN m i j) + discreteDiv M BN m i j)) =
        elemScalarInner M m (fun i j ↦ (1 / 4 : ℝ) * hN m i j) (fun i j ↦
          bN m i j * discreteDiv M FN m i j + (FN m i j ⬝ᵥ discreteGrad M bN m i j) +
            discreteDiv M BN m i j) := by
      simp only [elemScalarInner_def]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hbd_eq : elemBdryScalar M m (fun s j ↦ (elemBdryTrace (FN m) s j ⬝ᵥ
          bdryConormal M (m, s) j) * ((1 / 2 : ℝ) * numFluxBuoyancy M βFlux bN (m, s) j *
          (ifaceAvg M hN (m, s) j - elemBdryTrace (hN m) s j) +
          (numFluxG M αFlux GN FN (m, s) j - elemBdryTrace (GN m) s j))) +
        elemBdryScalar M m (fun s j ↦ elemBdryTrace (GN m) s j *
          ((numFluxF M FN (m, s) j - elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j)) +
        elemBdryScalar M m (fun s j ↦ elemBdryTrace (fun i j ↦ (1 / 2 : ℝ) * hN m i j) s j *
          ((numFluxB M βFlux bN FN (m, s) j - elemBdryTrace (BN m) s j) ⬝ᵥ
            bdryConormal M (m, s) j)) =
        (1 / 2 : ℝ) * elemBdryScalar M m (fun s j ↦
          (elemBdryTrace (hN m) s j • (numFluxB M βFlux bN FN (m, s) j -
            elemBdryTrace (BN m) s j) + (numFluxBuoyancy M βFlux bN (m, s) j *
            (ifaceAvg M hN (m, s) j - elemBdryTrace (hN m) s j)) •
              elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j) +
        elemBdryScalar M m (fun s j ↦ (elemBdryTrace (GN m) s j •
          (numFluxF M FN (m, s) j - elemBdryTrace (FN m) s j) +
          (numFluxG M αFlux GN FN (m, s) j - elemBdryTrace (GN m) s j) •
            elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j) := by
      rw [elemBdryScalar_add, elemBdryScalar_add, elemBdryScalar_mul, elemBdryScalar_add]
      exact elemBdryScalar_congr M m fun s j ↦ by
        simp only [elemBdryTrace_eq', add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    change elemVecInner M m (FN m) (nodalVec M uDot m) +
      elemScalarInner M m (GN m) (nodalScalar M hDot m) +
      elemScalarInner M m (fun i j ↦ (1 / 2 : ℝ) * hN m i j) (nodalScalar M hbDot m) =
      elemEnergyRateKinInt M βFlux uN hN hbN m + elemEnergyRateCoriolis M ωN uN hN m +
      elemEnergyRateKinPot M αFlux uN hN hbN m
    dsimp only [elemEnergyRateKinInt, elemEnergyRateCoriolis, elemEnergyRateKinPot]
    linear_combination hv + hm_eq + hb_eq - hv_vol - hb_vol - hbd_eq
  have hC : globalEnergyRateCoriolis M ωN uN hN = 0 := by
    simp only [globalEnergyRateCoriolis, elemEnergyRateCoriolis, elemVecInner_def]
    refine Finset.sum_eq_zero fun m _ ↦ neg_eq_zero.mpr (Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [nodalMassFlux_def, smul_dotProduct, dotProduct_smul, dot_cross_self, smul_zero, smul_zero,
      mul_zero]
  have hK : globalEnergyRateKinInt M βFlux uN hN hbN = 0 := by
    let qK : M.Elem × Fin 4 → Fin (p + 1) → (Fin 3 → ℝ) := fun e j ↦
      bdryTrace hN e j • numFluxB M βFlux bN FN e j +
        (numFluxBuoyancy M βFlux bN e j * (ifaceAvg M hN e j - bdryTrace hN e j)) •
          bdryTrace FN e j
    have helK : ∀ m, elemEnergyRateKinInt M βFlux uN hN hbN m =
        -(1 / 2 : ℝ) * elemBdryScalar M m (fun s j ↦ qK (m, s) j ⬝ᵥ bdryConormal M (m, s) j) := by
      intro m
      have hsbp1 := element_sbp_nodal hp M m hN BN; have hsbp2 := element_sbp_nodal hp M m hbN FN
      have hhb_eq : ∀ i j, hN m i j * bN m i j = hbN m i j := fun i j ↦ by
        dsimp only [bN]; rw [nodalBuoyancy_def, mul_comm, div_mul_cancel₀ _ (hh m i j).ne']
      have hvolK : -elemVecInner M m (fun i j ↦ (1 / 4 : ℝ) • FN m i j)
            (fun i j ↦ bN m i j • discreteGrad M hN m i j + discreteGrad M hbN m i j -
              hN m i j • discreteGrad M bN m i j) -
          elemScalarInner M m (fun i j ↦ (1 / 4 : ℝ) * hN m i j)
            (fun i j ↦ bN m i j * discreteDiv M FN m i j + (FN m i j ⬝ᵥ discreteGrad M bN m i j) +
              discreteDiv M BN m i j) =
          -(1 / 4 : ℝ) * (elemScalarInner M m (hN m) (discreteDiv M BN m) +
            elemVecInner M m (discreteGrad M hN m) (BN m)) -
          (1 / 4 : ℝ) * (elemScalarInner M m (hbN m) (discreteDiv M FN m) +
            elemVecInner M m (discreteGrad M hbN m) (FN m)) := by
        simp only [elemVecInner_def, elemScalarInner_def, mul_add, Finset.mul_sum,
          ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : bN m i j * (FN m i j ⬝ᵥ discreteGrad M hN m i j) =
            discreteGrad M hN m i j ⬝ᵥ BN m i j := by
          dsimp only [bN, FN, BN]; rw [dotProduct_comm, ← smul_eq_mul, ← dotProduct_smul,
            bN_smul_FN_eq_BN M hh m i j]
        have h2 : FN m i j ⬝ᵥ discreteGrad M hbN m i j = discreteGrad M hbN m i j ⬝ᵥ FN m i j :=
          dotProduct_comm _ _
        simp only [smul_dotProduct, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
        linear_combination -(1 / 4 : ℝ) *
          (gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j) *
          (h1 + h2 + hhb_eq i j * discreteDiv M FN m i j)
      have hbdK : -(1 / 4 : ℝ) * elemBdryInner M m (fun i j ↦ hN m i j • BN m i j) -
          (1 / 4 : ℝ) * elemBdryInner M m (fun i j ↦ hbN m i j • FN m i j) -
          (1 / 2 : ℝ) * elemBdryScalar M m (fun s j ↦
            (elemBdryTrace (hN m) s j • (numFluxB M βFlux bN FN (m, s) j -
              elemBdryTrace (BN m) s j) + (numFluxBuoyancy M βFlux bN (m, s) j *
              (ifaceAvg M hN (m, s) j - elemBdryTrace (hN m) s j)) •
                elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j) =
          -(1 / 2 : ℝ) * elemBdryScalar M m
            (fun s j ↦ qK (m, s) j ⬝ᵥ bdryConormal M (m, s) j) := by
        rw [elemBdryInner_def, elemBdryInner_def, elemBdryScalar_mul, elemBdryScalar_mul,
          elemBdryScalar_mul, elemBdryScalar_mul, elemBdryScalar_sub, elemBdryScalar_sub]
        refine elemBdryScalar_congr M m fun s j ↦ ?_
        have hhbF : elemBdryTrace (hbN m) s j • elemBdryTrace (FN m) s j =
            elemBdryTrace (hN m) s j • elemBdryTrace (BN m) s j := by
          dsimp only [FN, BN]
          simp only [elemBdryTrace_eq', nodalMassFlux_def, nodalBuoyancyFlux_def, smul_smul,
            mul_comm]
        dsimp only [qK]; simp only [bdryTrace_eq', elemBdryTrace_eq'] at hhbF ⊢
        rw [hhbF]; simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      dsimp only [elemEnergyRateKinInt]
      linear_combination hvolK - (1 / 4 : ℝ) * hsbp1 - (1 / 4 : ℝ) * hsbp2 + hbdK
    simp only [globalEnergyRateKinInt, helK, ← Finset.mul_sum]
    rw [sum_elemBdryScalar_conormal_eq_plus_jump M qK]
    suffices h0 : (∑ e ∈ Finset.univ.filter (fun e : M.Elem × Fin 4 ↦ M.isPlusSide e = true),
        ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M e j *
          (jump (qK e j) (qK (M.seam e) (M.nodeMap e j)) ⬝ᵥ bdryConormal M e j)) = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have he_plus : M.isPlusSide e = true := (Finset.mem_filter.mp he).2
    have hq_jmp : jump (qK e j) (qK (M.seam e) (M.nodeMap e j)) = 0 := by
      have hh_p := (plusTrace_of_isPlusSide M hN he_plus j).symm
      have hh_m := (minusTrace_of_isPlusSide M hN he_plus j).symm
      have hF_p := (plusTrace_of_isPlusSide M FN he_plus j).symm
      have hF_m := (minusTrace_of_isPlusSide M FN he_plus j).symm
      have hB_s := numFluxB_seam M hβ bN FN e j; have hb_s := numFluxBuoyancy_seam M hβ bN e j
      have havg_s := ifaceAvg_seam M hN e j
      ext k; dsimp only [qK]
      rw [hh_p, hh_m, hF_p, hF_m, hB_s, hb_s, havg_s, numFluxB_def, ifaceAvg_def, ifaceAvg_def,
        avg_def, avg_def, jump_def]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
    rw [hq_jmp, zero_dotProduct, mul_zero]
  have hP : globalEnergyRateKinPot M αFlux uN hN hbN =
      -∑ e ∈ Finset.univ.filter (fun e : M.Elem × Fin 4 ↦ M.isPlusSide e = true),
        ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M e j *
          (αFlux e j * (ifaceJump M FN e j ⬝ᵥ plusConormal M e j) ^ 2) := by
    let qP : M.Elem × Fin 4 → Fin (p + 1) → (Fin 3 → ℝ) := fun e j ↦
      bdryTrace GN e j • numFluxF M FN e j + numFluxG M αFlux GN FN e j • bdryTrace FN e j -
        bdryTrace GN e j • bdryTrace FN e j
    have helP : ∀ m, elemEnergyRateKinPot M αFlux uN hN hbN m =
        -elemBdryScalar M m (fun s j ↦ qP (m, s) j ⬝ᵥ bdryConormal M (m, s) j) := by
      intro m
      have hsbp := element_sbp_nodal hp M m GN FN; rw [elemVecInner_comm] at hsbp
      have hbdP : elemBdryInner M m (fun i j ↦ GN m i j • FN m i j) +
          elemBdryScalar M m (fun s j ↦
            (elemBdryTrace (GN m) s j • (numFluxF M FN (m, s) j - elemBdryTrace (FN m) s j) +
              (numFluxG M αFlux GN FN (m, s) j - elemBdryTrace (GN m) s j) •
                elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j) =
          elemBdryScalar M m (fun s j ↦ qP (m, s) j ⬝ᵥ bdryConormal M (m, s) j) := by
        rw [elemBdryInner_def, elemBdryScalar_add]
        exact elemBdryScalar_congr M m fun s j ↦ by
          dsimp only [qP]; simp only [bdryTrace_eq', elemBdryTrace_eq', add_dotProduct,
            sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      dsimp only [elemEnergyRateKinPot]; linear_combination -hsbp - hbdP
    simp only [globalEnergyRateKinPot, helP, Finset.sum_neg_distrib]
    rw [sum_elemBdryScalar_conormal_eq_plus_jump M qP]; congr 1
    refine Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have he_plus : M.isPlusSide e = true := (Finset.mem_filter.mp he).2
    have hG_p := (plusTrace_of_isPlusSide M GN he_plus j).symm
    have hG_m := (minusTrace_of_isPlusSide M GN he_plus j).symm
    have hF_p := (plusTrace_of_isPlusSide M FN he_plus j).symm
    have hF_m := (minusTrace_of_isPlusSide M FN he_plus j).symm
    have hn_p := (plusConormal_of_isPlusSide M he_plus j).symm
    have hF_s := numFluxF_seam M FN e j; have hG_s := numFluxG_seam M hα GN FN e j
    have hq_jmp : jump (qP e j) (qP (M.seam e) (M.nodeMap e j)) =
        (αFlux e j * (ifaceJump M FN e j ⬝ᵥ plusConormal M e j)) • ifaceJump M FN e j := by
      ext k; dsimp only [qP]
      rw [hG_p, hG_m, hF_p, hF_m, hF_s, hG_s, numFluxF_def, numFluxG_def, ifaceAvg_def,
        ifaceAvg_def, ifaceJump_def, avg_def, avg_def, jump_def, jump_def]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hq_jmp, hn_p, smul_dotProduct, smul_eq_mul]; ring
  exact ⟨hsplit, hC, hK, hP, by rw [hsplit, hK, hC, hP]; ring⟩

/-- **Semi-discrete energy stability**: $\dot{\mathcal{E}} \le 0$ whenever $\alpha \ge 0$. -/
theorem semiDiscrete_energy_stable (hp : 1 ≤ p)
    {αFlux βFlux : IfaceScalarArray M}
    (hα : ∀ e j, αFlux (M.seam e) (M.nodeMap e j) = αFlux e j)
    (hβ : ∀ e j, βFlux (M.seam e) (M.nodeMap e j) = βFlux e j)
    {f : NodalScalarArray M} {u : dgVectorSpace M} {h hb : dgScalarSpace M}
    {uDot : dgVectorSpace M} {hDot hbDot : dgScalarSpace M}
    (hh : ∀ m i j, 0 < nodalScalar M h m i j)
    (hsd : IsSemiDiscreteTimeDeriv M αFlux βFlux f u h hb uDot hDot hbDot)
    (hα_nonneg : ∀ e j, 0 ≤ αFlux e j) :
    discreteEnergyRate M (nodalVec M u) (nodalScalar M h) (nodalScalar M hb)
      (nodalVec M uDot) (nodalScalar M hDot) (nodalScalar M hbDot) ≤ 0 := by
  rw [(semiDiscrete_energy_rate_eq M hp hα hβ hh hsd).2.2.2.2, neg_nonpos]
  exact Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (mul_nonneg (gllRefWeights_pos hp j).le (bdryMetricFactor_nonneg M e j))
    (mul_nonneg (hα_nonneg e j) (sq_nonneg _))

/-- **Semi-discrete energy conservation** for centered potential flux $\alpha = 0$. -/
theorem semiDiscrete_energy_conservation (hp : 1 ≤ p)
    {βFlux : IfaceScalarArray M} (hβ : ∀ e j, βFlux (M.seam e) (M.nodeMap e j) = βFlux e j)
    {f : NodalScalarArray M} {u : dgVectorSpace M} {h hb : dgScalarSpace M}
    {uDot : dgVectorSpace M} {hDot hbDot : dgScalarSpace M}
    (hh : ∀ m i j, 0 < nodalScalar M h m i j)
    (hsd : IsSemiDiscreteTimeDeriv M (conservativeAlpha M) βFlux f u h hb uDot hDot hbDot) :
    discreteEnergyRate M (nodalVec M u) (nodalScalar M h) (nodalScalar M hb)
      (nodalVec M uDot) (nodalScalar M hDot) (nodalScalar M hbDot) = 0 := by
  rw [(semiDiscrete_energy_rate_eq M hp (fun _ _ ↦ by simp) hβ hh hsd).2.2.2.2]
  simp [conservativeAlpha_apply]

/-- **Rusanov semi-discrete energy stability**: for $0 \le g$ and positive nodal depth, the
nonlinear state-dependent Rusanov penalty `rusanovAlpha M g (nodalVec M u) (nodalScalar M h)`
satisfies $\dot{\mathcal{E}} \le 0$. -/
theorem semiDiscrete_rusanov_energy_stable (hp : 1 ≤ p) {g : ℝ} (hg : 0 ≤ g)
    {βFlux : IfaceScalarArray M} (hβ : ∀ e j, βFlux (M.seam e) (M.nodeMap e j) = βFlux e j)
    {f : NodalScalarArray M} {u : dgVectorSpace M} {h hb : dgScalarSpace M}
    {uDot : dgVectorSpace M} {hDot hbDot : dgScalarSpace M}
    (hh : ∀ m i j, 0 < nodalScalar M h m i j)
    (hsd : IsSemiDiscreteTimeDeriv M (rusanovAlpha M g (nodalVec M u) (nodalScalar M h))
      βFlux f u h hb uDot hDot hbDot) :
    discreteEnergyRate M (nodalVec M u) (nodalScalar M h) (nodalScalar M hb)
      (nodalVec M uDot) (nodalScalar M hDot) (nodalScalar M hbDot) ≤ 0 :=
  let _ := hg
  semiDiscrete_energy_stable M hp (rusanovAlpha_seam M g _ _) hβ hh hsd
    (rusanovAlpha_nonneg M g _ hh)

/-- **Trajectory energy conservation** for $\alpha = 0$ along any `IsSemiDiscreteTRSWSolution`. -/
theorem semiDiscrete_trajectory_energy_conservation (hp : 1 ≤ p)
    {J : Set ℝ} {βFlux : ℝ → IfaceScalarArray M}
    (hβ : ∀ t ∈ J, ∀ e j, βFlux t (M.seam e) (M.nodeMap e j) = βFlux t e j)
    {f : ℝ → NodalScalarArray M} {u : ℝ → dgVectorSpace M} {h hb : ℝ → dgScalarSpace M}
    (hsol : IsSemiDiscreteTRSWSolution M (fun _ ↦ conservativeAlpha M) βFlux f J u h hb)
    {t : ℝ} (ht : t ∈ J) :
    deriv (fun s ↦ globalDiscreteEnergy M
      (nodalVec M (u s)) (nodalScalar M (h s)) (nodalScalar M (hb s))) t = 0 := by
  obtain ⟨hh_pos, uDot, hDot, hbDot, hu_d, hh_d, hhb_d, hsd⟩ := hsol t ht
  exact (hasDerivAt_globalDiscreteEnergy M hu_d hh_d hhb_d).deriv.trans
    (semiDiscrete_energy_conservation M hp (hβ t ht) hh_pos hsd)

/-- **Trajectory Rusanov energy stability** along any `IsSemiDiscreteTRSWSolution` with the
nonlinear state-dependent Rusanov penalty `rusanovAlpha`. -/
theorem semiDiscrete_trajectory_rusanov_energy_stable (hp : 1 ≤ p) {g : ℝ}
    (hg : 0 ≤ g) {J : Set ℝ} {βFlux : ℝ → IfaceScalarArray M}
    (hβ : ∀ t ∈ J, ∀ e j, βFlux t (M.seam e) (M.nodeMap e j) = βFlux t e j)
    {f : ℝ → NodalScalarArray M} {u : ℝ → dgVectorSpace M} {h hb : ℝ → dgScalarSpace M}
    (hsol : IsSemiDiscreteTRSWSolution M
      (fun s ↦ rusanovAlpha M g (nodalVec M (u s)) (nodalScalar M (h s))) βFlux f J u h hb)
    {t : ℝ} (ht : t ∈ J) :
    deriv (fun s ↦ globalDiscreteEnergy M
      (nodalVec M (u s)) (nodalScalar M (h s)) (nodalScalar M (hb s))) t ≤ 0 := by
  obtain ⟨hh_pos, uDot, hDot, hbDot, hu_d, hh_d, hhb_d, hsd⟩ := hsol t ht
  rw [(hasDerivAt_globalDiscreteEnergy M hu_d hh_d hhb_d).deriv]
  exact semiDiscrete_rusanov_energy_stable M hp hg (hβ t ht) hh_pos hsd

end EnergyBalance

/-! ### 5. Total Discrete Vorticity Conservation and Compatible Buoyancy Advection -/

section VorticityAndCompatibility
variable {p : ℕ} (M : CurvilinearDGMesh p)

/-- **Total discrete vorticity identity**: for any `ω` satisfying `IsDiscreteVorticity M f u ω`,
$\mathcal{W} = \langle 1, \omega \rangle_\Omega = \langle 1, f \rangle_\Omega$. -/
theorem semiDiscrete_total_vorticity_eq {f : NodalScalarArray M} {u : dgVectorSpace M}
    {ω : dgScalarSpace M} (hω : IsDiscreteVorticity M f u ω) :
    globalDiscreteVorticity M (nodalScalar M ω) = globalScalarInner M (fun _ _ _ ↦ 1) f := by
  let oneS : dgScalarSpace M := ⟨fun _ _ ↦ 1, const_mem_dgScalarSpace M 1⟩
  have hel : ∀ m, elemScalarInner M m (fun _ _ ↦ 1) (nodalScalar M ω m) =
      elemScalarInner M m (fun _ _ ↦ 1) (f m) +
      elemBdryScalar M m
        (fun s j ↦ ifaceAvg M (nodalVec M u) (m, s) j ⬝ᵥ bdryTangent M (m, s) j) := by
    intro m; have h1 := hω m oneS
    have h1n : nodalScalar M oneS m = fun _ _ ↦ 1 := by ext i j; rfl
    rw [h1n] at h1
    have hc0 : elemVecInner M m (-discreteCurlNormal M (nodalScalar M oneS) m)
        (nodalVec M u m) = 0 := by
      change elemVecInner M m (-discreteCurlNormal M (fun _ _ _ ↦ 1) m) (nodalVec M u m) = 0
      simp [discreteCurlNormal_const_eq_zero, elemVecInner_def]
    have hbd : elemBdryScalar M m (fun s j ↦ elemBdryTrace (fun _ _ ↦ (1 : ℝ)) s j *
          (ifaceAvg M (nodalVec M u) (m, s) j ⬝ᵥ bdryTangent M (m, s) j)) =
        elemBdryScalar M m
          (fun s j ↦ ifaceAvg M (nodalVec M u) (m, s) j ⬝ᵥ bdryTangent M (m, s) j) :=
      elemBdryScalar_congr M m fun _ _ ↦ by rw [elemBdryTrace_eq', one_mul]
    linear_combination h1 + hc0 + hbd
  rw [globalDiscreteVorticity, globalScalarInner_def, globalScalarInner_def]; simp_rw [hel]
  rw [Finset.sum_add_distrib, sum_elemBdryScalar_singleValued_tangent_eq_zero M
    (ifaceAvg M (nodalVec M u)) (ifaceAvg_seam M (nodalVec M u)), add_zero]

/-- **Conservation of total discrete vorticity** along any trajectory with time-independent
Coriolis parameter $f_0$ on an open time domain $J$. -/
theorem semiDiscrete_vorticity_conservation {f₀ : NodalScalarArray M} {J : Set ℝ}
    (hJ_open : IsOpen J) {u : ℝ → dgVectorSpace M} {ω : ℝ → dgScalarSpace M}
    (hω : ∀ s ∈ J, IsDiscreteVorticity M f₀ (u s) (ω s)) {t : ℝ} (ht : t ∈ J) :
    deriv (fun s ↦ globalDiscreteVorticity M (nodalScalar M (ω s))) t = 0 := by
  have hev : (fun s ↦ globalDiscreteVorticity M (nodalScalar M (ω s))) =ᶠ[𝓝 t]
      fun _ ↦ globalScalarInner M (fun _ _ _ ↦ 1) f₀ := by
    filter_upwards [hJ_open.mem_nhds ht] with s hs
    exact semiDiscrete_total_vorticity_eq M (hω s hs)
  exact ((hasDerivAt_const t (globalScalarInner M (fun _ _ _ ↦ 1) f₀)).congr_of_eventuallyEq
    hev).deriv

/-- **Compatible buoyancy advection**: when $hb = c \cdot h$ (in particular $c = 1$, $b = 1$
everywhere) with positive nodal depth and $p \ge 1$, $(hb)_t = c \cdot h_t$. -/
theorem semiDiscrete_compatible_buoyancy_advection (hp : 1 ≤ p)
    {αFlux βFlux : IfaceScalarArray M} {f : NodalScalarArray M} {c : ℝ}
    {u : dgVectorSpace M} {h hb : dgScalarSpace M}
    {uDot : dgVectorSpace M} {hDot hbDot : dgScalarSpace M}
    (hh : ∀ m i j, 0 < nodalScalar M h m i j) (hhb : hb = c • h)
    (hsd : IsSemiDiscreteTimeDeriv M αFlux βFlux f u h hb uDot hDot hbDot) :
    hbDot = c • hDot := by
  rcases hsd with ⟨_, hmass, hbuoy⟩
  let uN := nodalVec M u; let hN := nodalScalar M h; let hbN := nodalScalar M hb
  let FN := nodalMassFlux uN hN
  have hhb_n : ∀ m i j, hbN m i j = c * hN m i j := fun m i j ↦ by
    dsimp only [hbN, hN]; rw [hhb]; rfl
  have hbN_eq : nodalBuoyancy hN hbN = fun _ _ _ ↦ c := by
    ext m i j; rw [nodalBuoyancy_def, hhb_n, mul_div_cancel_right₀ c (hh m i j).ne']
  have hBN_eq : nodalBuoyancyFlux uN hbN = fun m i j ↦ c • FN m i j := by
    ext m i j k; rw [nodalBuoyancyFlux_def]; dsimp only [FN]; rw [nodalMassFlux_def, hhb_n]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hdiv_BN : ∀ m i j, discreteDiv M (nodalBuoyancyFlux uN hbN) m i j =
      c * discreteDiv M FN m i j := fun m i j ↦ by
    rw [hBN_eq, discreteDiv_def, discreteDiv_def]
    have hc1 : ∀ k, nodalJacobian M m k j * contraComp1 M (fun m' i' j' ↦ c • FN m' i' j') m k j =
        c * (nodalJacobian M m k j * contraComp1 M FN m k j) := fun k ↦ by
      rw [contraComp1_eq', contraComp1_eq', smul_dotProduct, smul_eq_mul]; ring
    have hc2 : ∀ l, nodalJacobian M m i l * contraComp2 M (fun m' i' j' ↦ c • FN m' i' j') m i l =
        c * (nodalJacobian M m i l * contraComp2 M FN m i l) := fun l ↦ by
      rw [contraComp2_eq', contraComp2_eq', smul_dotProduct, smul_eq_mul]; ring
    simp_rw [hc1, hc2, mul_left_comm _ c _, ← Finset.mul_sum]; ring
  have hbHat : ∀ e j, numFluxBuoyancy M βFlux (nodalBuoyancy hN hbN) e j = c := fun e j ↦ by
    rw [hbN_eq, numFluxBuoyancy_def, ifaceAvg_const, ifaceJump_const, mul_zero, add_zero]
  refine dgScalar_eq_of_forall_globalScalarInner_eq hp M fun ψ ↦ ?_
  simp only [globalScalarInner_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm_eq := hmass m ψ; have hb_eq := hbuoy m ψ
  have hvol_eq : elemScalarInner M m (nodalScalar M ψ m) (fun i j ↦ (1 / 2 : ℝ) *
      (nodalBuoyancy hN hbN m i j * discreteDiv M FN m i j +
        (FN m i j ⬝ᵥ discreteGrad M (nodalBuoyancy hN hbN) m i j) +
        discreteDiv M (nodalBuoyancyFlux uN hbN) m i j)) =
      c * elemScalarInner M m (nodalScalar M ψ m) (discreteDiv M FN m) := by
    simp only [hbN_eq, discreteGrad_const_eq_zero, dotProduct_zero, add_zero, hdiv_BN,
      elemScalarInner_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hbd_eq : elemBdryScalar M m (fun s j ↦ elemBdryTrace (nodalScalar M ψ m) s j *
      ((numFluxB M βFlux (nodalBuoyancy hN hbN) FN (m, s) j -
        elemBdryTrace (nodalBuoyancyFlux uN hbN m) s j) ⬝ᵥ bdryConormal M (m, s) j)) =
      c * elemBdryScalar M m (fun s j ↦ elemBdryTrace (nodalScalar M ψ m) s j *
        ((numFluxF M FN (m, s) j - elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j)) := by
    rw [elemBdryScalar_mul]; exact elemBdryScalar_congr M m fun s j ↦ by
      simp only [numFluxB_def, hbHat, hBN_eq, numFluxF_def, elemBdryTrace_eq', sub_dotProduct,
        smul_dotProduct, smul_eq_mul]; ring
  have hsc := elemScalarInner_smul_right M m c (nodalScalar M ψ m) (nodalScalar M hDot m)
  change elemScalarInner M m (nodalScalar M ψ m) (nodalScalar M hbDot m) =
    elemScalarInner M m (nodalScalar M ψ m) (c • nodalScalar M hDot m)
  linear_combination hb_eq - hvol_eq - hbd_eq - hsc - c * hm_eq

/-- **Forward preservation of uniform buoyancy**: along any entropy-stable
`IsSemiDiscreteTRSWSolution` (covering both $\beta = 0$ and `upwindBeta`) on an order-connected
time domain $J \ni 0$, if $hb(0) = c \cdot h(0)$, then $hb(t) = c \cdot h(t)$ for all
$t \in J \cap [0, \infty)$. -/
theorem semiDiscrete_const_buoyancy_preserved (hp : 1 ≤ p)
    {J : Set ℝ} (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    {αFlux βFlux : ℝ → IfaceScalarArray M}
    (hβ : ∀ s ∈ J, ∀ e j, βFlux s (M.seam e) (M.nodeMap e j) = βFlux s e j)
    {f : ℝ → NodalScalarArray M} {c : ℝ}
    {u : ℝ → dgVectorSpace M} {h hb : ℝ → dgScalarSpace M} (hhb0 : hb 0 = c • h 0)
    (hsol : IsSemiDiscreteTRSWSolution M αFlux βFlux f J u h hb)
    (hsign : ∀ s ∈ J, ∀ e j, 0 ≤ βFlux s e j *
      (ifaceAvg M (nodalMassFlux (nodalVec M (u s)) (nodalScalar M (h s))) e j ⬝ᵥ
        plusConormal M e j))
    {t : ℝ} (ht : t ∈ J) (ht0 : 0 ≤ t) : hb t = c • h t := by
  let V : ℝ → ℝ := fun s ↦
    globalDiscreteEntropy M (nodalScalar M (h s)) (nodalScalar M (hb s)) -
      c * globalDiscreteBuoyancy M (nodalScalar M (hb s)) +
      (c ^ 2 / 2) * globalDiscreteMass M (nodalScalar M (h s))
  have hV_eq : ∀ s ∈ J, V s = ∑ m : M.Elem, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j *
        ((nodalScalar M (hb s) m i j - c * nodalScalar M (h s) m i j) ^ 2 /
          (2 * nodalScalar M (h s) m i j)) := fun s hs ↦ by
    have hpos := (hsol s hs).1
    simp only [V, globalDiscreteEntropy, elemDiscreteEntropy, globalDiscreteBuoyancy,
      elemDiscreteBuoyancy, globalDiscreteMass, elemDiscreteMass, elemScalarInner_def, one_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    have hne := (hpos m i j).ne'; field_simp [hne]; ring
  have hV_deriv : ∀ s ∈ J, ∃ d ≤ 0, HasDerivAt V d s := fun s hs ↦ by
    obtain ⟨hh_pos, uDot, hDot, hbDot, _, hh_d, hhb_d, hsd⟩ := hsol s hs
    obtain ⟨hm0, hb0⟩ := semiDiscrete_mass_and_buoyancy_rate_zero M hp (hβ s hs) hh_pos hsd
    have hZ_le := semiDiscrete_entropy_stable M hp (hβ s hs) hh_pos hsd (hsign s hs)
    have hd := ((hasDerivAt_globalDiscreteEntropy M hh_pos hh_d hhb_d).sub
      ((hasDerivAt_globalDiscreteBuoyancy M hhb_d).const_mul c)).add
      ((hasDerivAt_globalDiscreteMass M hh_d).const_mul (c ^ 2 / 2))
    rw [hm0, hb0, mul_zero, mul_zero, sub_zero, add_zero] at hd; exact ⟨_, hZ_le, hd⟩
  have hV0 : V 0 = 0 := by
    rw [hV_eq 0 h0J]; refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ ?_
    have heq : nodalScalar M (hb 0) m i j = c * nodalScalar M (h 0) m i j := by rw [hhb0]; rfl
    rw [heq, sub_self, zero_pow two_ne_zero, zero_div, mul_zero]
  have hVt_le : V t ≤ 0 := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · exact hV0.le
    · have hsub : Set.Icc 0 t ⊆ J := hJ_ord.out h0J ht
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope V ht_pos
        (fun s hs ↦ let ⟨_, _, hd⟩ := hV_deriv s (hsub hs); hd.continuousAt.continuousWithinAt)
        (fun s hs ↦ let ⟨_, _, hd⟩ := hV_deriv s (hsub (Set.Ioo_subset_Icc_self hs))
          hd.differentiableAt.differentiableWithinAt)
      obtain ⟨d, hd_le, hd⟩ := hV_deriv ξ (hsub (Set.Ioo_subset_Icc_self hξ))
      rw [hd.deriv, hV0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hslope; nlinarith
  have hterm_nn : ∀ m i j, 0 ≤ gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j *
      ((nodalScalar M (hb t) m i j - c * nodalScalar M (h t) m i j) ^ 2 /
        (2 * nodalScalar M (h t) m i j)) := fun m i j ↦
    mul_nonneg (gllQuadratureWeight_pos hp M m i j).le
      (div_nonneg (sq_nonneg _) (by linarith [(hsol t ht).1 m i j]))
  have hVt_eq : V t = 0 := le_antisymm hVt_le (by
    rw [hV_eq t ht]; exact Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hterm_nn m i j)
  rw [hV_eq t ht, Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn m i j] at hVt_eq
  refine (dgScalarNodalEquiv M).injective ?_; ext m i j
  have hm := hVt_eq m (Finset.mem_univ m)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm_nn m i j] at hm
  have hi := hm i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn m i j] at hi
  have hj := (mul_eq_zero.mp (hi j (Finset.mem_univ j))).resolve_left
    (gllQuadratureWeight_pos hp M m i j).ne'
  have hsq : (nodalScalar M (hb t) m i j - c * nodalScalar M (h t) m i j) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hj).resolve_right (by linarith [(hsol t ht).1 m i j])
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end VorticityAndCompatibility

end Papers.arxiv_2310_16237
