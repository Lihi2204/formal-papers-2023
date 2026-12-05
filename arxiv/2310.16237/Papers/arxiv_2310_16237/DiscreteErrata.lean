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

public import Papers.arxiv_2310_16237.SemiDiscreteStability

import Mathlib.Tactic.LinearCombination

/-!
# Unsplit-Velocity Energy Drift and Discrete Flux/Sign Errata Counterexamples

Formalization of the Section 5.2.3 unsplit-velocity energy growth formula
(`unsplitVelocity_energy_rate`) and explicit counterexamples on `rectPeriodicMesh` to the literal
printed flux/sign conventions in `arXiv:2310.16237v3`, proved under standard Lean axioms.

## Source correspondence

- Section 5.2.3 (Eq. (87), `main.tex:822`): `IsUnsplitVelocityTimeDeriv`,
  `unsplitVelocity_energy_rate`, `erratum_unsplit_energy_sign_counterexample` ($\dot{\mathcal{E}} =
  0$ vs. printed $-6 \ne 0$).
- Section 3.4 & Section 4.2 (Eq. (64) & Eq. (74)): `erratum_rawPrintedBeta_generates_entropy`
  ($\dot{\mathcal{Z}} = 4 > 0$ for `rawPrintedBeta` vs. $-4 < 0$ for `upwindBeta`).
- Section 4.3 (Eq. (83)): `erratum_negative_alpha_generates_energy`
  ($\dot{\mathcal{E}} = 8 > 0$ for $\alpha = -1 < 0$).
-/

@[expose] public section

namespace Papers.arxiv_2310_16237

open scoped Matrix
open NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts

private theorem bdryTrace_eq'' {α : Type*} {p : ℕ} {Elem : Type*}
    (f : Elem → Fin (p + 1) → Fin (p + 1) → α) (e : Elem × Fin 4) (j : Fin (p + 1)) :
    bdryTrace f e j = f e.1 (bdryRefIdx p e.2 j).1 (bdryRefIdx p e.2 j).2 := rfl
private theorem elemBdryTrace_eq'' {α : Type*} {p : ℕ}
    (f : Fin (p + 1) → Fin (p + 1) → α) (s : Fin 4) (j : Fin (p + 1)) :
    elemBdryTrace f s j = f (bdryRefIdx p s j).1 (bdryRefIdx p s j).2 := rfl

private theorem massFlux_mem_tangent' {p : ℕ} (M : CurvilinearDGMesh p) (u : dgVectorSpace M)
    (hN : NodalScalarArray M) :
    nodalMassFlux (nodalVec M u) hN ∈ nodalTangentSubmodule M := fun m i j ↦ by
  rw [nodalMassFlux_def, smul_dotProduct, nodalVec_dot_nodalSurfNormal M u m i j, smul_zero]

/-- Variational time-derivative relation for the entropy-conserving unsplit-velocity variant
($\alpha = 0, \beta = 0$), replacing the split pressure-gradient volume term by
$\frac{1}{2} b \nabla_d h$. -/
def IsUnsplitVelocityTimeDeriv {p : ℕ} (M : CurvilinearDGMesh p) (f : NodalScalarArray M)
    (u : dgVectorSpace M) (h hb : dgScalarSpace M)
    (uDot : dgVectorSpace M) (hDot hbDot : dgScalarSpace M) : Prop :=
  let uN := nodalVec M u; let hN := nodalScalar M h; let hbN := nodalScalar M hb
  let bN := nodalBuoyancy hN hbN; let FN := nodalMassFlux uN hN
  let BN := nodalBuoyancyFlux uN hbN; let GN := nodalPotential uN hbN
  (∃ ω : dgScalarSpace M, IsDiscreteVorticity M f u ω ∧
    ∀ (m : M.Elem) (w : dgVectorSpace M),
      elemVecInner M m (nodalVec M w m) (nodalVec M uDot m) +
        elemVecInner M m (nodalVec M w m) (fun i j ↦
          nodalScalar M ω m i j • crossProduct (nodalSurfNormal M m i j) (uN m i j) +
            discreteGrad M GN m i j + ((1 / 2 : ℝ) * bN m i j) • discreteGrad M hN m i j) +
        elemBdryScalar M m (fun s j ↦
          (elemBdryTrace (nodalVec M w m) s j ⬝ᵥ bdryConormal M (m, s) j) *
            ((1 / 2 : ℝ) * numFluxBuoyancy M (conservativeBeta M) bN (m, s) j *
              (ifaceAvg M hN (m, s) j - elemBdryTrace (hN m) s j) +
              (numFluxG M (conservativeAlpha M) GN FN (m, s) j - elemBdryTrace (GN m) s j))) = 0) ∧
  (∀ (m : M.Elem) (ϕ : dgScalarSpace M),
    elemScalarInner M m (nodalScalar M ϕ m) (nodalScalar M hDot m) +
      elemScalarInner M m (nodalScalar M ϕ m) (discreteDiv M FN m) +
      elemBdryScalar M m (fun s j ↦ elemBdryTrace (nodalScalar M ϕ m) s j *
        ((numFluxF M FN (m, s) j - elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j)) = 0) ∧
  (∀ (m : M.Elem) (ψ : dgScalarSpace M),
    elemScalarInner M m (nodalScalar M ψ m) (nodalScalar M hbDot m) +
      elemScalarInner M m (nodalScalar M ψ m) (fun i j ↦
        (1 / 2 : ℝ) * (bN m i j * discreteDiv M FN m i j +
          (FN m i j ⬝ᵥ discreteGrad M bN m i j) + discreteDiv M BN m i j)) +
      elemBdryScalar M m (fun s j ↦ elemBdryTrace (nodalScalar M ψ m) s j *
        ((numFluxB M (conservativeBeta M) bN FN (m, s) j - elemBdryTrace (BN m) s j) ⬝ᵥ
          bdryConormal M (m, s) j)) = 0)

/-- **Exact unsplit-velocity energy growth formula**:
$\dot{\mathcal{E}} = \frac{1}{4}\langle \mathbf{F}, \nabla_d(hb) - b\nabla_d h - h\nabla_d b
\rangle_\Omega$. -/
theorem unsplitVelocity_energy_rate {p : ℕ} (hp : 1 ≤ p) (M : CurvilinearDGMesh p)
    {f : NodalScalarArray M} {u : dgVectorSpace M} {h hb : dgScalarSpace M}
    {uDot : dgVectorSpace M} {hDot hbDot : dgScalarSpace M}
    (hh : ∀ m i j, 0 < nodalScalar M h m i j)
    (hunsplit : IsUnsplitVelocityTimeDeriv M f u h hb uDot hDot hbDot) :
    let uN := nodalVec M u; let hN := nodalScalar M h; let hbN := nodalScalar M hb
    let bN := nodalBuoyancy hN hbN; let FN := nodalMassFlux uN hN
    discreteEnergyRate M uN hN hbN (nodalVec M uDot) (nodalScalar M hDot) (nodalScalar M hbDot) =
      (1 / 4 : ℝ) * globalVecInner M FN (fun m i j ↦ discreteGrad M hbN m i j -
        bN m i j • discreteGrad M hN m i j - hN m i j • discreteGrad M bN m i j) := by
  let uDotSplit := dgVelocityRHS M (conservativeAlpha M) (conservativeBeta M) f u h hb
  let hDotSplit := dgDepthRHS M u h
  let hbDotSplit := dgBuoyancyRHS M (conservativeBeta M) u h hb
  have hsd := isSemiDiscreteTimeDeriv_dgRHS M hp (conservativeAlpha M) (conservativeBeta M) f u h hb
  have hE0 := semiDiscrete_energy_conservation M hp (fun _ _ ↦ rfl) hh hsd
  rcases hunsplit with ⟨⟨ω₁, hω₁, hvel₁⟩, hmass₁, hbuoy₁⟩
  rcases hsd with ⟨⟨ω₂, hω₂, hvel₂⟩, hmass₂, hbuoy₂⟩
  have hω_eq : ω₁ = ω₂ := (existsUnique_isDiscreteVorticity M hp f u).unique hω₁ hω₂; subst hω_eq
  let uN := nodalVec M u; let hN := nodalScalar M h; let hbN := nodalScalar M hb
  let bN := nodalBuoyancy hN hbN; let FN := nodalMassFlux uN hN; let GN := nodalPotential uN hbN
  have hdiff : discreteEnergyRate M uN hN hbN (nodalVec M uDot) (nodalScalar M hDot)
        (nodalScalar M hbDot) -
      discreteEnergyRate M uN hN hbN (nodalVec M uDotSplit) (nodalScalar M hDotSplit)
        (nodalScalar M hbDotSplit) =
      (1 / 4 : ℝ) * globalVecInner M FN (fun m i j ↦ discreteGrad M hbN m i j -
        bN m i j • discreteGrad M hN m i j - hN m i j • discreteGrad M bN m i j) := by
    simp only [discreteEnergyRate_def, elemDiscreteEnergyRate_def, globalVecInner_def,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let wF := (dgVectorNodalEquiv M).symm ⟨FN, massFlux_mem_tangent' M u hN⟩
    let ϕG := (dgScalarNodalEquiv M).symm GN
    let ψh := (dgScalarNodalEquiv M).symm (fun m' i j ↦ (1 / 2 : ℝ) * hN m' i j)
    have hv1 := hvel₁ m wF; have hv2 := hvel₂ m wF
    have hm1 := hmass₁ m ϕG; have hm2 := hmass₂ m ϕG
    have hb1 := hbuoy₁ m ψh; have hb2 := hbuoy₂ m ψh
    rw [nodalVec_dgVectorNodalEquiv_symm] at hv1 hv2
    rw [nodalScalar_dgScalarNodalEquiv_symm] at hm1 hm2 hb1 hb2
    have hvd : elemVecInner M m (FN m) (fun i j ↦ nodalScalar M ω₁ m i j •
          crossProduct (nodalSurfNormal M m i j) (uN m i j) + discreteGrad M GN m i j +
          (1 / 4 : ℝ) • (bN m i j • discreteGrad M hN m i j + discreteGrad M hbN m i j -
            hN m i j • discreteGrad M bN m i j)) -
        elemVecInner M m (FN m) (fun i j ↦ nodalScalar M ω₁ m i j •
          crossProduct (nodalSurfNormal M m i j) (uN m i j) + discreteGrad M GN m i j +
          ((1 / 2 : ℝ) * bN m i j) • discreteGrad M hN m i j) =
        (1 / 4 : ℝ) * elemVecInner M m (FN m) (fun i j ↦ discreteGrad M hbN m i j -
          bN m i j • discreteGrad M hN m i j - hN m i j • discreteGrad M bN m i j) := by
      simp only [elemVecInner_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    change (elemVecInner M m (FN m) (nodalVec M uDot m) +
        elemScalarInner M m (GN m) (nodalScalar M hDot m) +
        elemScalarInner M m (fun i j ↦ (1 / 2 : ℝ) * hN m i j) (nodalScalar M hbDot m)) -
      (elemVecInner M m (FN m) (nodalVec M uDotSplit m) +
        elemScalarInner M m (GN m) (nodalScalar M hDotSplit m) +
        elemScalarInner M m (fun i j ↦ (1 / 2 : ℝ) * hN m i j) (nodalScalar M hbDotSplit m)) = _
    linear_combination hv1 - hv2 + hm1 - hm2 + hb1 - hb2 + hvd
  linarith

/-! #### Geometry Helpers on `rectPeriodicMesh` and Discrete Errata Counterexamples -/

private theorem rectSeam_eq (e : (Fin 2 × Fin 2) × Fin 4) : rectSeam e =
    let flip : Fin 2 → Fin 2 := fun | 0 => 1 | 1 => 0
    match e.2 with
    | 0 => ((flip e.1.1, e.1.2), 1) | 1 => ((flip e.1.1, e.1.2), 0)
    | 2 => ((e.1.1, flip e.1.2), 3) | 3 => ((e.1.1, flip e.1.2), 2) := rfl
private theorem rect_seam (e : rectPeriodicMesh.Elem × Fin 4) :
    rectPeriodicMesh.seam e = rectSeam e := rfl
private theorem rect_nodeMap (e : rectPeriodicMesh.Elem × Fin 4) (j : Fin 2) :
    rectPeriodicMesh.nodeMap e j = j := rfl
private theorem rect_isPlusSide (e : rectPeriodicMesh.Elem × Fin 4) :
    rectPeriodicMesh.isPlusSide e =
      match e.2 with | 0 => true | 1 => false | 2 => true | 3 => false := rfl
private theorem rect_sqrt4 : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private theorem rect_fderiv0 (m : Fin 2 × Fin 2) (ξ v : Fin 2 → ℝ) :
    fderiv ℝ (fun s : Fin 2 → ℝ ↦ 4 * (m.1.1 : ℝ) + 2 * (s 0 + 1)) ξ v = 2 * v 0 := by
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  have hfn : (fun s : Fin 2 → ℝ ↦ 4 * (m.1.1 : ℝ) + 2 * (s 0 + 1)) =
      ⇑(p0 + p0) + fun _ ↦ 4 * (m.1.1 : ℝ) + 2 := by ext s; simp [p0]; ring
  rw [hfn, ((p0 + p0).hasFDerivAt.add (hasFDerivAt_const _ ξ)).fderiv]; simp [p0]; ring
private theorem rect_fderiv1 (m : Fin 2 × Fin 2) (ξ v : Fin 2 → ℝ) :
    fderiv ℝ (fun s : Fin 2 → ℝ ↦ 2 * (m.2.1 : ℝ) + (s 1 + 1)) ξ v = v 1 := by
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hfn : (fun s : Fin 2 → ℝ ↦ 2 * (m.2.1 : ℝ) + (s 1 + 1)) =
      ⇑p1 + fun _ ↦ 2 * (m.2.1 : ℝ) + 1 := by ext s; simp [p1]; ring
  rw [hfn, (p1.hasFDerivAt.add (hasFDerivAt_const _ ξ)).fderiv]; simp [p1]
private theorem rect_cov1 (m : Fin 2 × Fin 2) (ξ : Fin 2 → ℝ) :
    covVec1 (rectInvRefMap m) ξ = ![2, 0, 0] := by
  ext k; fin_cases k
  · exact (rect_fderiv0 m ξ (Pi.single 0 1)).trans (by simp)
  · exact (rect_fderiv1 m ξ (Pi.single 0 1)).trans (by simp)
  · change fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) ξ (Pi.single 0 1) = 0
    rw [(hasFDerivAt_const (0 : ℝ) ξ).fderiv]; simp
private theorem rect_cov2 (m : Fin 2 × Fin 2) (ξ : Fin 2 → ℝ) :
    covVec2 (rectInvRefMap m) ξ = ![0, 1, 0] := by
  ext k; fin_cases k
  · exact (rect_fderiv0 m ξ (Pi.single 1 1)).trans (by simp)
  · exact (rect_fderiv1 m ξ (Pi.single 1 1)).trans (by simp)
  · change fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) ξ (Pi.single 1 1) = 0
    rw [(hasFDerivAt_const (0 : ℝ) ξ).fderiv]; simp
private theorem rect_cross (m : Fin 2 × Fin 2) (ξ : Fin 2 → ℝ) :
    crossProduct (covVec1 (rectInvRefMap m) ξ) (covVec2 (rectInvRefMap m) ξ) = ![0, 0, 2] := by
  rw [rect_cov1, rect_cov2]; ext k; fin_cases k <;> simp [cross_apply]
private theorem rect_unitNormal (m : Fin 2 × Fin 2) (ξ : Fin 2 → ℝ) :
    elemUnitNormal (rectInvRefMap m) ξ = ![0, 0, 1] := by
  have hd : (![0, 0, 2] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 2] = 4 := by simp; norm_num
  rw [elemUnitNormal_def, elemJacobian_def, rect_cross, hd, rect_sqrt4]; ext k; fin_cases k <;> simp
private theorem rect_normal (m : rectPeriodicMesh.Elem) (i j : Fin 2) :
    nodalSurfNormal rectPeriodicMesh m i j = ![0, 0, 1] :=
  rect_unitNormal m (gllPoint2D 1 i j)
private theorem rect_jacobian (m : rectPeriodicMesh.Elem) (i j : Fin 2) :
    nodalJacobian rectPeriodicMesh m i j = 2 := by
  let m' : Fin 2 × Fin 2 := m
  have hd : (![0, 0, 2] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 2] = 4 := by simp; norm_num
  change elemJacobian (rectInvRefMap m') (gllPoint2D 1 i j) = 2
  rw [elemJacobian_def, rect_cross, hd, rect_sqrt4]
private theorem rect_contra1 (m : rectPeriodicMesh.Elem) (i j : Fin 2) :
    nodalContra1 rectPeriodicMesh m i j = ![1 / 2, 0, 0] := by
  let m' : Fin 2 × Fin 2 := m
  rw [nodalContra1_def, contraVec1_def, ← nodalJacobian_def, ← nodalSurfNormal_def, rect_jacobian,
    rect_normal]
  change (2 : ℝ)⁻¹ • crossProduct (covVec2 (rectInvRefMap m') (gllPoint2D 1 i j)) ![0, 0, 1] = _
  rw [rect_cov2]; ext k; fin_cases k <;> simp [cross_apply]
private theorem rect_bdryMetric (e : rectPeriodicMesh.Elem × Fin 4) (j : Fin 2) :
    bdryMetricFactor rectPeriodicMesh e j =
      match e.2 with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 := by
  rcases e with ⟨m, s⟩; let m' : Fin 2 × Fin 2 := m
  have h1 : (![2, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![2, 0, 0] = 4 := by simp; norm_num
  have h2 : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by simp
  change edgeMetricFactor (rectInvRefMap m') s (bdryRefPoint 1 s j) = _
  fin_cases s <;> simp [rect_cov1, rect_cov2, h1, h2, rect_sqrt4]
private theorem rect_bdryConormal (e : rectPeriodicMesh.Elem × Fin 4) (j : Fin 2) :
    bdryConormal rectPeriodicMesh e j =
      match e.2 with
      | 0 => ![1, 0, 0] | 1 => ![-1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![0, -1, 0] := by
  rcases e with ⟨m, s⟩; let m' : Fin 2 × Fin 2 := m
  have h1 : (![2, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![2, 0, 0] = 4 := by simp; norm_num
  have h2 : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by simp
  change outwardConormal (rectInvRefMap m') s (bdryRefPoint 1 s j) = _
  fin_cases s <;> (ext k; fin_cases k <;>
    simp [rect_cov1, rect_cov2, rect_unitNormal, h1, h2, rect_sqrt4, cross_apply])
private theorem rect_gllWeights_one (j : Fin 2) : gllRefWeights 1 j = 1 := by
  have hsum := sum_gllRefWeights (N := 1) le_rfl; rw [Fin.sum_univ_two] at hsum
  have hd : ∀ i : Fin 2, ∑ k : Fin 2, gllDiffMatrix 1 i k * gllRefNodes 1 k = 1 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using
      congr_fun (gllDiffMatrix_mulVec_eval_poly (P := 1) Polynomial.natDegree_X_le) i
  have hibp := (isFSBPOperator_gll (P := 1) le_rfl).discrete_ibp_endpoints (Nat.succ_pos 1)
    (gllRefNodes 1) (gllRefNodes 1)
  have hlast : (⟨1 + 1 - 1, by omega⟩ : Fin 2) = 1 := rfl
  have hg0 : gllRefNodes 1 0 = -1 := gllRefNodes_zero 1
  have hg1 : gllRefNodes 1 1 = 1 := gllRefNodes_last (P := 1) le_rfl
  rw [hlast, show (⟨0, Nat.succ_pos 1⟩ : Fin 2) = 0 from rfl, hg0, hg1] at hibp
  have ht1 : gllRefNodes 1 ⬝ᵥ (Matrix.diagonal (gllRefWeights 1) *ᵥ
      (gllDiffMatrix 1 *ᵥ gllRefNodes 1)) = -gllRefWeights 1 0 + gllRefWeights 1 1 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, hd, mul_one]
    rw [Fin.sum_univ_two, hg0, hg1]; ring
  have ht2 : gllRefNodes 1 ⬝ᵥ ((gllDiffMatrix 1)ᵀ *ᵥ (Matrix.diagonal (gllRefWeights 1) *ᵥ
      gllRefNodes 1)) = -gllRefWeights 1 0 + gllRefWeights 1 1 := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, hd]
    rw [Fin.sum_univ_two, hg0, hg1]; ring
  rw [ht1, ht2] at hibp
  fin_cases j <;> [change gllRefWeights 1 0 = 1; change gllRefWeights 1 1 = 1] <;> linarith
private theorem rect_gllDiff_one (i : Fin 2) :
    gllDiffMatrix 1 i 0 = -(1 / 2 : ℝ) ∧ gllDiffMatrix 1 i 1 = (1 / 2 : ℝ) := by
  have h0 := sum_gllDiffMatrix_row 1 i; rw [Fin.sum_univ_two] at h0
  have h1 : ∑ k : Fin 2, gllDiffMatrix 1 i k * gllRefNodes 1 k = 1 := by
    simpa [Matrix.mulVec, dotProduct] using
      congr_fun (gllDiffMatrix_mulVec_eval_poly (P := 1) Polynomial.natDegree_X_le) i
  rw [Fin.sum_univ_two, gllRefNodes_zero 1,
    show gllRefNodes 1 1 = 1 from gllRefNodes_last (P := 1) le_rfl] at h1
  constructor <;> linarith

private theorem sum_fin_one_add_one (g : Fin (1 + 1) → ℝ) :
    (∑ i : Fin (1 + 1), g i) = g 0 + g 1 := Fin.sum_univ_two g

private theorem sum_rect_elem (f : rectPeriodicMesh.Elem → ℝ) :
    (∑ m : rectPeriodicMesh.Elem, f m) =
      f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  let g : Fin 2 × Fin 2 → ℝ := fun p ↦ f p
  change (∑ p : Fin 2 × Fin 2, g p) = g (0, 0) + g (0, 1) + g (1, 0) + g (1, 1)
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring

private theorem sum_rectPlusEdges (f : rectPeriodicMesh.Elem × Fin 4 → ℝ) :
    (∑ e ∈ Finset.univ.filter (fun e : rectPeriodicMesh.Elem × Fin 4 ↦
        rectPeriodicMesh.isPlusSide e = true), f e) =
      (f ((0, 0), 0) + f ((0, 0), 2)) + (f ((0, 1), 0) + f ((0, 1), 2)) +
        (f ((1, 0), 0) + f ((1, 0), 2)) + (f ((1, 1), 0) + f ((1, 1), 2)) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, sum_rect_elem]
  simp only [Fin.sum_univ_four, rect_isPlusSide]; norm_num

/-- **Counterexample to the literal printed sign in `rawPrintedBeta`**: on `rectPeriodicMesh` with
$h = 1$, $\mathbf{u} = (-1, 0, 0)$, and $hb = 2$ on $m_1 = 0$ else $1$, `rawPrintedBeta` generates
entropy ($\dot{\mathcal{Z}} = 4 > 0$), whereas `upwindBeta` dissipates entropy
($\dot{\mathcal{Z}} = -4 < 0$). -/
theorem erratum_rawPrintedBeta_generates_entropy :
    ∃ (u : dgVectorSpace rectPeriodicMesh) (h hb : dgScalarSpace rectPeriodicMesh),
      (∀ m i j, 0 < nodalScalar rectPeriodicMesh h m i j) ∧
      let FN := nodalMassFlux (nodalVec rectPeriodicMesh u) (nodalScalar rectPeriodicMesh h)
      let hDotRaw := dgDepthRHS rectPeriodicMesh u h
      let hbDotRaw := dgBuoyancyRHS rectPeriodicMesh (rawPrintedBeta rectPeriodicMesh FN) u h hb
      let hbDotUpw := dgBuoyancyRHS rectPeriodicMesh (upwindBeta rectPeriodicMesh FN) u h hb
      discreteEntropyRate rectPeriodicMesh (nodalScalar rectPeriodicMesh h)
        (nodalScalar rectPeriodicMesh hb) (nodalScalar rectPeriodicMesh hDotRaw)
        (nodalScalar rectPeriodicMesh hbDotRaw) = 4 ∧
      discreteEntropyRate rectPeriodicMesh (nodalScalar rectPeriodicMesh h)
        (nodalScalar rectPeriodicMesh hb) (nodalScalar rectPeriodicMesh hDotRaw)
        (nodalScalar rectPeriodicMesh hbDotUpw) = -4 := by
  let hbArr : NodalScalarArray rectPeriodicMesh :=
    fun m _ _ ↦ if (m : Fin 2 × Fin 2).1 = 0 then (2 : ℝ) else 1
  let u : dgVectorSpace rectPeriodicMesh := (dgVectorNodalEquiv rectPeriodicMesh).symm
    ⟨fun _ _ _ ↦ ![-1, 0, 0], fun m i j ↦ by rw [rect_normal]; simp⟩
  let h : dgScalarSpace rectPeriodicMesh := (dgScalarNodalEquiv rectPeriodicMesh).symm
    (fun _ _ _ ↦ 1)
  let hb : dgScalarSpace rectPeriodicMesh := (dgScalarNodalEquiv rectPeriodicMesh).symm hbArr
  have huN : nodalVec rectPeriodicMesh u = fun _ _ _ ↦ ![-1, 0, 0] :=
    nodalVec_dgVectorNodalEquiv_symm rectPeriodicMesh _
  have hhN : nodalScalar rectPeriodicMesh h = fun _ _ _ ↦ 1 :=
    nodalScalar_dgScalarNodalEquiv_symm rectPeriodicMesh _
  have hhbN : nodalScalar rectPeriodicMesh hb = hbArr :=
    nodalScalar_dgScalarNodalEquiv_symm rectPeriodicMesh _
  have hh_pos : ∀ m i j, 0 < nodalScalar rectPeriodicMesh h m i j := fun _ _ _ ↦ by
    rw [hhN]; norm_num
  have hF_const : nodalMassFlux (fun (_ : rectPeriodicMesh.Elem) (_ _ : Fin 2) ↦ ![-1, 0, 0])
      (fun _ _ _ ↦ 1) = fun _ _ _ ↦ ![-1, 0, 0] := by
    ext m i j k; simp [nodalMassFlux_def]
  have hb_eq : nodalBuoyancy (fun _ _ _ ↦ 1) hbArr = hbArr := by
    ext m i j; simp [nodalBuoyancy_def]
  have hcon_seam : ∀ (e : rectPeriodicMesh.Elem × Fin 4) (j : Fin 2),
      bdryConormal rectPeriodicMesh (rectPeriodicMesh.seam e) j =
        match e.2 with
        | 0 => ![-1, 0, 0] | 1 => ![1, 0, 0] | 2 => ![0, -1, 0] | 3 => ![0, 1, 0] := by
    rintro ⟨m, s⟩ j; fin_cases s <;> exact rect_bdryConormal (rectSeam (m, _)) j
  have htr_const : ∀ (v : Fin 3 → ℝ) (e : rectPeriodicMesh.Elem × Fin 4) (j : Fin 2),
      bdryTrace (fun (_ : rectPeriodicMesh.Elem) (_ _ : Fin 2) ↦ v)
        (rectPeriodicMesh.seam e) j = v :=
    fun _ _ _ ↦ rfl
  have htr_hb : ∀ (e : rectPeriodicMesh.Elem × Fin 4) (j : Fin 2),
      bdryTrace hbArr (rectPeriodicMesh.seam e) j =
        match e.2 with
        | 0 => if (e.1 : Fin 2 × Fin 2).1 = 0 then (1 : ℝ) else 2
        | 1 => if (e.1 : Fin 2 × Fin 2).1 = 0 then 1 else 2
        | 2 => if (e.1 : Fin 2 × Fin 2).1 = 0 then 2 else 1
        | 3 => if (e.1 : Fin 2 × Fin 2).1 = 0 then 2 else 1 := by
    rintro ⟨⟨a, b⟩, s⟩ j; fin_cases a <;> fin_cases b <;> fin_cases s <;> rfl
  refine ⟨u, h, hb, hh_pos, ?_, ?_⟩
  · have hsd := isSemiDiscreteTimeDeriv_dgRHS rectPeriodicMesh (p := 1) le_rfl
      (conservativeAlpha rectPeriodicMesh) (rawPrintedBeta rectPeriodicMesh
        (nodalMassFlux (nodalVec rectPeriodicMesh u) (nodalScalar rectPeriodicMesh h)))
      (fun _ _ _ ↦ 0) u h hb
    have hrate := semiDiscrete_entropy_rate_eq rectPeriodicMesh le_rfl
      (rawPrintedBeta_seam rectPeriodicMesh _) hh_pos hsd
    rw [hrate, huN, hhN, hhbN, hF_const, hb_eq, sum_rectPlusEdges]
    simp only [sum_fin_one_add_one, rect_gllWeights_one, rect_bdryMetric, rawPrintedBeta_def,
      realSign_def, ifaceJump_def, ifaceAvg_def, plusTrace_def, minusTrace_def, plusConormal_def,
      minusConormal_def, rect_isPlusSide, rect_nodeMap, rect_bdryConormal, hcon_seam,
      htr_const, htr_hb, bdryTrace_eq'', jump_def, avg_def, hbArr, dotProduct, Fin.sum_univ_three]
    norm_num
  · have hsd := isSemiDiscreteTimeDeriv_dgRHS rectPeriodicMesh (p := 1) le_rfl
      (conservativeAlpha rectPeriodicMesh) (upwindBeta rectPeriodicMesh
        (nodalMassFlux (nodalVec rectPeriodicMesh u) (nodalScalar rectPeriodicMesh h)))
      (fun _ _ _ ↦ 0) u h hb
    rw [(semiDiscrete_upwind_entropy_stable rectPeriodicMesh le_rfl hh_pos hsd).1, huN, hhN, hhbN,
      hF_const, hb_eq, sum_rectPlusEdges]
    simp only [sum_fin_one_add_one, rect_gllWeights_one, rect_bdryMetric, ifaceJump_def,
      ifaceAvg_def, plusTrace_def, minusTrace_def, minusConormal_def, rect_isPlusSide,
      rect_nodeMap, rect_bdryConormal, hcon_seam, htr_const, htr_hb, bdryTrace_eq'', jump_def,
      avg_def, hbArr, dotProduct, Fin.sum_univ_three]
    norm_num

/-- **Counterexample to negative potential penalty $\alpha < 0$**: on `rectPeriodicMesh` with
$h = hb = 1$, $\mathbf{u} = (1, 0, 0)$ on $m_1 = 0$ else $0$, and $\alpha = -1$,
$\dot{\mathcal{E}} = 8 > 0$. -/
theorem erratum_negative_alpha_generates_energy :
    ∃ (u : dgVectorSpace rectPeriodicMesh) (h hb : dgScalarSpace rectPeriodicMesh),
      (∀ m i j, 0 < nodalScalar rectPeriodicMesh h m i j) ∧
      let αNeg : IfaceScalarArray rectPeriodicMesh := fun _ _ ↦ -1
      let uDot := dgVelocityRHS rectPeriodicMesh αNeg (conservativeBeta rectPeriodicMesh)
        (fun _ _ _ ↦ 0) u h hb
      let hDot := dgDepthRHS rectPeriodicMesh u h
      let hbDot := dgBuoyancyRHS rectPeriodicMesh (conservativeBeta rectPeriodicMesh) u h hb
      discreteEnergyRate rectPeriodicMesh (nodalVec rectPeriodicMesh u)
        (nodalScalar rectPeriodicMesh h) (nodalScalar rectPeriodicMesh hb)
        (nodalVec rectPeriodicMesh uDot) (nodalScalar rectPeriodicMesh hDot)
        (nodalScalar rectPeriodicMesh hbDot) = 8 := by
  let uArr : NodalVecArray rectPeriodicMesh :=
    fun m _ _ ↦ if (m : Fin 2 × Fin 2).1 = 0 then ![1, 0, 0] else ![0, 0, 0]
  let u : dgVectorSpace rectPeriodicMesh := (dgVectorNodalEquiv rectPeriodicMesh).symm
    ⟨uArr, fun m i j ↦ by dsimp only [uArr]; rw [rect_normal]; split_ifs <;> simp⟩
  let h : dgScalarSpace rectPeriodicMesh := (dgScalarNodalEquiv rectPeriodicMesh).symm
    (fun _ _ _ ↦ 1)
  have huN : nodalVec rectPeriodicMesh u = uArr :=
    nodalVec_dgVectorNodalEquiv_symm rectPeriodicMesh _
  have hhN : nodalScalar rectPeriodicMesh h = fun _ _ _ ↦ 1 :=
    nodalScalar_dgScalarNodalEquiv_symm rectPeriodicMesh _
  have hh_pos : ∀ m i j, 0 < nodalScalar rectPeriodicMesh h m i j := fun _ _ _ ↦ by
    rw [hhN]; norm_num
  have hF_eq : nodalMassFlux uArr (fun _ _ _ ↦ 1) = uArr := by
    ext m i j k; simp [nodalMassFlux_def]
  have htr_u : ∀ (e : rectPeriodicMesh.Elem × Fin 4) (j : Fin 2),
      bdryTrace uArr (rectPeriodicMesh.seam e) j =
        match e.2 with
        | 0 => if (e.1 : Fin 2 × Fin 2).1 = 0 then ![0, 0, 0] else ![1, 0, 0]
        | 1 => if (e.1 : Fin 2 × Fin 2).1 = 0 then ![0, 0, 0] else ![1, 0, 0]
        | 2 => if (e.1 : Fin 2 × Fin 2).1 = 0 then ![1, 0, 0] else ![0, 0, 0]
        | 3 => if (e.1 : Fin 2 × Fin 2).1 = 0 then ![1, 0, 0] else ![0, 0, 0] := by
    rintro ⟨⟨a, b⟩, s⟩ j; fin_cases a <;> fin_cases b <;> fin_cases s <;> rfl
  refine ⟨u, h, h, hh_pos, ?_⟩; dsimp only
  have hsd := isSemiDiscreteTimeDeriv_dgRHS rectPeriodicMesh (p := 1) le_rfl (fun _ _ ↦ -1)
    (conservativeBeta rectPeriodicMesh) (fun _ _ _ ↦ 0) u h h
  rw [(semiDiscrete_energy_rate_eq rectPeriodicMesh le_rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    hh_pos hsd).2.2.2.2, huN, hhN, hF_eq, sum_rectPlusEdges]
  simp only [sum_fin_one_add_one, rect_isPlusSide, rect_gllWeights_one, rect_bdryMetric,
    ifaceJump_def, plusTrace_def, minusTrace_def, plusConormal_def, rect_nodeMap,
    rect_bdryConormal, htr_u, bdryTrace_eq'', jump_def, uArr, dotProduct, Fin.sum_univ_three]
  norm_num

/-- **Counterexample to the printed sign combination in the unsplit-velocity energy-growth
formula**: on `rectPeriodicMesh` with $h_{ij}^m = 1 + i$, $hb = h$ ($b = 1$), and
$\mathbf{u} = (1, 0, 0)$, the true unsplit-velocity energy rate is $\dot{\mathcal{E}} = 0$, whereas
$\frac{1}{4}\langle \mathbf{F}, h\nabla_d b - \nabla_d(hb) - b\nabla_d h \rangle_\Omega = -6$. -/
theorem erratum_unsplit_energy_sign_counterexample :
    ∃ (u : dgVectorSpace rectPeriodicMesh) (h hb : dgScalarSpace rectPeriodicMesh)
      (uDot : dgVectorSpace rectPeriodicMesh) (hDot hbDot : dgScalarSpace rectPeriodicMesh),
      (∀ m i j, 0 < nodalScalar rectPeriodicMesh h m i j) ∧
      IsUnsplitVelocityTimeDeriv rectPeriodicMesh (fun _ _ _ ↦ 0) u h hb uDot hDot hbDot ∧
      let uN := nodalVec rectPeriodicMesh u; let hN := nodalScalar rectPeriodicMesh h
      let hbN := nodalScalar rectPeriodicMesh hb; let bN := nodalBuoyancy hN hbN
      let FN := nodalMassFlux uN hN
      discreteEnergyRate rectPeriodicMesh uN hN hbN (nodalVec rectPeriodicMesh uDot)
        (nodalScalar rectPeriodicMesh hDot) (nodalScalar rectPeriodicMesh hbDot) = 0 ∧
      (1 / 4 : ℝ) * globalVecInner rectPeriodicMesh FN (fun m i j ↦
        hN m i j • discreteGrad rectPeriodicMesh bN m i j -
        discreteGrad rectPeriodicMesh hbN m i j -
        bN m i j • discreteGrad rectPeriodicMesh hN m i j) = -6 := by
  let u : dgVectorSpace rectPeriodicMesh := (dgVectorNodalEquiv rectPeriodicMesh).symm
    ⟨fun _ _ _ ↦ ![1, 0, 0], fun m i j ↦ by rw [rect_normal]; simp⟩
  let h : dgScalarSpace rectPeriodicMesh := (dgScalarNodalEquiv rectPeriodicMesh).symm
    (fun _ i _ ↦ 1 + (i.1 : ℝ))
  have huN : nodalVec rectPeriodicMesh u = fun _ _ _ ↦ ![1, 0, 0] :=
    nodalVec_dgVectorNodalEquiv_symm rectPeriodicMesh _
  have hhN : nodalScalar rectPeriodicMesh h = fun _ i _ ↦ 1 + (i.1 : ℝ) :=
    nodalScalar_dgScalarNodalEquiv_symm rectPeriodicMesh _
  have hh_pos : ∀ m i j, 0 < nodalScalar rectPeriodicMesh h m i j := fun _ i _ ↦ by
    rw [hhN]; fin_cases i <;> norm_num
  have hb_one : nodalBuoyancy (nodalScalar rectPeriodicMesh h) (nodalScalar rectPeriodicMesh h) =
      fun _ _ _ ↦ 1 := by ext m i j; rw [nodalBuoyancy_def, div_self (hh_pos m i j).ne']
  let uDot := dgVelocityRHS rectPeriodicMesh (conservativeAlpha rectPeriodicMesh)
    (conservativeBeta rectPeriodicMesh) (fun _ _ _ ↦ 0) u h h
  let hDot := dgDepthRHS rectPeriodicMesh u h
  let hbDot := dgBuoyancyRHS rectPeriodicMesh (conservativeBeta rectPeriodicMesh) u h h
  have hsd := isSemiDiscreteTimeDeriv_dgRHS rectPeriodicMesh (p := 1) le_rfl
    (conservativeAlpha rectPeriodicMesh) (conservativeBeta rectPeriodicMesh) (fun _ _ _ ↦ 0) u h h
  have hunsplit : IsUnsplitVelocityTimeDeriv rectPeriodicMesh (fun _ _ _ ↦ 0) u h h
      uDot hDot hbDot := by
    rcases hsd with ⟨⟨ω, hω, hvel⟩, hmass, hbuoy⟩
    refine ⟨⟨ω, hω, fun m w ↦ ?_⟩, hmass, hbuoy⟩
    have hgrad_eq : (fun i j ↦ nodalScalar rectPeriodicMesh ω m i j •
          crossProduct (nodalSurfNormal rectPeriodicMesh m i j)
            (nodalVec rectPeriodicMesh u m i j) +
          discreteGrad rectPeriodicMesh (nodalPotential (nodalVec rectPeriodicMesh u)
            (nodalScalar rectPeriodicMesh h)) m i j +
          ((1 / 2 : ℝ) * nodalBuoyancy (nodalScalar rectPeriodicMesh h)
            (nodalScalar rectPeriodicMesh h) m i j) •
            discreteGrad rectPeriodicMesh (nodalScalar rectPeriodicMesh h) m i j) =
        (fun i j ↦ nodalScalar rectPeriodicMesh ω m i j •
          crossProduct (nodalSurfNormal rectPeriodicMesh m i j)
            (nodalVec rectPeriodicMesh u m i j) +
          discreteGrad rectPeriodicMesh (nodalPotential (nodalVec rectPeriodicMesh u)
            (nodalScalar rectPeriodicMesh h)) m i j +
          (1 / 4 : ℝ) • (nodalBuoyancy (nodalScalar rectPeriodicMesh h)
            (nodalScalar rectPeriodicMesh h) m i j •
            discreteGrad rectPeriodicMesh (nodalScalar rectPeriodicMesh h) m i j +
            discreteGrad rectPeriodicMesh (nodalScalar rectPeriodicMesh h) m i j -
            nodalScalar rectPeriodicMesh h m i j •
            discreteGrad rectPeriodicMesh (nodalBuoyancy (nodalScalar rectPeriodicMesh h)
              (nodalScalar rectPeriodicMesh h)) m i j)) := by
      ext i j k; simp only [hb_one, discreteGrad_const_eq_zero, smul_zero, sub_zero, one_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hgrad_eq]; exact hvel m w
  refine ⟨u, h, h, uDot, hDot, hbDot, hh_pos, hunsplit, ?_, ?_⟩
  · rw [unsplitVelocity_energy_rate le_rfl rectPeriodicMesh hh_pos hunsplit, hb_one]
    simp [discreteGrad_const_eq_zero, globalVecInner_def, elemVecInner_def]
  · rw [hb_one, huN, hhN, globalVecInner_def]
    have hgrad_h : ∀ (m : rectPeriodicMesh.Elem) (i j : Fin 2),
        discreteGrad rectPeriodicMesh (fun _ i' _ ↦ 1 + (i'.1 : ℝ)) m i j = ![1 / 4, 0, 0] := by
      intro m i j
      rw [discreteGrad_def, Fin.sum_univ_two, Fin.sum_univ_two, (rect_gllDiff_one i).1,
        (rect_gllDiff_one i).2, (rect_gllDiff_one j).1, (rect_gllDiff_one j).2, rect_contra1]
      ext k; fin_cases k <;> norm_num
    simp_rw [elemVecInner_def, discreteGrad_const_eq_zero, hgrad_h, rect_gllWeights_one,
      rect_jacobian, nodalMassFlux_def]
    rw [sum_rect_elem]
    simp only [sum_fin_one_add_one, smul_zero, zero_sub, one_smul, dotProduct, Fin.sum_univ_three]
    norm_num

end Papers.arxiv_2310_16237
