module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Begüm Ateşli, Oğul Esen, Manuel de León,
   Cristina Sardón, "On Non-autonomous Hamiltonian Dynamics, Dual Spaces, and Kinetic Lifts",
   arXiv:2308.10336, https://arxiv.org/abs/2308.10336. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_10336/README.md.
-/

public import Papers.arxiv_2308_10336.CosymplecticDynamics

import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorField.ModelChart
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-! # Kinetic Lifts of Symplectic and Cosymplectic Dynamics (§2.4–§2.5, Tables 4–5)

Formalizes Sections 2.4 and 2.5 and the symplectic/cosymplectic entries of Tables 4 and 5 of
`arXiv:2308.10336`:
1. General volume-divergence helpers `div_lieBracket` (`div_ν([X, Y]) = X(div_ν Y) - Y(div_ν X)`)
   and `div_const_topForm` for constant top forms on finite-dimensional normed spaces.
2. Symplectic kinetic momentum formulation (`\mathfrak{X}^*_{\mathrm{ham}}(M)`, `\Phi^*`,
   L² duality, coadjoint action `\mathcal{L}_{X_H^s}`, momentum-Vlasov equation) and density
   formulation (flip-flow `\eqref{flip-flow}`, momentum-to-density intertwining, Darboux `\Phi^*`,
   and the classical Vlasov PDE `\eqref{Vla}`).
3. Cosymplectic kinetic momentum formulation (`\mathfrak{X}^*_{\mathrm{cs-ham}}`, `\bar{\Phi}^*`,
   `\bar{\Phi}^*(\bar{\Pi}) = \mathrm{div}(\sharp_{\Lambda^{cs}} \bar{\Pi})`, L² pairing
   `\eqref{heye}`, `\sharp_{\Lambda^{cs}}(\mathcal{L}_{X_H^{cs}} \bar{\Pi}) =
   [X_H^{cs}, \sharp_{\Lambda^{cs}} \bar{\Pi}]`) and density formulation (`\eqref{associ}`,
   `\eqref{cos-ss}`–`\eqref{hess-2}`, nonautonomous Vlasov PDE `\eqref{non-Vlasov}` & `\eqref{V}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CosymplecticGeometry
open scoped ContDiff Manifold Topology

/-! ### General Volume Divergence Helpers -/

section DivergenceHelpers

/-- Divergence of a Lie bracket: `div_ν([X, Y]) = X(div_ν Y) - Y(div_ν X)`. -/
theorem div_lieBracket {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
    [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
    {m : ℕ} (ν : SmoothForm I M ℝ m) (hm : Module.finrank ℝ E = m) (hν : ∀ x, ν.1 x ≠ 0)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ν.div hm hν ((LieAlgebroid.tangent I M).bracket X Y) =
      vectorFieldDerivation X (ν.div hm hν Y) - vectorFieldDerivation Y (ν.div hm hν X) := by
  refine SmoothForm.div_eq_of_lieDeriv_eq ν hm hν _ ?_
  rw [← SmoothForm.lieDeriv_lieDeriv_sub X Y ν, SmoothForm.lieDeriv_eq_div_smul ν hm hν Y,
    SmoothForm.lieDeriv_eq_div_smul ν hm hν X, SmoothForm.lieDeriv_smul_contMDiffMap,
    SmoothForm.lieDeriv_smul_contMDiffMap, SmoothForm.lieDeriv_eq_div_smul ν hm hν X,
    SmoothForm.lieDeriv_eq_div_smul ν hm hν Y]
  apply Subtype.ext; funext x; ext v
  conv_lhs => rw [sub_eq_add_neg]
  simp only [SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
    SmoothForm.coe_smul_contMDiffMap, ContMDiffMap.coe_sub, Pi.add_apply, Pi.neg_apply,
    Pi.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-- Divergence of a vector field on a flat finite-dimensional space with respect to a constant
nowhere-vanishing top form `ν`, computed in any basis `b : Basis (Fin m) ℝ E`. -/
theorem div_const_topForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (ν : SmoothForm 𝓘(ℝ, E) E ℝ m)
    (hm : Module.finrank ℝ E = m) (hν : ∀ x, ν.1 x ≠ 0)
    (hν_const : ∀ x y (v : Fin m → E),
      ν.1 x (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (v i)) =
        ν.1 y (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (v i)))
    (b : Module.Basis (Fin m) ℝ E)
    (Y : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯) (x : E) :
    ν.div hm hν Y x = ∑ i : Fin m, b.repr (fderiv ℝ (fun y : E ↦ (Y y : E)) x (b i)) i := by
  let Y₀ : E → E := fun y ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) y (Y y)
  let ν₀ : E → E [⋀^Fin m]→L[ℝ] ℝ := fun y ↦
    (ν.1 y).compContinuousLinearMap ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm : E →L[ℝ] _)
  have hL := congrArg (fun φ : SmoothForm 𝓘(ℝ, E) E ℝ m ↦
      φ.1 x (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (b i)))
    (SmoothForm.lieDeriv_eq_div_smul ν hm hν Y)
  rw [SmoothForm.coe_smul_contMDiffMap] at hL
  dsimp only at hL
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, SmoothForm.coe_lieDeriv] at hL
  have h_eq : TauCeti.mlieDerivForm (⇑Y) ν.1 x
      (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (b i)) =
      TauCeti.lieDerivForm Y₀ ν₀ x b := by
    rw [TauCeti.mlieDerivForm_eq_lieDerivForm]; rfl
  have h_rhs : ν.1 x (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (b i)) =
      ν₀ x b := rfl
  rw [h_eq, h_rhs, TauCeti.lieDerivForm_apply] at hL
  have hconst_fun : ν₀ = fun _ ↦ ν₀ x := by
    funext y; ext v
    exact hν_const y x v
  have hfd0 : fderiv ℝ ν₀ x = 0 := by
    rw [hconst_fun, fderiv_fun_const, Pi.zero_apply]
  have h0 : (fderiv ℝ ν₀ x (Y₀ x)) ⇑b = 0 := by
    rw [hfd0]; simp
  rw [h0, zero_add] at hL
  have hY0_eq : Y₀ = fun y : E ↦ (Y y : E) := by
    funext y; exact NormedSpace.fromTangentSpace_apply y (Y y)
  rw [hY0_eq] at hL
  have hsum :
      ∑ i : Fin m, ν₀ x (Function.update b i (fderiv ℝ (fun y : E ↦ (Y y : E)) x (b i))) =
      (∑ i : Fin m, b.repr (fderiv ℝ (fun y : E ↦ (Y y : E)) x (b i)) i) * ν₀ x b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrep : fderiv ℝ (fun y : E ↦ (Y y : E)) x (b i) =
        ∑ j : Fin m, b.repr (fderiv ℝ (fun y : E ↦ (Y y : E)) x (b i)) j • b j :=
      (b.sum_repr _).symm
    conv_lhs =>
      change (ν₀ x).toAlternatingMap
        (Function.update b i (fderiv ℝ (fun y : E ↦ (Y y : E)) x (b i)))
      rw [hrep, AlternatingMap.map_update_sum]
      arg 2; ext j
      rw [AlternatingMap.map_update_smul, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have heq : Function.update b i (b j) i = Function.update b i (b j) j := by
        rw [Function.update_self, Function.update_of_ne hj]
      rw [(ν₀ x).toAlternatingMap.map_eq_zero_of_eq _ heq hj.symm, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum] at hL
  have hx0 : ν₀ x ≠ 0 := fun hx ↦ hν x <| by
    ext v
    change (ν.1 x v : ℝ) = 0
    have hv := congrArg (fun φ ↦ φ (fun i ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v i))) hx
    have hcomp_v : (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v i))) = v :=
      funext fun i ↦ ContinuousLinearEquiv.symm_apply_apply _ _
    change (ν.1 x) (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v i))) = (0 : ℝ) at hv
    rwa [hcomp_v] at hv
  have hne : ν₀ x b ≠ 0 :=
    (ContinuousAlternatingMap.map_basis_ne_zero_iff (ν₀ x) b).mpr hx0
  exact mul_right_cancel₀ hne hL.symm

private lemma neg_smul_toRoughForm {E H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    [IsManifold I ∞ M] {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (ν : SmoothForm I M ℝ k) :
    ((-f) • ν).1 = (-1 : ℝ) • (f • ν).1 := by
  funext x; ext v
  simp [SmoothForm.coe_smul_contMDiffMap]

end DivergenceHelpers

/-! ### Section 2.4 & 2.5 (Symplectic Case): Kinetic Lift of Symplectic Dynamics -/

section SymplecticKinetic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma lieDeriv_wedgePow_eq_zero_of_lieDeriv_twoForm {k : ℕ} (σ : SmoothTwoForm I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hX : SmoothForm.lieDeriv X σ = 0) :
    SmoothForm.lieDeriv X (SmoothForm.wedgePow σ k) = 0 := by
  induction k with
  | zero =>
    rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
    have h1 : SmoothForm.wedgePow σ 0 = SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯) :=
      Subtype.ext <| funext fun _ ↦ by
        ext _; simp [SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply]
    rw [h1, mextDerivₗ_ofFunction_one, SmoothForm.interior_zero]
  | succ k ih =>
    rw [SmoothForm.wedgePow_succ, SmoothForm.lieDeriv_wedge, ih, hX, LinearMap.map_zero₂,
      map_zero, add_zero]

@[simp] theorem lieDeriv_sympHamVF_symplecticSignedVolume [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (n : ℕ) (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (sympHamVF hσ.isNondegenerate H) (symplecticSignedVolume σ n) = 0 := by
  have hLσ : SmoothForm.lieDeriv (sympHamVF hσ.isNondegenerate H) σ = 0 := by
    apply Subtype.ext; rw [SmoothForm.coe_lieDeriv]
    exact mlieDerivForm_sympHamVF_eq_zero hσ H
  have hvol : symplecticSignedVolume σ n =
      ((-1 : ℝ) ^ (n * (n - 1) / 2) * (n.factorial : ℝ)⁻¹) • SmoothForm.wedgePow σ n := by
    apply Subtype.ext; funext x; ext v
    simp [symplecticSignedVolume_apply, SmoothForm.wedgePow_apply]
  rw [hvol, map_smul, lieDeriv_wedgePow_eq_zero_of_lieDeriv_twoForm σ _ hLσ, smul_zero]

/-- Symplectic Hamiltonian vector fields are divergence-free with respect to `μ`. -/
@[simp] theorem div_sympHamVF [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) {n : ℕ} (hm : Module.finrank ℝ E = 2 * n) (H : C^∞⟮I, M; ℝ⟯) :
    (symplecticSignedVolume σ n).div hm (symplecticSignedVolume_apply_ne_zero hσ.isNondegenerate hm)
        (sympHamVF hσ.isNondegenerate H) = 0 := by
  refine SmoothForm.div_eq_of_lieDeriv_eq _ hm _ _ ?_
  rw [lieDeriv_sympHamVF_symplecticSignedVolume hσ n H, zero_smul]

/-- Symplectic momentum-to-density map `\Phi^* : \Gamma^1(M) → C^\infty(M)` sending `Π` to
`div_μ(♯^s Π)` (`\eqref{phi-*}`). -/
def sympMomentumToDensity [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) {n : ℕ} (hm : Module.finrank ℝ E = 2 * n) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun α := (symplecticSignedVolume σ n).div hm (symplecticSignedVolume_apply_ne_zero hσ hm)
    (sympSharp hσ α)
  map_add' α₁ α₂ := by rw [map_add, SmoothForm.div_add]
  map_smul' c α := by rw [map_smul, SmoothForm.div_smul, RingHom.id_apply]

@[simp, grind =] theorem sympMomentumToDensity_apply [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {n : ℕ} (hm : Module.finrank ℝ E = 2 * n)
    (α : SmoothForm I M ℝ 1) :
    sympMomentumToDensity hσ hm α =
      (symplecticSignedVolume σ n).div hm (symplecticSignedVolume_apply_ne_zero hσ hm)
        (sympSharp hσ α) := by rfl

/-- Regular dual space `\mathfrak{X}^*_{\mathrm{ham}}(M)` of symplectic Hamiltonian vector fields
(`\eqref{dual-symp-ham}`): one-forms `Π` with `div_μ(♯^s Π) ≠ 0`, union `{0}`. -/
def sympDualMem [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {n : ℕ} (hm : Module.finrank ℝ E = 2 * n) (α : SmoothForm I M ℝ 1) : Prop :=
  sympMomentumToDensity hσ hm α ≠ 0 ∨ α = 0

@[simp, grind =] theorem sympDualMem_iff [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) {n : ℕ} (hm : Module.finrank ℝ E = 2 * n) (α : SmoothForm I M ℝ 1) :
    sympDualMem hσ hm α ↔ sympMomentumToDensity hσ hm α ≠ 0 ∨ α = 0 := Iff.rfl

private lemma evalVectorField_sympHamVF_eq_neg_derivation [FiniteDimensional ℝ E]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (α : SmoothForm I M ℝ 1)
    (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField α (sympHamVF hσ H) =
      -vectorFieldDerivation (sympSharp hσ α) H := by
  refine ContMDiffMap.ext fun x ↦ ?_
  rw [SmoothForm.evalVectorField_apply, sympHamVF_eq_sympSharp, sympSharp_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, ← sympSharpAt_pairing hσ x _ _,
    SmoothBundleForm.eval₂_swap, ← sympSharp_apply hσ α x, sympSharpAt_pairing hσ x _ _,
    ContMDiffMap.coe_neg, Pi.neg_apply, ContMDiffSection.vectorFieldDerivation_apply_apply]

/-- Symplectic L² pairing identity (`\eqref{phi-*}`):
`∫_M ⟨Π, X_H^s⟩ μ = ∫_M H · \Phi^*(Π) μ` under compact support. -/
theorem sympDualPairing [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {n : ℕ}
    (hn0 : 0 < n) (hm : Module.finrank ℝ E = 2 * n)
    (o : Manifold.Orientation I M (Fin ((2 * n - 1) + 1)))
    (α : SmoothForm I M ℝ 1) (H : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n - 1)]→L[ℝ] ℝ)
      (((H * (1 : C^∞⟮I, M; ℝ⟯)) •
        SmoothForm.castDegree (Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)).symm
          (symplecticSignedVolume σ n)).interior (sympSharp hσ α)).1)) :
    let ν := SmoothForm.castDegree (Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)).symm
      (symplecticSignedVolume σ n)
    integralTopForm o ((SmoothForm.evalVectorField α (sympHamVF hσ H) • ν).1) =
      integralTopForm o (((H * sympMomentumToDensity hσ hm α) • ν).1) := by
  intro ν
  have hm' : Module.finrank ℝ E = (2 * n - 1) + 1 := hm.trans (Nat.sub_add_cancel (by omega)).symm
  have hν : ∀ x, ν.1 x ≠ 0 := fun x hx ↦ by
    apply symplecticSignedVolume_apply_ne_zero hσ hm x; ext v
    have hv := congrArg (fun φ ↦ φ (v ∘ Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)))) hx
    rw [SmoothForm.castDegree_apply_eval] at hv; simpa [Function.comp_def] using hv
  have hdiv : ν.div hm' hν (sympSharp hσ α) = sympMomentumToDensity hσ hm α := by
    refine SmoothForm.div_eq_of_lieDeriv_eq ν hm' hν _ ?_
    rw [SmoothForm.lieDeriv_castDegree,
      SmoothForm.lieDeriv_eq_div_smul (symplecticSignedVolume σ n) hm
        (symplecticSignedVolume_apply_ne_zero hσ hm) (sympSharp hσ α),
      sympMomentumToDensity_apply]
    apply Subtype.ext; funext x; ext v
    rw [SmoothForm.castDegree_apply_eval, SmoothForm.smul_contMDiffMap_apply,
      SmoothForm.smul_contMDiffMap_apply, SmoothForm.castDegree_apply_eval]
  have hibp := SmoothForm.integralTopForm_vectorFieldDerivation_mul_eq_neg ν hm' hν o
    (sympSharp hσ α) H 1 hc
  have hder1 : vectorFieldDerivation (sympSharp hσ α) (1 : C^∞⟮I, M; ℝ⟯) = 0 :=
    Derivation.map_one_eq_zero _
  rw [hder1, zero_add, one_mul, hdiv] at hibp
  have hev : (SmoothForm.evalVectorField α (sympHamVF hσ H) • ν).1 =
      (-1 : ℝ) • ((vectorFieldDerivation (sympSharp hσ α) H * (1 : C^∞⟮I, M; ℝ⟯)) • ν).1 := by
    rw [evalVectorField_sympHamVF_eq_neg_derivation, mul_one, neg_smul_toRoughForm]
  rw [hev, integralTopForm_smul, hibp, neg_one_mul, neg_neg]

/-- Compact-manifold version of `sympDualPairing`. -/
theorem sympDualPairing_of_compactSpace [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {n : ℕ}
    (hn0 : 0 < n) (hm : Module.finrank ℝ E = 2 * n)
    (o : Manifold.Orientation I M (Fin ((2 * n - 1) + 1)))
    (α : SmoothForm I M ℝ 1) (H : C^∞⟮I, M; ℝ⟯) :
    let ν := SmoothForm.castDegree (Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)).symm
      (symplecticSignedVolume σ n)
    integralTopForm o ((SmoothForm.evalVectorField α (sympHamVF hσ H) • ν).1) =
      integralTopForm o (((H * sympMomentumToDensity hσ hm α) • ν).1) :=
  sympDualPairing hσ hn0 hm o α H (isClosed_tsupport _).isCompact

/-- Musical intertwining identity `♯^s(\mathcal{L}_{X_H^s} Π) = [X_H^s, ♯^s Π]`. -/
theorem sympSharp_lieDeriv_sympHamVF [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) (H : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1) :
    sympSharp hσ.isNondegenerate (SmoothForm.lieDeriv (sympHamVF hσ.isNondegenerate H) α) =
      (LieAlgebroid.tangent I M).bracket (sympHamVF hσ.isNondegenerate H)
        (sympSharp hσ.isNondegenerate α) := by
  have hnd := hσ.isNondegenerate
  have hflat_int : ∀ Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      sympFlat σ Y = σ.interior Y := fun Y ↦ by
    rw [sympFlat_def]
    apply Subtype.ext; funext x; ext v
    rw [SmoothTwoForm.coe_interiorₗ, SmoothForm.interior_apply, RoughForm.interior_apply]
  have hσ_eq : σ.interior (sympSharp hnd α) = α := by
    rw [← hflat_int, sympFlat_sympSharp]
  have hLσ : SmoothForm.lieDeriv (sympHamVF hnd H) σ = 0 := by
    apply Subtype.ext; rw [SmoothForm.coe_lieDeriv]; exact mlieDerivForm_sympHamVF_eq_zero hσ H
  have hi := SmoothForm.lieDeriv_interior (sympHamVF hnd H) (sympSharp hnd α) σ
  rw [hσ_eq, hLσ, SmoothForm.interior_zero, add_zero, ← hflat_int] at hi
  have hres := congrArg (sympSharp hnd) hi
  rwa [sympSharp_sympFlat hnd] at hres

/-- Pointwise momentum-to-density intertwiner (`main.tex:738`):
`\Phi^*(\mathcal{L}_{X_H^s} Π) = {\Phi^*(Π), H}^s`. -/
theorem sympMomentumToDensity_lieDeriv_sympHamVF [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) {n : ℕ} (hm : Module.finrank ℝ E = 2 * n)
    (H : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1) :
    sympMomentumToDensity hσ.isNondegenerate hm
        (SmoothForm.lieDeriv (sympHamVF hσ.isNondegenerate H) α) =
      SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate
        (sympMomentumToDensity hσ.isNondegenerate hm α) H := by
  rw [sympMomentumToDensity_apply, sympSharp_lieDeriv_sympHamVF hσ, div_lieBracket,
    div_sympHamVF hσ hm H, Derivation.map_zero, sub_zero]
  refine ContMDiffMap.ext fun x ↦ ?_
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, sympMomentumToDensity_apply,
    SmoothTwoForm.symplecticPoissonBracket_apply, sympPoissonBracket_eq_mvfderiv]

/-- Symplectic integral flip-flow identity (`\eqref{flip-flow}`):
`∫_M {F, H}^s K μ = ∫_M F {H, K}^s μ`. -/
theorem sympPoissonBracket_integral_flip [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {n : ℕ}
    (hn0 : 0 < n) (hm : Module.finrank ℝ E = 2 * n)
    (o : Manifold.Orientation I M (Fin ((2 * n - 1) + 1)))
    (F H K : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n - 1)]→L[ℝ] ℝ)
      (((F * K) • SmoothForm.castDegree (Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)).symm
        (symplecticSignedVolume σ n)).interior (sympHamVF hσ.isNondegenerate H)).1)) :
    let ν := SmoothForm.castDegree (Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)).symm
      (symplecticSignedVolume σ n)
    integralTopForm o
        (((SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate F H * K) • ν).1) =
      integralTopForm o
        (((F * SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate H K) • ν).1) := by
  intro ν
  have hm' : Module.finrank ℝ E = (2 * n - 1) + 1 := hm.trans (Nat.sub_add_cancel (by omega)).symm
  have hν : ∀ x, ν.1 x ≠ 0 := fun x hx ↦ by
    apply symplecticSignedVolume_apply_ne_zero hσ.isNondegenerate hm x; ext v
    have hv := congrArg (fun φ ↦ φ (v ∘ Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)))) hx
    rw [SmoothForm.castDegree_apply_eval] at hv; simpa [Function.comp_def] using hv
  have hdiv : ν.div hm' hν (sympHamVF hσ.isNondegenerate H) = 0 := by
    refine SmoothForm.div_eq_of_lieDeriv_eq ν hm' hν _ ?_
    rw [SmoothForm.lieDeriv_castDegree, lieDeriv_sympHamVF_symplecticSignedVolume hσ n H, map_zero,
      zero_smul]
  have hibp := SmoothForm.integralTopForm_vectorFieldDerivation_mul_eq_neg ν hm' hν o
    (sympHamVF hσ.isNondegenerate H) F K hc
  have hder (G : C^∞⟮I, M; ℝ⟯) :
      vectorFieldDerivation (sympHamVF hσ.isNondegenerate H) G =
        SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate G H :=
    ContMDiffMap.ext fun x ↦ by
      rw [ContMDiffSection.vectorFieldDerivation_apply_apply,
        SmoothTwoForm.symplecticPoissonBracket_apply, sympPoissonBracket_eq_mvfderiv]
  have hskew : SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate K H =
      -SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate H K :=
    ContMDiffMap.ext fun x ↦ by
      rw [SmoothTwoForm.symplecticPoissonBracket_apply,
        sympPoissonBracket_eq_eval₂ hσ.isNondegenerate, SmoothBundleForm.eval₂_swap,
        ← sympPoissonBracket_eq_eval₂ hσ.isNondegenerate, ContMDiffMap.coe_neg, Pi.neg_apply,
        SmoothTwoForm.symplecticPoissonBracket_apply]
  rw [hdiv, mul_zero, add_zero, hder F, hder K, hskew] at hibp
  have hneg :
      ((F * (-SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate H K)) • ν).1 =
      (-1 : ℝ) • ((F * SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate H K) • ν).1 := by
    rw [mul_neg, neg_smul_toRoughForm]
  rw [hibp, hneg, integralTopForm_smul]; ring

/-- Closed-manifold version of `sympPoissonBracket_integral_flip`. -/
theorem sympPoissonBracket_integral_flip_of_compactSpace [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) {n : ℕ} (hn0 : 0 < n) (hm : Module.finrank ℝ E = 2 * n)
    (o : Manifold.Orientation I M (Fin ((2 * n - 1) + 1))) (F H K : C^∞⟮I, M; ℝ⟯) :
    let ν := SmoothForm.castDegree (Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)).symm
      (symplecticSignedVolume σ n)
    integralTopForm o
        (((SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate F H * K) • ν).1) =
      integralTopForm o
        (((F * SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate H K) • ν).1) :=
  sympPoissonBracket_integral_flip hσ hn0 hm o F H K (isClosed_tsupport _).isCompact

/-- Coadjoint-pairing calculation (`main.tex:720-735`): for a closed symplectic manifold,
`∫ ⟨L_{X_H^s} Π, X_K^s⟩ μ = ∫ {Φ^*(Π), H}^s K μ`. -/
theorem sympMomentumToDensity_coadjoint_integral [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) {n : ℕ} (hn0 : 0 < n) (hm : Module.finrank ℝ E = 2 * n)
    (o : Manifold.Orientation I M (Fin ((2 * n - 1) + 1)))
    (H K : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1) :
    let ν := SmoothForm.castDegree (Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)).symm
      (symplecticSignedVolume σ n)
    integralTopForm o
        ((SmoothForm.evalVectorField (SmoothForm.lieDeriv (sympHamVF hσ.isNondegenerate H) α)
          (sympHamVF hσ.isNondegenerate K) • ν).1) =
      integralTopForm o
        (((SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate
          (sympMomentumToDensity hσ.isNondegenerate hm α) H * K) • ν).1) := by
  intro ν
  rw [sympDualPairing_of_compactSpace hσ.isNondegenerate hn0 hm o _ K,
    sympMomentumToDensity_lieDeriv_sympHamVF hσ hm H α, mul_comm K]

/-- Symplectic Darboux coordinate formula for `\Phi^*` (`main.tex:623`):
`\Phi^*(Π)(q, p) = ∑ i, (∂Π^i/∂q^i - ∂Π_i/∂p_i)`. -/
theorem stdSymplectic_momentumToDensity_apply (n : ℕ)
    (α : SmoothForm 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin n → ℝ)) ℝ 1)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    sympMomentumToDensity (stdSymplectic_isSymplectic n).isNondegenerate (n := n) (by
        rw [Module.finrank_prod, Module.finrank_fin_fun, two_mul]) α x =
      ∑ i : Fin n,
        (fderiv ℝ (fun y : (Fin n → ℝ) × (Fin n → ℝ) ↦
            α.1 y ![(0, Pi.single i (1 : ℝ))]) x (Pi.single i 1, 0) -
          fderiv ℝ (fun y : (Fin n → ℝ) × (Fin n → ℝ) ↦
            α.1 y ![(Pi.single i (1 : ℝ), 0)]) x (0, Pi.single i 1)) := by
  have hm : Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) = 2 * n := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, two_mul]
  let bProd : Module.Basis (Fin n ⊕ Fin n) ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))
  let eIdx : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr (two_mul n).symm)
  let b : Module.Basis (Fin (2 * n)) ℝ ((Fin n → ℝ) × (Fin n → ℝ)) := bProd.reindex eIdx
  let eSymm (p : (Fin n → ℝ) × (Fin n → ℝ)) :
      ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) p :=
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm : _ →L[ℝ] _)
  have hconst : ∀ (y z : (Fin n → ℝ) × (Fin n → ℝ))
      (v : Fin (2 * n) → (Fin n → ℝ) × (Fin n → ℝ)),
      (symplecticSignedVolume (stdSymplectic n) n).1 y
          (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (v i)) =
        (symplecticSignedVolume (stdSymplectic n) n).1 z
          (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i)) := fun y z v ↦ by
    let ωS : ((Fin n → ℝ) × (Fin n → ℝ)) [⋀^Fin 2]→L[ℝ] ℝ :=
      { toFun := fun v ↦ ∑ i : Fin n, ((v 0).1 i * (v 1).2 i - (v 1).1 i * (v 0).2 i)
        map_update_add' := fun v i _ _ ↦ by
          fin_cases i <;> simp [Finset.sum_add_distrib, add_mul, mul_add] <;> ring
        map_update_smul' := fun v i _ _ ↦ by
          fin_cases i <;> simp [smul_eq_mul, Finset.mul_sum, mul_sub, mul_left_comm, mul_assoc]
        map_eq_zero_of_eq' := fun v i j _ _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [sub_self]
        cont := by fun_prop }
    have h2 : ∀ p, ((stdSymplectic n).1 p).compContinuousLinearMap (eSymm p) = ωS := fun p ↦ by
      apply ContinuousAlternatingMap.ext; intro w
      have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
      have hcomp_vec : (⇑(eSymm p) ∘ ![w 0, w 1]) = ![eSymm p (w 0), eSymm p (w 1)] := by
        funext i; fin_cases i <;> rfl
      rw [hw, ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp_vec,
        ← SmoothBundleForm.eval₂_apply (stdSymplectic n) p, stdSymplectic_def,
        SymplecticForm.fromTangentSpace_constSmooth_apply]
      simp only [eSymm, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
        darbouxSymplecticForm_apply]
      change (∑ i : Fin n, ((w 0).1 i * (w 1).2 i - (w 0).2 i * (w 1).1 i)) =
        ∑ i : Fin n, ((w 0).1 i * (w 1).2 i - (w 1).1 i * (w 0).2 i)
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hval : ∀ p, (symplecticSignedVolume (stdSymplectic n) n).1 p
        (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (v i)) =
        ((-1 : ℝ) ^ (n * (n - 1) / 2) * (n.factorial : ℝ)⁻¹) * (ωS.wedgePow n) v := fun p ↦ by
      rw [symplecticSignedVolume_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hpow : (((stdSymplectic n).1 p).wedgePow n)
          (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (v i)) =
          (((stdSymplectic n).1 p).wedgePow n).compContinuousLinearMap (eSymm p) v := rfl
      rw [hpow, ContinuousAlternatingMap.wedgePow_compContinuousLinearMap, h2 p]
    rw [hval y, hval z]
  rw [sympMomentumToDensity_apply,
    div_const_topForm (symplecticSignedVolume (stdSymplectic n) n) hm _ hconst b]
  let fP : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun j y ↦ α.1 y ![(0, Pi.single j 1)]
  let fQ : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun j y ↦ α.1 y ![(Pi.single j 1, 0)]
  have hsharp : (fun y : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (sympSharp (stdSymplectic_isSymplectic n).isNondegenerate α y :
        (Fin n → ℝ) × (Fin n → ℝ))) =
      fun y ↦ (fun i : Fin n ↦ fP i y, fun i : Fin n ↦ -(fQ i y)) := by
    funext y
    have hs := stdSymplectic_sharp_apply n y (SmoothForm.degreeOneEquiv α y)
    rw [← sympSharp_apply] at hs
    refine hs.trans (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · dsimp only [fP]
      exact (SmoothForm.degreeOneEquiv_apply_apply_vec _ _ _).trans
        (congrArg (fun u ↦ (α.1 y ![u] : ℝ)) (NormedSpace.fromTangentSpace_symm_apply _ _))
    · dsimp only [fQ]
      exact congrArg Neg.neg
        ((SmoothForm.degreeOneEquiv_apply_apply_vec _ _ _).trans
          (congrArg (fun u ↦ (α.1 y ![u] : ℝ)) (NormedSpace.fromTangentSpace_symm_apply _ _)))
  rw [hsharp]
  have hsum : ∀ F : Fin (2 * n) → ℝ,
      ∑ k : Fin (2 * n), F k =
        (∑ i : Fin n, F (eIdx (Sum.inl i))) + ∑ i : Fin n, F (eIdx (Sum.inr i)) := by
    intro F; rw [← Equiv.sum_comp eIdx F, Fintype.sum_sum_type]
  rw [hsum]
  have hbL : ∀ i : Fin n, b (eIdx (Sum.inl i)) = ((Pi.single i 1, 0) : (Fin n → ℝ) × _) :=
    fun i ↦ by simp [b, bProd]
  have hbR : ∀ i : Fin n, b (eIdx (Sum.inr i)) = ((0, Pi.single i 1) : _ × (Fin n → ℝ)) :=
    fun i ↦ by simp [b, bProd]
  have hrepL : ∀ (w : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n),
      b.repr w (eIdx (Sum.inl i)) = w.1 i := fun w i ↦ by simp [b, bProd]
  have hrepR : ∀ (w : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n),
      b.repr w (eIdx (Sum.inr i)) = w.2 i := fun w i ↦ by simp [b, bProd]
  simp_rw [hbL, hbR, hrepL, hrepR]
  have hdP : ∀ j, DifferentiableAt ℝ (fP j) x := fun j ↦ by
    have hf : fP j = ⇑(SmoothForm.evalVectorField α
        ⟨TauCeti.constVectorField ((0, Pi.single j (1 : ℝ)) : (Fin n → ℝ) × (Fin n → ℝ)),
          TauCeti.contMDiff_constVectorField _⟩) :=
      funext fun y ↦ by
        dsimp only [fP]
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
          ContMDiffSection.coeFn_mk, TauCeti.constVectorField_apply,
          NormedSpace.fromTangentSpace_symm_apply]
    rw [hf]
    exact ((contMDiff_iff_contDiff.mp (SmoothForm.evalVectorField α _).contMDiff).differentiable
      (by simp)).differentiableAt
  have hdQ : ∀ j, DifferentiableAt ℝ (fQ j) x := fun j ↦ by
    have hf : fQ j = ⇑(SmoothForm.evalVectorField α
        ⟨TauCeti.constVectorField ((Pi.single j (1 : ℝ), 0) : (Fin n → ℝ) × (Fin n → ℝ)),
          TauCeti.contMDiff_constVectorField _⟩) :=
      funext fun y ↦ by
        dsimp only [fQ]
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
          ContMDiffSection.coeFn_mk, TauCeti.constVectorField_apply,
          NormedSpace.fromTangentSpace_symm_apply]
    rw [hf]
    exact ((contMDiff_iff_contDiff.mp (SmoothForm.evalVectorField α _).contMDiff).differentiable
      (by simp)).differentiableAt
  have hdiff : DifferentiableAt ℝ (fun y : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (fun j : Fin n ↦ fP j y, fun j : Fin n ↦ -(fQ j y))) x :=
    DifferentiableAt.prodMk (differentiableAt_pi.mpr hdP)
      (differentiableAt_pi.mpr fun j ↦ (hdQ j).neg)
  have hd_fst : ∀ (i : Fin n) (v : (Fin n → ℝ) × (Fin n → ℝ)),
      (fderiv ℝ (fun y : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (fun j : Fin n ↦ fP j y, fun j : Fin n ↦ -(fQ j y))) x v).1 i =
        fderiv ℝ (fP i) x v := by
    intro i v
    let hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
    have hev := congrArg (fun L : _ →L[ℝ] ℝ ↦ L v)
      (hcomp.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv.symm
    rw [ContinuousLinearMap.comp_apply] at hev
    dsimp only [hcomp] at hev
    exact hev
  have hd_snd : ∀ (i : Fin n) (v : (Fin n → ℝ) × (Fin n → ℝ)),
      (fderiv ℝ (fun y : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (fun j : Fin n ↦ fP j y, fun j : Fin n ↦ -(fQ j y))) x v).2 i =
        -fderiv ℝ (fQ i) x v := by
    intro i v
    let hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))
    have hev := congrArg (fun L : _ →L[ℝ] ℝ ↦ L v)
      (hcomp.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv.symm
    rw [ContinuousLinearMap.comp_apply] at hev
    dsimp only [hcomp] at hev
    change _ = fderiv ℝ (fun y ↦ -(fQ i y)) x v at hev
    rwa [fderiv_fun_neg, neg_apply] at hev
  have hL1 : (∑ i : Fin n, (fderiv ℝ (fun y : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (fun j ↦ fP j y, fun j ↦ -(fQ j y))) x (Pi.single i 1, 0)).1 i) =
      ∑ i : Fin n, fderiv ℝ (fP i) x (Pi.single i 1, 0) :=
    Finset.sum_congr rfl fun i _ ↦ hd_fst i _
  have hL2 : (∑ i : Fin n, (fderiv ℝ (fun y : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (fun j ↦ fP j y, fun j ↦ -(fQ j y))) x (0, Pi.single i 1)).2 i) =
      ∑ i : Fin n, -fderiv ℝ (fQ i) x (0, Pi.single i 1) :=
    Finset.sum_congr rfl fun i _ ↦ hd_snd i _
  rw [hL1, hL2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (sub_eq_add_neg _ _).symm

/-- Autonomous Vlasov equation (`\eqref{Vla}`) in Darboux coordinates for
`H(q, p) = (1 / (2 m)) ∑ p_i² + e φ(q)`: `∂_t f = {H, f}^s` iff
`∂_t f + (1/m) ∑ p_i ∂f/∂q^i - e ∑ (∂φ/∂q^i) ∂f/∂p_i = 0`. -/
theorem stdSymplectic_vlasov_eq_zero_iff (n : ℕ) {m e : ℝ}
    (φ : C^∞⟮𝓘(ℝ, (Fin n → ℝ)), (Fin n → ℝ); ℝ⟯)
    (f : ℝ → C^∞⟮𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)), (Fin n → ℝ) × (Fin n → ℝ); ℝ⟯)
    {t : ℝ} (x : (Fin n → ℝ) × (Fin n → ℝ)) (fdot : ℝ) :
  let H : C^∞⟮𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)), (Fin n → ℝ) × (Fin n → ℝ); ℝ⟯ :=
      ⟨fun z ↦ (1 / (2 * m)) * (∑ i : Fin n, z.2 i ^ 2) + e * φ z.1, by
        have hq : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, (Fin n → ℝ)) ∞ Prod.fst :=
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).contMDiff
        have hp : ∀ i : Fin n, ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, ℝ) ∞
            (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.2 i) := fun i ↦
          ((ContinuousLinearMap.proj i).comp
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).contMDiff
        exact (contMDiff_const.mul (ContMDiff.sum fun i _ ↦ (hp i).pow 2)).add
          (contMDiff_const.mul (φ.contMDiff.comp hq))⟩;
    (fdot = (stdSymplectic n).poissonBracket H (f t) x) ↔
      fdot + ∑ i : Fin n, ((1 / m) * x.2 i * fderiv ℝ (f t) x (Pi.single i 1, 0) -
        e * fderiv ℝ φ x.1 (Pi.single i 1) * fderiv ℝ (f t) x (0, Pi.single i 1)) = 0 := by
  intro H
  have hHfd : HasFDerivAt (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (1 / (2 * m)) * (∑ j : Fin n, z.2 j ^ 2) + e * φ z.1)
      ((1 / (2 * m)) • (∑ j : Fin n, (2 * x.2 j) •
        ((ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)))) +
        e • ((fderiv ℝ φ x.1).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)))) x := by
    refine HasFDerivAt.add ?_ ?_
    · refine (HasFDerivAt.fun_sum fun j _ ↦ ?_).const_mul (1 / (2 * m))
      have hpr := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).hasFDerivAt (x := x)
      simpa [sq, two_mul, add_smul, mul_assoc] using hpr.pow 2
    · exact (((contMDiff_iff_contDiff.mp φ.contMDiff).differentiable
          (by simp)).differentiableAt.hasFDerivAt.comp x
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt).const_mul e
  have hp_deriv : ∀ i : Fin n, fderiv ℝ H x (0, Pi.single i 1) = (1 / m) * x.2 i := fun i ↦ by
    change fderiv ℝ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (1 / (2 * m)) * (∑ j : Fin n, z.2 j ^ 2) + e * φ z.1) x (0, Pi.single i 1) = _
    rw [hHfd.fderiv]; simp [Pi.single_apply]; ring
  have hq_deriv : ∀ i : Fin n,
      fderiv ℝ H x (Pi.single i 1, 0) = e * fderiv ℝ φ x.1 (Pi.single i 1) := fun i ↦ by
    change fderiv ℝ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (1 / (2 * m)) * (∑ j : Fin n, z.2 j ^ 2) + e * φ z.1) x (Pi.single i 1, 0) = _
    rw [hHfd.fderiv]; simp
  rw [stdSymplectic_poissonBracket_apply]
  have hbr : ∑ i : Fin n, (fderiv ℝ H x (Pi.single i 1, 0) * fderiv ℝ (f t) x (0, Pi.single i 1) -
      fderiv ℝ H x (0, Pi.single i 1) * fderiv ℝ (f t) x (Pi.single i 1, 0)) =
      -∑ i : Fin n, ((1 / m) * x.2 i * fderiv ℝ (f t) x (Pi.single i 1, 0) -
        e * fderiv ℝ φ x.1 (Pi.single i 1) * fderiv ℝ (f t) x (0, Pi.single i 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hq_deriv, hp_deriv]; ring
  rw [hbr, eq_neg_iff_add_eq_zero]

end SymplecticKinetic

/-! ### Section 2.4 & 2.5 (Cosymplectic Case): Kinetic Lift of Cosymplectic Dynamics -/

section CosymplecticKinetic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (S : CosymplecticStructure I M n)
  (hn : Module.finrank ℝ E = 2 * n + 1)

/-- Cosymplectic momentum-to-density map `\bar{\Phi}^* : \Gamma^1(\bar{M}) → C^\infty(\bar{M})`
(`\eqref{den-cos}`):
`\bar{\Phi}^*(\bar{\Pi}) = div(\sharp^{cs} \bar{\Pi}) - R^\tau⟨\bar{\Pi}, R^\tau⟩`. -/
def cosympMomentumToDensity : SmoothForm I M ℝ 1 →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun α := (cosymplecticVolumeTopForm S).div hn (cosymplecticVolumeTopForm_apply_ne_zero S hn)
      (cosympSharp S hn α) -
    vectorFieldDerivation (S.reeb hn) (SmoothForm.evalVectorField α (S.reeb hn))
  map_add' α₁ α₂ := by
    rw [map_add, SmoothForm.div_add, SmoothForm.evalVectorField_add_left, map_add]; abel
  map_smul' c α := by
    rw [map_smul, SmoothForm.div_smul, SmoothForm.evalVectorField_smul_left,
      (vectorFieldDerivation (S.reeb hn)).map_smul, RingHom.id_apply, smul_sub]

@[simp, grind =] theorem cosympMomentumToDensity_apply (α : SmoothForm I M ℝ 1) :
    cosympMomentumToDensity S hn α =
      (cosymplecticVolumeTopForm S).div hn (cosymplecticVolumeTopForm_apply_ne_zero S hn)
          (cosympSharp S hn α) -
        vectorFieldDerivation (S.reeb hn) (SmoothForm.evalVectorField α (S.reeb hn)) := by rfl

/-- Equivalent bivector-divergence formula
`\bar{\Phi}^*(\bar{\Pi}) = div(\sharp_{\Lambda^{cs}} \bar{\Pi})`. -/
theorem cosympMomentumToDensity_eq_div_sharpLambda (α : SmoothForm I M ℝ 1) :
    cosympMomentumToDensity S hn α =
      (cosymplecticVolumeTopForm S).div hn (cosymplecticVolumeTopForm_apply_ne_zero S hn)
        (cosympSharpLambda S hn α) := by
  have hdef : cosympSharpLambda S hn α =
      cosympSharp S hn α - SmoothForm.evalVectorField α (S.reeb hn) • S.reeb hn := by
    ext x
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply,
      cosympSharpLambda_apply, cosympSharpLambdaAt_apply, cosympSharp_apply,
      SmoothForm.evalVectorField_apply, S.reeb_apply hn]
  rw [cosympMomentumToDensity_apply, hdef, SmoothForm.div_sub, SmoothForm.div_smul_contMDiffMap,
    div_reeb_eq_zero, mul_zero, zero_add]

/-- Regular dual space `\mathfrak{X}^*_{\mathrm{cs-ham}}(\bar{M})` (`\eqref{X-cs-ham}`). -/
def cosympDualMem (α : SmoothForm I M ℝ 1) : Prop :=
  cosympMomentumToDensity S hn α ≠ 0 ∨ α = 0

@[simp, grind =] theorem cosympDualMem_iff (α : SmoothForm I M ℝ 1) :
    cosympDualMem S hn α ↔ cosympMomentumToDensity S hn α ≠ 0 ∨ α = 0 := Iff.rfl

private lemma evalVectorField_hamiltonianVectorField_eq_neg_derivation
    (α : SmoothForm I M ℝ 1) (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField α (S.hamiltonianVectorField hn H) =
      -vectorFieldDerivation (cosympSharpLambda S hn α) H := by
  refine ContMDiffMap.ext fun x ↦ ?_
  rw [SmoothForm.evalVectorField_apply, hamiltonianVectorField_eq_cosympSharpLambda S hn,
    cosympSharpLambda_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    ← cosympBivectorAt_eq_apply_cosympSharpLambdaAt S hn, cosympBivectorAt_skew,
    cosympBivectorAt_eq_apply_cosympSharpLambdaAt S hn, ContMDiffMap.coe_neg, Pi.neg_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply, cosympSharpLambda_apply]

/-- Cosymplectic L² pairing identity (`\eqref{dual-calc-C-1}`–`\eqref{heye}`):
`∫_{\bar{M}} ⟨\bar{\Pi}, X_H^{cs}⟩ \bar{μ} = ∫_{\bar{M}} H · \bar{\Phi}^*(\bar{\Pi}) \bar{μ}`. -/
theorem cosympDualPairing [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    (o : Manifold.Orientation I M (Fin (2 * n + 1))) (α : SmoothForm I M ℝ 1) (H : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n)]→L[ℝ] ℝ)
      (((H * (1 : C^∞⟮I, M; ℝ⟯)) • cosymplecticVolumeTopForm S).interior
        (cosympSharpLambda S hn α)).1)) :
    integralTopForm o
        ((SmoothForm.evalVectorField α (S.hamiltonianVectorField hn H) •
          cosymplecticVolumeTopForm S).1) =
      integralTopForm o (((H * cosympMomentumToDensity S hn α) •
        cosymplecticVolumeTopForm S).1) := by
  have hibp := SmoothForm.integralTopForm_vectorFieldDerivation_mul_eq_neg
    (cosymplecticVolumeTopForm S) hn (cosymplecticVolumeTopForm_apply_ne_zero S hn) o
    (cosympSharpLambda S hn α) H 1 hc
  have hder1 : vectorFieldDerivation (cosympSharpLambda S hn α) (1 : C^∞⟮I, M; ℝ⟯) = 0 :=
    Derivation.map_one_eq_zero _
  rw [hder1, zero_add, one_mul, ← cosympMomentumToDensity_eq_div_sharpLambda] at hibp
  have hev : (SmoothForm.evalVectorField α (S.hamiltonianVectorField hn H) •
      cosymplecticVolumeTopForm S).1 =
      (-1 : ℝ) • ((vectorFieldDerivation (cosympSharpLambda S hn α) H * (1 : C^∞⟮I, M; ℝ⟯)) •
        cosymplecticVolumeTopForm S).1 := by
    rw [evalVectorField_hamiltonianVectorField_eq_neg_derivation, mul_one, neg_smul_toRoughForm]
  rw [hev, integralTopForm_smul, hibp, neg_one_mul, neg_neg]

/-- Compact-manifold version of `cosympDualPairing`. -/
theorem cosympDualPairing_of_compactSpace [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin (2 * n + 1))) (α : SmoothForm I M ℝ 1)
    (H : C^∞⟮I, M; ℝ⟯) :
    integralTopForm o
        ((SmoothForm.evalVectorField α (S.hamiltonianVectorField hn H) •
          cosymplecticVolumeTopForm S).1) =
      integralTopForm o (((H * cosympMomentumToDensity S hn α) •
        cosymplecticVolumeTopForm S).1) :=
  cosympDualPairing S hn o α H (isClosed_tsupport _).isCompact

private lemma mlieBracket_hamiltonianVectorField_reeb (H : C^∞⟮I, M; ℝ⟯) :
    (LieAlgebroid.tangent I M).bracket (S.hamiltonianVectorField hn H) (S.reeb hn) =
      -S.hamiltonianVectorField hn (vectorFieldDerivation (S.reeb hn) H) := by
  let X := S.hamiltonianVectorField hn H
  let R := S.reeb hn
  let Z := (LieAlgebroid.tangent I M).bracket X R
  have hneg : -Z = S.hamiltonianVectorField hn (vectorFieldDerivation R H) := by
    rw [eq_hamiltonianVectorField_iff]
    refine ⟨?_, ?_⟩
    · have hi := SmoothForm.lieDeriv_interior X R S.twoForm
      rw [twoForm_interior_eq_interiorₗ, twoForm_interiorₗ_reeb, map_zero,
        lieDeriv_hamiltonianVectorField_twoForm, SmoothForm.interior_neg,
        interior_wedge_oneForm, SmoothForm.evalVectorField_mextDeriv_ofFunction,
        evalVectorField_oneForm_reeb, one_smul] at hi
      have hZ : SmoothTwoForm.interiorₗ S.twoForm (-Z) = -(S.twoForm.interior Z) := by
        apply Subtype.ext; funext x; ext v
        rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, SmoothForm.neg_toRoughForm,
          ContMDiffSection.coe_neg, Pi.neg_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
          SmoothForm.interior_apply]
        have hvec : Matrix.vecCons (-Z x) v = Function.update (Matrix.vecCons (Z x) v) 0 (-Z x) :=
          by ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
        have hvec0 : Function.update (Matrix.vecCons (Z x) v) 0 (Z x) = Matrix.vecCons (Z x) v :=
          by ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
        rw [hvec, ← neg_one_smul ℝ (Z x), (S.twoForm.1 x).map_update_smul, hvec0, neg_one_smul]
      rw [hZ, eq_neg_of_add_eq_zero_left hi.symm]; abel
    · have hi := SmoothForm.lieDeriv_interior X R S.oneForm
      rw [oneForm_interior_reeb, lieDeriv_hamiltonianVectorField_oneForm, SmoothForm.interior_zero,
        add_zero, SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, mextDerivₗ_ofFunction_one,
        SmoothForm.interior_zero] at hi
      rw [SmoothForm.evalVectorField_neg_right, neg_eq_zero]
      exact ContMDiffMap.ext fun x ↦ by
        have hx := congrArg (fun φ : SmoothForm I M ℝ 0 ↦ φ.1 x 0) hi
        rw [oneForm_interior_apply_zero] at hx
        exact hx.symm
  exact neg_eq_iff_eq_neg.mp hneg

/-- Musical intertwining identity:
`\sharp_{\Lambda^{cs}}(\mathcal{L}_{X_H^{cs}} \bar{\Pi}) =
[X_H^{cs}, \sharp_{\Lambda^{cs}} \bar{\Pi}]`. -/
theorem cosympSharpLambda_lieDeriv_hamiltonianVectorField (H : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ 1) :
    cosympSharpLambda S hn (SmoothForm.lieDeriv (S.hamiltonianVectorField hn H) α) =
      (LieAlgebroid.tangent I M).bracket (S.hamiltonianVectorField hn H)
        (cosympSharpLambda S hn α) := by
  let X := S.hamiltonianVectorField hn H
  let Y := cosympSharpLambda S hn α
  let L := cosympSharpLambda S hn (SmoothForm.lieDeriv X α)
  let R := (LieAlgebroid.tangent I M).bracket X Y
  have hYτ : SmoothForm.evalVectorField S.oneForm Y = 0 := ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      cosympSharpLambda_apply, oneForm_cosympSharpLambdaAt S hn, ContMDiffMap.coe_zero,
      Pi.zero_apply]
  have hRτ : SmoothForm.evalVectorField S.oneForm R = 0 := by
    have hi := SmoothForm.lieDeriv_interior X Y S.oneForm
    have hY0 : S.oneForm.interior Y = 0 := by
      apply Subtype.ext; funext x; ext u
      rw [oneForm_interior_apply_zero, hYτ]; rfl
    rw [hY0, map_zero, lieDeriv_hamiltonianVectorField_oneForm, SmoothForm.interior_zero,
      add_zero] at hi
    exact ContMDiffMap.ext fun x ↦ by
      have hx := congrArg (fun φ : SmoothForm I M ℝ 0 ↦ φ.1 x 0) hi
      rw [oneForm_interior_apply_zero] at hx
      exact hx.symm
  have hLτ : SmoothForm.evalVectorField S.oneForm L = 0 := ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      cosympSharpLambda_apply, oneForm_cosympSharpLambdaAt S hn, ContMDiffMap.coe_zero,
      Pi.zero_apply]
  have hΩ_at : ∀ β : SmoothForm I M ℝ 1,
      SmoothTwoForm.interiorₗ S.twoForm (cosympSharpLambda S hn β) =
        β - SmoothForm.evalVectorField β (S.reeb hn) • S.oneForm := fun β ↦ by
    apply SmoothForm.degreeOneEquiv.injective; ext x w
    rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
      SmoothBundleForm.eval₂_apply, cosympSharpLambda_apply, twoForm_cosympSharpLambdaAt S hn,
      map_sub, SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.coe_sub,
      Pi.sub_apply, sub_apply, ContMDiffSection.smul_apply, smul_apply,
      smul_eq_mul, SmoothForm.evalVectorField_apply, S.reeb_apply hn]
    simp_rw [SmoothForm.degreeOneEquiv_apply_apply_vec]
  have hRΩ : SmoothTwoForm.interiorₗ S.twoForm R =
      SmoothTwoForm.interiorₗ S.twoForm L := by
    have hi := SmoothForm.lieDeriv_interior X Y S.twoForm
    have hYΩ : S.twoForm.interior Y = α - SmoothForm.evalVectorField α (S.reeb hn) • S.oneForm :=
      (twoForm_interior_eq_interiorₗ S.twoForm Y).trans (hΩ_at α)
    have hRΩ' : S.twoForm.interior R = SmoothTwoForm.interiorₗ S.twoForm R :=
      twoForm_interior_eq_interiorₗ S.twoForm R
    rw [eq_sub_iff_add_eq.mpr hi.symm, hYΩ, map_sub, SmoothForm.lieDeriv_smul_contMDiffMap,
      lieDeriv_hamiltonianVectorField_oneForm, smul_zero, zero_add,
      lieDeriv_hamiltonianVectorField_twoForm, SmoothForm.interior_neg, interior_wedge_oneForm,
      SmoothForm.evalVectorField_mextDeriv_ofFunction, hYτ, zero_smul, sub_zero] at hRΩ'
    rw [hΩ_at (SmoothForm.lieDeriv X α), ← hRΩ']
    have hcoeff : SmoothForm.evalVectorField (SmoothForm.lieDeriv X α) (S.reeb hn) =
        vectorFieldDerivation X (SmoothForm.evalVectorField α (S.reeb hn)) -
          vectorFieldDerivation Y (vectorFieldDerivation (S.reeb hn) H) := by
      have hv := SmoothForm.vectorFieldDerivation_evalVectorField α X (S.reeb hn)
      rw [mlieBracket_hamiltonianVectorField_reeb, SmoothForm.evalVectorField_neg_right,
        evalVectorField_hamiltonianVectorField_eq_neg_derivation, neg_neg] at hv
      ext z
      have hzx := congrArg (· z) hv
      dsimp only [Y] at hzx ⊢
      simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_sub, Pi.sub_apply] at hzx ⊢
      linarith
    rw [hcoeff]
    apply Subtype.ext; funext z; ext w
    simp only [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
      SmoothForm.coe_smul_contMDiffMap, Pi.add_apply, Pi.neg_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContMDiffMap.coe_add,
      ContMDiffMap.coe_neg]
    ring
  ext x; apply S.injective_flatAt hn x; ext w
  have hxτ := congrArg (· x) (hLτ.trans hRτ.symm)
  have hxΩ := congrArg (fun β : SmoothForm I M ℝ 1 ↦ SmoothForm.degreeOneEquiv β x w) hRΩ.symm
  rw [SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec] at hxτ
  rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.degreeOneEquiv_interiorₗ,
    SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply,
    SmoothBundleForm.eval₂_apply] at hxΩ
  rw [S.flatAt_apply, S.flatAt_apply, hxτ, hxΩ]

/-- Pointwise cosymplectic momentum-to-density intertwiner (`\eqref{hess-2}`):
`\bar{\Phi}^*(\mathcal{L}_{X_H^{cs}} \bar{\Pi}) = {\bar{\Phi}^*(\bar{\Pi}), H}^{cs}`. -/
theorem cosympMomentumToDensity_lieDeriv_hamiltonianVectorField (H : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ 1) :
    cosympMomentumToDensity S hn (SmoothForm.lieDeriv (S.hamiltonianVectorField hn H) α) =
      cosymplecticPoissonBracket S hn (cosympMomentumToDensity S hn α) H := by
  rw [cosympMomentumToDensity_eq_div_sharpLambda, cosympSharpLambda_lieDeriv_hamiltonianVectorField,
    div_lieBracket, div_hamiltonianVectorField, Derivation.map_zero, sub_zero,
    ← cosympMomentumToDensity_eq_div_sharpLambda,
    cosymplecticPoissonBracket_eq_vectorFieldDerivation]

/-- Cosymplectic integral flip-flow identity (`\eqref{associ}`–`\eqref{symp-bra-comt}`):
`∫_{\bar{M}} {F, H}^{cs} K \bar{μ} = ∫_{\bar{M}} F {H, K}^{cs} \bar{μ}`. -/
theorem cosymplecticPoissonBracket_integral_flip [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] (o : Manifold.Orientation I M (Fin (2 * n + 1)))
    (F H K : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * n)]→L[ℝ] ℝ)
      (((F * K) • cosymplecticVolumeTopForm S).interior
        (S.hamiltonianVectorField hn H)).1)) :
    integralTopForm o (((cosymplecticPoissonBracket S hn F H * K) •
        cosymplecticVolumeTopForm S).1) =
      integralTopForm o (((F * cosymplecticPoissonBracket S hn H K) •
        cosymplecticVolumeTopForm S).1) := by
  have hibp := SmoothForm.integralTopForm_vectorFieldDerivation_mul_eq_neg
    (cosymplecticVolumeTopForm S) hn (cosymplecticVolumeTopForm_apply_ne_zero S hn) o
    (S.hamiltonianVectorField hn H) F K hc
  rw [div_hamiltonianVectorField, mul_zero, add_zero,
    ← cosymplecticPoissonBracket_eq_vectorFieldDerivation S hn F H,
    ← cosymplecticPoissonBracket_eq_vectorFieldDerivation S hn K H] at hibp
  have hskew : cosymplecticPoissonBracket S hn K H = -cosymplecticPoissonBracket S hn H K :=
    (isPoissonBracket_cosymplecticPoissonBracket S hn).skew K H
  rw [hskew] at hibp
  have hneg : ((F * (-cosymplecticPoissonBracket S hn H K)) • cosymplecticVolumeTopForm S).1 =
      (-1 : ℝ) • ((F * cosymplecticPoissonBracket S hn H K) • cosymplecticVolumeTopForm S).1 := by
    rw [mul_neg, neg_smul_toRoughForm]
  rw [hibp, hneg, integralTopForm_smul]; ring

/-- Closed-manifold version of `cosymplecticPoissonBracket_integral_flip`. -/
theorem cosymplecticPoissonBracket_integral_flip_of_compactSpace [BoundarylessManifold I M]
    [T2Space M] [CompactSpace M] (o : Manifold.Orientation I M (Fin (2 * n + 1)))
    (F H K : C^∞⟮I, M; ℝ⟯) :
    integralTopForm o (((cosymplecticPoissonBracket S hn F H * K) •
        cosymplecticVolumeTopForm S).1) =
      integralTopForm o (((F * cosymplecticPoissonBracket S hn H K) •
        cosymplecticVolumeTopForm S).1) :=
  cosymplecticPoissonBracket_integral_flip S hn o F H K (isClosed_tsupport _).isCompact

/-- Cosymplectic coadjoint-pairing identity (`\eqref{cos-ss}`–`\eqref{hess-1}`):
`∫ ⟨L_{X_H^{cs}} \bar{\Pi}, X_K^{cs}⟩ \bar{μ} = ∫ {\bar{\Phi}^*(\bar{\Pi}), H}^{cs} K \bar{μ}`. -/
theorem cosympMomentumToDensity_coadjoint_integral [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] (o : Manifold.Orientation I M (Fin (2 * n + 1)))
    (H K : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1) :
    integralTopForm o
        ((SmoothForm.evalVectorField
          (SmoothForm.lieDeriv (S.hamiltonianVectorField hn H) α)
          (S.hamiltonianVectorField hn K) • cosymplecticVolumeTopForm S).1) =
      integralTopForm o
        (((cosymplecticPoissonBracket S hn (cosympMomentumToDensity S hn α) H * K) •
          cosymplecticVolumeTopForm S).1) := by
  rw [cosympDualPairing_of_compactSpace S hn o _ K,
    cosympMomentumToDensity_lieDeriv_hamiltonianVectorField S hn H α, mul_comm K]

/-- Cosymplectic Darboux coordinate formula for `\bar{\Phi}^*` (`main.tex:597-598`):
`\bar{\Phi}^*(\bar{\Pi})(q, p, t) = ∑ i, (∂\bar{\Pi}^i/∂q^i - ∂\bar{\Pi}_i/∂p_i)`. -/
theorem stdCosymplectic_momentumToDensity_apply (n : ℕ)
    (α : SmoothForm 𝓘(ℝ, DarbouxSpace n) (DarbouxSpace n) ℝ 1) (x : DarbouxSpace n) :
    cosympMomentumToDensity (stdCosymplectic n) (finrank_darbouxSpace n) α x =
      ∑ i : Fin n,
        (fderiv ℝ (fun y : DarbouxSpace n ↦ α.1 y ![(0, Pi.single i (1 : ℝ), 0)]) x
            (Pi.single i 1, 0, 0) -
          fderiv ℝ (fun y : DarbouxSpace n ↦ α.1 y ![(Pi.single i (1 : ℝ), 0, 0)]) x
            (0, Pi.single i 1, 0)) := by
  let bProd : Module.Basis (Fin n ⊕ (Fin n ⊕ Unit)) ℝ (DarbouxSpace n) :=
    (Pi.basisFun ℝ (Fin n)).prod ((Pi.basisFun ℝ (Fin n)).prod (Module.Basis.singleton Unit ℝ))
  let eUnit : Unit ≃ Fin 1 :=
    ⟨fun _ ↦ 0, fun _ ↦ (), fun () ↦ rfl, fun i ↦ Subsingleton.elim _ _⟩
  let eIdx : Fin n ⊕ (Fin n ⊕ Unit) ≃ Fin (2 * n + 1) :=
    (Equiv.sumAssoc (Fin n) (Fin n) Unit).symm.trans
      (((finSumFinEquiv.sumCongr eUnit).trans finSumFinEquiv).trans
        (finCongr (by omega)))
  let b : Module.Basis (Fin (2 * n + 1)) ℝ (DarbouxSpace n) := bProd.reindex eIdx
  let eSymm (p : DarbouxSpace n) :
      DarbouxSpace n →L[ℝ] TangentSpace 𝓘(ℝ, DarbouxSpace n) p :=
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm : _ →L[ℝ] _)
  let ω₁ : DarbouxSpace n [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (DarbouxSpace n) ℝ (0 : Fin 1)
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))
  let ω₂ : DarbouxSpace n [⋀^Fin 2]→L[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ i : Fin n, ((v 0).1 i * (v 1).2.1 i - (v 1).1 i * (v 0).2.1 i)
      map_update_add' := fun v i _ _ ↦ by
        fin_cases i <;> simp [Finset.sum_add_distrib, add_mul, mul_add] <;> ring
      map_update_smul' := fun v i _ _ ↦ by
        fin_cases i <;> simp [smul_eq_mul, Finset.mul_sum, mul_sub, mul_left_comm, mul_assoc]
      map_eq_zero_of_eq' := fun v i j _ _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [sub_self]
      cont := by fun_prop }
  have hconst : ∀ (y z : DarbouxSpace n) (v : Fin (2 * n + 1) → DarbouxSpace n),
      (cosymplecticVolumeTopForm (stdCosymplectic n)).1 y
          (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (v i)) =
        (cosymplecticVolumeTopForm (stdCosymplectic n)).1 z
          (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i)) := fun y z v ↦ by
    have h1 : ∀ p, ((stdCosymplectic n).oneForm.1 p).compContinuousLinearMap (eSymm p) = ω₁ :=
      fun p ↦ ContinuousAlternatingMap.ext fun w ↦ by
        have hw : w = ![w 0] := by funext i; fin_cases i; rfl
        have hcomp_vec : (⇑(eSymm p) ∘ ![w 0]) = ![eSymm p (w 0)] := by
          funext i; fin_cases i; rfl
        rw [hw, ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp_vec]
        change (stdCosymplectic n).oneForm.1 p ![eSymm p (w 0)] = ω₁ ![w 0]
        rw [stdCosymplectic_oneForm_apply]
        simp [eSymm, ω₁]
    have h2 : ∀ p, ((stdCosymplectic n).twoForm.1 p).compContinuousLinearMap (eSymm p) = ω₂ :=
      fun p ↦ ContinuousAlternatingMap.ext fun w ↦ by
        have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
        have hcomp_vec : (⇑(eSymm p) ∘ ![w 0, w 1]) = ![eSymm p (w 0), eSymm p (w 1)] := by
          funext i; fin_cases i <;> rfl
        rw [hw, ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp_vec]
        change (stdCosymplectic n).twoForm.1 p ![eSymm p (w 0), eSymm p (w 1)] = ω₂ ![w 0, w 1]
        rw [stdCosymplectic_twoForm_apply]
        simp only [eSymm, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
        change (∑ i : Fin n, ((w 0).1 i * (w 1).2.1 i - (w 1).1 i * (w 0).2.1 i)) =
          ω₂ ![w 0, w 1]
        rfl
    have hval : ∀ p, (cosymplecticVolumeTopForm (stdCosymplectic n)).1 p
        (fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (v i)) =
        ((-1 : ℝ) ^ (n * (n - 1) / 2) * (n.factorial : ℝ)⁻¹) *
          (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ω₁ (ω₂.wedgePow n))
            (v ∘ Fin.cast (Nat.add_comm 1 (2 * n))) := fun p ↦ by
      rw [cosymplecticVolumeTopForm_def, SmoothForm.castDegree_apply_eval,
        cosymplecticSignedVolume_eq_smul_wedge_wedgePow, SmoothForm.smul_toRoughForm,
        Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      congr 1
      have hcomp : ((stdCosymplectic n).oneForm.wedge
          (SmoothForm.wedgePow (stdCosymplectic n).twoForm n)).1 p
          ((fun i ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (v i)) ∘
            Fin.cast (Nat.add_comm 1 (2 * n))) =
          ((ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            ((stdCosymplectic n).oneForm.1 p)
            (((stdCosymplectic n).twoForm.1 p).wedgePow n)).compContinuousLinearMap
              (eSymm p)) (v ∘ Fin.cast (Nat.add_comm 1 (2 * n))) := by
        rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
          SmoothForm.wedgePow_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        rfl
      rw [hcomp, ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
        ContinuousAlternatingMap.wedgePow_compContinuousLinearMap, h1 p, h2 p]
    rw [hval y, hval z]
  rw [cosympMomentumToDensity_eq_div_sharpLambda,
    div_const_topForm _ (finrank_darbouxSpace n) _ hconst b]
  let fP : Fin n → DarbouxSpace n → ℝ := fun j y ↦ α.1 y ![(0, Pi.single j 1, 0)]
  let fQ : Fin n → DarbouxSpace n → ℝ := fun j y ↦ α.1 y ![(Pi.single j 1, 0, 0)]
  have hsharp : (fun y : DarbouxSpace n ↦
      (cosympSharpLambda (stdCosymplectic n) (finrank_darbouxSpace n) α y : DarbouxSpace n)) =
      fun y ↦ (fun i : Fin n ↦ fP i y, fun i : Fin n ↦ -(fQ i y), (0 : ℝ)) := by
    funext y
    have hs := stdCosymplectic_cosympSharpLambdaAt_apply n y (SmoothForm.degreeOneEquiv α y)
    rw [← cosympSharpLambda_apply] at hs
    refine hs.trans (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl))
    · exact SmoothForm.degreeOneEquiv_apply_apply_vec α y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (0, Pi.single i 1, 0))
    · exact congrArg Neg.neg
        (SmoothForm.degreeOneEquiv_apply_apply_vec α y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (Pi.single i 1, 0, 0)))
  rw [hsharp]
  have hsum : ∀ F : Fin (2 * n + 1) → ℝ,
      ∑ k : Fin (2 * n + 1), F k =
        (∑ i : Fin n, F (eIdx (Sum.inl i))) +
          (∑ i : Fin n, F (eIdx (Sum.inr (Sum.inl i)))) +
          F (eIdx (Sum.inr (Sum.inr ()))) := by
    intro F
    rw [← Equiv.sum_comp eIdx F]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rw [hsum]
  have hbL : ∀ i : Fin n, b (eIdx (Sum.inl i)) = ((Pi.single i 1, 0, 0) : DarbouxSpace n) :=
    fun i ↦ by ext <;> simp [b, bProd]
  have hbM : ∀ i : Fin n,
      b (eIdx (Sum.inr (Sum.inl i))) = ((0, Pi.single i 1, 0) : DarbouxSpace n) :=
    fun i ↦ by ext <;> simp [b, bProd]
  have hbR : b (eIdx (Sum.inr (Sum.inr ()))) = ((0, 0, 1) : DarbouxSpace n) := by
    ext <;> simp [b, bProd]
  have hrepL : ∀ (w : DarbouxSpace n) (i : Fin n),
      b.repr w (eIdx (Sum.inl i)) = w.1 i := fun w i ↦ by simp [b, bProd]
  have hrepM : ∀ (w : DarbouxSpace n) (i : Fin n),
      b.repr w (eIdx (Sum.inr (Sum.inl i))) = w.2.1 i := fun w i ↦ by simp [b, bProd]
  have hrepR : ∀ w : DarbouxSpace n,
      b.repr w (eIdx (Sum.inr (Sum.inr ()))) = w.2.2 := fun w ↦ by simp [b, bProd]
  simp_rw [hbL, hbM, hbR, hrepL, hrepM, hrepR]
  have hdP : ∀ j, DifferentiableAt ℝ (fP j) x := fun j ↦ by
    have hf : fP j = ⇑(SmoothForm.evalVectorField α
        ⟨TauCeti.constVectorField ((0, Pi.single j (1 : ℝ), 0) : DarbouxSpace n),
          TauCeti.contMDiff_constVectorField _⟩) :=
      funext fun y ↦ by
        dsimp only [fP]
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
          ContMDiffSection.coeFn_mk, TauCeti.constVectorField_apply,
          NormedSpace.fromTangentSpace_symm_apply]
    rw [hf]
    exact ((contMDiff_iff_contDiff.mp (SmoothForm.evalVectorField α _).contMDiff).differentiable
      (by simp)).differentiableAt
  have hdQ : ∀ j, DifferentiableAt ℝ (fQ j) x := fun j ↦ by
    have hf : fQ j = ⇑(SmoothForm.evalVectorField α
        ⟨TauCeti.constVectorField ((Pi.single j (1 : ℝ), 0, 0) : DarbouxSpace n),
          TauCeti.contMDiff_constVectorField _⟩) :=
      funext fun y ↦ by
        dsimp only [fQ]
        rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
          ContMDiffSection.coeFn_mk, TauCeti.constVectorField_apply,
          NormedSpace.fromTangentSpace_symm_apply]
    rw [hf]
    exact ((contMDiff_iff_contDiff.mp (SmoothForm.evalVectorField α _).contMDiff).differentiable
      (by simp)).differentiableAt
  have hdiff : DifferentiableAt ℝ (fun y : DarbouxSpace n ↦
      (fun j : Fin n ↦ fP j y, fun j : Fin n ↦ -(fQ j y), (0 : ℝ))) x :=
    DifferentiableAt.prodMk (differentiableAt_pi.mpr hdP)
      (DifferentiableAt.prodMk (differentiableAt_pi.mpr fun j ↦ (hdQ j).neg)
        (differentiableAt_const _))
  have hd1 : ∀ (i : Fin n) (v : DarbouxSpace n),
      (fderiv ℝ (fun y : DarbouxSpace n ↦
        (fun j : Fin n ↦ fP j y, fun j : Fin n ↦ -(fQ j y), (0 : ℝ))) x v).1 i =
        fderiv ℝ (fP i) x v := by
    intro i v
    let hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))
    have hev := congrArg (fun L : _ →L[ℝ] ℝ ↦ L v)
      (hcomp.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv.symm
    rw [ContinuousLinearMap.comp_apply] at hev
    dsimp only [hcomp] at hev
    exact hev
  have hd2 : ∀ (i : Fin n) (v : DarbouxSpace n),
      (fderiv ℝ (fun y : DarbouxSpace n ↦
        (fun j : Fin n ↦ fP j y, fun j : Fin n ↦ -(fQ j y), (0 : ℝ))) x v).2.1 i =
        -fderiv ℝ (fQ i) x v := by
    intro i v
    let hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))
    have hev := congrArg (fun L : _ →L[ℝ] ℝ ↦ L v)
      (hcomp.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv.symm
    rw [ContinuousLinearMap.comp_apply] at hev
    dsimp only [hcomp] at hev
    change _ = fderiv ℝ (fun y ↦ -(fQ i y)) x v at hev
    rwa [fderiv_fun_neg, neg_apply] at hev
  have hd3 : (fderiv ℝ (fun y : DarbouxSpace n ↦
      (fun j : Fin n ↦ fP j y, fun j : Fin n ↦ -(fQ j y), (0 : ℝ))) x (0, 0, 1)).2.2 = 0 := by
    let hcomp := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))
    have hev := congrArg (fun L : _ →L[ℝ] ℝ ↦ L ((0, 0, 1) : DarbouxSpace n))
      (hcomp.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv.symm
    rw [ContinuousLinearMap.comp_apply] at hev
    dsimp only [hcomp] at hev
    change _ = fderiv ℝ (fun _ : DarbouxSpace n ↦ (0 : ℝ)) x (0, 0, 1) at hev
    rw [fderiv_fun_const] at hev
    exact hev
  have hL1 : (∑ i : Fin n, (fderiv ℝ (fun y : DarbouxSpace n ↦
        (fun j ↦ fP j y, fun j ↦ -(fQ j y), (0 : ℝ))) x (Pi.single i 1, 0, 0)).1 i) =
      ∑ i : Fin n, fderiv ℝ (fP i) x (Pi.single i 1, 0, 0) :=
    Finset.sum_congr rfl fun i _ ↦ hd1 i _
  have hL2 : (∑ i : Fin n, (fderiv ℝ (fun y : DarbouxSpace n ↦
        (fun j ↦ fP j y, fun j ↦ -(fQ j y), (0 : ℝ))) x (0, Pi.single i 1, 0)).2.1 i) =
      ∑ i : Fin n, -fderiv ℝ (fQ i) x (0, Pi.single i 1, 0) :=
    Finset.sum_congr rfl fun i _ ↦ hd2 i _
  rw [hL1, hL2, hd3, add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (sub_eq_add_neg _ _).symm

/-- Nonautonomous Vlasov invariance equivalence: `E_H(f) = 0 ↔ R^τ(f) = {H, f}^{cs}`. -/
theorem evolutionVectorField_zero_iff_reeb_eq_poissonBracket (H f : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (S.evolutionVectorField hn H) f = 0 ↔
      vectorFieldDerivation (S.reeb hn) f = cosymplecticPoissonBracket S hn H f := by
  have hev : vectorFieldDerivation (S.evolutionVectorField hn H) f =
      vectorFieldDerivation (S.reeb hn) f - cosymplecticPoissonBracket S hn H f := by
    rw [evolutionVectorField_eq_hamiltonianVectorField_add, map_add, FunLike.coe_add,
      Pi.add_apply, ← cosymplecticPoissonBracket_eq_vectorFieldDerivation,
      (isPoissonBracket_cosymplecticPoissonBracket S hn).skew f H]
    ring
  rw [hev, sub_eq_zero]

/-- Nonautonomous Vlasov PDEs in Darboux coordinates (`\eqref{non-Vlasov}` & `\eqref{V}`):
(1) for general `H`, `∂f/∂t = {H, f}^{cs}` iff
    `∂f/∂t + ∑ i, (∂H/∂p_i ∂f/∂q^i - ∂H/∂q^i ∂f/∂p_i) = 0`;
(2) for `H(q, p, t) = (1/(2 m)) ∑ p_i² + e φ(q)`, `∂f/∂t = {H, f}^{cs}` iff
    `∂f/∂t + (1/m) ∑ p_i ∂f/∂q^i - e ∑ (∂φ/∂q^i) ∂f/∂p_i = 0`. -/
theorem stdCosymplectic_nonautonomous_vlasov_iff (n : ℕ)
    (H f : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) (x : DarbouxSpace n) :
    (fderiv ℝ f x (0, 0, 1) =
        cosymplecticPoissonBracket (stdCosymplectic n) (finrank_darbouxSpace n) H f x ↔
      fderiv ℝ f x (0, 0, 1) + ∑ i : Fin n,
        (fderiv ℝ H x (0, Pi.single i 1, 0) * fderiv ℝ f x (Pi.single i 1, 0, 0) -
          fderiv ℝ H x (Pi.single i 1, 0, 0) * fderiv ℝ f x (0, Pi.single i 1, 0)) = 0) := by
  rw [stdCosymplectic_poissonBracket_apply]
  have hbr : ∑ i : Fin n, (mvfderiv 𝓘(ℝ, DarbouxSpace n) H x (Pi.single i 1, 0, 0) *
      mvfderiv 𝓘(ℝ, DarbouxSpace n) f x (0, Pi.single i 1, 0) -
      mvfderiv 𝓘(ℝ, DarbouxSpace n) H x (0, Pi.single i 1, 0) *
      mvfderiv 𝓘(ℝ, DarbouxSpace n) f x (Pi.single i 1, 0, 0)) =
      -∑ i : Fin n, (fderiv ℝ H x (0, Pi.single i 1, 0) * fderiv ℝ f x (Pi.single i 1, 0, 0) -
        fderiv ℝ H x (Pi.single i 1, 0, 0) * fderiv ℝ f x (0, Pi.single i 1, 0)) := by
    have hmv (G : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) (v : DarbouxSpace n) :
        mvfderiv 𝓘(ℝ, DarbouxSpace n) G x v = fderiv ℝ G x v := by
      rw [mvfderiv_eq_fderiv]; rfl
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hmv]
    ring
  rw [hbr, eq_neg_iff_add_eq_zero]

theorem stdCosymplectic_plasma_vlasov_iff (n : ℕ) {m e : ℝ}
    (φ : C^∞⟮𝓘(ℝ, (Fin n → ℝ)), (Fin n → ℝ); ℝ⟯)
    (f : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) (x : DarbouxSpace n) :
    let H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯ :=
      ⟨fun z ↦ (1 / (2 * m)) * (∑ i : Fin n, z.2.1 i ^ 2) + e * φ z.1, by
        have hq : ContMDiff 𝓘(ℝ, DarbouxSpace n) 𝓘(ℝ, (Fin n → ℝ)) ∞
            (fun z : DarbouxSpace n ↦ z.1) :=
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).contMDiff
        have hp : ∀ i : Fin n, ContMDiff 𝓘(ℝ, DarbouxSpace n) 𝓘(ℝ, ℝ) ∞
            (fun z : DarbouxSpace n ↦ z.2.1 i) := fun i ↦
          ((ContinuousLinearMap.proj i).comp
            ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
              (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))).contMDiff
        exact (contMDiff_const.mul (ContMDiff.sum fun i _ ↦ (hp i).pow 2)).add
          (contMDiff_const.mul (φ.contMDiff.comp hq))⟩
    (fderiv ℝ f x (0, 0, 1) =
        cosymplecticPoissonBracket (stdCosymplectic n) (finrank_darbouxSpace n) H f x ↔
      fderiv ℝ f x (0, 0, 1) + ∑ i : Fin n,
        ((1 / m) * x.2.1 i * fderiv ℝ f x (Pi.single i 1, 0, 0) -
          e * fderiv ℝ φ x.1 (Pi.single i 1) * fderiv ℝ f x (0, Pi.single i 1, 0)) = 0) := by
  intro H
  have hpL : (fun z : DarbouxSpace n ↦ z.2.1) =
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)) := rfl
  have hHfd : HasFDerivAt (fun z : DarbouxSpace n ↦
      (1 / (2 * m)) * (∑ j : Fin n, z.2.1 j ^ 2) + e * φ z.1)
      ((1 / (2 * m)) • (∑ j : Fin n, (2 * x.2.1 j) •
        ((ContinuousLinearMap.proj j).comp
          ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))))) +
        e • ((fderiv ℝ φ x.1).comp
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))) x := by
    refine HasFDerivAt.add ?_ ?_
    · refine (HasFDerivAt.fun_sum fun j _ ↦ ?_).const_mul (1 / (2 * m))
      have hpr := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
        ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))).hasFDerivAt (x := x)
      simpa [sq, two_mul, add_smul, mul_assoc] using hpr.pow 2
    · exact (((contMDiff_iff_contDiff.mp φ.contMDiff).differentiable
          (by simp)).differentiableAt.hasFDerivAt.comp x
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).hasFDerivAt).const_mul e
  have hp_deriv : ∀ i : Fin n, fderiv ℝ H x (0, Pi.single i 1, 0) = (1 / m) * x.2.1 i :=
    fun i ↦ by
      change fderiv ℝ (fun z : DarbouxSpace n ↦
        (1 / (2 * m)) * (∑ j : Fin n, z.2.1 j ^ 2) + e * φ z.1) x (0, Pi.single i 1, 0) = _
      rw [hHfd.fderiv]; simp [Pi.single_apply]; ring
  have hq_deriv : ∀ i : Fin n,
      fderiv ℝ H x (Pi.single i 1, 0, 0) = e * fderiv ℝ φ x.1 (Pi.single i 1) := fun i ↦ by
    change fderiv ℝ (fun z : DarbouxSpace n ↦
      (1 / (2 * m)) * (∑ j : Fin n, z.2.1 j ^ 2) + e * φ z.1) x (Pi.single i 1, 0, 0) = _
    rw [hHfd.fderiv]; simp
  rw [stdCosymplectic_nonautonomous_vlasov_iff]
  have hcongr : ∑ i : Fin n,
      (fderiv ℝ H x (0, Pi.single i 1, 0) * fderiv ℝ f x (Pi.single i 1, 0, 0) -
        fderiv ℝ H x (Pi.single i 1, 0, 0) * fderiv ℝ f x (0, Pi.single i 1, 0)) =
      ∑ i : Fin n, ((1 / m) * x.2.1 i * fderiv ℝ f x (Pi.single i 1, 0, 0) -
        e * fderiv ℝ φ x.1 (Pi.single i 1) * fderiv ℝ f x (0, Pi.single i 1, 0)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hp_deriv, hq_deriv]
  rw [hcongr]

end CosymplecticKinetic

/-! ### Tables 4–5 Summary (Symplectic & Cosymplectic Rows) -/

section Tables4And5Cosymplectic

/-- Summary of Table 4 rows 1–2 and Table 5 rows 1–2 (`main.tex:2092-2093, 2110-2113`):
Lie algebra maps (`sympHamLieHom`, `cosympHamLieHom`), dual membership predicates,
momentum-to-density intertwiners (`\Phi^*(\mathcal{L}_{X_H^s} Π) = {\Phi^*(Π), H}^s` and
`\bar{\Phi}^*(\mathcal{L}_{X_H^{cs}} \bar{\Pi}) = {\bar{\Phi}^*(\bar{\Pi}), H}^{cs}`), and
repaired Table 5 density formula `\bar{\Phi}^*(\bar{\Pi}) = div(\sharp^{cs} \bar{\Pi}) -
\mathcal{L}_{R^\tau}⟨\bar{\Pi}, R^\tau⟩`. -/
theorem tables_4_5_symplectic_cosymplectic_summary {E H₀ M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E H₀} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M] :
    (∀ {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) {n : ℕ} (hm : Module.finrank ℝ E = 2 * n)
        (H : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1),
      (symplecticSignedVolume σ n).div hm
          (symplecticSignedVolume_apply_ne_zero hσ.isNondegenerate hm)
          (sympHamVF hσ.isNondegenerate H) = 0 ∧
        sympMomentumToDensity hσ.isNondegenerate hm
            (SmoothForm.lieDeriv (sympHamVF hσ.isNondegenerate H) α) =
          SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate
            (sympMomentumToDensity hσ.isNondegenerate hm α) H) ∧
    (∀ {n : ℕ} (S : CosymplecticStructure I M n) (hn : Module.finrank ℝ E = 2 * n + 1)
        (H : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1),
      (cosymplecticVolumeTopForm S).div hn (cosymplecticVolumeTopForm_apply_ne_zero S hn)
          (S.hamiltonianVectorField hn H) = 0 ∧
        cosympMomentumToDensity S hn α =
          (cosymplecticVolumeTopForm S).div hn (cosymplecticVolumeTopForm_apply_ne_zero S hn)
            (cosympSharpLambda S hn α) ∧
        cosympMomentumToDensity S hn (SmoothForm.lieDeriv (S.hamiltonianVectorField hn H) α) =
          cosymplecticPoissonBracket S hn (cosympMomentumToDensity S hn α) H) :=
  ⟨fun {_} hσ {_} hm H α ↦
     ⟨div_sympHamVF hσ hm H, sympMomentumToDensity_lieDeriv_sympHamVF hσ hm H α⟩,
   fun {_} S hn H α ↦ ⟨div_hamiltonianVectorField S hn H,
     cosympMomentumToDensity_eq_div_sharpLambda S hn α,
     cosympMomentumToDensity_lieDeriv_hamiltonianVectorField S hn H α⟩⟩

end Tables4And5Cosymplectic

end Papers.arxiv_2308_10336
end
