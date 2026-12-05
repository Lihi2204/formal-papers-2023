module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Feng, "Spin Statistics and Field
   Equations for any Spin", arXiv:2304.11394 (v1), https://arxiv.org/abs/2304.11394v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2304_11394.FieldEquations
public import Papers.arxiv_2304_11394.FockAlgebra
public import Papers.arxiv_2304_11394.LorentzMeasure
public import Papers.arxiv_2304_11394.PauliJordan

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Fock-Space Realization of Massive Free Quantum Fields

Constructs the two-sector one-particle Hilbert space `OneParticleSpace dj`, the unitary Poincaré
and Lorentz representations `poincareOneParticleIso`, `poincareFockRep`, and `lorentzFockRep` on
`FockAlg (OneParticleSpace dj) isBoson`, the smeared massive free field `fockFreeField` and its
adjoint `fockFreeFieldAdjoint`, Axiom 1 covariance, the exact CCR/CAR commutator in terms of
`pauliJordanPos` / `pauliJordanNeg` (yielding Axiom 2 spacelike vanishing), and the distributional
covariant field equations and Klein–Gordon equation under standard Lean axioms.

## Main declarations

* `OneParticleSpace`, `innerBra`, `oneParticleSpace_inner_eq`, `ofSectorFun`
* `poincareOneParticleFun`, `poincareOneParticleIso`, `poincareFockRep`, `lorentzFockRep`
* `freeFieldPosKet`, `freeFieldNegKet`, `freeFieldAdjointPosKet`, `freeFieldAdjointNegKet`,
  `fockFreeField`, `fockFreeFieldAdjoint`
* `fockFreeField_poincare`, `fockFreeFieldAdjoint_poincare`
* `gradedBracket_fockFreeField_fockFreeFieldAdjoint`,
  `gradedBracket_fockFreeField_fockFreeFieldAdjoint_eq_pauliJordan`,
  `gradedBracket_fockFreeField_fockFreeFieldAdjoint_eq_zero_of_spacelike`
* `distEvalMatrixDiffOp`, `fockFreeField_field_equation_general`,
  `fockFreeField_field_equation_via_spinSum`, `fockFreeField_kleinGordon`
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology Real TauCeti
open scoped ComplexConjugate InnerProductSpace SchwartzMap

namespace Papers.arxiv_2304_11394

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ
private abbrev S4 := 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)

/-! ### 1. Concrete 1-Particle Hilbert Space -/

/-- Two-sector one-particle Hilbert space `L²(ℝ³; ℂ^{dj+1}) ⊕ L²(ℝ³; ℂ^{dj+1})`. -/
abbrev OneParticleSpace (dj : ℕ) : Type :=
  PiLp 2 (fun _ : Bool × Fin (dj + 1) ↦
    MeasureTheory.Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))

/-- Continuous linear functional `k ↦ ⟪h, k⟫_ℂ` on `OneParticleSpace dj`, antilinear in `h`. -/
def innerBra {dj : ℕ} (h : OneParticleSpace dj) : OneParticleSpace dj →ₗ[ℂ] ℂ :=
  (innerSL ℂ h).toLinearMap

@[simp]
theorem innerBra_apply {dj : ℕ} (h k : OneParticleSpace dj) : innerBra h k = ⟪h, k⟫_ℂ := by rfl

theorem innerBra_add {dj : ℕ} (h₁ h₂ : OneParticleSpace dj) :
    innerBra (h₁ + h₂) = innerBra h₁ + innerBra h₂ := by ext k; simp [inner_add_left]

theorem innerBra_smul {dj : ℕ} (c : ℂ) (h : OneParticleSpace dj) :
    innerBra (c • h) = star c • innerBra h := by ext k; simp [inner_smul_left, smul_eq_mul]

theorem innerBra_sum {ι : Type*} (s : Finset ι) {dj : ℕ} (h : ι → OneParticleSpace dj) :
    innerBra (∑ i ∈ s, h i) = ∑ i ∈ s, innerBra (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext k; simp
  | insert i s hi ih => rw [Finset.sum_insert hi, innerBra_add, ih, Finset.sum_insert hi]

/-- Explicit `L²` integral formula for the inner product on `OneParticleSpace dj`. -/
theorem oneParticleSpace_inner_eq {dj : ℕ} (h k : OneParticleSpace dj) :
    ⟪h, k⟫_ℂ = ∑ c : Bool, ∑ σ : Fin (dj + 1),
      ∫ p : EuclideanSpace ℝ (Fin 3), star (h (c, σ) p) * k (c, σ) p := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ RCLike.inner_apply' _ _)

/-- Embed a spin-indexed `L²` family into sector `c₀ : Bool` of `OneParticleSpace dj`. -/
def ofSectorFun {dj : ℕ} (c₀ : Bool) (φ : Fin (dj + 1) → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hφ : ∀ σ, MemLp (φ σ) 2 volume) : OneParticleSpace dj :=
  WithLp.toLp 2 fun p : Bool × Fin (dj + 1) ↦ if p.1 = c₀ then (hφ p.2).toLp (φ p.2) else 0

theorem ofSectorFun_apply_eq {dj : ℕ} (c₀ : Bool)
    (φ : Fin (dj + 1) → EuclideanSpace ℝ (Fin 3) → ℂ) (hφ : ∀ σ, MemLp (φ σ) 2 volume)
    (σ : Fin (dj + 1)) :
    (ofSectorFun c₀ φ hφ (c₀, σ) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] φ σ := by
  change ((if c₀ = c₀ then (hφ σ).toLp (φ σ) else 0 :
    MeasureTheory.Lp ℂ 2 (volume : Measure R3)) : R3 → ℂ) =ᵐ[volume] _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact (hφ σ).coeFn_toLp

theorem ofSectorFun_apply_ne {dj : ℕ} {c₀ c : Bool} (hc : c ≠ c₀)
    (φ : Fin (dj + 1) → EuclideanSpace ℝ (Fin 3) → ℂ) (hφ : ∀ σ, MemLp (φ σ) 2 volume)
    (σ : Fin (dj + 1)) : ofSectorFun c₀ φ hφ (c, σ) = 0 := by
  change (if c = c₀ then (hφ σ).toLp (φ σ) else 0) = 0
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]

private theorem lp_coeFn_zero :
    ((0 : MeasureTheory.Lp ℂ 2 (volume : Measure R3)) : R3 → ℂ) =ᵐ[volume] fun _ ↦ 0 :=
  MeasureTheory.Lp.coeFn_zero ℂ 2 volume

private theorem lp_finset_sum_coeFn {ι : Type*} (s : Finset ι)
    (f : ι → MeasureTheory.Lp ℂ 2 (volume : Measure R3)) :
    ((∑ i ∈ s, f i : MeasureTheory.Lp ℂ 2 (volume : Measure R3)) : R3 → ℂ) =ᵐ[volume]
      fun p ↦ ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lp_coeFn_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [MeasureTheory.Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with p h1 h2
    simp only [Pi.add_apply] at h1; rw [h1, h2, Finset.sum_insert hi]

private theorem piLp_finset_sum_apply {ι : Type*} (s : Finset ι) {dj : ℕ}
    (x : ι → OneParticleSpace dj) (idx : Bool × Fin (dj + 1)) :
    (∑ i ∈ s, x i) idx = ∑ i ∈ s, x i idx := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PiLp.zero_apply]
  | insert i s hi ih => rw [Finset.sum_insert hi, PiLp.add_apply, ih, Finset.sum_insert hi]

private theorem ofSectorFun_eq_of_ae {dj : ℕ} (c₀ : Bool) (φ : Fin (dj + 1) → R3 → ℂ)
    (hφ : ∀ σ, MemLp (φ σ) 2 volume) (η : OneParticleSpace dj)
    (heq : ∀ σ, (η (c₀, σ) : R3 → ℂ) =ᵐ[volume] φ σ)
    (hne : ∀ {c}, c ≠ c₀ → ∀ σ, η (c, σ) = 0) : ofSectorFun c₀ φ hφ = η := by
  refine PiLp.ext fun ⟨c, σ⟩ ↦ MeasureTheory.Lp.ext ?_
  by_cases hc : c = c₀
  · subst c; exact (ofSectorFun_apply_eq c₀ φ hφ σ).trans (heq σ).symm
  · rw [ofSectorFun_apply_ne hc, hne hc]

private theorem ofSectorFun_eq_zero {dj : ℕ} (c₀ : Bool) (φ : Fin (dj + 1) → R3 → ℂ)
    (hφ : ∀ σ, MemLp (φ σ) 2 volume) (h0 : ∀ σ p, φ σ p = 0) : ofSectorFun c₀ φ hφ = 0 :=
  ofSectorFun_eq_of_ae c₀ φ hφ 0
    (fun σ ↦ lp_coeFn_zero.trans (Filter.Eventually.of_forall fun p ↦ (h0 σ p).symm))
    (fun _ _ ↦ rfl)

private theorem ofSectorFun_add {dj : ℕ} (c₀ : Bool) {φ₁₂ φ₁ φ₂ : Fin (dj + 1) → R3 → ℂ}
    (h₁₂ : ∀ σ, MemLp (φ₁₂ σ) 2 volume) (h₁ : ∀ σ, MemLp (φ₁ σ) 2 volume)
    (h₂ : ∀ σ, MemLp (φ₂ σ) 2 volume) (hadd : ∀ σ p, φ₁₂ σ p = φ₁ σ p + φ₂ σ p) :
    ofSectorFun c₀ φ₁₂ h₁₂ = ofSectorFun c₀ φ₁ h₁ + ofSectorFun c₀ φ₂ h₂ :=
  ofSectorFun_eq_of_ae c₀ φ₁₂ h₁₂ _ (fun σ ↦ by
    rw [PiLp.add_apply]; refine (MeasureTheory.Lp.coeFn_add _ _).trans ?_
    filter_upwards [ofSectorFun_apply_eq c₀ φ₁ h₁ σ, ofSectorFun_apply_eq c₀ φ₂ h₂ σ] with p
      h1 h2; simp only [Pi.add_apply]; rw [h1, h2, hadd])
    (fun hc σ ↦ by simp [PiLp.add_apply, ofSectorFun_apply_ne hc])

private theorem ofSectorFun_smul {dj : ℕ} (c₀ : Bool) (α : ℂ) {φ' φ : Fin (dj + 1) → R3 → ℂ}
    (h' : ∀ σ, MemLp (φ' σ) 2 volume) (h : ∀ σ, MemLp (φ σ) 2 volume)
    (hsm : ∀ σ p, φ' σ p = α * φ σ p) : ofSectorFun c₀ φ' h' = α • ofSectorFun c₀ φ h :=
  ofSectorFun_eq_of_ae c₀ φ' h' _ (fun σ ↦ by
    rw [PiLp.smul_apply]; refine (MeasureTheory.Lp.coeFn_smul α _).trans ?_
    filter_upwards [ofSectorFun_apply_eq c₀ φ h σ] with p hp
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hp, hsm])
    (fun hc σ ↦ by simp [PiLp.smul_apply, ofSectorFun_apply_ne hc])

private theorem ofSectorFun_sum {ι : Type*} [Fintype ι] {dj : ℕ} (c₀ : Bool)
    {φ : Fin (dj + 1) → R3 → ℂ} (ψ : ι → Fin (dj + 1) → R3 → ℂ)
    (hφ : ∀ σ, MemLp (φ σ) 2 volume) (hψ : ∀ k σ, MemLp (ψ k σ) 2 volume)
    (hsum : ∀ σ p, (∑ k : ι, ψ k σ p) = φ σ p) :
    (∑ k : ι, ofSectorFun c₀ (ψ k) (hψ k)) = ofSectorFun c₀ φ hφ := by
  refine (ofSectorFun_eq_of_ae c₀ φ hφ _ (fun σ ↦ ?_) (fun hc σ ↦ ?_)).symm
  · rw [piLp_finset_sum_apply]; refine (lp_finset_sum_coeFn Finset.univ _).trans ?_
    filter_upwards [Filter.eventually_all.mpr fun k ↦ ofSectorFun_apply_eq c₀ (ψ k) (hψ k) σ]
      with p hpk; simp_rw [hpk]; exact hsum σ p
  · rw [piLp_finset_sum_apply]; exact Finset.sum_eq_zero fun k _ ↦ ofSectorFun_apply_ne hc _ _ σ

/-- Inner product of two one-particle states supported in the same sector `c₀`. -/
theorem inner_ofSectorFun_self {dj : ℕ} (c₀ : Bool)
    (φ ψ : Fin (dj + 1) → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hφ : ∀ σ, MemLp (φ σ) 2 volume) (hψ : ∀ σ, MemLp (ψ σ) 2 volume) :
    ⟪ofSectorFun c₀ φ hφ, ofSectorFun c₀ ψ hψ⟫_ℂ =
      ∑ σ : Fin (dj + 1), ∫ p : EuclideanSpace ℝ (Fin 3), star (φ σ p) * ψ σ p := by
  rw [oneParticleSpace_inner_eq, Fintype.sum_bool]
  have h0 {c} (hc : c ≠ c₀) :
      ∑ σ, ∫ p, star ((ofSectorFun c₀ φ hφ (c, σ)) p) * (ofSectorFun c₀ ψ hψ (c, σ)) p = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ integral_eq_zero_of_ae (by
      rw [ofSectorFun_apply_ne hc]; filter_upwards [lp_coeFn_zero] with p hp
      rw [hp, star_zero, zero_mul]; rfl)
  have heq : ∑ σ, ∫ p, star ((ofSectorFun c₀ φ hφ (c₀, σ)) p) *
      (ofSectorFun c₀ ψ hψ (c₀, σ)) p = ∑ σ, ∫ p, star (φ σ p) * ψ σ p :=
    Finset.sum_congr rfl fun σ _ ↦ integral_congr_ae (by
      filter_upwards [ofSectorFun_apply_eq c₀ φ hφ σ, ofSectorFun_apply_eq c₀ ψ hψ σ] with p
        h1 h2; rw [h1, h2])
  cases c₀
  · rw [h0 (show true ≠ false by decide), zero_add, heq]
  · rw [h0 (show false ≠ true by decide), add_zero, heq]

/-- States supported in distinct sectors `c₁ ≠ c₂` are orthogonal in `OneParticleSpace dj`. -/
theorem inner_ofSectorFun_ne {dj : ℕ} {c₁ c₂ : Bool} (hc : c₁ ≠ c₂)
    (φ ψ : Fin (dj + 1) → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hφ : ∀ σ, MemLp (φ σ) 2 volume) (hψ : ∀ σ, MemLp (ψ σ) 2 volume) :
    ⟪ofSectorFun c₁ φ hφ, ofSectorFun c₂ ψ hψ⟫_ℂ = 0 := by
  rw [oneParticleSpace_inner_eq]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun σ _ ↦ integral_eq_zero_of_ae ?_
  by_cases h1 : c = c₁
  · subst c; rw [ofSectorFun_apply_ne hc]
    filter_upwards [lp_coeFn_zero] with p hp; rw [hp, mul_zero]; rfl
  · rw [ofSectorFun_apply_ne h1]
    filter_upwards [lp_coeFn_zero] with p hp; rw [hp, star_zero, zero_mul]; rfl

/-! ### 2. Unitary Poincaré Representation on `OneParticleSpace dj` and `FockAlg` -/

/-- Pointwise formula for the unitary Poincaré action `(Λ, a)` on `OneParticleSpace dj`. -/
def poincareOneParticleFun {m : ℝ} (hm : 0 < m) (dj : ℕ)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (ξ : OneParticleSpace dj) (c : Bool) (τ : Fin (dj + 1))
    (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((Real.sqrt (massShellEnergy m (massShellBoostMap hm Λ⁻¹ p) /
      massShellEnergy m p) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) a : ℂ)) *
    ∑ σ : Fin (dj + 1), repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL
      (wignerRotation hm Λ (massShellBoostMap hm Λ⁻¹ p))) τ σ *
      ξ (c, σ) (massShellBoostMap hm Λ⁻¹ p)

private abbrev wignerSL {m : ℝ} (hm : 0 < m) (Λ : SL2C) (q : R3) : SL2C :=
  Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ q)

private abbrev jacSqrt (m : ℝ) (q p : R3) : ℂ :=
  ((Real.sqrt (massShellEnergy m q / massShellEnergy m p) : ℝ) : ℂ)

private theorem toSL_wignerRotation_eq {m : ℝ} (hm : 0 < m) (Λ : SL2C) (q : R3) :
    wignerSL hm Λ q = (pureBoost hm (massShellBoostMap hm Λ q))⁻¹ * Λ * pureBoost hm q := by
  have h := mul_pureBoost_eq_pureBoost_mul_wignerRotation hm Λ q
  rw [show spatialPart (lorentzMatrix Λ *ᵥ massShellVec m q) =
    (massShellBoostMap hm Λ q : Fin 3 → ℝ) from by rw [massShellBoostMap_apply, WithLp.ofLp_toLp]]
    at h
  simpa only [← mul_assoc, inv_mul_cancel, one_mul] using
    (congrArg ((pureBoost hm (massShellBoostMap hm Λ q))⁻¹ * ·) h).symm

private theorem continuous_toSL_wignerRotation {m : ℝ} (hm : 0 < m) (Λ : SL2C) :
    Continuous (fun q : R3 ↦ wignerSL hm Λ q) := by
  simp_rw [toSL_wignerRotation_eq]
  exact ((continuous_inv.comp ((continuous_pureBoost hm).comp ((PiLp.continuous_ofLp 2
    (fun _ : Fin 3 ↦ ℝ)).comp (continuous_massShellBoostMap hm Λ)))).mul continuous_const).mul
    ((continuous_pureBoost hm).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)))

private theorem norm_repSpinMatrix_toSL_le (dj : ℕ) (U : TauCeti.SU2) (τ σ : Fin (dj + 1)) :
    ‖repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U) τ σ‖ ≤ 1 := by
  have hu := congrArg Complex.re (congrFun₂ (repSpinMatrix_toSL_unitary dj U) σ σ)
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at hu
  simp only [Matrix.conjTranspose_apply] at hu
  have hsum : ∑ k, ‖repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U) k σ‖ ^ 2 = 1 := by
    rw [← hu]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  nlinarith [norm_nonneg (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U) τ σ),
    (Finset.single_le_sum (f := fun k ↦ ‖repSpinMatrix dj
      (Matrix.specialUnitaryGroup.toSL U) k σ‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ τ)).trans_eq hsum]

private theorem norm_exp_neg_I_minkowskiDot (m : ℝ) (a : Fin 4 → ℝ) (p : R3) :
    ‖Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) a : ℂ))‖ = 1 := by
  rw [show -Complex.I * (minkowskiDot (massShellVec m p) a : ℂ) =
      ((-minkowskiDot (massShellVec m p) a : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem continuous_exp_neg_I_minkowskiDot (m : ℝ) (a : Fin 4 → ℝ) :
    Continuous (fun p : R3 ↦ Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) a : ℂ)))
      := by
  have hc (i : Fin 3) : Continuous (fun p : R3 ↦ p i) := PiLp.continuous_apply 2 _ i
  have hE : Continuous (fun p : R3 ↦ massShellEnergy m p) := by
    rw [show (fun p : R3 ↦ massShellEnergy m p) = fun p ↦ Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 +
      m ^ 2) from funext fun p ↦ by rw [massShellEnergy_def]; simp [dotProduct, Fin.sum_univ_three,
        sq]]; fun_prop
  have hdot : Continuous (fun p : R3 ↦ minkowskiDot (massShellVec m p) a) := by
    rw [show (fun p : R3 ↦ minkowskiDot (massShellVec m p) a) =
        fun p : R3 ↦ -(massShellEnergy m p * a 0) + p 0 * a 1 + p 1 * a 2 + p 2 * a 3 from
      funext fun p ↦ by rw [minkowskiDot_eq, massShellVec_zero_coord,
        (spatialPart_apply_zero _).symm.trans (congrFun (spatialPart_massShellVec m p) 0),
        (spatialPart_apply_one _).symm.trans (congrFun (spatialPart_massShellVec m p) 1),
        (spatialPart_apply_two _).symm.trans (congrFun (spatialPart_massShellVec m p) 2)]]
    fun_prop
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))

private theorem memLp_poincareOneParticleFun {m : ℝ} (hm : 0 < m) (dj : ℕ) (Λ : SL2C)
    (a : Fin 4 → ℝ) (ξ : OneParticleSpace dj) (c : Bool) (τ : Fin (dj + 1)) :
    MemLp (poincareOneParticleFun hm dj Λ a ξ c τ) 2 volume := by
  let g : Fin (dj + 1) → R3 → ℂ := fun σ p ↦
    jacSqrt m (massShellBoostMap hm Λ⁻¹ p) p * ξ (c, σ) (massShellBoostMap hm Λ⁻¹ p)
  let w : Fin (dj + 1) → R3 → ℂ := fun σ p ↦
    Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) a : ℂ)) *
      repSpinMatrix dj (wignerSL hm Λ (massShellBoostMap hm Λ⁻¹ p)) τ σ
  have hg (σ) : MemLp (g σ) 2 volume := by
    simpa [g, smul_eq_mul] using
      (memLp_sqrt_jac_comp_massShellBoostMap_iff hm Λ (ξ (c, σ))).mpr (Lp.memLp (ξ (c, σ)))
  have hw (σ) : Continuous (w σ) := (continuous_exp_neg_I_minkowskiDot m a).mul
    ((continuous_apply σ).comp ((continuous_apply τ).comp ((continuous_repSpinMatrix dj).comp
      ((continuous_toSL_wignerRotation hm Λ).comp (continuous_massShellBoostMap hm Λ⁻¹)))))
  rw [show poincareOneParticleFun hm dj Λ a ξ c τ = fun p ↦ ∑ σ, w σ p * g σ p from
    funext fun p ↦ by
      simp only [poincareOneParticleFun, w, g, jacSqrt, wignerSL, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring]
  exact MeasureTheory.memLp_finsetSum Finset.univ fun σ _ ↦ (hg σ).norm.mono'
    ((hw σ).aestronglyMeasurable.mul (hg σ).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ by
      rw [norm_mul]; refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [norm_mul, norm_exp_neg_I_minkowskiDot,
        one_mul]; exact norm_repSpinMatrix_toSL_le dj _ τ σ)

private theorem ae_eq_comp_massShellBoostMap {m : ℝ} (hm : 0 < m) (Λ : SL2C) {E : Type*}
    {f g : R3 → E} (h : f =ᵐ[volume] g) :
    (fun p ↦ f (massShellBoostMap hm Λ⁻¹ p)) =ᵐ[volume]
      fun p ↦ g (massShellBoostMap hm Λ⁻¹ p) := by
  rw [Filter.EventuallyEq, ae_iff] at h ⊢
  have hsub : {p | ¬f (massShellBoostMap hm Λ⁻¹ p) = g (massShellBoostMap hm Λ⁻¹ p)} ⊆
      massShellBoostMap hm Λ '' {q | ¬f q = g q} :=
    fun p hp ↦ ⟨massShellBoostMap hm Λ⁻¹ p, hp, massShellBoostMap_rightInverse hm Λ p⟩
  exact measure_mono_null hsub
    (MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun p _ ↦ (hasFDerivAt_massShellBoostMap hm Λ p).differentiableAt.differentiableWithinAt) h)

private theorem oneParticleSpace_norm_sq {dj : ℕ} (η : OneParticleSpace dj) :
    ‖η‖ ^ 2 = ∑ c : Bool, ∑ τ : Fin (dj + 1), ∫ p : R3, ‖η (c, τ) p‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have hre : ‖η (c, τ)‖ ^ 2 = (∫ p : R3, ⟪η (c, τ) p, η (c, τ) p⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans
      (congrArg Complex.re (MeasureTheory.L2.inner_def _ _))
  rw [hre]; simp_rw [← RCLike.re_to_complex]; rw [← integral_re]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _)
  · exact ((Lp.memLp (η (c, τ))).star.integrable_mul (Lp.memLp _)).congr
      (Filter.Eventually.of_forall fun p ↦ (RCLike.inner_apply' _ _).symm)

private lemma unitary_mulVec_norm_sq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (hW : Wᴴ * W = 1)
    (v : Fin n → ℂ) : ∑ τ : Fin n, ‖(W *ᵥ v) τ‖ ^ 2 = ∑ σ : Fin n, ‖v σ‖ ^ 2 := by
  have hre := congrArg Complex.re (show (star (W *ᵥ v)) ⬝ᵥ (W *ᵥ v) = (star v) ⬝ᵥ v by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hW,
      Matrix.one_mulVec])
  simpa only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re] using hre

private def poincareAction {m : ℝ} (hm : 0 < m) (dj : ℕ) (Λ : SL2C) (a : Fin 4 → ℝ)
    (ξ : OneParticleSpace dj) : OneParticleSpace dj :=
  WithLp.toLp 2 fun p : Bool × Fin (dj + 1) ↦ (memLp_poincareOneParticleFun hm dj Λ a ξ p.1
    p.2).toLp (poincareOneParticleFun hm dj Λ a ξ p.1 p.2)

private theorem poincareAction_coeFn {m : ℝ} (hm : 0 < m) (dj : ℕ) (Λ : SL2C) (a : Fin 4 → ℝ)
    (ξ : OneParticleSpace dj) (c : Bool) (τ : Fin (dj + 1)) :
    ((poincareAction hm dj Λ a ξ) (c, τ) : R3 → ℂ) =ᵐ[volume]
      poincareOneParticleFun hm dj Λ a ξ c τ :=
  (memLp_poincareOneParticleFun hm dj Λ a ξ c τ).coeFn_toLp

private theorem poincareAction_add {m : ℝ} (hm : 0 < m) (dj : ℕ) (Λ : SL2C) (a : Fin 4 → ℝ)
    (ξ₁ ξ₂ : OneParticleSpace dj) :
    poincareAction hm dj Λ a (ξ₁ + ξ₂) =
      poincareAction hm dj Λ a ξ₁ + poincareAction hm dj Λ a ξ₂ := by
  refine PiLp.ext fun ⟨c, τ⟩ ↦ MeasureTheory.Lp.ext ?_; rw [PiLp.add_apply]
  refine (poincareAction_coeFn hm dj Λ a (ξ₁ + ξ₂) c τ).trans
    (Filter.EventuallyEq.trans ?_ (MeasureTheory.Lp.coeFn_add _ _).symm)
  filter_upwards [poincareAction_coeFn hm dj Λ a ξ₁ c τ, poincareAction_coeFn hm dj Λ a ξ₂ c τ,
    Filter.eventually_all.mpr fun σ ↦ ae_eq_comp_massShellBoostMap hm Λ
      (MeasureTheory.Lp.coeFn_add (ξ₁ (c, σ)) (ξ₂ (c, σ)))] with p hp1 hp2 hσ
  change poincareOneParticleFun hm dj Λ a (ξ₁ + ξ₂) c τ p = _ + _
  rw [hp1, hp2]; simp only [poincareOneParticleFun, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  have hξ := hσ σ; simp only [Pi.add_apply] at hξ
  change _ * ((ξ₁ (c, σ) + ξ₂ (c, σ)) (massShellBoostMap hm Λ⁻¹ p)) = _; rw [hξ, mul_add]

private theorem poincareAction_smul {m : ℝ} (hm : 0 < m) (dj : ℕ) (Λ : SL2C) (a : Fin 4 → ℝ)
    (k : ℂ) (ξ : OneParticleSpace dj) :
    poincareAction hm dj Λ a (k • ξ) = k • poincareAction hm dj Λ a ξ := by
  refine PiLp.ext fun ⟨c, τ⟩ ↦ MeasureTheory.Lp.ext ?_; rw [PiLp.smul_apply]
  refine (poincareAction_coeFn hm dj Λ a (k • ξ) c τ).trans
    (Filter.EventuallyEq.trans ?_ (MeasureTheory.Lp.coeFn_smul k _).symm)
  filter_upwards [poincareAction_coeFn hm dj Λ a ξ c τ, Filter.eventually_all.mpr fun σ ↦
    ae_eq_comp_massShellBoostMap hm Λ (MeasureTheory.Lp.coeFn_smul k (ξ (c, σ)))] with p hp1 hσ
  change poincareOneParticleFun hm dj Λ a (k • ξ) c τ p = k * _
  rw [hp1]; simp only [poincareOneParticleFun]
  have hsum : (∑ σ, repSpinMatrix dj (wignerSL hm Λ (massShellBoostMap hm Λ⁻¹ p)) τ σ *
        (k • ξ) (c, σ) (massShellBoostMap hm Λ⁻¹ p)) = k * ∑ σ, repSpinMatrix dj
      (wignerSL hm Λ (massShellBoostMap hm Λ⁻¹ p)) τ σ * ξ (c, σ) (massShellBoostMap hm Λ⁻¹ p) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hξ := hσ σ; simp only [Pi.smul_apply, smul_eq_mul] at hξ
    change _ * ((k • ξ (c, σ)) (massShellBoostMap hm Λ⁻¹ p)) = _; rw [hξ]; ring
  dsimp only [wignerSL] at hsum; rw [hsum]; ring

private theorem poincareAction_norm {m : ℝ} (hm : 0 < m) (dj : ℕ) (Λ : SL2C) (a : Fin 4 → ℝ)
    (ξ : OneParticleSpace dj) : ‖poincareAction hm dj Λ a ξ‖ = ‖ξ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg ξ)).mp ?_
  rw [oneParticleSpace_norm_sq, oneParticleSpace_norm_sq]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 : ∑ τ, ∫ p : R3, ‖poincareAction hm dj Λ a ξ (c, τ) p‖ ^ 2 =
      ∑ τ, ∫ p : R3, ‖poincareOneParticleFun hm dj Λ a ξ c τ p‖ ^ 2 :=
    Finset.sum_congr rfl fun τ _ ↦ integral_congr_ae (by
      filter_upwards [poincareAction_coeFn hm dj Λ a ξ c τ] with p hp; rw [hp])
  have hint_σ (σ) : Integrable (fun p : R3 ↦
      ‖jacSqrt m (massShellBoostMap hm Λ⁻¹ p) p * ξ (c, σ) (massShellBoostMap hm Λ⁻¹ p)‖ ^ 2)
      volume := by
    simpa [smul_eq_mul] using ((memLp_sqrt_jac_comp_massShellBoostMap_iff hm Λ
      (ξ (c, σ))).mpr (Lp.memLp (ξ (c, σ)))).norm.integrable_sq
  rw [h1, ← MeasureTheory.integral_finsetSum _ fun τ _ ↦
    (memLp_poincareOneParticleFun hm dj Λ a ξ c τ).norm.integrable_sq]
  have hpt (p : R3) : ∑ τ, ‖poincareOneParticleFun hm dj Λ a ξ c τ p‖ ^ 2 =
      ∑ σ, ‖jacSqrt m (massShellBoostMap hm Λ⁻¹ p) p *
        ξ (c, σ) (massShellBoostMap hm Λ⁻¹ p)‖ ^ 2 := by
    let s := Real.sqrt (massShellEnergy m (massShellBoostMap hm Λ⁻¹ p) / massShellEnergy m p)
    let W := repSpinMatrix dj (wignerSL hm Λ (massShellBoostMap hm Λ⁻¹ p))
    let v : Fin (dj + 1) → ℂ := fun σ ↦ ξ (c, σ) (massShellBoostMap hm Λ⁻¹ p)
    have hl : ∑ τ, ‖poincareOneParticleFun hm dj Λ a ξ c τ p‖ ^ 2 =
      s ^ 2 * ∑ τ, ‖(W *ᵥ v) τ‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      change ‖(s : ℂ) * Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) a : ℂ)) *
          (W *ᵥ v) τ‖ ^ 2 = _
      rw [norm_mul, norm_mul, norm_exp_neg_I_minkowskiDot, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    rw [hl, unitary_mulVec_norm_sq W (repSpinMatrix_toSL_unitary dj _) v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  simp_rw [hpt, MeasureTheory.integral_finsetSum _ fun σ _ ↦ hint_σ σ]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    simpa [smul_eq_mul] using integral_norm_sq_sqrt_jac_comp_massShellBoostMap hm Λ (ξ (c, σ))

private theorem wignerRotation_one {m : ℝ} (hm : 0 < m) (p : R3) : wignerSL hm 1 p = 1 := by
  rw [toSL_wignerRotation_eq, massShellBoostMap_one, mul_one, inv_mul_cancel]

private theorem wignerRotation_mul {m : ℝ} (hm : 0 < m) (Λ₁ Λ₂ : SL2C) (p : R3) :
    wignerSL hm (Λ₁ * Λ₂) p = wignerSL hm Λ₁ (massShellBoostMap hm Λ₂ p) * wignerSL hm Λ₂ p := by
  have hL := mul_pureBoost_eq_pureBoost_mul_wignerRotation hm (Λ₁ * Λ₂) p
  have h2 := mul_pureBoost_eq_pureBoost_mul_wignerRotation hm Λ₂ p
  have h1 := mul_pureBoost_eq_pureBoost_mul_wignerRotation hm Λ₁ (massShellBoostMap hm Λ₂ p)
  rw [show spatialPart (lorentzMatrix Λ₂ *ᵥ massShellVec m p) =
    (massShellBoostMap hm Λ₂ p : Fin 3 → ℝ) from by rw [massShellBoostMap_apply, WithLp.ofLp_toLp]]
    at h2
  rw [show spatialPart (lorentzMatrix Λ₁ *ᵥ massShellVec m (massShellBoostMap hm Λ₂ p)) =
      spatialPart (lorentzMatrix (Λ₁ * Λ₂) *ᵥ massShellVec m p) from by
    simpa [massShellBoostMap_apply] using (congrArg (WithLp.ofLp : R3 → Fin 3 → ℝ)
      (massShellBoostMap_mul hm Λ₁ Λ₂ p)).symm] at h1
  exact mul_left_cancel (hL.symm.trans (by
    calc (Λ₁ * Λ₂) * pureBoost hm p = Λ₁ * (Λ₂ * pureBoost hm p) := by group
      _ = (Λ₁ * pureBoost hm (massShellBoostMap hm Λ₂ p)) * wignerSL hm Λ₂ p := by rw [h2]; group
      _ = _ := by rw [h1]; group))

private theorem poincareAction_one {m : ℝ} (hm : 0 < m) (dj : ℕ) (ξ : OneParticleSpace dj) :
    poincareAction hm dj 1 0 ξ = ξ := by
  refine PiLp.ext fun ⟨c, τ⟩ ↦ MeasureTheory.Lp.ext ?_
  refine (poincareAction_coeFn hm dj 1 0 ξ c τ).trans (Filter.Eventually.of_forall fun p ↦ ?_)
  have hdot : minkowskiDot (massShellVec m p) 0 = 0 := by rw [minkowskiDot_eq]; simp
  simp only [poincareOneParticleFun, inv_one, massShellBoostMap_one,
    div_self (massShellEnergy_pos hm p).ne', Real.sqrt_one, Complex.ofReal_one,
    hdot, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  change ∑ σ, repSpinMatrix dj (wignerSL hm 1 p) τ σ * ξ (c, σ) p = ξ (c, τ) p
  rw [wignerRotation_one, map_one, Finset.sum_eq_single τ]
  · simp
  · intro σ _ hσ; simp [Ne.symm hσ]
  · intro hmem; exact absurd (Finset.mem_univ τ) hmem

private theorem poincareAction_mul {m : ℝ} (hm : 0 < m) (dj : ℕ) (Λ₁ Λ₂ : SL2C) (a₁ a₂ : Fin 4 → ℝ)
    (ξ : OneParticleSpace dj) :
    poincareAction hm dj (Λ₁ * Λ₂) (lorentzMatrix Λ₁ *ᵥ a₂ + a₁) ξ =
      poincareAction hm dj Λ₁ a₁ (poincareAction hm dj Λ₂ a₂ ξ) := by
  refine PiLp.ext fun ⟨c, τ⟩ ↦ MeasureTheory.Lp.ext ?_
  refine (poincareAction_coeFn hm dj (Λ₁ * Λ₂) _ ξ c τ).trans (Filter.EventuallyEq.trans ?_
    (poincareAction_coeFn hm dj Λ₁ a₁ (poincareAction hm dj Λ₂ a₂ ξ) c τ).symm)
  filter_upwards [Filter.eventually_all.mpr fun σ ↦ ae_eq_comp_massShellBoostMap hm Λ₁
    (poincareAction_coeFn hm dj Λ₂ a₂ ξ c σ)] with p hp_η
  simp only [poincareOneParticleFun]
  set p₁ := massShellBoostMap hm Λ₁⁻¹ p; set p₂ := massShellBoostMap hm Λ₂⁻¹ p₁
  have hp2 : massShellBoostMap hm (Λ₁ * Λ₂)⁻¹ p = p₂ := by
    rw [_root_.mul_inv_rev, massShellBoostMap_mul]
  have hp1 : massShellBoostMap hm Λ₂ p₂ = p₁ := massShellBoostMap_rightInverse hm Λ₂ p₁
  have hsqrt : jacSqrt m p₂ p = jacSqrt m p₁ p * jacSqrt m p₂ p₁ := by
    dsimp only [jacSqrt]; rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg
      (massShellEnergy_pos hm p₁).le (massShellEnergy_pos hm p).le)]
    congr 2; field_simp [(massShellEnergy_pos hm p).ne', (massShellEnergy_pos hm p₁).ne']
  have hdot : minkowskiDot (massShellVec m p) (lorentzMatrix Λ₁ *ᵥ a₂ + a₁) =
      minkowskiDot (massShellVec m p) a₁ + minkowskiDot (massShellVec m p₁) a₂ := by
    have hvec1 : massShellVec m p₁ = lorentzMatrix Λ₁⁻¹ *ᵥ massShellVec m p := by
      rw [show p₁ = WithLp.toLp 2 (spatialPart (lorentzMatrix Λ₁⁻¹ *ᵥ massShellVec m p)) from
        massShellBoostMap_apply hm Λ₁⁻¹ p, WithLp.ofLp_toLp]
      exact (eq_massShellVec_of_onMassShell
        (onMassShell_lorentzMatrix_mulVec hm Λ₁⁻¹ (onMassShell_massShellVec hm p))).symm
    have h := minkowskiDot_lorentzMatrix_mulVec Λ₁⁻¹ (massShellVec m p) (lorentzMatrix Λ₁ *ᵥ a₂)
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec, ← hvec1] at h
    have h' := h.symm; rw [minkowskiDot_eq, minkowskiDot_eq] at h'
    rw [minkowskiDot_eq, minkowskiDot_eq, minkowskiDot_eq]; simp only [Pi.add_apply]; linarith
  have hexp : Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p)
        (lorentzMatrix Λ₁ *ᵥ a₂ + a₁) : ℂ)) =
      Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) a₁ : ℂ)) *
        Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p₁) a₂ : ℂ)) := by
    rw [hdot, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hsum_spin : (∑ ρ, repSpinMatrix dj (wignerSL hm (Λ₁ * Λ₂) p₂) τ ρ * ξ (c, ρ) p₂) =
      ∑ σ, repSpinMatrix dj (wignerSL hm Λ₁ p₁) τ σ *
        ∑ ρ, repSpinMatrix dj (wignerSL hm Λ₂ p₂) σ ρ * ξ (c, ρ) p₂ := by
    have hW := wignerRotation_mul hm Λ₁ Λ₂ p₂; rw [hp1] at hW
    simp_rw [hW, map_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun ρ _ ↦ by ring
  have hη_sub : (∑ σ, repSpinMatrix dj (wignerSL hm Λ₁ p₁) τ σ *
        (poincareAction hm dj Λ₂ a₂ ξ) (c, σ) p₁) =
      jacSqrt m p₂ p₁ * Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p₁) a₂ : ℂ)) *
        ∑ σ, repSpinMatrix dj (wignerSL hm Λ₁ p₁) τ σ *
          ∑ ρ, repSpinMatrix dj (wignerSL hm Λ₂ p₂) σ ρ * ξ (c, ρ) p₂ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hp_η σ]; simp only [poincareOneParticleFun, p₁, p₂]; ring
  dsimp only [jacSqrt, wignerSL] at hsqrt hsum_spin hη_sub
  rw [hp2, hsqrt, hexp, hsum_spin, hη_sub]; ring

/-- Unitary Poincaré representation `(Λ, a) ↦ U₁(Λ, a)` on `OneParticleSpace dj`. -/
def poincareOneParticleIso {m : ℝ} (hm : 0 < m) (dj : ℕ)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ) :
    OneParticleSpace dj ≃ₗᵢ[ℂ] OneParticleSpace dj where
  toLinearEquiv :=
    { toFun := poincareAction hm dj Λ a, map_add' := poincareAction_add hm dj Λ a
      map_smul' := poincareAction_smul hm dj Λ a
      invFun := poincareAction hm dj Λ⁻¹ (-(lorentzMatrix Λ⁻¹ *ᵥ a))
      left_inv ξ := by
        have h := (poincareAction_mul hm dj Λ⁻¹ Λ (-(lorentzMatrix Λ⁻¹ *ᵥ a)) a ξ).symm
        rwa [inv_mul_cancel, add_neg_cancel, poincareAction_one] at h
      right_inv ξ := by
        have h0 : lorentzMatrix Λ *ᵥ (-(lorentzMatrix Λ⁻¹ *ᵥ a)) + a = 0 := by
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one,
            Matrix.one_mulVec, neg_add_cancel]
        have h := (poincareAction_mul hm dj Λ Λ⁻¹ a (-(lorentzMatrix Λ⁻¹ *ᵥ a)) ξ).symm
        rwa [mul_inv_cancel, h0, poincareAction_one] at h }
  norm_map' := poincareAction_norm hm dj Λ a

theorem poincareOneParticleIso_apply_ae {m : ℝ} (hm : 0 < m) (dj : ℕ)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (ξ : OneParticleSpace dj) (c : Bool) (τ : Fin (dj + 1)) :
    (poincareOneParticleIso hm dj Λ a ξ (c, τ) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      poincareOneParticleFun hm dj Λ a ξ c τ := poincareAction_coeFn hm dj Λ a ξ c τ

theorem poincareOneParticleIso_one {m : ℝ} (hm : 0 < m) (dj : ℕ) :
    poincareOneParticleIso hm dj 1 0 = LinearIsometryEquiv.refl ℂ (OneParticleSpace dj) :=
  LinearIsometryEquiv.ext (poincareAction_one hm dj)

theorem poincareOneParticleIso_mul {m : ℝ} (hm : 0 < m) (dj : ℕ)
    (Λ₁ Λ₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a₁ a₂ : Fin 4 → ℝ) :
    poincareOneParticleIso hm dj (Λ₁ * Λ₂) (lorentzMatrix Λ₁ *ᵥ a₂ + a₁) =
      (poincareOneParticleIso hm dj Λ₂ a₂).trans (poincareOneParticleIso hm dj Λ₁ a₁) :=
  LinearIsometryEquiv.ext (poincareAction_mul hm dj Λ₁ Λ₂ a₁ a₂)

/-- Second-quantized unitary Poincaré representation `(Λ, a) ↦ U₀(Λ, a)` on
`(FockAlg (OneParticleSpace dj) isBoson)ˣ`. -/
def poincareFockRep {m : ℝ} (hm : 0 < m) (dj : ℕ) (isBoson : Bool)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ) :
    (FockAlg (OneParticleSpace dj) isBoson)ˣ :=
  fockEquivUnit isBoson (poincareOneParticleIso hm dj Λ a).toLinearEquiv

theorem poincareFockRep_one {m : ℝ} (hm : 0 < m) (dj : ℕ) (isBoson : Bool) :
    poincareFockRep hm dj isBoson 1 0 = 1 := by
  rw [poincareFockRep, poincareOneParticleIso_one]; exact (fockEquivUnit isBoson).map_one

theorem poincareFockRep_mul {m : ℝ} (hm : 0 < m) (dj : ℕ) (isBoson : Bool)
    (Λ₁ Λ₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a₁ a₂ : Fin 4 → ℝ) :
    poincareFockRep hm dj isBoson (Λ₁ * Λ₂) (lorentzMatrix Λ₁ *ᵥ a₂ + a₁) =
      poincareFockRep hm dj isBoson Λ₁ a₁ * poincareFockRep hm dj isBoson Λ₂ a₂ := by
  rw [poincareFockRep, poincareOneParticleIso_mul]
  change fockEquivUnit isBoson ((poincareOneParticleIso hm dj Λ₁ a₁).toLinearEquiv *
    (poincareOneParticleIso hm dj Λ₂ a₂).toLinearEquiv) = _; rw [map_mul]; rfl

/-- Homogeneous Lorentz group representation `Λ ↦ U₀(Λ, 0)` as a `MonoidHom`. -/
def lorentzFockRep {m : ℝ} (hm : 0 < m) (dj : ℕ) (isBoson : Bool) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →* (FockAlg (OneParticleSpace dj) isBoson)ˣ where
  toFun Λ := poincareFockRep hm dj isBoson Λ 0
  map_one' := poincareFockRep_one hm dj isBoson
  map_mul' Λ₁ Λ₂ := by
    simpa [Matrix.mulVec_zero, add_zero] using poincareFockRep_mul hm dj isBoson Λ₁ Λ₂ 0 0

@[simp]
theorem lorentzFockRep_apply {m : ℝ} (hm : 0 < m) (dj : ℕ) (isBoson : Bool)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    lorentzFockRep hm dj isBoson Λ = poincareFockRep hm dj isBoson Λ 0 := by rfl

/-! ### 3. Smeared Massive Free Quantum Fields and `ℂ`-Linearity -/

private theorem memLp_freeFieldAdjointPosKet {dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) (g : S4)
    (b : Fin (dC + 1) × Fin (dD + 1)) (σ : Fin (dj + 1)) :
    MemLp (fun p : R3 ↦ star (boostedU hm u p b σ) * spacetimeNegWavePairing m g p) 2 volume :=
  (memLp_boostedU_mul_spacetimeNegWavePairing hm u g b σ).norm.mono'
    ((((continuous_apply σ).comp ((continuous_apply b).comp ((continuous_boostedU hm u).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))))).star.mul
        (continuous_spacetimeNegWavePairing m g)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ by simp)

private theorem memLp_freeFieldAdjointNegKet {dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) (g : S4)
    (b : Fin (dC + 1) × Fin (dD + 1)) (σ : Fin (dj + 1)) :
    MemLp (fun p : R3 ↦ boostedV hm (conjRestIntertwinerOf u) p b σ *
      star (spacetimePosWavePairing m g p)) 2 volume :=
  (memLp_boostedV_mul_spacetimePosWavePairing hm (conjRestIntertwinerOf u) g b σ).norm.mono'
    ((((continuous_apply σ).comp ((continuous_apply b).comp ((continuous_boostedV hm
      (conjRestIntertwinerOf u)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))))).mul
      (continuous_spacetimePosWavePairing m g).star).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ by simp)

/-- Particle-sector one-particle state entering the annihilation part of `fockFreeField`. -/
def freeFieldPosKet {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (a : Fin (dA + 1) × Fin (dB + 1)) :
    OneParticleSpace dj :=
  ofSectorFun false (fun σ p ↦ star (boostedU hm u p a σ * spacetimePosWavePairing m f p))
    (fun σ ↦ (memLp_boostedU_mul_spacetimePosWavePairing hm u f a σ).star)

/-- Antiparticle-sector one-particle state entering the creation part of `fockFreeField`. -/
def freeFieldNegKet {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (a : Fin (dA + 1) × Fin (dB + 1)) :
    OneParticleSpace dj :=
  ofSectorFun true
    (fun σ p ↦ boostedV hm (conjRestIntertwinerOf u) p a σ * spacetimeNegWavePairing m f p)
    (memLp_boostedV_mul_spacetimeNegWavePairing hm (conjRestIntertwinerOf u) f a)

/-- Particle-sector one-particle state entering the creation part of `fockFreeFieldAdjoint`. -/
def freeFieldAdjointPosKet {dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    OneParticleSpace dj :=
  ofSectorFun false (fun σ p ↦ star (boostedU hm u p b σ) * spacetimeNegWavePairing m g p)
    (memLp_freeFieldAdjointPosKet hm u g b)

/-- Antiparticle-sector one-particle state entering the annihilation part of
`fockFreeFieldAdjoint`. -/
def freeFieldAdjointNegKet {dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    OneParticleSpace dj :=
  ofSectorFun true
    (fun σ p ↦ boostedV hm (conjRestIntertwinerOf u) p b σ * star (spacetimePosWavePairing m g p))
    (memLp_freeFieldAdjointNegKet hm u g b)

/-- Smeared massive free quantum field `ψ^{AB}_{a}(f)` in `FockAlg`. -/
def fockFreeField {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) (κ lam : ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (a : Fin (dA + 1) × Fin (dB + 1)) :
    FockAlg (OneParticleSpace dj) isBoson :=
  (((2 * Real.pi : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) •
    (κ • fockAnnihilate isBoson (innerBra (freeFieldPosKet hm u f a)) +
      lam • fockCreate isBoson (freeFieldNegKet hm u f a))

/-- Smeared adjoint massive free quantum field `ψ^{CD†}_{b}(g)`. -/
def fockFreeFieldAdjoint {dC dD dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    (u : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) (κ lam : ℂ)
    (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    FockAlg (OneParticleSpace dj) isBoson :=
  (((2 * Real.pi : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) •
    (star κ • fockCreate isBoson (freeFieldAdjointPosKet hm u g b) +
      star lam • fockAnnihilate isBoson (innerBra (freeFieldAdjointNegKet hm u g b)))

private lemma spPos_add (m : ℝ) (f₁ f₂ : S4) (p : R3) :
    spacetimePosWavePairing m (f₁ + f₂) p =
      spacetimePosWavePairing m f₁ p + spacetimePosWavePairing m f₂ p := by
  simp only [spacetimePosWavePairing_eq_fourier, ← SchwartzMap.fourierTransformCLM_apply ℂ,
    map_add]; rfl

private lemma spPos_smul (m : ℝ) (c : ℂ) (f : S4) (p : R3) :
    spacetimePosWavePairing m (c • f) p = c * spacetimePosWavePairing m f p := by
  simp only [spacetimePosWavePairing_eq_fourier, ← SchwartzMap.fourierTransformCLM_apply ℂ,
    map_smul]; rfl

private lemma spNeg_add (m : ℝ) (f₁ f₂ : S4) (p : R3) :
    spacetimeNegWavePairing m (f₁ + f₂) p =
      spacetimeNegWavePairing m f₁ p + spacetimeNegWavePairing m f₂ p := by
  simp only [spacetimeNegWavePairing_eq_fourier, ← SchwartzMap.fourierTransformCLM_apply ℂ,
    map_add]; rfl

private lemma spNeg_smul (m : ℝ) (c : ℂ) (f : S4) (p : R3) :
    spacetimeNegWavePairing m (c • f) p = c * spacetimeNegWavePairing m f p := by
  simp only [spacetimeNegWavePairing_eq_fourier, ← SchwartzMap.fourierTransformCLM_apply ℂ,
    map_smul]; rfl

private lemma fockCombo_add_eq {A : Type*} [AddCommGroup A] [Module ℂ A]
    (s α β : ℂ) (x₁ x₂ y₁ y₂ : A) :
    s • (α • (x₁ + x₂) + β • (y₁ + y₂)) = s • (α • x₁ + β • y₁) + s • (α • x₂ + β • y₂) := by
  simp only [smul_add]; abel

private lemma fockCombo_smul_eq {A : Type*} [AddCommGroup A] [Module ℂ A]
    (s α β c : ℂ) (x y : A) : s • (α • (c • x) + β • (c • y)) = c • (s • (α • x + β • y)) := by
  simp only [smul_add, smul_smul]; congr 1 <;> · congr 1; ring

/-- Additivity of `fockFreeField` in the Schwartz test function. -/
theorem fockFreeField_add {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) (κ lam : ℂ)
    (f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (a : Fin (dA + 1) × Fin (dB + 1)) :
    fockFreeField hm isBoson u κ lam (f₁ + f₂) a =
      fockFreeField hm isBoson u κ lam f₁ a + fockFreeField hm isBoson u κ lam f₂ a := by
  have hp : freeFieldPosKet hm u (f₁ + f₂) a =
      freeFieldPosKet hm u f₁ a + freeFieldPosKet hm u f₂ a :=
    ofSectorFun_add false _ _ _ fun _ p ↦ by rw [spPos_add, mul_add, star_add]
  have hn : freeFieldNegKet hm u (f₁ + f₂) a =
      freeFieldNegKet hm u f₁ a + freeFieldNegKet hm u f₂ a :=
    ofSectorFun_add true _ _ _ fun _ p ↦ by rw [spNeg_add, mul_add]
  simp only [fockFreeField, hp, hn, innerBra_add, map_add]; exact fockCombo_add_eq _ _ _ _ _ _ _

/-- `ℂ`-homogeneity of `fockFreeField` in the Schwartz test function. -/
theorem fockFreeField_smul {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) (κ lam c : ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (a : Fin (dA + 1) × Fin (dB + 1)) :
    fockFreeField hm isBoson u κ lam (c • f) a = c • fockFreeField hm isBoson u κ lam f a := by
  have hp : freeFieldPosKet hm u (c • f) a = star c • freeFieldPosKet hm u f a :=
    ofSectorFun_smul false (star c) _ _ fun _ p ↦ by simp_rw [spPos_smul, star_mul']; ring
  have hn : freeFieldNegKet hm u (c • f) a = c • freeFieldNegKet hm u f a :=
    ofSectorFun_smul true c _ _ fun _ p ↦ by rw [spNeg_smul]; ring
  simp only [fockFreeField, hp, hn, innerBra_smul, star_star, map_smul]
  exact fockCombo_smul_eq _ _ _ c _ _

/-- Additivity of `fockFreeFieldAdjoint` in the Schwartz test function. -/
theorem fockFreeFieldAdjoint_add {dC dD dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    (u : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) (κ lam : ℂ)
    (g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    fockFreeFieldAdjoint hm isBoson u κ lam (g₁ + g₂) b =
      fockFreeFieldAdjoint hm isBoson u κ lam g₁ b +
        fockFreeFieldAdjoint hm isBoson u κ lam g₂ b := by
  have hp : freeFieldAdjointPosKet hm u (g₁ + g₂) b =
      freeFieldAdjointPosKet hm u g₁ b + freeFieldAdjointPosKet hm u g₂ b :=
    ofSectorFun_add false _ _ _ fun _ p ↦ by rw [spNeg_add, mul_add]
  have hn : freeFieldAdjointNegKet hm u (g₁ + g₂) b =
      freeFieldAdjointNegKet hm u g₁ b + freeFieldAdjointNegKet hm u g₂ b :=
    ofSectorFun_add true _ _ _ fun _ p ↦ by rw [spPos_add, star_add, mul_add]
  simp only [fockFreeFieldAdjoint, hp, hn, innerBra_add,
    map_add]; exact fockCombo_add_eq _ _ _ _ _ _ _

/-- `ℂ`-homogeneity of `fockFreeFieldAdjoint` in the Schwartz test function. -/
theorem fockFreeFieldAdjoint_smul {dC dD dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    (u : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) (κ lam c : ℂ)
    (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    fockFreeFieldAdjoint hm isBoson u κ lam (c • g) b =
      c • fockFreeFieldAdjoint hm isBoson u κ lam g b := by
  have hp : freeFieldAdjointPosKet hm u (c • g) b = c • freeFieldAdjointPosKet hm u g b :=
    ofSectorFun_smul false c _ _ fun _ p ↦ by rw [spNeg_smul]; ring
  have hn : freeFieldAdjointNegKet hm u (c • g) b = star c • freeFieldAdjointNegKet hm u g b :=
    ofSectorFun_smul true (star c) _ _ fun _ p ↦ by rw [spPos_smul, star_mul']; ring
  simp only [fockFreeFieldAdjoint, hp, hn, innerBra_smul, star_star, map_smul]
  exact fockCombo_smul_eq _ _ _ c _ _

/-! ### 4. Axiom 1 Verification on Fock Free Fields -/

private theorem innerBra_comp_poincareOneParticleIso {m : ℝ} (hm : 0 < m) (dj : ℕ) (Λ : SL2C)
    (a : Fin 4 → ℝ) (h : OneParticleSpace dj) :
    innerBra h ∘ₗ (poincareOneParticleIso hm dj Λ a).toLinearEquiv.toLinearMap =
      innerBra ((poincareOneParticleIso hm dj Λ a).symm h) := by
  ext k; change ⟪h, poincareOneParticleIso hm dj Λ a k⟫_ℂ =
    ⟪(poincareOneParticleIso hm dj Λ a).symm h, k⟫_ℂ
  rw [← (poincareOneParticleIso hm dj Λ a).inner_map_map _ k, LinearIsometryEquiv.apply_symm_apply]

private theorem wigner_unitary_sum_eq {m : ℝ} (hm : 0 < m) (dj : ℕ) (Λ : SL2C) (q : R3)
    (τ : Fin (dj + 1)) (c : Fin (dj + 1) → ℂ) :
    ∑ σ, repSpinMatrix dj (wignerSL hm Λ q) τ σ *
        ∑ τ', c τ' * star (repSpinMatrix dj (wignerSL hm Λ q) τ' σ) = c τ := by
  let W := repSpinMatrix dj (wignerSL hm Λ q)
  have hu_mat : wignerSL hm Λ q * conjTransposeSL (wignerSL hm Λ q) = 1 := by
    apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
      coe_conjTransposeSL, Matrix.specialUnitaryGroup.coe_toSL]
    exact Matrix.mem_unitaryGroup_iff.mp
      (Matrix.specialUnitaryGroup_le_unitaryGroup (wignerRotation hm Λ q).2)
  have hW_mul : W * Wᴴ = 1 := by
    change repSpinMatrix dj _ * (repSpinMatrix dj _)ᴴ = 1
    rw [← repSpinMatrix_conjTransposeSL, ← map_mul, hu_mat, map_one]
  calc ∑ σ, W τ σ * ∑ τ', c τ' * star (W τ' σ)
      = ∑ τ', c τ' * ∑ σ, W τ σ * star (W τ' σ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ' _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
    _ = ∑ τ', c τ' * (if τ = τ' then (1 : ℂ) else 0) := Finset.sum_congr rfl fun τ' _ ↦
        congrArg (c τ' * ·) (by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.one_apply] using congrFun₂ hW_mul τ τ')
    _ = c τ := by simp

private lemma wigner_ket_cancel {dj : ℕ} {m : ℝ} (hm : 0 < m) (Λ : SL2C) (p : R3)
    (τ : Fin (dj + 1)) (F : Fin (dj + 1) → ℂ) :
    jacSqrt m (massShellBoostMap hm Λ⁻¹ p) p *
      ∑ σ : Fin (dj + 1), repSpinMatrix dj (wignerSL hm Λ (massShellBoostMap hm Λ⁻¹ p)) τ σ *
        (jacSqrt m p (massShellBoostMap hm Λ⁻¹ p) * ∑ τ' : Fin (dj + 1),
          F τ' * star (repSpinMatrix dj (wignerSL hm Λ (massShellBoostMap hm Λ⁻¹ p)) τ' σ)) =
            F τ := by
  set q := massShellBoostMap hm Λ⁻¹ p
  have hjac : jacSqrt m q p * jacSqrt m p q = 1 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg (massShellEnergy_pos hm q).le
      (massShellEnergy_pos hm p).le), show (massShellEnergy m q / massShellEnergy m p) *
        (massShellEnergy m p / massShellEnergy m q) = 1 by
        field_simp [(massShellEnergy_pos hm p).ne', (massShellEnergy_pos hm q).ne'],
      Real.sqrt_one, Complex.ofReal_one]
  rw [show (∑ σ, repSpinMatrix dj (wignerSL hm Λ q) τ σ * (jacSqrt m p q *
        ∑ τ', F τ' * star (repSpinMatrix dj (wignerSL hm Λ q) τ' σ))) = jacSqrt m p q * F τ from by
    rw [← wigner_unitary_sum_eq hm dj Λ q τ F, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring, ← mul_assoc, hjac, one_mul]

private lemma spatialPart_boostMap_inv {m : ℝ} (hm : 0 < m) (Λ : SL2C) (p : R3) :
    spatialPart (lorentzMatrix Λ *ᵥ massShellVec m (massShellBoostMap hm Λ⁻¹ p)) =
      (p : Fin 3 → ℝ) := by
  simpa [massShellBoostMap_apply] using congrArg (WithLp.ofLp : R3 → Fin 3 → ℝ)
    (massShellBoostMap_rightInverse hm Λ p)

private theorem poincare_boostedU_ket_eq {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dA dB dj u) (Λ : SL2C) (p : R3) (r : Fin (dA + 1) × Fin (dB + 1))
    (τ : Fin (dj + 1)) :
    jacSqrt m (massShellBoostMap hm Λ⁻¹ p) p *
      ∑ σ, repSpinMatrix dj (wignerSL hm Λ (massShellBoostMap hm Λ⁻¹ p)) τ σ *
        star (∑ r', repABMatrix dA dB Λ r r' *
          boostedU hm u (massShellBoostMap hm Λ⁻¹ p) r' σ) = star (boostedU hm u p r τ) := by
  have hmat (σ : Fin (dj + 1)) :
      ∑ r', repABMatrix dA dB Λ r r' * boostedU hm u (massShellBoostMap hm Λ⁻¹ p) r' σ =
        jacSqrt m p (massShellBoostMap hm Λ⁻¹ p) * ∑ τ', boostedU hm u p r τ' *
          repSpinMatrix dj (wignerSL hm Λ (massShellBoostMap hm Λ⁻¹ p)) τ' σ := by
    have hσ := congrFun₂ (boostedU_lorentzMatrix hm hu Λ (massShellBoostMap hm Λ⁻¹ p)) r σ
    rw [spatialPart_boostMap_inv hm Λ p] at hσ; simpa [Matrix.mul_apply, smul_eq_mul] using hσ
  simp_rw [hmat, star_mul', star_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.star_def]
  exact wigner_ket_cancel hm Λ p τ fun τ' ↦ star (boostedU hm u p r τ')

private theorem poincare_boostedV_ket_eq {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dA dB dj u) (Λ : SL2C) (p : R3) (r : Fin (dA + 1) × Fin (dB + 1))
    (τ : Fin (dj + 1)) :
    jacSqrt m (massShellBoostMap hm Λ⁻¹ p) p *
      ∑ σ, repSpinMatrix dj (wignerSL hm Λ (massShellBoostMap hm Λ⁻¹ p)) τ σ *
        ∑ r', repABMatrix dA dB Λ r r' * boostedV hm (conjRestIntertwinerOf u)
          (massShellBoostMap hm Λ⁻¹ p) r' σ = boostedV hm (conjRestIntertwinerOf u) p r τ := by
  have hmat (σ : Fin (dj + 1)) :
      ∑ r', repABMatrix dA dB Λ r r' * boostedV hm (conjRestIntertwinerOf u)
          (massShellBoostMap hm Λ⁻¹ p) r' σ =
        jacSqrt m p (massShellBoostMap hm Λ⁻¹ p) * ∑ τ', boostedV hm (conjRestIntertwinerOf u)
          p r τ' * star (repSpinMatrix dj (wignerSL hm Λ (massShellBoostMap hm Λ⁻¹ p)) τ' σ) := by
    have hσ := congrFun₂ (boostedV_lorentzMatrix hm
      (isConjRestIntertwiner_conjRestIntertwinerOf hu) Λ (massShellBoostMap hm Λ⁻¹ p)) r σ
    rw [spatialPart_boostMap_inv hm Λ p] at hσ
    simpa [Matrix.mul_apply, Matrix.map_apply, smul_eq_mul] using hσ
  simp_rw [hmat]
  exact wigner_ket_cancel hm Λ p τ fun τ' ↦ boostedV hm (conjRestIntertwinerOf u) p r τ'

private theorem poincareOneParticleIso_symm_ofSectorFun_sum
    {κ : Type*} [Fintype κ] {dj : ℕ} {m : ℝ} (hm : 0 < m) (Λ : SL2C) (a : Fin 4 → ℝ) (c₀ : Bool)
    (φ : Fin (dj + 1) → R3 → ℂ) (ψ : κ → Fin (dj + 1) → R3 → ℂ)
    (hφ : ∀ σ, MemLp (φ σ) 2 volume) (hψ : ∀ k σ, MemLp (ψ k σ) 2 volume) (M : κ → ℂ)
    (hpt : ∀ τ (p : R3), φ τ p = jacSqrt m (massShellBoostMap hm Λ⁻¹ p) p *
        Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) a : ℂ)) *
        ∑ σ : Fin (dj + 1), repSpinMatrix dj (wignerSL hm Λ (massShellBoostMap hm Λ⁻¹ p)) τ σ *
          ∑ k : κ, M k * ψ k σ (massShellBoostMap hm Λ⁻¹ p)) :
    (poincareOneParticleIso hm dj Λ a).symm (ofSectorFun c₀ φ hφ) =
      ∑ k : κ, M k • ofSectorFun c₀ (ψ k) (hψ k) := by
  refine ((poincareOneParticleIso hm dj Λ a).symm_apply_eq).mpr (PiLp.ext fun ⟨c, τ⟩ ↦
    MeasureTheory.Lp.ext ?_)
  have hRHS := poincareOneParticleIso_apply_ae hm dj Λ a
    (∑ k : κ, M k • ofSectorFun c₀ (ψ k) (hψ k)) c τ
  by_cases hc : c = c₀
  · subst c; refine (ofSectorFun_apply_eq c₀ φ hφ τ).trans (Filter.EventuallyEq.trans ?_ hRHS.symm)
    have hsum_ae (σ : Fin (dj + 1)) :
        ((∑ k : κ, M k • ofSectorFun c₀ (ψ k) (hψ k)) (c₀, σ) : R3 → ℂ) =ᵐ[volume]
          fun q ↦ ∑ k : κ, M k * ψ k σ q := by
      rw [piLp_finset_sum_apply]
      have hk (k : κ) : ((M k • ofSectorFun c₀ (ψ k) (hψ k) (c₀, σ) :
          MeasureTheory.Lp ℂ 2 volume) : R3 → ℂ) =ᵐ[volume] fun q ↦ M k * ψ k σ q := by
        filter_upwards [MeasureTheory.Lp.coeFn_smul (M k) (ofSectorFun c₀ (ψ k) (hψ k) (c₀, σ)),
          ofSectorFun_apply_eq c₀ (ψ k) (hψ k) σ] with q hq1 hq2
        simp only [Pi.smul_apply, smul_eq_mul] at hq1; rw [hq1, hq2]
      filter_upwards [lp_finset_sum_coeFn (Finset.univ : Finset κ) _,
        Filter.eventually_all.mpr hk] with q h1 h2
      rw [h1]; exact Finset.sum_congr rfl fun k _ ↦ h2 k
    filter_upwards [Filter.eventually_all.mpr fun σ ↦
      ae_eq_comp_massShellBoostMap hm Λ (hsum_ae σ)] with p hp_comp
    simp only [poincareOneParticleFun]; rw [hpt τ p]; dsimp only [jacSqrt, wignerSL]
    congr 1; exact Finset.sum_congr rfl fun σ _ ↦ by rw [hp_comp σ]
  · rw [ofSectorFun_apply_ne hc]; refine Filter.EventuallyEq.trans ?_ hRHS.symm
    have hcomp (σ : Fin (dj + 1)) := ae_eq_comp_massShellBoostMap hm Λ
      (show ((∑ k : κ, M k • ofSectorFun c₀ (ψ k) (hψ k)) (c, σ) : R3 → ℂ) =ᵐ[volume]
          fun _ ↦ 0 by
        rw [piLp_finset_sum_apply, Finset.sum_eq_zero fun k _ ↦ by
          simp [PiLp.smul_apply, ofSectorFun_apply_ne hc]]; exact lp_coeFn_zero)
    filter_upwards [lp_coeFn_zero, Filter.eventually_all.mpr hcomp] with p hp0 hpσ
    rw [hp0]; simp only [poincareOneParticleFun]
    rw [Finset.sum_eq_zero fun σ _ ↦ by rw [hpσ σ, mul_zero], mul_zero]

private theorem star_exp_I (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp

private lemma sum_wigner_conj_factor {ι : Type*} [Fintype ι] {dj : ℕ}
    (W : Matrix (Fin (dj + 1)) (Fin (dj + 1)) ℂ) (M : ι → ℂ) (U : ι → Fin (dj + 1) → ℂ)
    (w : ℂ) (τ : Fin (dj + 1)) : (∑ σ, W τ σ * ∑ i, M i * (star (U i σ) * w)) =
      w * ∑ σ, W τ σ * star (∑ i, star (M i) * U i σ) := by
  simp only [star_sum, star_mul', star_star, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_wigner_factor {ι : Type*} [Fintype ι] {dj : ℕ}
    (W : Matrix (Fin (dj + 1)) (Fin (dj + 1)) ℂ) (M : ι → ℂ) (V : ι → Fin (dj + 1) → ℂ)
    (w : ℂ) (τ : Fin (dj + 1)) :
    (∑ σ, W τ σ * ∑ i, M i * (V i σ * w)) = w * ∑ σ, W τ σ * ∑ i, M i * V i σ := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem poincare_freeFieldPosKet {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dA dB dj u) (Λ : SL2C) (a : Fin 4 → ℝ) (f : S4)
    (r : Fin (dA + 1) × Fin (dB + 1)) :
    (poincareOneParticleIso hm dj Λ a).symm (freeFieldPosKet hm u (poincareSchwartz Λ a f) r) =
      ∑ r', star (repABMatrix dA dB Λ r r') • freeFieldPosKet hm u f r' := by
  refine poincareOneParticleIso_symm_ofSectorFun_sum hm Λ a false _ _ _ _ _ fun τ p ↦ ?_
  simp_rw [star_mul']
  rw [sum_wigner_conj_factor _ _ (fun r' σ ↦ boostedU hm u (massShellBoostMap hm Λ⁻¹ p) r' σ)
    (star (spacetimePosWavePairing m f (massShellBoostMap hm Λ⁻¹ p))),
    spacetimePosWavePairing_poincare hm Λ a f p, star_mul', star_exp_I]
  simp_rw [star_star]; rw [← poincare_boostedU_ket_eq hm hu Λ p r τ]; ring

private theorem poincare_freeFieldNegKet {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dA dB dj u) (Λ : SL2C) (a : Fin 4 → ℝ) (f : S4)
    (r : Fin (dA + 1) × Fin (dB + 1)) :
    (poincareOneParticleIso hm dj Λ a).symm (freeFieldNegKet hm u (poincareSchwartz Λ a f) r) =
      ∑ r', repABMatrix dA dB Λ r r' • freeFieldNegKet hm u f r' := by
  refine poincareOneParticleIso_symm_ofSectorFun_sum hm Λ a true _ _ _ _ _ fun τ p ↦ ?_
  rw [sum_wigner_factor _ _ (fun r' σ ↦ boostedV hm (conjRestIntertwinerOf u)
    (massShellBoostMap hm Λ⁻¹ p) r' σ) (spacetimeNegWavePairing m f (massShellBoostMap hm Λ⁻¹ p)),
    spacetimeNegWavePairing_poincare hm Λ a f p, ← poincare_boostedV_ket_eq hm hu Λ p r τ]; ring

private theorem poincare_freeFieldAdjointPosKet {dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {u : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dC dD dj u) (Λ : SL2C) (a : Fin 4 → ℝ) (g : S4)
    (s : Fin (dC + 1) × Fin (dD + 1)) :
    (poincareOneParticleIso hm dj Λ a).symm
        (freeFieldAdjointPosKet hm u (poincareSchwartz Λ a g) s) =
      ∑ s', (repABMatrix dC dD Λ)ᴴ s' s • freeFieldAdjointPosKet hm u g s' := by
  refine poincareOneParticleIso_symm_ofSectorFun_sum hm Λ a false _ _ _ _ _ fun τ p ↦ ?_
  rw [sum_wigner_conj_factor _ _ (fun s' σ ↦ boostedU hm u (massShellBoostMap hm Λ⁻¹ p) s' σ)
    (spacetimeNegWavePairing m g (massShellBoostMap hm Λ⁻¹ p)),
    spacetimeNegWavePairing_poincare hm Λ a g p]
  simp only [Matrix.conjTranspose_apply, star_star]
  rw [← poincare_boostedU_ket_eq hm hu Λ p s τ]; ring

private theorem poincare_freeFieldAdjointNegKet {dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {u : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dC dD dj u) (Λ : SL2C) (a : Fin 4 → ℝ) (g : S4)
    (s : Fin (dC + 1) × Fin (dD + 1)) :
    (poincareOneParticleIso hm dj Λ a).symm
        (freeFieldAdjointNegKet hm u (poincareSchwartz Λ a g) s) =
      ∑ s', star ((repABMatrix dC dD Λ)ᴴ s' s) • freeFieldAdjointNegKet hm u g s' := by
  refine poincareOneParticleIso_symm_ofSectorFun_sum hm Λ a true _ _ _ _ _ fun τ p ↦ ?_
  rw [sum_wigner_factor _ _ (fun s' σ ↦ boostedV hm (conjRestIntertwinerOf u)
      (massShellBoostMap hm Λ⁻¹ p) s' σ) (star (spacetimePosWavePairing m g
      (massShellBoostMap hm Λ⁻¹ p))), spacetimePosWavePairing_poincare hm Λ a g p, star_mul',
    star_exp_I]
  simp only [Matrix.conjTranspose_apply, star_star]
  rw [← poincare_boostedV_ket_eq hm hu Λ p s τ]; ring

private theorem conj_field_linear {R : Type*} [Ring R] [Algebra ℂ R]
    {ι : Type*} [Fintype ι] (U : Rˣ) (s α β : ℂ) (A B : R) (M : ι → ℂ) (A' B' : ι → R)
    (hA : (↑U⁻¹ : R) * A * (U : R) = ∑ i, M i • A' i)
    (hB : (↑U⁻¹ : R) * B * (U : R) = ∑ i, M i • B' i) :
    (↑U⁻¹ : R) * (s • (α • A + β • B)) * (U : R) = ∑ i, M i • (s • (α • A' i + β • B' i)) := by
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hA, hB,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_add, smul_smul]; congr 1 <;> · congr 1; ring

/-- **Axiom 1 for `fockFreeField`**: Poincaré covariance of the smeared massive free field. -/
theorem fockFreeField_poincare {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dA dB dj u) (κ lam : ℂ)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (r : Fin (dA + 1) × Fin (dB + 1)) :
    (↑(poincareFockRep hm dj isBoson Λ a)⁻¹ : FockAlg (OneParticleSpace dj) isBoson) *
        fockFreeField hm isBoson u κ lam (poincareSchwartz Λ a f) r *
        (↑(poincareFockRep hm dj isBoson Λ a) : FockAlg (OneParticleSpace dj) isBoson) =
      ∑ r', repABMatrix dA dB Λ r r' • fockFreeField hm isBoson u κ lam f r' := by
  refine conj_field_linear (poincareFockRep hm dj isBoson Λ a)
    (((2 * Real.pi : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) κ lam _ _
    (fun r' ↦ repABMatrix dA dB Λ r r') _ _ ?_ ?_
  · rw [poincareFockRep, fockEquivUnit_conj_fockAnnihilate, innerBra_comp_poincareOneParticleIso,
      poincare_freeFieldPosKet hm hu Λ a f r, innerBra_sum, map_sum]
    exact Finset.sum_congr rfl fun r' _ ↦ by rw [innerBra_smul, star_star, map_smul]
  · rw [poincareFockRep, fockEquivUnit_inv_conj_fockCreate]
    change fockCreate isBoson ((poincareOneParticleIso hm dj Λ a).symm
      (freeFieldNegKet hm u (poincareSchwartz Λ a f) r)) = _
    rw [poincare_freeFieldNegKet hm hu Λ a f r, map_sum]
    exact Finset.sum_congr rfl fun r' _ ↦ by rw [map_smul]

/-- **Axiom 1 (adjoint form) for `fockFreeFieldAdjoint`**: Poincaré covariance of the adjoint
smeared massive free field. -/
theorem fockFreeFieldAdjoint_poincare {dC dD dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    {u : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dC dD dj u) (κ lam : ℂ)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (s : Fin (dC + 1) × Fin (dD + 1)) :
    (↑(poincareFockRep hm dj isBoson Λ a)⁻¹ : FockAlg (OneParticleSpace dj) isBoson) *
        fockFreeFieldAdjoint hm isBoson u κ lam (poincareSchwartz Λ a g) s *
        (↑(poincareFockRep hm dj isBoson Λ a) : FockAlg (OneParticleSpace dj) isBoson) =
      ∑ s', (repABMatrix dC dD Λ)ᴴ s' s • fockFreeFieldAdjoint hm isBoson u κ lam g s' := by
  refine conj_field_linear (poincareFockRep hm dj isBoson Λ a)
    (((2 * Real.pi : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) (star κ) (star lam) _ _
    (fun s' ↦ (repABMatrix dC dD Λ)ᴴ s' s) _ _ ?_ ?_
  · rw [poincareFockRep, fockEquivUnit_inv_conj_fockCreate]
    change fockCreate isBoson ((poincareOneParticleIso hm dj Λ a).symm
      (freeFieldAdjointPosKet hm u (poincareSchwartz Λ a g) s)) = _
    rw [poincare_freeFieldAdjointPosKet hm hu Λ a g s, map_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by rw [map_smul]
  · rw [poincareFockRep, fockEquivUnit_conj_fockAnnihilate, innerBra_comp_poincareOneParticleIso,
      poincare_freeFieldAdjointNegKet hm hu Λ a g s, innerBra_sum, map_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by rw [innerBra_smul, star_star, map_smul]

/-! ### 5. Exact Graded Commutator Formula and Pauli–Jordan Kernel -/

private theorem two_pi_norm_sq :
    (((2 * Real.pi : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [← Complex.ofReal_mul, ← Real.rpow_add hpos, show -(3 : ℝ) / 2 + -(3 : ℝ) / 2 = -((3 : ℕ) : ℝ)
    by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast, inv_pow]

private theorem inner_freeFieldPosKet_freeFieldAdjointPosKet
    {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) (f g : S4)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    innerBra (freeFieldPosKet hm uAB f a) (freeFieldAdjointPosKet hm uCD g b) =
      ∫ p : R3, (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
        spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p := by
  rw [innerBra_apply, freeFieldPosKet, freeFieldAdjointPosKet, inner_ofSectorFun_self]
  have hint (σ : Fin (dj + 1)) : Integrable (fun p : R3 ↦
      star (star (boostedU hm uAB p a σ * spacetimePosWavePairing m f p)) *
        (star (boostedU hm uCD p b σ) * spacetimeNegWavePairing m g p)) volume :=
    ((memLp_boostedU_mul_spacetimePosWavePairing hm uAB f a σ).integrable_mul
      (memLp_freeFieldAdjointPosKet hm uCD g b σ)).congr
      (Filter.Eventually.of_forall fun p ↦ by simp [mul_comm, mul_left_comm, mul_assoc])
  rw [← MeasureTheory.integral_finsetSum _ fun σ _ ↦ hint σ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [star_star, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

private theorem inner_freeFieldAdjointNegKet_freeFieldNegKet
    {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) (f g : S4)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    innerBra (freeFieldAdjointNegKet hm uCD g b) (freeFieldNegKet hm uAB f a) =
      ∫ p : R3, (boostedV hm (conjRestIntertwinerOf uAB) p *
        (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
        spacetimePosWavePairing m g p * spacetimeNegWavePairing m f p := by
  rw [innerBra_apply, freeFieldAdjointNegKet, freeFieldNegKet, inner_ofSectorFun_self]
  have hint (σ : Fin (dj + 1)) : Integrable (fun p : R3 ↦
      star (boostedV hm (conjRestIntertwinerOf uCD) p b σ * star (spacetimePosWavePairing m g p)) *
        (boostedV hm (conjRestIntertwinerOf uAB) p a σ * spacetimeNegWavePairing m f p)) volume :=
    (memLp_freeFieldAdjointNegKet hm uCD g b σ).star.integrable_mul
      (memLp_boostedV_mul_spacetimeNegWavePairing hm (conjRestIntertwinerOf uAB) f a σ)
  rw [← MeasureTheory.integral_finsetSum _ fun σ _ ↦ hint σ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [star_mul', star_star, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ ↦ by ring

/-- Exact CCR/CAR graded commutator of `fockFreeField` and `fockFreeFieldAdjoint`. -/
theorem gradedBracket_fockFreeField_fockFreeFieldAdjoint
    {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) (κAB lamAB : ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) (κCD lamCD : ℂ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    gradedBracket (fockSign isBoson)
        (fockFreeField hm isBoson uAB κAB lamAB f a)
        (fockFreeFieldAdjoint hm isBoson uCD κCD lamCD g b) =
      ((((2 * Real.pi : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) *
        (κAB * star κCD * (∫ p : EuclideanSpace ℝ (Fin 3),
            (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
              spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p) -
          fockSign isBoson * (lamAB * star lamCD) * (∫ p : EuclideanSpace ℝ (Fin 3),
            (boostedV hm (conjRestIntertwinerOf uAB) p *
              (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
              spacetimePosWavePairing m g p * spacetimeNegWavePairing m f p))) •
        (1 : FockAlg (OneParticleSpace dj) isBoson) := by
  simp only [fockFreeField, fockFreeFieldAdjoint, gradedBracket_smul_left,
    gradedBracket_smul_right, gradedBracket_add_left, gradedBracket_add_right,
    gradedBracket_fockAnnihilate_fockAnnihilate, gradedBracket_fockCreate_fockCreate,
    gradedBracket_fockAnnihilate_fockCreate, gradedBracket_fockCreate_fockAnnihilate,
    smul_zero, add_zero, zero_add]
  rw [inner_freeFieldPosKet_freeFieldAdjointPosKet hm uAB uCD f g a b,
    inner_freeFieldAdjointNegKet_freeFieldNegKet hm uAB uCD f g a b]
  simp only [smul_add, smul_smul]; rw [← add_smul]
  refine congrArg (· • (1 : FockAlg (OneParticleSpace dj) isBoson)) ?_
  rw [← two_pi_norm_sq]; ring

private lemma eval_aeval_neg_fin4'' (P : MvPolynomial (Fin 4) ℂ) (p : Fin 4 → ℝ) :
    MvPolynomial.eval (fun μ ↦ -(p μ : ℂ)) P = MvPolynomial.eval (fun μ ↦ (p μ : ℂ))
      (MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f μ hf => rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, map_neg,
      MvPolynomial.eval_X, MvPolynomial.eval_X]

private lemma eval_neg_spinSumPoly {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) (p : Fin 3 → ℝ) :
    MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) (spinSumPoly hm huAB huCD a b) =
      (-1 : ℂ) ^ (dA + dD) *
        MvPolynomial.eval (fun μ ↦ -(massShellVec m p μ : ℂ)) (spinSumPoly hm huAB huCD a b) := by
  rw [eval_aeval_neg_fin4'', spinSumPoly_parity hm huAB huCD a b, MvPolynomial.smul_eq_C_mul,
    map_mul, MvPolynomial.eval_C, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

private lemma inv_two_massShellEnergy_mul {m : ℝ} (hm : 0 < m) (p : R3) :
    (((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) * (2 * (massShellEnergy m p : ℂ)) = 1 := by
  rw [show (2 * (massShellEnergy m p : ℂ)) = ((2 * massShellEnergy m p : ℝ) : ℂ) by
    push_cast; rfl, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (mul_pos two_pos (massShellEnergy_pos hm p)).ne', Complex.ofReal_one]

/-- Exact Pauli–Jordan form of the graded commutator of `fockFreeField` and
`fockFreeFieldAdjoint` whenever `uAB` and `uCD` are rest-frame intertwiners. -/
theorem gradedBracket_fockFreeField_fockFreeFieldAdjoint_eq_pauliJordan
    {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (κAB lamAB κCD lamCD : ℂ) (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    gradedBracket (fockSign isBoson)
        (fockFreeField hm isBoson uAB κAB lamAB f a)
        (fockFreeFieldAdjoint hm isBoson uCD κCD lamCD g b) =
      ((((2 * Real.pi : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) *
        (κAB * star κCD *
            pauliJordanPos m (schwartzEvalAdjDiffOp (spinSumPoly hm huAB huCD a b) f) g -
          fockSign isBoson * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD) *
            pauliJordanNeg m (schwartzEvalAdjDiffOp (spinSumPoly hm huAB huCD a b) f) g)) •
        (1 : FockAlg (OneParticleSpace dj) isBoson) := by
  rw [gradedBracket_fockFreeField_fockFreeFieldAdjoint]
  let P := spinSumPoly hm huAB huCD a b
  have hUV (p : R3) :
      (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b = (((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
        MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) P ∧
      (boostedV hm (conjRestIntertwinerOf uAB) p *
          (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b =
        (((2 * massShellEnergy m p : ℝ)⁻¹ : ℝ) : ℂ) *
          MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) P := by
    have hs1 := congrFun₂ (spinSum_def hm uAB uCD p) a b
    have hs2 := congrFun₂ (spinSum_eq_boostedV hm uAB uCD p) a b
    have hev := congrFun₂ (spinSumPoly_eval_massShellVec hm huAB huCD p) a b
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hs1 hs2 hev
    refine ⟨?_, ?_⟩
    · rw [← one_mul ((boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b),
        ← inv_two_massShellEnergy_mul hm p, mul_assoc, ← hs1, ← hev]
    · rw [← one_mul ((boostedV hm (conjRestIntertwinerOf uAB) p *
          (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b),
        ← inv_two_massShellEnergy_mul hm p, mul_assoc, ← hs2, ← hev]
  have hI1 : (∫ p : R3, (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
        spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p) =
      pauliJordanPos m (schwartzEvalAdjDiffOp P f) g := by
    rw [pauliJordanPos_apply]; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [(hUV p).1, spacetimePosWavePairing_schwartzEvalAdjDiffOp]; ring
  have hI2 : (∫ p : R3, (boostedV hm (conjRestIntertwinerOf uAB) p *
          (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
        spacetimePosWavePairing m g p * spacetimeNegWavePairing m f p) =
      (-1 : ℂ) ^ (dA + dD) * pauliJordanNeg m (schwartzEvalAdjDiffOp P f) g := by
    rw [pauliJordanNeg_apply, pauliJordanPos_apply, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [(hUV p).2, eval_neg_spinSumPoly hm huAB huCD a b p,
      spacetimeNegWavePairing_schwartzEvalAdjDiffOp]; ring
  have hsub := (congrArg₂ (· - ·) (congrArg (κAB * star κCD * ·) hI1)
    (congrArg (fockSign isBoson * (lamAB * star lamCD) * ·) hI2)).trans (by ring :
      κAB * star κCD * pauliJordanPos m (schwartzEvalAdjDiffOp P f) g -
        fockSign isBoson * (lamAB * star lamCD) *
          ((-1 : ℂ) ^ (dA + dD) * pauliJordanNeg m (schwartzEvalAdjDiffOp P f) g) =
      κAB * star κCD * pauliJordanPos m (schwartzEvalAdjDiffOp P f) g -
        fockSign isBoson * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD) *
          pauliJordanNeg m (schwartzEvalAdjDiffOp P f) g)
  dsimp only [P] at hsub
  exact congrArg (· • (1 : FockAlg (OneParticleSpace dj) isBoson))
    (congrArg ((((2 * Real.pi : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) * ·) hsub)

/-- **Axiom 2 (Microscopic causality) on `fockFreeField`**: if
`κAB * star κCD = fockSign isBoson * (-1)^(dA + dD) * (lamAB * star lamCD)` and `f, g` have
spacelike-separated supports, `[ψ^{AB}_a(f), ψ^{CD†}_b(g)]_∓ = 0`. -/
theorem gradedBracket_fockFreeField_fockFreeFieldAdjoint_eq_zero_of_spacelike
    {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    {κAB lamAB κCD lamCD : ℂ}
    (hcausal : κAB * star κCD = fockSign isBoson * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD))
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (hsep : ∀ x ∈ tsupport (f : EuclideanSpace ℝ (Fin 4) → ℂ),
      ∀ y ∈ tsupport (g : EuclideanSpace ℝ (Fin 4) → ℂ), IsSpacelike (x - y))
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    gradedBracket (fockSign isBoson)
        (fockFreeField hm isBoson uAB κAB lamAB f a)
        (fockFreeFieldAdjoint hm isBoson uCD κCD lamCD g b) = 0 := by
  rw [gradedBracket_fockFreeField_fockFreeFieldAdjoint_eq_pauliJordan hm isBoson huAB huCD,
    ← hcausal]
  have hpj := pauliJordan_eq_zero_of_spacelike hm
    (schwartzEvalAdjDiffOp (spinSumPoly hm huAB huCD a b) f) g fun x hx y hy ↦
      hsep x (tsupport_schwartzEvalAdjDiffOp_subset (spinSumPoly hm huAB huCD a b) f hx) y hy
  rw [pauliJordan_apply] at hpj
  rw [show κAB * star κCD * pauliJordanPos m _ g - κAB * star κCD * pauliJordanNeg m _ g = 0 by
    rw [← mul_sub, hpj, mul_zero], mul_zero, zero_smul]

/-! ### 6. Distributional Field Equations on `fockFreeField` -/

/-- Distributional matrix differential operator
`(P(-i∂) Ψ)(f)_a = ∑ b, Ψ (P_{ab}(-i∂)^* f) b`. -/
def distEvalMatrixDiffOp {ι κ A : Type*} [Fintype κ] [AddCommMonoid A]
    (P : Matrix ι κ (MvPolynomial (Fin 4) ℂ)) (Ψ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) → κ → A)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (a : ι) : A :=
  ∑ b : κ, Ψ (schwartzEvalAdjDiffOp (P a b) f) b

theorem distEvalMatrixDiffOp_apply {ι κ A : Type*} [Fintype κ] [AddCommMonoid A]
    (P : Matrix ι κ (MvPolynomial (Fin 4) ℂ)) (Ψ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) → κ → A)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (a : ι) :
    distEvalMatrixDiffOp P Ψ f a = ∑ b : κ, Ψ (schwartzEvalAdjDiffOp (P a b) f) b := by rfl

private lemma parity_phase_cancel' {dA dB dC dD dj : ℕ}
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj) :
    (-1 : ℂ) ^ (dA + dC) * (-1 : ℂ) ^ dD = (-1 : ℂ) ^ dB := by
  rcases isClebschGordanHalfInt_iff.mp hcgAB with ⟨_, _, _, r, _⟩
  rcases isClebschGordanHalfInt_iff.mp hcgCD with ⟨_, _, _, s, _⟩
  have h1 : (-1 : ℂ) ^ (dA + dC + dD + dB) = 1 := Even.neg_one_pow ⟨r + s - dj, by omega⟩
  have hsq : (-1 : ℂ) ^ dB * (-1 : ℂ) ^ dB = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ (dA + dC) * (-1 : ℂ) ^ dD
      = ((-1 : ℂ) ^ (dA + dC) * (-1 : ℂ) ^ dD * (-1 : ℂ) ^ dB) * (-1 : ℂ) ^ dB := by
        rw [mul_assoc, hsq, mul_one]
    _ = (-1 : ℂ) ^ (dA + dC + dD + dB) * (-1 : ℂ) ^ dB := by rw [← pow_add, ← pow_add]
    _ = (-1 : ℂ) ^ dB := by rw [h1, one_mul]

private lemma sum_freeFieldPosKet_eq {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ} (hiso : uCDᴴ * uCD = 1)
    (Q : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1))
      (MvPolynomial (Fin 4) ℂ))
    (hQ_eval : ∀ p : Fin 3 → ℝ,
      Q.map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) = twistedSpinSum hm uAB uCD p)
    (f : S4) (a : Fin (dA + 1) × Fin (dB + 1)) :
    ∑ b : Fin (dC + 1) × Fin (dD + 1),
        freeFieldPosKet hm uCD (schwartzEvalAdjDiffOp (Q a b) f) b =
      freeFieldPosKet hm uAB f a := by
  refine ofSectorFun_sum false _ _ _ fun σ p ↦ ?_
  simp_rw [spacetimePosWavePairing_schwartzEvalAdjDiffOp]
  have hmul : ∑ b, MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) (Q a b) *
      boostedU hm uCD p b σ = boostedU hm uAB p a σ := by
    have h1 := congrFun₂ (twistedSpinSum_mul_boostedU hm uAB hiso p) a σ
    rw [Matrix.mul_apply] at h1; refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans h1
    have hQab := congrFun₂ (hQ_eval p) a b; simp only [Matrix.map_apply] at hQab; rw [hQab]
  calc ∑ b, star (boostedU hm uCD p b σ * (MvPolynomial.eval (fun μ ↦
          (massShellVec m p μ : ℂ)) (Q a b) * spacetimePosWavePairing m f p))
      = star ((∑ b, MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) (Q a b) *
          boostedU hm uCD p b σ) * spacetimePosWavePairing m f p) := by
        simp only [star_sum, star_mul', Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = _ := by rw [hmul]

private lemma sum_freeFieldNegKet_eq {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ} (hiso : uCDᴴ * uCD = 1)
    (Q : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1))
      (MvPolynomial (Fin 4) ℂ))
    (hQ_eval : ∀ p : Fin 3 → ℝ,
      Q.map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) = twistedSpinSum hm uAB uCD p)
    (hQ_par : ∀ a b, MvPolynomial.aeval
        (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) (Q a b) =
      ((-1 : ℂ) ^ (dA + dC)) • Q a b) (f : S4) (a : Fin (dA + 1) × Fin (dB + 1)) :
    ∑ b : Fin (dC + 1) × Fin (dD + 1),
        freeFieldNegKet hm uCD (schwartzEvalAdjDiffOp (Q a b) f) b =
      (-1 : ℂ) ^ (dA + dC) • freeFieldNegKet hm uAB f a := by
  have hsum : ∑ b : Fin (dC + 1) × Fin (dD + 1),
        freeFieldNegKet hm uCD (schwartzEvalAdjDiffOp (Q a b) f) b =
      ofSectorFun true (fun σ (p : R3) ↦ (-1 : ℂ) ^ (dA + dC) *
        (boostedV hm (conjRestIntertwinerOf uAB) p a σ * spacetimeNegWavePairing m f p))
        (fun σ ↦ (memLp_boostedV_mul_spacetimeNegWavePairing hm
          (conjRestIntertwinerOf uAB) f a σ).const_mul _) := by
    refine ofSectorFun_sum true _ _ _ fun σ p ↦ ?_
    simp_rw [spacetimeNegWavePairing_schwartzEvalAdjDiffOp]
    have heval_neg (b) : MvPolynomial.eval (fun μ ↦ -(massShellVec m p μ : ℂ)) (Q a b) =
        (-1 : ℂ) ^ (dA + dC) * twistedSpinSum hm uAB uCD p a b := by
      rw [eval_aeval_neg_fin4'', hQ_par a b, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C]
      have hQab := congrFun₂ (hQ_eval p) a b; simp only [Matrix.map_apply] at hQab; rw [hQab]
    have hmul : ∑ b, twistedSpinSum hm uAB uCD p a b *
        boostedV hm (conjRestIntertwinerOf uCD) p b σ =
        boostedV hm (conjRestIntertwinerOf uAB) p a σ := by
      simpa [Matrix.mul_apply] using congrFun₂ (twistedSpinSum_mul_boostedV hm uAB hiso p) a σ
    calc ∑ b, boostedV hm (conjRestIntertwinerOf uCD) p b σ * (MvPolynomial.eval (fun μ ↦
            -(massShellVec m p μ : ℂ)) (Q a b) * spacetimeNegWavePairing m f p)
        = (-1 : ℂ) ^ (dA + dC) * (∑ b, twistedSpinSum hm uAB uCD p a b *
            boostedV hm (conjRestIntertwinerOf uCD) p b σ) * spacetimeNegWavePairing m f p := by
          simp_rw [heval_neg, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = _ := by rw [hmul]; ring
  rw [hsum]; exact ofSectorFun_smul true ((-1 : ℂ) ^ (dA + dC)) _ _ fun _ _ ↦ rfl

private lemma fockField_sum_combine {H A : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup A] [Module ℂ A] {ι : Type*} [Fintype ι]
    (bra : H → (H →ₗ[ℂ] ℂ)) (hbra_sum : ∀ k : ι → H, bra (∑ i, k i) = ∑ i, bra (k i))
    (ann : (H →ₗ[ℂ] ℂ) →ₗ[ℂ] A) (cr : H →ₗ[ℂ] A) (s κ lam₁ α : ℂ)
    (kP kN : ι → H) (p₀ n₀ : H) (hp : (∑ i, kP i) = p₀) (hn : (∑ i, kN i) = α • n₀) :
    (∑ i, s • (κ • ann (bra (kP i)) + lam₁ • cr (kN i))) =
      s • (κ • ann (bra p₀) + (lam₁ * α) • cr n₀) := by
  calc (∑ i, s • (κ • ann (bra (kP i)) + lam₁ • cr (kN i)))
      = s • (κ • ann (∑ i, bra (kP i)) + lam₁ • cr (∑ i, kN i)) := by
        rw [map_sum, map_sum, Finset.smul_sum, Finset.smul_sum,
          ← Finset.sum_add_distrib, Finset.smul_sum]
    _ = _ := by rw [← hbra_sum kP, hp, hn, map_smul, smul_smul]

private lemma fockFreeField_field_equation_of_eval_parity
    {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ} (hiso : uCDᴴ * uCD = 1)
    (Q : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1))
      (MvPolynomial (Fin 4) ℂ))
    (hQ_eval : ∀ p : Fin 3 → ℝ,
      Q.map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) = twistedSpinSum hm uAB uCD p)
    (hQ_par : ∀ a b, MvPolynomial.aeval
        (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) (Q a b) =
      ((-1 : ℂ) ^ (dA + dC)) • Q a b) (κ c : ℂ) (f : S4) :
    distEvalMatrixDiffOp Q (fockFreeField hm isBoson uCD κ ((-1 : ℂ) ^ dD * κ * c)) f =
      fockFreeField hm isBoson uAB κ ((-1 : ℂ) ^ dB * κ * c) f := by
  funext a; rw [distEvalMatrixDiffOp_apply]
  have hcomb := fockField_sum_combine (H := OneParticleSpace dj)
    innerBra (fun k ↦ innerBra_sum Finset.univ k) (fockAnnihilate isBoson) (fockCreate isBoson)
    (((2 * Real.pi : ℝ) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) κ ((-1 : ℂ) ^ dD * κ * c) ((-1 : ℂ) ^ (dA + dC))
    (fun b ↦ freeFieldPosKet hm uCD (schwartzEvalAdjDiffOp (Q a b) f) b)
    (fun b ↦ freeFieldNegKet hm uCD (schwartzEvalAdjDiffOp (Q a b) f) b)
    (freeFieldPosKet hm uAB f a) (freeFieldNegKet hm uAB f a)
    (sum_freeFieldPosKet_eq hm uAB hiso Q hQ_eval f a)
    (sum_freeFieldNegKet_eq hm uAB hiso Q hQ_eval hQ_par f a)
  rw [show (-1 : ℂ) ^ dD * κ * c * (-1 : ℂ) ^ (dA + dC) = (-1 : ℂ) ^ dB * κ * c by
    calc (-1 : ℂ) ^ dD * κ * c * (-1 : ℂ) ^ (dA + dC)
        = ((-1 : ℂ) ^ (dA + dC) * (-1 : ℂ) ^ dD) * κ * c := by ring
      _ = (-1 : ℂ) ^ dB * κ * c := by rw [parity_phase_cancel' hcgAB hcgCD]] at hcomb
  exact hcomb

/-- **General distributional massive free-field equation** on `fockFreeField`:
`Π^{AB, CD}(-i∂) ψ^{CD}(f) = ψ^{AB}(f)`. -/
theorem fockFreeField_field_equation_general
    {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsIsometricRestIntertwiner dC dD dj uCD)
    (κ c : ℂ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    distEvalMatrixDiffOp (twistedSpinSumPoly hm huAB huCD.1)
        (fockFreeField hm isBoson uCD κ ((-1 : ℂ) ^ dD * κ * c)) f =
      fockFreeField hm isBoson uAB κ ((-1 : ℂ) ^ dB * κ * c) f :=
  fockFreeField_field_equation_of_eval_parity hm isBoson hcgAB hcgCD uAB huCD.2
    (twistedSpinSumPoly hm huAB huCD.1) (twistedSpinSumPoly_eval_massShellVec hm huAB huCD.1)
    (twistedSpinSumPoly_parity hm huAB huCD.1) κ c f

/-- **Distributional massive free-field equation in ordinary spin-sum form**:
if `Ω_{DC} u^{DC} = η u^{CD}` with `‖η‖ = 1`, then
`ψ^{AB}(f) = (η / (2 m)) π^{AB, DC}(-i∂) Ω_{DC}ᴴ ψ^{CD}(f)`. -/
theorem fockFreeField_field_equation_via_spinSum
    {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    {uDC : Matrix (Fin (dD + 1) × Fin (dC + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsIsometricRestIntertwiner dC dD dj uCD)
    (huDC : IsIsometricRestIntertwiner dD dC dj uDC)
    {η : ℂ} (hη : ‖η‖ = 1) (hswap : swapIntertwiner dD dC * uDC = η • uCD)
    (κ c : ℂ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    fockFreeField hm isBoson uAB κ ((-1 : ℂ) ^ dB * κ * c) f =
      distEvalMatrixDiffOp (Matrix.of fun a b ↦ MvPolynomial.C (η / (2 * m : ℂ)) *
        ∑ k : Fin (dD + 1) × Fin (dC + 1),
          spinSumPoly hm huAB huDC.1 a k * MvPolynomial.C ((swapIntertwiner dD dC)ᴴ k b))
        (fockFreeField hm isBoson uCD κ ((-1 : ℂ) ^ dD * κ * c)) f := by
  let Q : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1))
      (MvPolynomial (Fin 4) ℂ) :=
    Matrix.of fun a b ↦ MvPolynomial.C (η / (2 * m : ℂ)) *
      ∑ k, spinSumPoly hm huAB huDC.1 a k * MvPolynomial.C ((swapIntertwiner dD dC)ᴴ k b)
  have hQ_eval (p : Fin 3 → ℝ) : Q.map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
      twistedSpinSum hm uAB uCD p := by
    rw [twistedSpinSum_eq_phase_mul_spinSum_mul_swap hm uAB hη hswap p,
      ← spinSumPoly_eval_massShellVec hm huAB huDC.1 p]
    ext a b; simp only [Q, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, map_mul, map_sum, MvPolynomial.eval_C]
  have hQ_par a b :
      MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) (Q a b) =
        ((-1 : ℂ) ^ (dA + dC)) • Q a b := by
    simp only [Q, Matrix.of_apply, map_mul, map_sum, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, spinSumPoly_parity hm huAB huDC.1, smul_mul_assoc,
      ← Finset.smul_sum, mul_smul_comm]
  exact (fockFreeField_field_equation_of_eval_parity hm isBoson hcgAB hcgCD uAB huCD.2
    Q hQ_eval hQ_par κ c f).symm

/-- **Distributional Klein–Gordon equation**: `(-∂² + m²) ψ^{AB}_a(f) = 0`. -/
theorem fockFreeField_kleinGordon {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m) (isBoson : Bool)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) (κ lam : ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (a : Fin (dA + 1) × Fin (dB + 1)) :
    fockFreeField hm isBoson u κ lam (schwartzEvalAdjDiffOp (kleinGordonPoly m) f) a = 0 := by
  have hpos : freeFieldPosKet hm u (schwartzEvalAdjDiffOp (kleinGordonPoly m) f) a = 0 :=
    ofSectorFun_eq_zero false _ _ fun _ p ↦ by
      simp [spacetimePosWavePairing_schwartzEvalAdjDiffOp, eval_kleinGordonPoly_massShellVec]
  have hneg : freeFieldNegKet hm u (schwartzEvalAdjDiffOp (kleinGordonPoly m) f) a = 0 :=
    ofSectorFun_eq_zero true _ _ fun _ p ↦ by
      simp [spacetimeNegWavePairing_schwartzEvalAdjDiffOp, eval_kleinGordonPoly_neg_massShellVec]
  rw [fockFreeField, hpos, hneg]
  have hb : innerBra (0 : OneParticleSpace dj) = 0 := by ext k; simp
  rw [hb, map_zero, map_zero, smul_zero, smul_zero, add_zero, smul_zero]

end Papers.arxiv_2304_11394
