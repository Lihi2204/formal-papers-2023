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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2304_11394.CausalityAnalysis
public import Papers.arxiv_2304_11394.GammaBasis
public import Papers.arxiv_2304_11394.GammaTensors
public import Papers.arxiv_2304_11394.SL2CRep
public import Papers.arxiv_2304_11394.Spacetime

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.SU2.Irreducible
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Massive Polarization Matrices, Spin Sums, and the Covariant Polynomial Theorem

This module formalizes the rest-frame and boosted polarization matrices `u(p)`, `v(p)` (Section 1),
the massive spin sum `π^{AB, CD}(p)` (Definition 3.1), its Lorentz covariance (Proposition 3.1),
its covariant four-momentum polynomial representation with parity `(-1)^{2A+2D}` (Theorem 3.1),
and the non-vanishing of the even mass-shell polynomial `massShellPolyEven m (spinSumPoly ... a b)`
for Zixuan Feng, *Spin Statistics and Field Equations for any Spin* (`arXiv:2304.11394v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsRestIntertwiner`, `IsIsometricRestIntertwiner`, `IsConjRestIntertwiner`: rest-frame `SU(2)`
  intertwining conditions for particle and antiparticle polarization matrices.
* `exists_isometricRestIntertwiner`: existence of an isometric rest-frame intertwiner whenever
  `IsClebschGordanHalfInt dA dB dj`.
* `su2SympJ`, `conjRestIntertwinerOf`: canonical antiparticle intertwiner satisfying
  `v(0) D^{(j)*}(W) = D^{AB}(W) v(0)` and preserving `u^{AB} u^{CD}ᴴ = v^{AB} v^{CD}ᴴ`.
* `boostedU`, `boostedV`, `boostedU_lorentzMatrix`, `boostedV_lorentzMatrix`: boosted polarization
  matrices and their Wigner little-group transformation laws.
* `spinSum`, `spinSum_eq_boost`, `spinSum_eq_boostedV`, `spinSum_lorentzMatrix`: Definition 3.1
  and Proposition 3.1 (Lorentz covariance of the spin sum).
* `covariantPolyMvPoly`, `spinSumPoly`, `spinSumPoly_eval_massShellVec`, `spinSumPoly_parity`,
  `spinSumPoly_coeff_eq_zero_of_not_admissible`, `exists_spinSum_mvPolynomial`: explicit
  four-momentum polynomial realization of the spin sum and Theorem 3.1.
* `pureBoost_neg_eq_or`, `pureBoost_mul_self_eq_or`,
  `exists_entry_massShellPolyEven_spinSumPoly_ne_zero`: pure-boost inversion/doubling up to
  central sign and non-vanishing of the even mass-shell polynomial for every isometric spin sum.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Section 1 (`L173–L191`): boosted polarization matrices `u(p)`, `v(p)` and rest-frame
    intertwining equations.
  * Section 3 (`L486–L585`): Definition 3.1 (spin sum), Proposition 3.1 (Lorentz transformation
    of the spin sum), and Theorem 3.1 (four-momentum polynomial representation with parity
    `(-1)^{2A+2D}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Complex TauCeti
open scoped Matrix ComplexConjugate Kronecker TensorProduct DirectSum

namespace Papers.arxiv_2304_11394

/-! ### 1. Rest-Frame and Boosted Polarization Matrices -/

/-- Rest-frame `SU(2)`-intertwining condition `D^{AB}(U) u = u D^{(j)}(U)` for a particle
polarization matrix `u(0)`. -/
@[expose] def IsRestIntertwiner (dA dB dj : ℕ)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) : Prop :=
  ∀ U : TauCeti.SU2,
    repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * u =
      u * repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U)

/-- Definitional unfolding of `IsRestIntertwiner`. -/
theorem isRestIntertwiner_def (dA dB dj : ℕ)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) :
    IsRestIntertwiner dA dB dj u =
      ∀ U : TauCeti.SU2,
        repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * u =
          u * repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U) := rfl

@[simp]
theorem isRestIntertwiner_iff {dA dB dj : ℕ}
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ} :
    IsRestIntertwiner dA dB dj u ↔
      ∀ U : TauCeti.SU2,
        repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * u =
          u * repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U) := Iff.rfl

/-- An isometric rest-frame intertwiner satisfies `D^{AB}(U) u = u D^{(j)}(U)` and `uᴴ u = 1`. -/
@[expose] def IsIsometricRestIntertwiner (dA dB dj : ℕ)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) : Prop :=
  IsRestIntertwiner dA dB dj u ∧ uᴴ * u = 1

/-- Definitional unfolding of `IsIsometricRestIntertwiner`. -/
theorem isIsometricRestIntertwiner_def (dA dB dj : ℕ)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) :
    IsIsometricRestIntertwiner dA dB dj u =
      (IsRestIntertwiner dA dB dj u ∧ uᴴ * u = 1) := rfl

@[simp]
theorem isIsometricRestIntertwiner_iff {dA dB dj : ℕ}
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ} :
    IsIsometricRestIntertwiner dA dB dj u ↔
      IsRestIntertwiner dA dB dj u ∧ uᴴ * u = 1 := Iff.rfl

/-- Conjugate rest-frame `SU(2)`-intertwining condition `D^{AB}(U) v = v D^{(j)*}(U)` for an
antiparticle polarization matrix `v(0)`. -/
@[expose] def IsConjRestIntertwiner (dA dB dj : ℕ)
    (v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) : Prop :=
  ∀ U : TauCeti.SU2,
    repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * v =
      v * (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U)).map (starRingEnd ℂ)

/-- Definitional unfolding of `IsConjRestIntertwiner`. -/
theorem isConjRestIntertwiner_def (dA dB dj : ℕ)
    (v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) :
    IsConjRestIntertwiner dA dB dj v =
      ∀ U : TauCeti.SU2,
        repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * v =
          v * (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U)).map (starRingEnd ℂ) := rfl

@[simp]
theorem isConjRestIntertwiner_iff {dA dB dj : ℕ}
    {v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ} :
    IsConjRestIntertwiner dA dB dj v ↔
      ∀ U : TauCeti.SU2,
        repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * v =
          v * (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U)).map (starRingEnd ℂ) := Iff.rfl

private theorem repSpinMatrix_toSL_mul_conjTranspose (d : ℕ) (U : TauCeti.SU2) :
    repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U) *
        (repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U))ᴴ = 1 := by
  have hU : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)
  have h1 : Matrix.specialUnitaryGroup.toSL U *
      conjTransposeSL (Matrix.specialUnitaryGroup.toSL U) = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
      coe_conjTransposeSL, Matrix.specialUnitaryGroup.coe_toSL]
    exact hU
  rw [← repSpinMatrix_conjTransposeSL, ← map_mul, h1, map_one]

private theorem toMatrix_repSpin_toSL (d : ℕ) (U : TauCeti.SU2) :
    LinearMap.toMatrix (unitaryWeightBasis d) (unitaryWeightBasis d)
        (TauCeti.SU2.symPower d U) =
      repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U) := by
  have hact : TauCeti.SU2.symPower d U = repSpin d (Matrix.specialUnitaryGroup.toSL U) :=
    (congrArg (fun r : Representation ℂ TauCeti.SU2 _ ↦ r U) (repSpin_comp_toSL d)).symm
  ext i j
  rw [hact, LinearMap.toMatrix_apply, unitaryWeightBasis_repr_eq_symPowerHermForm,
    repSpinMatrix_apply]

private theorem toMatrix_tprod_symPower (dA dB : ℕ) (U : TauCeti.SU2) :
    LinearMap.toMatrix
        ((unitaryWeightBasis dA).tensorProduct (unitaryWeightBasis dB))
        ((unitaryWeightBasis dA).tensorProduct (unitaryWeightBasis dB))
        (((TauCeti.SU2.symPower dA).tprod (TauCeti.SU2.symPower dB)) U) =
      repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) := by
  have hact (d : ℕ) : TauCeti.SU2.symPower d U = repSpin d (Matrix.specialUnitaryGroup.toSL U) :=
    (congrArg (fun r : Representation ℂ TauCeti.SU2 _ ↦ r U) (repSpin_comp_toSL d)).symm
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply', Representation.tprod_apply,
    TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply]
  simp only [hact, unitaryWeightBasis_repr_eq_symPowerHermForm, repABMatrix_apply,
    conjTransposeInvSL_toSL, Matrix.kroneckerMap_apply, repSpinMatrix_apply, smul_eq_mul, mul_comm]

/-- Existence of an isometric rest-frame `SU(2)`-intertwiner whenever `(dA, dB, dj)` satisfies
the Clebsch–Gordan condition `|A - B| ≤ j ≤ A + B` with matching parity. -/
theorem exists_isometricRestIntertwiner {dA dB dj : ℕ}
    (hcg : IsClebschGordanHalfInt dA dB dj) :
    ∃ u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ,
      IsIsometricRestIntertwiner dA dB dj u := by
  rcases TauCeti.SU2.isClebschGordanTriple_iff_exists_sub.mp hcg with ⟨k, hk_le, rfl⟩
  set d := dA + dB - 2 * k
  let kFin : Fin (min dA dB + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
  let e := (TauCeti.SU2.nonempty_clebschGordanEquiv dA dB).some
  let φ : Sym[ℂ]^d(Fin 2 → ℂ) →ₗ[ℂ] Sym[ℂ]^dA(Fin 2 → ℂ) ⊗[ℂ] Sym[ℂ]^dB(Fin 2 → ℂ) :=
    e.symm.toLinearEquiv.toLinearMap ∘ₗ
      DirectSum.lof ℂ (Fin (min dA dB + 1))
        (fun i ↦ Sym[ℂ]^(dA + dB - 2 * i.val)(Fin 2 → ℂ)) kFin
  have hφ_inj : Function.Injective φ :=
    e.symm.injective.comp (DirectSum.of_injective _)
  have hφ_inter (U : TauCeti.SU2) :
      ((TauCeti.SU2.symPower dA).tprod (TauCeti.SU2.symPower dB)) U ∘ₗ φ =
        φ ∘ₗ TauCeti.SU2.symPower d U := by
    refine LinearMap.ext fun v ↦ ?_
    have he := LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' U)
      (DirectSum.lof ℂ (Fin (min dA dB + 1))
        (fun i ↦ Sym[ℂ]^(dA + dB - 2 * i.val)(Fin 2 → ℂ)) kFin v)
    simp only [φ, LinearMap.comp_apply, Representation.directSum_apply,
      DirectSum.lof_eq_of, DirectSum.lmap_of] at he ⊢
    exact he.symm
  let bAB := (unitaryWeightBasis dA).tensorProduct (unitaryWeightBasis dB)
  let bd := unitaryWeightBasis d
  let u₀ : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (d + 1)) ℂ := LinearMap.toMatrix bd bAB φ
  have hu₀_inter : IsRestIntertwiner dA dB d u₀ := by
    intro U
    rw [← toMatrix_tprod_symPower dA dB U, ← toMatrix_repSpin_toSL d U]
    change LinearMap.toMatrix bAB bAB _ * LinearMap.toMatrix bd bAB φ =
      LinearMap.toMatrix bd bAB φ * LinearMap.toMatrix bd bd _
    rw [← LinearMap.toMatrix_comp bd bAB bAB, ← LinearMap.toMatrix_comp bd bd bAB, hφ_inter U]
  have hcomm (U : TauCeti.SU2) :
      repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U) * (u₀ᴴ * u₀) =
        (u₀ᴴ * u₀) * repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U) := by
    have hconj := congrArg Matrix.conjTranspose (hu₀_inter U)
    simp only [Matrix.conjTranspose_mul] at hconj
    have h1 : (repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U))ᴴ * (u₀ᴴ * u₀) *
        repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U) = u₀ᴴ * u₀ := by
      calc (repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U))ᴴ * (u₀ᴴ * u₀) *
              repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U)
          = ((repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U))ᴴ * u₀ᴴ) *
              (u₀ * repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U)) := by
            simp only [Matrix.mul_assoc]
        _ = (u₀ᴴ * (repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U))ᴴ) *
              (repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * u₀) := by
            rw [← hconj, ← hu₀_inter U]
        _ = u₀ᴴ * ((repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U))ᴴ *
              repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U)) * u₀ := by
            simp only [Matrix.mul_assoc]
        _ = u₀ᴴ * u₀ := by rw [repABMatrix_toSL_unitary dA dB U, Matrix.mul_one]
    calc repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U) * (u₀ᴴ * u₀)
        = repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U) *
            ((repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U))ᴴ * (u₀ᴴ * u₀) *
              repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U)) := by rw [h1]
      _ = (repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U) *
            (repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U))ᴴ) *
            ((u₀ᴴ * u₀) * repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U)) := by
          simp only [Matrix.mul_assoc]
      _ = (u₀ᴴ * u₀) * repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U) := by
          rw [repSpinMatrix_toSL_mul_conjTranspose d U, Matrix.one_mul]
  let f : Sym[ℂ]^d(Fin 2 → ℂ) →ₗ[ℂ] Sym[ℂ]^d(Fin 2 → ℂ) :=
    (LinearMap.toMatrix bd bd).symm (u₀ᴴ * u₀)
  have hf_inter : ∀ (U : TauCeti.SU2) (v : Sym[ℂ]^d(Fin 2 → ℂ)),
      f (TauCeti.SU2.symPower d U v) = TauCeti.SU2.symPower d U (f v) := by
    intro U
    have hcomp : f ∘ₗ TauCeti.SU2.symPower d U = TauCeti.SU2.symPower d U ∘ₗ f := by
      apply (LinearMap.toMatrix bd bd).injective
      rw [LinearMap.toMatrix_comp bd bd bd, LinearMap.toMatrix_comp bd bd bd,
        toMatrix_repSpin_toSL d U, LinearEquiv.apply_symm_apply]
      exact (hcomm U).symm
    exact fun v ↦ LinearMap.congr_fun hcomp v
  let ψ : Representation.IntertwiningMap (TauCeti.SU2.symPower d) (TauCeti.SU2.symPower d) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ f hf_inter
  have : IsSimpleModule (MonoidAlgebra ℂ TauCeti.SU2) (TauCeti.SU2.symPower d).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp
      (TauCeti.SU2.isIrreducible_symPower d)
  have hfin1 : Module.finrank ℂ
      (Representation.IntertwiningMap (TauCeti.SU2.symPower d) (TauCeti.SU2.symPower d)) = 1 := by
    rw [(Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq]
    exact (LinearEquiv.refl (MonoidAlgebra ℂ TauCeti.SU2)
      (TauCeti.SU2.symPower d).asModule).finrank_linearMap_eq_one
  have hid_ne : Representation.IntertwiningMap.id (TauCeti.SU2.symPower d) ≠ 0 := fun h0 ↦
    bd.ne_zero 0 (by simpa using congrArg (fun L ↦ L.toLinearMap (bd 0)) h0)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ψ = c • Representation.IntertwiningMap.id (TauCeti.SU2.symPower d) := by
    have hspan_top :
        Submodule.span ℂ {Representation.IntertwiningMap.id (TauCeti.SU2.symPower d)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hid_ne, hfin1])
    have hmem : ψ ∈
        Submodule.span ℂ {Representation.IntertwiningMap.id (TauCeti.SU2.symPower d)} := by
      rw [hspan_top]; trivial
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  have hf_eq : f = c • LinearMap.id := by
    refine LinearMap.ext fun v ↦ ?_
    have hs := congrArg (fun L ↦ L.toLinearMap v) hc
    simpa [ψ] using hs
  have hgram : u₀ᴴ * u₀ = c • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) := by
    have hmat := congrArg (LinearMap.toMatrix bd bd) hf_eq
    rw [LinearEquiv.apply_symm_apply, map_smul, LinearMap.toMatrix_id] at hmat
    exact hmat
  have hc_sum : c = ∑ p : Fin (dA + 1) × Fin (dB + 1), ((‖u₀ p 0‖ ^ 2 : ℝ) : ℂ) := by
    have h00 := congrFun₂ hgram 0 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.mul_apply,
      Matrix.conjTranspose_apply] at h00
    rw [← h00]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc_re : c.re = ∑ p : Fin (dA + 1) × Fin (dB + 1), ‖u₀ p 0‖ ^ 2 := by
    rw [hc_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Complex.ofReal_re _
  have hc_ofReal : (c.re : ℂ) = c := by
    rw [hc_re, hc_sum, Complex.ofReal_sum]
  have hcol_ne : ∃ p₀ : Fin (dA + 1) × Fin (dB + 1), u₀ p₀ 0 ≠ 0 := by
    by_contra h
    push Not at h
    have hφ0 : φ (bd 0) = 0 := by
      apply bAB.repr.injective
      ext p
      simpa [u₀, LinearMap.toMatrix_apply] using h p
    have hbd0 : bd 0 = 0 := hφ_inj (hφ0.trans (map_zero _).symm)
    exact bd.ne_zero 0 hbd0
  obtain ⟨p₀, hp₀⟩ := hcol_ne
  have hc_pos : 0 < c.re := by
    rw [hc_re]
    exact Finset.sum_pos' (fun p _ ↦ sq_nonneg _) ⟨p₀, Finset.mem_univ p₀,
      sq_pos_of_pos (norm_pos_iff.mpr hp₀)⟩
  let α : ℝ := (Real.sqrt c.re)⁻¹
  refine ⟨(α : ℂ) • u₀, ?_, ?_⟩
  · intro U
    rw [Matrix.mul_smul, Matrix.smul_mul, hu₀_inter U]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hgram, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← hc_ofReal]
    have hprod : (α : ℂ) * (α : ℂ) * (c.re : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hreal : α * α * c.re = 1 := by
        dsimp only [α]
        rw [← _root_.mul_inv, Real.mul_self_sqrt hc_pos.le, inv_mul_cancel₀ hc_pos.ne']
      rw [hreal, Complex.ofReal_one]
    rw [hprod, one_smul]

/-- The symplectic element `J = [[0, 1], [-1, 0]] ∈ SU(2)` implementing self-duality of `SU(2)`. -/
def su2SympJ : TauCeti.SU2 :=
  ⟨!![0, 1; -1, 0], Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]),
      by simp [Matrix.det_fin_two]⟩⟩

private def entryConjSL (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨(A : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ), by
    simpa [Matrix.det_fin_two, map_sub, map_mul] using
      congrArg (starRingEnd ℂ) ((Matrix.det_fin_two A.1).symm.trans A.2)⟩

private lemma su2SympJ_conj_toSL (U : TauCeti.SU2) :
    Matrix.specialUnitaryGroup.toSL su2SympJ * Matrix.specialUnitaryGroup.toSL U *
        (Matrix.specialUnitaryGroup.toSL su2SympJ)⁻¹ =
      entryConjSL (Matrix.specialUnitaryGroup.toSL U) := by
  have hUinv : (((Matrix.specialUnitaryGroup.toSL U)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    have hmul : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)
    have hSL : conjTransposeSL (Matrix.specialUnitaryGroup.toSL U) *
        Matrix.specialUnitaryGroup.toSL U = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
        coe_conjTransposeSL, Matrix.specialUnitaryGroup.coe_toSL]
      exact hmul
    have hinv_eq : (Matrix.specialUnitaryGroup.toSL U)⁻¹ =
        conjTransposeSL (Matrix.specialUnitaryGroup.toSL U) :=
      (eq_inv_of_mul_eq_one_left hSL).symm
    rw [hinv_eq, coe_conjTransposeSL, Matrix.specialUnitaryGroup.coe_toSL]
  have hJinv : (((Matrix.specialUnitaryGroup.toSL su2SympJ)⁻¹ :
      Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [su2SympJ, Matrix.specialUnitaryGroup.coe_toSL]
  have hUinv_entry := hUinv
  rw [Matrix.SpecialLinearGroup.coe_inv] at hUinv_entry
  have h00 : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.trace_fin_two] using
      congrFun₂ hUinv_entry 0 0
  have h01 : -(U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = star ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using congrFun₂ hUinv_entry 0 1
  have h10 : -(U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using congrFun₂ hUinv_entry 1 0
  have h11 : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = star ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.trace_fin_two] using
      congrFun₂ hUinv_entry 1 1
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hJinv]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [su2SympJ, entryConjSL, Matrix.specialUnitaryGroup.coe_toSL, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h00
  · simpa [su2SympJ, entryConjSL, Matrix.specialUnitaryGroup.coe_toSL, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h10
  · simpa [su2SympJ, entryConjSL, Matrix.specialUnitaryGroup.coe_toSL, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h01
  · simpa [su2SympJ, entryConjSL, Matrix.specialUnitaryGroup.coe_toSL, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h11

private lemma repSpinMatrix_entry_formula (d : ℕ) (B : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (i j : Fin (d + 1)) :
    repSpinMatrix d B i j =
      ((Real.sqrt (Nat.choose d j.val : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ))⁻¹ *
        (TauCeti.SU2.weightBasis d).repr
          (repSpin d B (TauCeti.SU2.weightBasis d j.rev)) i.rev := by
  rw [repSpinMatrix_apply, unitaryWeightBasis_apply, unitaryWeightBasis_apply,
    symPowerHermForm_smul_left, map_smul, symPowerHermForm_smul_right]
  have hsum : symPowerHermForm d (TauCeti.SU2.weightBasis d i.rev)
        (repSpin d B (TauCeti.SU2.weightBasis d j.rev)) =
      ((TauCeti.SU2.weightBasis d).repr (repSpin d B (TauCeti.SU2.weightBasis d j.rev)) i.rev) *
        ((Nat.choose d i.rev.val : ℝ)⁻¹ : ℂ) := by
    conv_lhs => arg 3; rw [← (TauCeti.SU2.weightBasis d).sum_repr
      (repSpin d B (TauCeti.SU2.weightBasis d j.rev))]
    rw [symPowerHermForm_sum_right]
    simp only [symPowerHermForm_smul_right, symPowerHermForm_weightBasis]
    rw [Finset.sum_eq_single i.rev (fun a _ ha ↦ by simp [ha.symm])
      (fun hm ↦ absurd (Finset.mem_univ i.rev) hm)]
    simp
  have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
  have hch : Nat.choose d i.rev.val = Nat.choose d i.val := by
    have := Fin.val_rev i; rw [show i.rev.val = d - i.val by omega, Nat.choose_symm hi]
  have hpos : (0 : ℝ) < Nat.choose d i.val := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hsq : Real.sqrt (Nat.choose d i.val : ℝ) * (Nat.choose d i.rev.val : ℝ)⁻¹ =
      (Real.sqrt (Nat.choose d i.val : ℝ))⁻¹ := by
    have hne : Real.sqrt (Nat.choose d i.val : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [hch]
    field_simp [hne]
    exact Real.sq_sqrt hpos.le
  have hsqC : ((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ) *
      ((Nat.choose d i.rev.val : ℝ)⁻¹ : ℂ) =
      (((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hsq, Complex.ofReal_inv]
  rw [hsum, Complex.star_def, Complex.conj_ofReal]
  calc ((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt (Nat.choose d j.val : ℝ) : ℝ) : ℂ) *
          ((TauCeti.SU2.weightBasis d).repr
              (repSpin d B (TauCeti.SU2.weightBasis d j.rev)) i.rev *
            ((Nat.choose d i.rev.val : ℝ)⁻¹ : ℂ)))
      = ((Real.sqrt (Nat.choose d j.val : ℝ) : ℝ) : ℂ) *
          (((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ) *
            ((Nat.choose d i.rev.val : ℝ)⁻¹ : ℂ)) *
          (TauCeti.SU2.weightBasis d).repr
            (repSpin d B (TauCeti.SU2.weightBasis d j.rev)) i.rev := by ring
    _ = _ := by rw [hsqC]

private theorem repSpinMatrix_entryConjSL (d : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (i j : Fin (d + 1)) :
    repSpinMatrix d (entryConjSL A) i j = star (repSpinMatrix d A i j) := by
  have hrepr_conj (B : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a b : Fin (d + 1)) :
      (TauCeti.SU2.weightBasis d).repr (repSpin d (entryConjSL B) (TauCeti.SU2.weightBasis d b)) a =
        star ((TauCeti.SU2.weightBasis d).repr (repSpin d B (TauCeti.SU2.weightBasis d b)) a) := by
    obtain ⟨fb, hfb⟩ := TauCeti.SU2.exists_weightBasis_eq_tprod d b
    have hact (C : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        repSpin d C (TauCeti.SU2.weightBasis d b) = ∑ τ : Fin d → Fin 2,
          (∏ k : Fin d, (C : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k)) •
            ⨂ₛ[ℂ] k, Pi.basisFun ℂ (Fin 2) (τ k) := by
      rw [hfb, repSpin_apply, TauCeti.symPowerRep, Representation.symmetricPower_apply_tprod]
      have hvec (k : Fin d) : TauCeti.stdRep ℂ 2 (Matrix.SpecialLinearGroup.toGL C)
            (Pi.basisFun ℂ (Fin 2) (fb k)) = ∑ i2 : Fin 2,
              (C : Matrix (Fin 2) (Fin 2) ℂ) i2 (fb k) • Pi.basisFun ℂ (Fin 2) i2 := by
        rw [TauCeti.stdRep_apply_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
        ext p; fin_cases p <;> simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
      simp_rw [hvec]; rw [MultilinearMap.map_sum_finset]; simp only [Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun τ _ ↦ MultilinearMap.map_smul_univ (SymmetricPower.tprod ℂ)
        (fun k ↦ (C : Matrix (Fin 2) (Fin 2) ℂ) (τ k) (fb k)) _
    have hbasis_real (τ : Fin d → Fin 2) :
        ((TauCeti.SU2.weightBasis d).repr (⨂ₛ[ℂ] k, Pi.basisFun ℂ (Fin 2) (τ k)) a : ℂ) =
          if TauCeti.symFinTwoEquiv d (Sym.ofFn τ) = a then 1 else 0 := by
      have h1 : (⨂ₛ[ℂ] k, Pi.basisFun ℂ (Fin 2) (τ k)) =
          TauCeti.SU2.weightBasis d (TauCeti.symFinTwoEquiv d (Sym.ofFn τ)) := by
        rw [TauCeti.SU2.weightBasis_apply, Module.Basis.symmetricPower_apply,
          Equiv.symm_apply_apply, SymmetricPower.tprodOfSym_ofFn]
      rw [h1, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [hact, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      hbasis_real, star_sum, star_mul']
    refine Finset.sum_congr rfl fun τ _ ↦ congrArg₂ (· * ·) ?_ (by split_ifs <;> simp)
    rw [star_prod]; exact Finset.prod_congr rfl fun k _ ↦ by simp [entryConjSL]
  rw [repSpinMatrix_entry_formula d (entryConjSL A), repSpinMatrix_entry_formula d A,
    hrepr_conj, star_mul', star_mul']
  simp only [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]

/-- Conjugating `repSpinMatrix dj (toSL U)` by `repSpinMatrix dj (toSL su2SympJ)` yields the
entrywise complex conjugate `(repSpinMatrix dj (toSL U)).map (starRingEnd ℂ)`. -/
theorem repSpinMatrix_su2SympJ_conj_toSL (dj : ℕ) (U : TauCeti.SU2) :
    repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ) *
        repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U) *
        (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ =
      (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U)).map (starRingEnd ℂ) := by
  have hJinv : (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ =
      repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ)⁻¹ := by
    have hmul : conjTransposeSL (Matrix.specialUnitaryGroup.toSL su2SympJ) *
        Matrix.specialUnitaryGroup.toSL su2SympJ = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
        coe_conjTransposeSL, Matrix.specialUnitaryGroup.coe_toSL]
      exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup su2SympJ.2)
    rw [← repSpinMatrix_conjTransposeSL, eq_inv_of_mul_eq_one_left hmul]
  rw [hJinv, ← map_mul, ← map_mul, su2SympJ_conj_toSL U]
  ext i j
  simpa [Matrix.map_apply] using
    repSpinMatrix_entryConjSL dj (Matrix.specialUnitaryGroup.toSL U) i j

/-- Canonical antiparticle rest-frame intertwiner `v(0) = u(0) D^{(j)}(J)ᴴ` associated with a
particle rest-frame intertwiner `u(0)`. -/
def conjRestIntertwinerOf {dA dB dj : ℕ}
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) :
    Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ :=
  u * (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ

/-- Definitional unfolding of `conjRestIntertwinerOf`. -/
theorem conjRestIntertwinerOf_def {dA dB dj : ℕ}
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) :
    conjRestIntertwinerOf u =
      u * (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ := by rfl

/-- `conjRestIntertwinerOf u` satisfies the antiparticle conjugate intertwining relation. -/
theorem isConjRestIntertwiner_conjRestIntertwinerOf {dA dB dj : ℕ}
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dA dB dj u) :
    IsConjRestIntertwiner dA dB dj (conjRestIntertwinerOf u) := by
  intro U
  rw [conjRestIntertwinerOf_def, ← Matrix.mul_assoc, hu U, ← repSpinMatrix_su2SympJ_conj_toSL dj U]
  calc u * repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U) *
          (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ
      = u * ((repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ *
            repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ)) *
          repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U) *
          (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ := by
        rw [repSpinMatrix_toSL_unitary dj su2SympJ, Matrix.mul_one]
    _ = u * (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ *
          (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ) *
            repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U) *
            (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ) := by
        simp only [Matrix.mul_assoc]

/-- `conjRestIntertwinerOf` preserves the isometry condition `uᴴ u = 1`. -/
theorem conjRestIntertwinerOf_isometric {dA dB dj : ℕ}
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ} (hiso : uᴴ * u = 1) :
    (conjRestIntertwinerOf u)ᴴ * conjRestIntertwinerOf u = 1 := by
  rw [conjRestIntertwinerOf_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ) * uᴴ *
          (u * (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ)
      = repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ) * (uᴴ * u) *
          (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hiso, Matrix.mul_one, repSpinMatrix_toSL_mul_conjTranspose dj su2SympJ]

/-- The rest-frame antiparticle product `v^{AB}(0) v^{CD}(0)ᴴ` equals `u^{AB}(0) u^{CD}(0)ᴴ`. -/
theorem conjRestIntertwinerOf_mul_conjTranspose {dA dB dC dD dj : ℕ}
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) :
    conjRestIntertwinerOf uAB * (conjRestIntertwinerOf uCD)ᴴ = uAB * uCDᴴ := by
  rw [conjRestIntertwinerOf_def, conjRestIntertwinerOf_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  calc uAB * (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ *
          (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ) * uCDᴴ)
      = uAB * ((repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ))ᴴ *
          repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL su2SympJ)) * uCDᴴ := by
        simp only [Matrix.mul_assoc]
    _ = uAB * uCDᴴ := by rw [repSpinMatrix_toSL_unitary dj su2SympJ, Matrix.mul_one]

/-- Boosted particle polarization matrix `u(p) = √(m / E_m(p)) D^{AB}(L(p)) u(0)` (`L175`). -/
def boostedU {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) (p : Fin 3 → ℝ) :
    Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ :=
  ((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ) • (repABMatrix dA dB (pureBoost hm p) * u)

/-- Definitional unfolding of `boostedU`. -/
theorem boostedU_def {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) (p : Fin 3 → ℝ) :
    boostedU hm u p =
      ((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ) •
        (repABMatrix dA dB (pureBoost hm p) * u) := by rfl

/-- Boosted antiparticle polarization matrix `v(p) = √(m / E_m(p)) D^{AB}(L(p)) v(0)` (`L177`). -/
def boostedV {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) (p : Fin 3 → ℝ) :
    Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ :=
  ((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ) • (repABMatrix dA dB (pureBoost hm p) * v)

/-- Definitional unfolding of `boostedV`. -/
theorem boostedV_def {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) (p : Fin 3 → ℝ) :
    boostedV hm v p =
      ((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ) •
        (repABMatrix dA dB (pureBoost hm p) * v) := by rfl

@[simp]
theorem boostedU_zero {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) :
    boostedU hm u 0 = u := by
  rw [boostedU_def, massShellEnergy_zero hm.le, div_self hm.ne', Real.sqrt_one, Complex.ofReal_one,
    pureBoost_zero hm, map_one, Matrix.one_mul, one_smul]

@[simp]
theorem boostedV_zero {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ) :
    boostedV hm v 0 = v := by
  rw [boostedV_def, massShellEnergy_zero hm.le, div_self hm.ne', Real.sqrt_one, Complex.ofReal_one,
    pureBoost_zero hm, map_one, Matrix.one_mul, one_smul]

private lemma sqrt_div_mul_sqrt_div {m ep eq : ℝ} (hm : 0 < m) (hep : 0 < ep) (heq : 0 < eq) :
    Real.sqrt (eq / ep) * Real.sqrt (m / eq) = Real.sqrt (m / ep) := by
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [hep.ne', heq.ne']

/-- Wigner transformation law for the boosted particle polarization matrix `u(p)`. -/
theorem boostedU_lorentzMatrix {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dA dB dj u)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : Fin 3 → ℝ) :
    repABMatrix dA dB Λ * boostedU hm u p =
      ((Real.sqrt (massShellEnergy m (spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)) /
        massShellEnergy m p) : ℝ) : ℂ) •
        (boostedU hm u (spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)) *
          repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p))) := by
  set q := spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)
  rw [boostedU_def, boostedU_def, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← Complex.ofReal_mul,
    sqrt_div_mul_sqrt_div hm (massShellEnergy_pos hm p) (massShellEnergy_pos hm q)]
  congr 1
  calc repABMatrix dA dB Λ * (repABMatrix dA dB (pureBoost hm p) * u)
      = repABMatrix dA dB (Λ * pureBoost hm p) * u := by rw [← Matrix.mul_assoc, ← map_mul]
    _ = repABMatrix dA dB (pureBoost hm q *
          Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p)) * u := by
        rw [mul_pureBoost_eq_pureBoost_mul_wignerRotation hm Λ p]
    _ = repABMatrix dA dB (pureBoost hm q) *
          (repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p)) * u) := by
        rw [map_mul, Matrix.mul_assoc]
    _ = repABMatrix dA dB (pureBoost hm q) * u *
          repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p)) := by
        rw [hu (wignerRotation hm Λ p), Matrix.mul_assoc]

/-- Wigner transformation law for the boosted antiparticle polarization matrix `v(p)`. -/
theorem boostedV_lorentzMatrix {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    {v : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hv : IsConjRestIntertwiner dA dB dj v)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : Fin 3 → ℝ) :
    repABMatrix dA dB Λ * boostedV hm v p =
      ((Real.sqrt (massShellEnergy m (spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)) /
        massShellEnergy m p) : ℝ) : ℂ) •
        (boostedV hm v (spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)) *
          (repSpinMatrix dj
            (Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p))).map (starRingEnd ℂ)) := by
  set q := spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)
  rw [boostedV_def, boostedV_def, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← Complex.ofReal_mul,
    sqrt_div_mul_sqrt_div hm (massShellEnergy_pos hm p) (massShellEnergy_pos hm q)]
  congr 1
  calc repABMatrix dA dB Λ * (repABMatrix dA dB (pureBoost hm p) * v)
      = repABMatrix dA dB (Λ * pureBoost hm p) * v := by rw [← Matrix.mul_assoc, ← map_mul]
    _ = repABMatrix dA dB (pureBoost hm q *
          Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p)) * v := by
        rw [mul_pureBoost_eq_pureBoost_mul_wignerRotation hm Λ p]
    _ = repABMatrix dA dB (pureBoost hm q) *
          (repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p)) * v) := by
        rw [map_mul, Matrix.mul_assoc]
    _ = repABMatrix dA dB (pureBoost hm q) * v *
          (repSpinMatrix dj
            (Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p))).map (starRingEnd ℂ) := by
        rw [hv (wignerRotation hm Λ p), Matrix.mul_assoc]

/-! ### 2. Spin Sum, Lorentz Covariance, and Polynomial Theorem -/

/-- **Definition 3.1** (`L486–L495`): the massive spin sum
`π^{AB, CD}(p) = 2 E_m(p) u^{AB}(p) u^{CD}(p)ᴴ`. -/
def spinSum {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) :
    Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ :=
  (2 * massShellEnergy m p : ℂ) • (boostedU hm uAB p * (boostedU hm uCD p)ᴴ)

/-- Definitional unfolding of `spinSum`. -/
theorem spinSum_def {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) :
    spinSum hm uAB uCD p =
      (2 * massShellEnergy m p : ℂ) • (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) := by rfl

/-- Boost formula `π^{AB, CD}(p) = 2 m D^{AB}(L(p)) (u^{AB} u^{CD}ᴴ) D^{CD}(L(p))ᴴ`. -/
theorem spinSum_eq_boost {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) :
    spinSum hm uAB uCD p =
      (2 * m : ℂ) •
        (repABMatrix dA dB (pureBoost hm p) * (uAB * uCDᴴ) *
          (repABMatrix dC dD (pureBoost hm p))ᴴ) := by
  have hE : 0 < massShellEnergy m p := massShellEnergy_pos hm p
  rw [spinSum_def, boostedU_def, boostedU_def, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_mul]
  have hcoeff : (2 * (massShellEnergy m p : ℂ)) *
      (((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ) *
        ((Real.sqrt (m / massShellEnergy m p) : ℝ) : ℂ)) = (2 * m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    have hreal : 2 * massShellEnergy m p * (m / massShellEnergy m p) = 2 * m := by
      field_simp [hE.ne']
    exact_mod_cast hreal
  rw [mul_assoc, hcoeff]
  simp only [Matrix.mul_assoc]

@[simp]
theorem spinSum_zero {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) :
    spinSum hm uAB uCD 0 = (2 * m : ℂ) • (uAB * uCDᴴ) := by
  simp only [spinSum_eq_boost, pureBoost_zero hm, map_one, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- Equality of particle and antiparticle spin sums (`L490–L492`). -/
theorem spinSum_eq_boostedV {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) :
    spinSum hm uAB uCD p =
      (2 * massShellEnergy m p : ℂ) •
        (boostedV hm (conjRestIntertwinerOf uAB) p *
          (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) := by
  rw [spinSum_def, boostedU_def, boostedU_def, boostedV_def, boostedV_def]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]
  have hmid : uAB * (uCDᴴ * (repABMatrix dC dD (pureBoost hm p))ᴴ) =
      conjRestIntertwinerOf uAB *
        ((conjRestIntertwinerOf uCD)ᴴ * (repABMatrix dC dD (pureBoost hm p))ᴴ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, conjRestIntertwinerOf_mul_conjTranspose]
  rw [hmid]

/-- The rest-frame spin sum `π^{AB, CD}(0)` lies in `su2InvariantMatrices dA dB dC dD`. -/
theorem spinSum_zero_mem_su2InvariantMatrices {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD) :
    spinSum hm uAB uCD 0 ∈ su2InvariantMatrices dA dB dC dD := by
  rw [mem_su2InvariantMatrices_iff, spinSum_zero hm]
  intro U
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hconj := congrArg Matrix.conjTranspose (huCD U)
  simp only [Matrix.conjTranspose_mul] at hconj
  calc repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * (uAB * uCDᴴ) *
          (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL U))ᴴ
      = (repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) * uAB) *
          (uCDᴴ * (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL U))ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (uAB * repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U)) *
          ((repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U))ᴴ * uCDᴴ) := by
        rw [huAB U, ← hconj]
    _ = uAB * (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U) *
          (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U))ᴴ) * uCDᴴ := by
        simp only [Matrix.mul_assoc]
    _ = uAB * uCDᴴ := by rw [repSpinMatrix_toSL_mul_conjTranspose dj U, Matrix.mul_one]

/-- **Proposition 3.1** (`L508–L525`): Lorentz covariance of the massive spin sum:
`π^{AB, CD}(Λ p) = D^{AB}(Λ) π^{AB, CD}(p) D^{CD}(Λ)ᴴ`. -/
theorem spinSum_lorentzMatrix {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : Fin 3 → ℝ) :
    spinSum hm uAB uCD (spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)) =
      repABMatrix dA dB Λ * spinSum hm uAB uCD p * (repABMatrix dC dD Λ)ᴴ := by
  set q := spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)
  have hEp : 0 < massShellEnergy m p := massShellEnergy_pos hm p
  have hEq : 0 < massShellEnergy m q := massShellEnergy_pos hm q
  have h1 := boostedU_lorentzMatrix hm huAB Λ p
  have h2 := congrArg Matrix.conjTranspose (boostedU_lorentzMatrix hm huCD Λ p)
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at h2
  rw [spinSum_def, spinSum_def, Matrix.mul_smul, Matrix.smul_mul]
  have hprod :
      repABMatrix dA dB Λ * (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) * (repABMatrix dC dD Λ)ᴴ =
        (repABMatrix dA dB Λ * boostedU hm uAB p) *
          (repABMatrix dC dD Λ * boostedU hm uCD p)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hprod, h1, h2, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_smul]
  have hW : boostedU hm uAB q *
        repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p)) *
        ((repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p)))ᴴ *
          (boostedU hm uCD q)ᴴ) =
      boostedU hm uAB q * (boostedU hm uCD q)ᴴ := by
    calc boostedU hm uAB q *
            repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p)) *
            ((repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p)))ᴴ *
              (boostedU hm uCD q)ᴴ)
        = boostedU hm uAB q *
            (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p)) *
              (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL (wignerRotation hm Λ p)))ᴴ) *
            (boostedU hm uCD q)ᴴ := by simp only [Matrix.mul_assoc]
      _ = boostedU hm uAB q * (boostedU hm uCD q)ᴴ := by
          rw [repSpinMatrix_toSL_mul_conjTranspose dj (wignerRotation hm Λ p), Matrix.mul_one]
  rw [hW]
  congr 1
  rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hreal : 2 * massShellEnergy m p * (massShellEnergy m q / massShellEnergy m p) =
      2 * massShellEnergy m q := by
    field_simp [hEp.ne']
  exact_mod_cast hreal.symm

/-- Four-momentum polynomial `∑ μ, T(μ) ∏ k, (-m)⁻¹ g_{μ_k, μ_k} X_{μ_k} ∈ ℂ[p⁰, p¹, p², p³]`
associated with a scalar rank-`r` tensor `T`. -/
def covariantPolyMvPoly {r : ℕ} (T : (Fin r → Fin 4) → ℂ) (m : ℝ) : MvPolynomial (Fin 4) ℂ :=
  ∑ μ : Fin r → Fin 4,
    MvPolynomial.C (T μ) *
      ∏ k : Fin r,
        MvPolynomial.C (((-m)⁻¹ * minkowskiMetric (μ k) (μ k) : ℝ) : ℂ) * MvPolynomial.X (μ k)

/-- Definitional unfolding of `covariantPolyMvPoly`. -/
theorem covariantPolyMvPoly_def {r : ℕ} (T : (Fin r → Fin 4) → ℂ) (m : ℝ) :
    covariantPolyMvPoly T m =
      ∑ μ : Fin r → Fin 4,
        MvPolynomial.C (T μ) *
          ∏ k : Fin r,
            MvPolynomial.C (((-m)⁻¹ * minkowskiMetric (μ k) (μ k) : ℝ) : ℂ) *
              MvPolynomial.X (μ k) := by rfl

/-- Evaluating `covariantPolyMvPoly T m` at a real four-vector `p` reproduces
`evalCovariantPoly T m p`. -/
theorem eval_covariantPolyMvPoly {r : ℕ} (T : (Fin r → Fin 4) → ℂ) (m : ℝ) (p : Fin 4 → ℝ) :
    MvPolynomial.eval (fun μ ↦ (p μ : ℂ)) (covariantPolyMvPoly T m) =
      evalCovariantPoly T m p := by
  rw [covariantPolyMvPoly_def, evalCovariantPoly_apply, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, ← Complex.ofReal_mul]
  have hlow (α : Fin 4) : minkowskiMetric α α * p α = lowerIndex p α := by
    fin_cases α <;> simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def, lowerIndex_apply]
  rw [mul_assoc, hlow (μ k)]
  simp [Complex.ofReal_mul]

/-- Negating the four-momentum variables scales `covariantPolyMvPoly T m` by `(-1)^r`. -/
theorem aeval_neg_covariantPolyMvPoly {r : ℕ} (T : (Fin r → Fin 4) → ℂ) (m : ℝ) :
    MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ))
        (covariantPolyMvPoly T m) =
      ((-1 : ℂ) ^ r) • covariantPolyMvPoly T m := by
  rw [covariantPolyMvPoly_def, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, map_prod]
  have hfac (k : Fin r) :
      MvPolynomial.aeval (fun ν : Fin 4 ↦ (-MvPolynomial.X ν : MvPolynomial (Fin 4) ℂ))
          (MvPolynomial.C (((-m)⁻¹ * minkowskiMetric (μ k) (μ k) : ℝ) : ℂ) *
            MvPolynomial.X (μ k)) =
        MvPolynomial.C (-1 : ℂ) *
          (MvPolynomial.C (((-m)⁻¹ * minkowskiMetric (μ k) (μ k) : ℝ) : ℂ) *
            MvPolynomial.X (μ k)) := by
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    change MvPolynomial.C _ * (-MvPolynomial.X (μ k)) = _
    rw [map_neg, map_one]
    ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [MvPolynomial.smul_eq_C_mul]
  change MvPolynomial.C (T μ) * (MvPolynomial.C (-1 : ℂ) ^ r * _) = _
  rw [← map_pow]
  ring

/-- `covariantPolyMvPoly T m` is homogeneous of degree `r`. -/
theorem isHomogeneous_covariantPolyMvPoly {r : ℕ} (T : (Fin r → Fin 4) → ℂ) (m : ℝ) :
    (covariantPolyMvPoly T m).IsHomogeneous r := by
  rw [covariantPolyMvPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ _ ↦ ?_
  have hprod : (∏ k : Fin r,
      MvPolynomial.C (((-m)⁻¹ * minkowskiMetric (μ k) (μ k) : ℝ) : ℂ) *
        MvPolynomial.X (μ k)).IsHomogeneous r := by
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun k : Fin r ↦ MvPolynomial.C (((-m)⁻¹ * minkowskiMetric (μ k) (μ k) : ℝ) : ℂ) *
        MvPolynomial.X (μ k))
      (fun _ ↦ 1)
      (fun k _ ↦ by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 4)
          (((-m)⁻¹ * minkowskiMetric (μ k) (μ k) : ℝ) : ℂ)).mul
            (MvPolynomial.isHomogeneous_X ℂ (μ k)))
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (T μ)).mul hprod

/-- The explicit four-momentum polynomial matrix realizing the massive spin sum via the
rest-frame generalized gamma-matrix expansion (`L557–L585`). -/
def spinSumPoly {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD) :
    Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) (MvPolynomial (Fin 4) ℂ) :=
  let ξ := (exists_unique_su2Invariant_expansion
    (spinSum_zero_mem_su2InvariantMatrices hm huAB huCD)).choose
  Matrix.of fun a b ↦
    ∑ k : admissibleGammaDegrees dA dB dC dD,
      ξ k • covariantPolyMvPoly
        (fun μ ↦ gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2) μ a b) m

/-- On the positive-energy mass shell, `spinSumPoly` evaluates to `spinSum` (`L536–L538`). -/
theorem spinSumPoly_eval_massShellVec {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (p : Fin 3 → ℝ) :
    (spinSumPoly hm huAB huCD).map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
      spinSum hm uAB uCD p := by
  let huniq := exists_unique_su2Invariant_expansion
    (spinSum_zero_mem_su2InvariantMatrices hm huAB huCD)
  set ξ := huniq.choose
  have hξ : spinSum hm uAB uCD 0 =
      ∑ k : admissibleGammaDegrees dA dB dC dD,
        ξ k • gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2) (fun _ ↦ 0) :=
    huniq.choose_spec.1
  have hmat :
      ∑ k : admissibleGammaDegrees dA dB dC dD,
          ξ k • evalCovariantPoly
            (gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2)) m
            (massShellVec m p) =
        spinSum hm uAB uCD p := by
    have hterm (k : admissibleGammaDegrees dA dB dC dD) :
        evalCovariantPoly
            (gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2)) m
            (massShellVec m p) =
          repABMatrix dA dB (pureBoost hm p) *
            gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2) (fun _ ↦ 0) *
            (repABMatrix dC dD (pureBoost hm p))ᴴ := by
      rw [← lorentzMatrix_pureBoost_restMomentum hm p,
        evalCovariantPoly_lorentzMatrix
          (isGeneralizedGammaMatrix_gammaMatrix (mem_admissibleGammaDegrees_iff.mp k.2)).2.2,
        evalCovariantPoly_restMomentum _ hm]
    calc ∑ k : admissibleGammaDegrees dA dB dC dD,
            ξ k • evalCovariantPoly
              (gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2)) m
              (massShellVec m p)
        = ∑ k : admissibleGammaDegrees dA dB dC dD,
            ξ k • (repABMatrix dA dB (pureBoost hm p) *
              gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2) (fun _ ↦ 0) *
              (repABMatrix dC dD (pureBoost hm p))ᴴ) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hterm k]
      _ = repABMatrix dA dB (pureBoost hm p) *
            (∑ k : admissibleGammaDegrees dA dB dC dD,
              ξ k • gammaMatrix dA dB dC dD k.1 (mem_admissibleGammaDegrees_iff.mp k.2)
                (fun _ ↦ 0)) *
            (repABMatrix dC dD (pureBoost hm p))ᴴ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = repABMatrix dA dB (pureBoost hm p) * spinSum hm uAB uCD 0 *
            (repABMatrix dC dD (pureBoost hm p))ᴴ := by rw [← hξ]
      _ = spinSum hm uAB uCD p := by
          rw [spinSum_zero hm, Matrix.mul_smul, Matrix.smul_mul, ← spinSum_eq_boost hm]
  ext a b
  rw [Matrix.map_apply, ← hmat]
  simp only [spinSumPoly, Matrix.of_apply, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C, eval_covariantPolyMvPoly, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, evalCovariantPoly_apply]
  rfl

/-- Every entry of `spinSumPoly` has definite four-momentum parity `(-1)^{dA + dD}` (`L541`). -/
theorem spinSumPoly_parity {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ))
        (spinSumPoly hm huAB huCD a b) =
      ((-1 : ℂ) ^ (dA + dD)) • spinSumPoly hm huAB huCD a b := by
  simp only [spinSumPoly, Matrix.of_apply, map_sum, map_smul, Finset.smul_sum,
    aeval_neg_covariantPolyMvPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heven : Even (dA + dD + k.1) :=
    (isClebschGordanHalfInt_iff.mp (mem_admissibleGammaDegrees_iff.mp k.2).1).2.2.2
  have hsign : (-1 : ℂ) ^ k.1 = (-1 : ℂ) ^ (dA + dD) := by
    have h1 : (-1 : ℂ) ^ (dA + dD) * (-1 : ℂ) ^ k.1 = 1 := by
      rw [← pow_add, heven.neg_one_pow]
    have h2 : (-1 : ℂ) ^ (dA + dD) * (-1 : ℂ) ^ (dA + dD) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc (-1 : ℂ) ^ k.1 = 1 * (-1 : ℂ) ^ k.1 := (one_mul _).symm
      _ = ((-1 : ℂ) ^ (dA + dD) * (-1 : ℂ) ^ (dA + dD)) * (-1 : ℂ) ^ k.1 := by rw [h2]
      _ = (-1 : ℂ) ^ (dA + dD) * ((-1 : ℂ) ^ (dA + dD) * (-1 : ℂ) ^ k.1) := by ring
      _ = (-1 : ℂ) ^ (dA + dD) := by rw [h1, mul_one]
  rw [hsign, smul_comm]

/-- Only monomials whose total degree lies in `admissibleGammaDegrees dA dB dC dD` can have
nonzero coefficient in `spinSumPoly`. -/
theorem spinSumPoly_coeff_eq_zero_of_not_admissible {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1))
    (s : Fin 4 →₀ ℕ) (hs : (∑ μ : Fin 4, s μ) ∉ admissibleGammaDegrees dA dB dC dD) :
    (spinSumPoly hm huAB huCD a b).coeff s = 0 := by
  simp only [spinSumPoly, Matrix.of_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : s.degree ≠ k.1 := by
    intro heq
    apply hs
    have hdeg : s.degree = ∑ μ : Fin 4, s μ := Finsupp.sum_fintype s (fun _ n ↦ n) (fun _ ↦ rfl)
    rw [← hdeg, heq]
    exact k.2
  rw [(isHomogeneous_covariantPolyMvPoly _ m).coeff_eq_zero hne, mul_zero]

private lemma eval_aeval_neg_fin4 (P : MvPolynomial (Fin 4) ℂ) (p : Fin 4 → ℝ) :
    MvPolynomial.eval (fun μ ↦ ((-p) μ : ℂ)) P =
      MvPolynomial.eval (fun μ ↦ (p μ : ℂ))
        (MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f μ hf =>
    rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, map_neg, MvPolynomial.eval_X,
      MvPolynomial.eval_X, Pi.neg_apply, Complex.ofReal_neg]

/-- **Theorem 3.1** (`L531–L544`): for any massive particle (`m > 0`) and rest-frame intertwiners
`u^{AB}`, `u^{CD}`, there exists a matrix `P` of four-variable polynomials matching the spin sum
on the positive-energy mass shell and satisfying `P(-p) = (-1)^{2A + 2D} P(p)` both algebraically
and pointwise on all four-vectors `p`. -/
theorem exists_spinSum_mvPolynomial {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD) :
    ∃ P : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1))
        (MvPolynomial (Fin 4) ℂ),
      (∀ p : Fin 3 → ℝ,
        P.map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
          spinSum hm uAB uCD p) ∧
      (∀ a b,
        MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ))
            (P a b) =
          ((-1 : ℂ) ^ (dA + dD)) • P a b) ∧
      (∀ p : Fin 4 → ℝ,
        P.map (MvPolynomial.eval (fun μ ↦ ((-p) μ : ℂ))) =
          ((-1 : ℂ) ^ (dA + dD)) • P.map (MvPolynomial.eval (fun μ ↦ (p μ : ℂ)))) := by
  refine ⟨spinSumPoly hm huAB huCD, spinSumPoly_eval_massShellVec hm huAB huCD,
    spinSumPoly_parity hm huAB huCD, fun p ↦ ?_⟩
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eval_aeval_neg_fin4,
    spinSumPoly_parity hm huAB huCD a b, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-! ### 3. Pure-Boost Inversion/Doubling and Non-Vanishing of `massShellPolyEven` -/

/-- The central element `-I ∈ SU(2)`. -/
def negOneSU2 : TauCeti.SU2 :=
  ⟨-1, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by simp), by simp [Matrix.det_fin_two]⟩⟩

private lemma mat2_sq_eq_trace_smul_sub_one (A : Matrix (Fin 2) (Fin 2) ℂ) (hdet : A.det = 1) :
    A * A = A.trace • A - 1 := by
  rw [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma eq_or_eq_neg_of_sq_eq {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.det = 1) (hB : B.det = 1) (hsq : A * A = B * B) (htr : A.trace ≠ 0) :
    A = B ∨ A = -B := by
  have h1 : A.trace • A = B.trace • B := by
    have hchA := mat2_sq_eq_trace_smul_sub_one A hA
    have hchB := mat2_sq_eq_trace_smul_sub_one B hB
    rw [hchA, hchB] at hsq
    exact sub_left_inj.mp hsq
  have hdet_eq : A.trace ^ 2 = B.trace ^ 2 := by
    have hd := congrArg Matrix.det h1
    simpa [Matrix.det_smul, Fintype.card_fin, hA, hB] using hd
  have htr_or : B.trace = A.trace ∨ B.trace = -A.trace := by
    have hfac : (B.trace - A.trace) * (B.trace + A.trace) = 0 := by linear_combination -hdet_eq
    rcases mul_eq_zero.mp hfac with h | h
    · left; linear_combination h
    · right; linear_combination h
  rcases htr_or with heq | hneg
  · left
    rw [heq] at h1
    exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) htr h1
  · right
    rw [hneg, neg_smul, ← smul_neg] at h1
    exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) htr h1

private lemma trace_pureBoost_ne_zero {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    ((pureBoost hm p : Matrix (Fin 2) (Fin 2) ℂ)).trace ≠ 0 := by
  intro h0
  have hch := mat2_sq_eq_trace_smul_sub_one (pureBoost hm p : Matrix (Fin 2) (Fin 2) ℂ)
    (pureBoost hm p).2
  rw [h0, zero_smul, zero_sub, pureBoost_mul_self hm p] at hch
  have htr := congrArg Matrix.trace hch
  rw [Matrix.trace_smul, vecToHermitian_apply, spatialPart_massShellVec, massShellVec_zero_coord,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_neg, Matrix.trace_one,
    Fintype.card_fin] at htr
  have hpauli_tr : (pauli p).trace = 0 := by
    simp [Matrix.trace_fin_two, pauli_apply]
  rw [hpauli_tr, sub_zero, smul_eq_mul, smul_eq_mul] at htr
  have hre := congrArg Complex.re htr
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, Complex.neg_re] at hre
  have hE : 0 < massShellEnergy m p := massShellEnergy_pos hm p
  have hpos : (0 : ℝ) < m⁻¹ * (massShellEnergy m p * 2) := by positivity
  linarith

/-- Negating the three-momentum inverts the pure boost up to the central element `-I ∈ SL(2, ℂ)`:
`L(-p) = L(p)⁻¹` or `L(-p) = -L(p)⁻¹`. -/
theorem pureBoost_neg_eq_or {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    pureBoost hm (-p) = (pureBoost hm p)⁻¹ ∨
      pureBoost hm (-p) = Matrix.specialUnitaryGroup.toSL negOneSU2 * (pureBoost hm p)⁻¹ := by
  have hsq :
      (pureBoost hm (-p) : Matrix (Fin 2) (Fin 2) ℂ) *
          (pureBoost hm (-p) : Matrix (Fin 2) (Fin 2) ℂ) =
        (((pureBoost hm p)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          (((pureBoost hm p)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul :
        ((pureBoost hm p : Matrix (Fin 2) (Fin 2) ℂ) *
            (pureBoost hm p : Matrix (Fin 2) (Fin 2) ℂ)) *
          ((pureBoost hm (-p) : Matrix (Fin 2) (Fin 2) ℂ) *
            (pureBoost hm (-p) : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      rw [pureBoost_mul_self hm p, pureBoost_mul_self hm (-p), Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, vecToHermitian_apply, vecToHermitian_apply, spatialPart_massShellVec,
        spatialPart_massShellVec, massShellVec_zero_coord, massShellVec_zero_coord,
        massShellEnergy_neg, map_neg, sub_neg_eq_add]
      have hprod :
          (((massShellEnergy m p : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauli p) *
            (((massShellEnergy m p : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauli p) =
            ((m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, pauli_mul_self,
          smul_smul]
        have hsqE : (massShellEnergy m p) ^ 2 = p ⬝ᵥ p + m ^ 2 := massShellEnergy_sq m p
        have hC : ((massShellEnergy m p : ℂ)) ^ 2 = ((p ⬝ᵥ p : ℝ) : ℂ) + (m : ℂ) ^ 2 := by
          exact_mod_cast hsqE
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, Complex.ofReal_pow] <;>
          norm_num
        · linear_combination hC
        · linear_combination hC
      rw [hprod, smul_smul]
      have hc : ((m⁻¹ : ℝ) : ℂ) * ((m⁻¹ : ℝ) : ℂ) * ((m ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hr : m⁻¹ * m⁻¹ * m ^ 2 = 1 := by field_simp [hm.ne']
        rw [hr, Complex.ofReal_one]
      rw [hc, one_smul]
    have hinvSL : (pureBoost hm p * pureBoost hm p) * (pureBoost hm (-p) * pureBoost hm (-p)) =
        1 := by
      apply Subtype.ext
      simpa [Matrix.SpecialLinearGroup.coe_mul] using hmul
    have heqSL : pureBoost hm (-p) * pureBoost hm (-p) =
        (pureBoost hm p)⁻¹ * (pureBoost hm p)⁻¹ := by
      rw [← _root_.mul_inv_rev]
      exact eq_inv_of_mul_eq_one_right hinvSL
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ (g : Matrix (Fin 2) (Fin 2) ℂ))
      heqSL
  have htr : ((pureBoost hm (-p) : Matrix (Fin 2) (Fin 2) ℂ)).trace ≠ 0 :=
    trace_pureBoost_ne_zero hm (-p)
  rcases eq_or_eq_neg_of_sq_eq (pureBoost hm (-p)).2 (pureBoost hm p)⁻¹.2 hsq htr with h | h
  · left; exact Subtype.ext h
  · right
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.specialUnitaryGroup.coe_toSL]
    change (pureBoost hm (-p) : Matrix (Fin 2) (Fin 2) ℂ) = (-1) * _
    rw [Matrix.neg_mul, Matrix.one_mul]
    exact h

/-- Squaring a pure boost produces the pure boost at `(2 E_m(p) / m) • p` up to the central
element `-I ∈ SL(2, ℂ)`. -/
theorem pureBoost_mul_self_eq_or {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    pureBoost hm p * pureBoost hm p =
        pureBoost hm ((2 * massShellEnergy m p / m) • p) ∨
      pureBoost hm p * pureBoost hm p =
        Matrix.specialUnitaryGroup.toSL negOneSU2 *
          pureBoost hm ((2 * massShellEnergy m p / m) • p) := by
  set E := massShellEnergy m p
  set q : Fin 3 → ℝ := (2 * E / m) • p
  have hE_pos : 0 < E := massShellEnergy_pos hm p
  have hE_ge : m ≤ E := le_massShellEnergy hm.le p
  have hEsq : E ^ 2 = p ⬝ᵥ p + m ^ 2 := massShellEnergy_sq m p
  have hEq : massShellEnergy m q = (2 * E ^ 2 - m ^ 2) / m := by
    have hnonneg : 0 ≤ (2 * E ^ 2 - m ^ 2) / m := by
      apply div_nonneg _ hm.le
      nlinarith
    rw [massShellEnergy_def]
    have hrad : q ⬝ᵥ q + m ^ 2 = ((2 * E ^ 2 - m ^ 2) / m) ^ 2 := by
      have hqdot : q ⬝ᵥ q = (2 * E / m) ^ 2 * (p ⬝ᵥ p) := by
        simp only [q, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [hqdot, show p ⬝ᵥ p = E ^ 2 - m ^ 2 by linarith]
      field_simp [hm.ne']
      ring
    rw [hrad, Real.sqrt_sq hnonneg]
  have hsq :
      ((pureBoost hm p * pureBoost hm p : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) *
        ((pureBoost hm p * pureBoost hm p : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) =
      (pureBoost hm q : Matrix (Fin 2) (Fin 2) ℂ) *
        (pureBoost hm q : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, pureBoost_mul_self hm p, pureBoost_mul_self hm q,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecToHermitian_apply, vecToHermitian_apply,
      spatialPart_massShellVec, spatialPart_massShellVec, massShellVec_zero_coord,
      massShellVec_zero_coord, hEq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, pauli_mul_self, smul_smul]
    have hq_pauli : pauli q = ((2 * E / m : ℝ) : ℂ) • pauli p := by
      ext i j
      simp [q, Complex.real_smul]
    rw [hq_pauli]
    have hsqC : (E : ℂ) ^ 2 = ((p ⬝ᵥ p : ℝ) : ℂ) + (m : ℂ) ^ 2 := by exact_mod_cast hEsq
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        pauli_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat] <;>
      norm_num <;>
      field_simp [hmC]
    · linear_combination -hsqC
    · ring
    · ring
    · linear_combination -hsqC
  have htr : ((pureBoost hm p * pureBoost hm p : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ).trace ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, pureBoost_mul_self hm p, Matrix.trace_smul,
      vecToHermitian_apply, spatialPart_massShellVec, massShellVec_zero_coord, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    have hpauli_tr : (pauli p).trace = 0 := by simp [Matrix.trace_fin_two, pauli_apply]
    rw [hpauli_tr, sub_zero, smul_eq_mul, smul_eq_mul]
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero, Complex.zero_re] at hre
    have hpos : (0 : ℝ) < m⁻¹ * (E * 2) := by positivity
    linarith
  rcases eq_or_eq_neg_of_sq_eq (pureBoost hm p * pureBoost hm p).2 (pureBoost hm q).2 hsq htr with
      h | h
  · left; exact Subtype.ext h
  · right
    apply Subtype.ext
    have hrhs : ((Matrix.specialUnitaryGroup.toSL negOneSU2 * pureBoost hm q :
        Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        -(pureBoost hm q : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.specialUnitaryGroup.coe_toSL]
      change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * _ = _
      rw [Matrix.neg_mul, Matrix.one_mul]
    exact h.trans hrhs.symm

private lemma repABMatrix_mul_negOneSU2_conj {dA dB dC dD : ℕ}
    {M : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ}
    (hM : M ∈ su2InvariantMatrices dA dB dC dD)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL negOneSU2 * Λ) * M *
        (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL negOneSU2 * Λ))ᴴ =
      repABMatrix dA dB Λ * M * (repABMatrix dC dD Λ)ᴴ := by
  have hcomm : Matrix.specialUnitaryGroup.toSL negOneSU2 * Λ =
      Λ * Matrix.specialUnitaryGroup.toSL negOneSU2 := by
    apply Subtype.ext
    simp [negOneSU2, Matrix.specialUnitaryGroup.coe_toSL]
  rw [hcomm, map_mul, map_mul, Matrix.conjTranspose_mul]
  calc repABMatrix dA dB Λ * repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL negOneSU2) * M *
          ((repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL negOneSU2))ᴴ *
            (repABMatrix dC dD Λ)ᴴ)
      = repABMatrix dA dB Λ *
          (repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL negOneSU2) * M *
            (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL negOneSU2))ᴴ) *
          (repABMatrix dC dD Λ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = repABMatrix dA dB Λ * M * (repABMatrix dC dD Λ)ᴴ := by
        rw [(mem_su2InvariantMatrices_iff.mp hM) negOneSU2]

private lemma repABMatrix_pureBoost_conjTranspose {dA dB : ℕ} {m : ℝ} (hm : 0 < m)
    (p : Fin 3 → ℝ) :
    (repABMatrix dA dB (pureBoost hm p))ᴴ = repABMatrix dA dB (pureBoost hm p) := by
  rw [← repABMatrix_conjTransposeSL]
  congr 1
  apply Subtype.ext
  rw [coe_conjTransposeSL]
  exact (isHermitian_pureBoost hm p).eq

/-- **Non-vanishing of the even mass-shell polynomial**: for any mass `m > 0` and any isometric
rest-frame intertwiners `u^{AB}`, `u^{CD}`, at least one matrix entry `(a, b)` has
`massShellPolyEven m (spinSumPoly hm huAB.1 huCD.1 a b) ≠ 0`. -/
theorem exists_entry_massShellPolyEven_spinSumPoly_ne_zero {dA dB dC dD dj : ℕ} {m : ℝ}
    (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsIsometricRestIntertwiner dA dB dj uAB)
    (huCD : IsIsometricRestIntertwiner dC dD dj uCD) :
    ∃ a b, massShellPolyEven m (spinSumPoly hm huAB.1 huCD.1 a b) ≠ 0 := by
  have hM_ne : uAB * uCDᴴ ≠ 0 := by
    intro h0
    have h1 : (1 : Matrix (Fin (dj + 1)) (Fin (dj + 1)) ℂ) = 0 := by
      calc (1 : Matrix (Fin (dj + 1)) (Fin (dj + 1)) ℂ)
          = (uABᴴ * uAB) * (uCDᴴ * uCD) := by rw [huAB.2, huCD.2, Matrix.mul_one]
        _ = uABᴴ * (uAB * uCDᴴ) * uCD := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    simpa using congrFun₂ h1 0 0
  have hrest_ne : spinSum hm uAB uCD 0 ≠ 0 := by
    rw [spinSum_zero hm]
    intro h0
    have hm2 : (2 * m : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * m).ne'
    exact hM_ne ((smul_eq_zero.mp h0).resolve_left hm2)
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b, spinSum hm uAB uCD 0 a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hrest_ne (Matrix.ext fun a b ↦ h a b)
  by_cases heven : Even (dA + dD)
  · refine ⟨a₀, b₀, ?_⟩
    have hpar : MvPolynomial.aeval
          (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ))
          (spinSumPoly hm huAB.1 huCD.1 a₀ b₀) =
        (1 : ℂ) • spinSumPoly hm huAB.1 huCD.1 a₀ b₀ := by
      simpa [heven.neg_one_pow] using spinSumPoly_parity hm huAB.1 huCD.1 a₀ b₀
    have hev0 : MvPolynomial.eval (fun μ ↦ (restMomentum m μ : ℂ))
        (spinSumPoly hm huAB.1 huCD.1 a₀ b₀) ≠ 0 := by
      have h0 := congrFun₂ (spinSumPoly_eval_massShellVec hm huAB.1 huCD.1 0) a₀ b₀
      rw [Matrix.map_apply, massShellVec_zero hm.le] at h0
      rw [h0]
      exact hab₀
    exact massShellPolyEven_ne_zero_of_even_rest_ne_zero hm.le _ hpar hev0
  · by_contra hall
    push Not at hall
    have hodd : (-1 : ℂ) ^ (dA + dD) = -1 := (Nat.not_even_iff_odd.mp heven).neg_one_pow
    have hsymm (p : Fin 3 → ℝ) : spinSum hm uAB uCD p = spinSum hm uAB uCD (-p) := by
      ext a b
      by_contra hne
      have hpar : MvPolynomial.aeval
            (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ))
            (spinSumPoly hm huAB.1 huCD.1 a b) =
          (-1 : ℂ) • spinSumPoly hm huAB.1 huCD.1 a b := by
        simpa [hodd] using spinSumPoly_parity hm huAB.1 huCD.1 a b
      have hevp := congrFun₂ (spinSumPoly_eval_massShellVec hm huAB.1 huCD.1 p) a b
      have hevnp := congrFun₂ (spinSumPoly_eval_massShellVec hm huAB.1 huCD.1 (-p)) a b
      rw [Matrix.map_apply] at hevp hevnp
      exact massShellPolyEven_ne_zero_of_odd_exists_ne m _ hpar p (by rw [hevp, hevnp]; exact hne)
        (hall a b)
    have hM_mem : uAB * uCDᴴ ∈ su2InvariantMatrices dA dB dC dD := by
      have hmem := spinSum_zero_mem_su2InvariantMatrices hm huAB.1 huCD.1
      rw [spinSum_zero hm] at hmem
      have hm2 : (2 * m : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * m).ne'
      have hsm := (su2InvariantMatrices dA dB dC dD).smul_mem (2 * m : ℂ)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hm2, one_smul] at hsm
    have hdouble (p : Fin 3 → ℝ) :
        spinSum hm uAB uCD ((2 * massShellEnergy m p / m) • p) = spinSum hm uAB uCD 0 := by
      set M := uAB * uCDᴴ
      have hsp := hsymm p
      rw [spinSum_eq_boost hm, spinSum_eq_boost hm] at hsp
      have hm2 : (2 * m : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * m).ne'
      have hconj_eq :
          repABMatrix dA dB (pureBoost hm p) * M * (repABMatrix dC dD (pureBoost hm p))ᴴ =
            repABMatrix dA dB (pureBoost hm (-p)) * M *
              (repABMatrix dC dD (pureBoost hm (-p)))ᴴ :=
        smul_right_injective _ hm2 hsp
      have hneg_eq :
          repABMatrix dA dB (pureBoost hm (-p)) * M * (repABMatrix dC dD (pureBoost hm (-p)))ᴴ =
            repABMatrix dA dB (pureBoost hm p)⁻¹ * M *
              (repABMatrix dC dD (pureBoost hm p)⁻¹)ᴴ := by
        rcases pureBoost_neg_eq_or hm p with h | h
        · rw [h]
        · rw [h, repABMatrix_mul_negOneSU2_conj hM_mem]
      rw [hneg_eq, repABMatrix_pureBoost_conjTranspose hm p] at hconj_eq
      have hinvH : (repABMatrix dC dD (pureBoost hm p)⁻¹)ᴴ =
          repABMatrix dC dD (pureBoost hm p)⁻¹ := by
        rw [← repABMatrix_conjTransposeSL]
        congr 1
        have hch : conjTransposeSL (pureBoost hm p) = pureBoost hm p := by
          apply Subtype.ext; rw [coe_conjTransposeSL]; exact (isHermitian_pureBoost hm p).eq
        apply mul_left_cancel (a := pureBoost hm p)
        rw [mul_inv_cancel, ← hch, ← conjTransposeSL_mul, hch, inv_mul_cancel, conjTransposeSL_one]
      rw [hinvH] at hconj_eq
      have hsqM :
          repABMatrix dA dB (pureBoost hm p * pureBoost hm p) * M *
              (repABMatrix dC dD (pureBoost hm p * pureBoost hm p))ᴴ = M := by
        have hsqH : (repABMatrix dC dD (pureBoost hm p * pureBoost hm p))ᴴ =
            repABMatrix dC dD (pureBoost hm p * pureBoost hm p) := by
          rw [map_mul, Matrix.conjTranspose_mul, repABMatrix_pureBoost_conjTranspose hm p]
        rw [hsqH, map_mul, map_mul]
        calc repABMatrix dA dB (pureBoost hm p) * repABMatrix dA dB (pureBoost hm p) * M *
                (repABMatrix dC dD (pureBoost hm p) * repABMatrix dC dD (pureBoost hm p))
            = repABMatrix dA dB (pureBoost hm p) *
                (repABMatrix dA dB (pureBoost hm p) * M * repABMatrix dC dD (pureBoost hm p)) *
                repABMatrix dC dD (pureBoost hm p) := by simp only [Matrix.mul_assoc]
          _ = repABMatrix dA dB (pureBoost hm p) *
                (repABMatrix dA dB (pureBoost hm p)⁻¹ * M *
                  repABMatrix dC dD (pureBoost hm p)⁻¹) *
                repABMatrix dC dD (pureBoost hm p) := by rw [hconj_eq]
          _ = (repABMatrix dA dB (pureBoost hm p) * repABMatrix dA dB (pureBoost hm p)⁻¹) * M *
                (repABMatrix dC dD (pureBoost hm p)⁻¹ * repABMatrix dC dD (pureBoost hm p)) := by
              simp only [Matrix.mul_assoc]
          _ = M := by
              rw [← map_mul, ← map_mul, mul_inv_cancel, inv_mul_cancel, map_one, map_one,
                Matrix.one_mul, Matrix.mul_one]
      rw [spinSum_eq_boost hm, spinSum_zero hm]
      congr 1
      rcases pureBoost_mul_self_eq_or hm p with h | h
      · rw [← h, hsqM]
      · rw [← repABMatrix_mul_negOneSU2_conj hM_mem, ← h, hsqM]
    set c : ℂ := spinSum hm uAB uCD 0 a₀ b₀
    set Q : MvPolynomial (Fin 3) ℂ := massShellPolyOdd m (spinSumPoly hm huAB.1 huCD.1 a₀ b₀)
    let r : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ), 0] Q
    have hreval (x : ℝ) :
        MvPolynomial.eval (fun i : Fin 3 ↦ ((![x, 0, 0] : Fin 3 → ℝ) i : ℂ)) Q =
          r.eval (x : ℂ) := by
      have hcomp : (Polynomial.evalRingHom (x : ℂ)).comp
            (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ), 0]).toRingHom =
          MvPolynomial.eval (fun i : Fin 3 ↦ ((![x, 0, 0] : Fin 3 → ℝ) i : ℂ)) := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp
        · intro i; fin_cases i <;> simp
      exact congrArg (fun f : MvPolynomial (Fin 3) ℂ →+* ℂ ↦ f Q) hcomp.symm
    let s : ℝ → ℝ := fun t ↦ (2 * massShellEnergy m ![t, 0, 0] / m) * t
    let F : Polynomial ℂ :=
      Polynomial.C 4 * (Polynomial.X ^ 2 + Polynomial.C ((m : ℂ) ^ 2)) * r ^ 2 -
        Polynomial.C (c ^ 2)
    have hroot (t : ℝ) : F.IsRoot (s t : ℂ) := by
      let p : Fin 3 → ℝ := ![t, 0, 0]
      let q : Fin 3 → ℝ := (2 * massShellEnergy m p / m) • p
      have hq_eq : q = ![s t, 0, 0] := by
        ext i; fin_cases i <;> simp [q, p, s]
      have hval : (2 * massShellEnergy m q : ℂ) * MvPolynomial.eval (fun i ↦ (q i : ℂ)) Q = c := by
        have h1 := eval_eq_massShellPolyEven_add_two_mul_energy_mul_odd m
          (spinSumPoly hm huAB.1 huCD.1 a₀ b₀) q
        have h2 := congrFun₂ (spinSumPoly_eval_massShellVec hm huAB.1 huCD.1 q) a₀ b₀
        rw [Matrix.map_apply, hdouble p] at h2
        rw [hall a₀ b₀, map_zero, zero_add] at h1
        exact h1.symm.trans h2
      rw [hq_eq, hreval (s t)] at hval
      have hEq_sq : (massShellEnergy m q) ^ 2 = (s t) ^ 2 + m ^ 2 := by
        rw [massShellEnergy_sq, hq_eq]
        simp [dotProduct, Fin.sum_univ_three, sq]
      have hEq_sqC : ((massShellEnergy m ![s t, 0, 0] : ℂ)) ^ 2 = (s t : ℂ) ^ 2 + (m : ℂ) ^ 2 := by
        rw [← hq_eq]; exact_mod_cast hEq_sq
      rw [Polynomial.IsRoot.def]
      simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      have hsqc := congrArg (fun z : ℂ ↦ z ^ 2) hval
      linear_combination hsqc - 4 * (r.eval (s t : ℂ)) ^ 2 * hEq_sqC
    have hs_strict : StrictMonoOn s (Set.Ici 0) := by
      intro t₁ ht₁ t₂ ht₂ hlt
      simp only [Set.mem_Ici] at ht₁ ht₂
      dsimp only [s]
      have hE1 : 0 < massShellEnergy m ![t₁, 0, 0] := massShellEnergy_pos hm _
      have hEle : massShellEnergy m ![t₁, 0, 0] ≤ massShellEnergy m ![t₂, 0, 0] := by
        rw [massShellEnergy_def, massShellEnergy_def]
        apply Real.sqrt_le_sqrt
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, mul_zero, add_zero]
        nlinarith
      have hdiv : 2 * massShellEnergy m ![t₁, 0, 0] / m ≤
          2 * massShellEnergy m ![t₂, 0, 0] / m := by
        apply div_le_div_of_nonneg_right (by linarith) hm.le
      have hpos1 : 0 < 2 * massShellEnergy m ![t₁, 0, 0] / m := by positivity
      nlinarith
    have hinf : Set.Infinite {z : ℂ | F.IsRoot z} := by
      refine Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ ↦ (s (n : ℝ) : ℂ)) ?_ (fun n ↦ hroot (n : ℝ))
      intro n₁ n₂ h
      have hreal : s (n₁ : ℝ) = s (n₂ : ℝ) := Complex.ofReal_injective h
      have hnat : (n₁ : ℝ) = (n₂ : ℝ) :=
        hs_strict.injOn (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₂) hreal
      exact Nat.cast_injective hnat
    have hF0 : F = 0 := Polynomial.eq_zero_of_infinite_isRoot F hinf
    have hFeq :
        Polynomial.C 4 * (Polynomial.X ^ 2 + Polynomial.C ((m : ℂ) ^ 2)) * r ^ 2 =
          Polynomial.C (c ^ 2) := sub_eq_zero.mp hF0
    by_cases hr0 : r = 0
    · rw [hr0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hFeq
      have hc2 : c ^ 2 = 0 := by
        have h0 := (congrArg (Polynomial.eval 0) hFeq).symm
        simpa using h0
      exact hab₀ (sq_eq_zero_iff.mp hc2)
    · have hquad_deg : (Polynomial.X ^ 2 + Polynomial.C ((m : ℂ) ^ 2)).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · simp
        · simp
      have hquad_ne : Polynomial.X ^ 2 + Polynomial.C ((m : ℂ) ^ 2) ≠ 0 := by
        intro h; rw [h, Polynomial.natDegree_zero] at hquad_deg; omega
      have h4_ne : (Polynomial.C (4 : ℂ) : Polynomial ℂ) ≠ 0 := by
        simp
      have hdeg := congrArg Polynomial.natDegree hFeq
      rw [Polynomial.natDegree_mul (mul_ne_zero h4_ne hquad_ne) (pow_ne_zero 2 hr0),
        Polynomial.natDegree_mul h4_ne hquad_ne, Polynomial.natDegree_C, zero_add, hquad_deg,
        Polynomial.natDegree_pow, Polynomial.natDegree_C] at hdeg
      omega

end Papers.arxiv_2304_11394
