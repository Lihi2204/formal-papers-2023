module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilham Ait Brik, Mohamed Boucetta, "On the
   Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with
   Bi-Invariant Pseudo-Riemannian Metric", arXiv:2302.09660 (v1),
   https://arxiv.org/abs/2302.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09660.LowDimClassification

/-!
# Positive Six-Dimensional Examples: $\mathfrak{n}_1(2, 2)$ and $\mathfrak{so}(3, 1)$

This module completes the Section 3 low-dimensional classification (`main.tex:590-605`, Table 4
`main.tex:892-907`) of Ait Brik and Boucetta (`arXiv:2302.09660v1`) for the two 6-dimensional
indecomposable quadratic Lie algebras depicted as admitting $k$-symplectic structures in the paper:

* **$\mathfrak{n}_1(2, 2)$ (`LieAlgN1`, 2-step nilpotent double extension)**:
  - Carries the explicit 1-symplectic structure `n1OneSymplecticStructure` on its center
    $Z(\mathfrak{n}_1(2, 2))$ (`main.tex:593-594`) and the explicit 2-symplectic structure
    `n1TwoSymplecticStructure` on $\mathrm{span}\{e_1, e_2, e_4, e_3 + e_6\}$ (`main.tex:590-592`).
  - Admits no 5-symplectic structure (`isEmpty_fiveSymplecticStructure_n1`), yielding the sharp
    characterization `nonempty_kSymplecticStructure_n1_iff` ($k \in \{1, 2\}$).
* **$\mathfrak{so}(3, 1)$ (`SO31LieAlgebra`, Lorentz Lie algebra)**:
  - Endowed with the Table 4 Lie bracket, signature-$(3, 3)$ metric `SO31LieAlgebra.metric`,
    invariant complex structure `SO31LieAlgebra.complexStruct` ($J^2 = -\mathrm{id}$), and proved
    simple (`SO31LieAlgebra.instIsSimple`).
  - Possesses no 5-dimensional real Lie subalgebra (`not_finrank_eq_five_lieSubalgebra_so31`), hence
    admits no 5-symplectic structure (`isEmpty_fiveSymplecticStructure_so31`), and admits no
    1-symplectic structure (`isEmpty_oneSymplecticStructure_so31`).
  - Carries the explicit 2-symplectic structure `so31TwoSymplecticStructure` (`main.tex:601-604`),
    yielding the sharp characterization `nonempty_kSymplecticStructure_so31_iff` ($k = 2$).

## Source correspondence

* Section 3 (`main.tex:590-605`) and Table 4 (`main.tex:892-907`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09660

open LieAlgebra Matrix Module
open scoped Papers.arxiv_2302_09660

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Dimension 6: 2-step nilpotent $\mathfrak{n}_1(2, 2)$ -/

/-- Nilpotent skew-symmetric derivation defining `𝔫₁(2, 2)` (`[e₆, e₃] = e₂, [e₆, e₅] = e₄`). -/
def n1SkewDeriv : skewDerivations (AbelianLieSpace.matrixForm nNeutralMatrixM) :=
  AbelianLieSpace.matrixSkewDeriv nNeutralMatrixM
    !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] fun u v ↦ by
      simp [nNeutralMatrixM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Indecomposable 6-dimensional 2-step nilpotent quadratic Lie algebra `𝔫₁(2, 2)`
(`main.tex:590-594, 907`). -/
abbrev LieAlgN1 : Type :=
  DoubleExt (AbelianLieSpace.matrixForm nNeutralMatrixM) n1SkewDeriv

instance instIsNilpotentLieAlgN1 : LieRing.IsNilpotent LieAlgN1 := by
  refine isNilpotent_doubleExt_of_pow_eq_zero _ n1SkewDeriv (r := 2) ?_
  ext u i
  rw [pow_two, Module.End.mul_eq_comp, LinearMap.comp_apply]
  fin_cases i <;>
    simp [n1SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]

/-- Dual basis `(e₁*, …, e₆*)` of `LieAlgN1` matching Table 4 (`e₁ = e, e₂..e₅ = mid, e₆ = ē`). -/
def n1DualBasis (i : Fin 6) : Module.Dual ℝ LieAlgN1 where
  toFun x :=
    match i with
    | 0 => DoubleExt.coordE x
    | 1 => x.mid.vec 0
    | 2 => x.mid.vec 1
    | 3 => x.mid.vec 2
    | 4 => x.mid.vec 3
    | 5 => DoubleExt.coordBar x
  map_add' x y := by fin_cases i <;> simp
  map_smul' c x := by fin_cases i <;> simp

private lemma lieAlgN1_bracket_coords (x y : LieAlgN1) :
    DoubleExt.coordE ⁅x, y⁆ = x.mid.vec 1 * y.mid.vec 3 - x.mid.vec 3 * y.mid.vec 1 ∧
      (⁅x, y⁆).mid.vec 0 = DoubleExt.coordBar x * y.mid.vec 1 -
        DoubleExt.coordBar y * x.mid.vec 1 ∧
      (⁅x, y⁆).mid.vec 1 = 0 ∧
      (⁅x, y⁆).mid.vec 2 = DoubleExt.coordBar x * y.mid.vec 3 -
        DoubleExt.coordBar y * x.mid.vec 3 ∧
      (⁅x, y⁆).mid.vec 3 = 0 ∧
      DoubleExt.coordBar ⁅x, y⁆ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, DoubleExt.coordBar_lie x y⟩
  · rw [DoubleExt.coordE_lie]
    simp [n1SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, nNeutralMatrixM_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · rw [DoubleExt.mid_lie]
    simp [n1SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, dotProduct, Fin.sum_univ_four,
      trivial_lie_zero]
  · rw [DoubleExt.mid_lie]
    simp [n1SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, dotProduct, Fin.sum_univ_four,
      trivial_lie_zero]
  · rw [DoubleExt.mid_lie]
    simp [n1SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, dotProduct, Fin.sum_univ_four,
      trivial_lie_zero]
  · rw [DoubleExt.mid_lie]
    simp [n1SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, dotProduct, Fin.sum_univ_four,
      trivial_lie_zero]

/-- Explicit 1-symplectic structure `(Z(𝔫₁(2, 2)), θ)` on `𝔫₁(2, 2)` (`main.tex:593-594`) with
`θ = e₁* ∧ e₃* - e₁* ∧ e₆* + e₂* ∧ e₅* + e₂* ∧ e₆* + e₄* ∧ e₅*`. -/
def n1OneSymplecticStructure : KSymplecticStructure 1 LieAlgN1 := by
  let ω := n1DualBasis
  let θ := wedgeDual (ω 0) (ω 2) - wedgeDual (ω 0) (ω 5) + wedgeDual (ω 1) (ω 4) +
    wedgeDual (ω 1) (ω 5) + wedgeDual (ω 3) (ω 4)
  have hZ_iff : ∀ x : LieAlgN1, x ∈ LieAlgebra.center ℝ LieAlgN1 ↔
      x.mid.vec 1 = 0 ∧ x.mid.vec 3 = 0 ∧ DoubleExt.coordBar x = 0 := by
    intro x
    rw [LieModule.mem_maxTrivSubmodule]
    constructor
    · intro hx
      have h1 := (lieAlgN1_bracket_coords (DoubleExt.ofMid ⟨![0, 0, 0, 1]⟩) x).1
      have h2 := (lieAlgN1_bracket_coords (DoubleExt.ofMid ⟨![0, 1, 0, 0]⟩) x).1
      have h3 := (lieAlgN1_bracket_coords (DoubleExt.ofMid ⟨![0, 1, 0, 0]⟩) x).2.1
      rw [hx (DoubleExt.ofMid ⟨![0, 0, 0, 1]⟩)] at h1
      rw [hx (DoubleExt.ofMid ⟨![0, 1, 0, 0]⟩)] at h2 h3
      exact ⟨by simpa using h1, (by simpa using h2 : 0 = x.mid.vec 3).symm,
        by linarith [show (0 : ℝ) = -x.coordBar by simpa using h3]⟩
    · rintro ⟨hx1, hx3, hxBar⟩ y
      obtain ⟨hE, hm0, hm1, hm2, hm3, hb⟩ := lieAlgN1_bracket_coords y x
      refine DoubleExt.ext (by simp [hE, hx1, hx3]) ?_ hb
      ext j
      fin_cases j
      · simpa [hx1, hxBar] using hm0
      · exact hm1
      · simpa [hx3, hxBar] using hm2
      · exact hm3
  let eZ : (Fin 3 → ℝ) ≃ₗ[ℝ] LieAlgebra.center ℝ LieAlgN1 :=
    { toFun c := ⟨DoubleExt.mk (c 0) ⟨![c 1, 0, c 2, 0]⟩ 0, (hZ_iff _).mpr ⟨rfl, rfl, rfl⟩⟩
      map_add' a b := Subtype.ext (DoubleExt.ext (by simp)
        (AbelianLieSpace.ext (funext fun j ↦ by fin_cases j <;> simp)) (by simp))
      map_smul' r a := Subtype.ext (DoubleExt.ext (by simp)
        (AbelianLieSpace.ext (funext fun j ↦ by fin_cases j <;> simp)) (by simp))
      invFun z := ![DoubleExt.coordE z.1, z.1.mid.vec 0, z.1.mid.vec 2]
      left_inv c := by ext j; fin_cases j <;> simp
      right_inv z := by
        obtain ⟨hz1, hz3, hzBar⟩ := (hZ_iff z.1).mp z.2
        apply Subtype.ext
        refine DoubleExt.ext (by simp) ?_ (by simp [hzBar])
        ext j; fin_cases j <;> simp [hz1, hz3] }
  refine
    { rankFactor := 3
      hk := by decide
      hrankFactor := by decide
      finrank_eq := by rw [DoubleExt.finrank_eq, AbelianLieSpace.finrank_eq]
      subalg := (LieAlgebra.center ℝ LieAlgN1).toLieSubalgebra
      finrank_subalg := by
        change Module.finrank ℝ (LieAlgebra.center ℝ LieAlgN1) = 3 * 1
        rw [← eZ.finrank_eq, Module.finrank_fin_fun]
      forms := ![θ]
      isCocycle := fun i ↦ by
        fin_cases i
        refine
          { isAlt u := by simp [θ]
            cocycle_cyclic := LinearMap.BilinForm.isLieTwoCocycle_iff.mpr fun u v w ↦ by
              obtain ⟨uE, um0, um1, um2, um3, ub⟩ := lieAlgN1_bracket_coords u v
              obtain ⟨vE, vm0, vm1, vm2, vm3, vb⟩ := lieAlgN1_bracket_coords v w
              obtain ⟨wE, wm0, wm1, wm2, wm3, wb⟩ := lieAlgN1_bracket_coords w u
              simp only [Fin.zero_eta, Matrix.cons_val_zero, θ, LinearMap.add_apply,
                LinearMap.sub_apply, wedgeDual_apply, ω, n1DualBasis, LinearMap.coe_mk,
                AddHom.coe_mk, uE, um0, um1, um2, um3, ub, vE, vm0, vm1, vm2, vm3, vb,
                wE, wm0, wm1, wm2, wm3, wb]
              ring }
      iInf_ker_eq_bot := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_iInf] at hx
        have h0 := LinearMap.mem_ker.mp (hx 0)
        have t0 := LinearMap.congr_fun h0 DoubleExt.eVec
        have t1 := LinearMap.congr_fun h0 (DoubleExt.ofMid ⟨![1, 0, 0, 0]⟩)
        have t2 := LinearMap.congr_fun h0 (DoubleExt.ofMid ⟨![0, 1, 0, 0]⟩)
        have t3 := LinearMap.congr_fun h0 (DoubleExt.ofMid ⟨![0, 0, 1, 0]⟩)
        have t4 := LinearMap.congr_fun h0 (DoubleExt.ofMid ⟨![0, 0, 0, 1]⟩)
        have t5 := LinearMap.congr_fun h0 DoubleExt.barVec
        refine DoubleExt.ext
          (by simp [θ, ω, n1DualBasis] at t0 t1 t2 t3 t4 t5 ⊢; linarith) ?_
          (by simp [θ, ω, n1DualBasis] at t0 t1 t2 t3 t4 t5 ⊢; linarith)
        ext j
        fin_cases j <;>
          { simp [θ, ω, n1DualBasis] at t0 t1 t2 t3 t4 t5 ⊢; linarith }
      isotropic := fun i {u v} hu hv ↦ by
        obtain ⟨hu1, hu3, huBar⟩ := (hZ_iff u).mp hu
        obtain ⟨hv1, hv3, hvBar⟩ := (hZ_iff v).mp hv
        fin_cases i
        simp [θ, ω, n1DualBasis, hu1, hu3, huBar, hv1, hv3, hvBar] }

/-- Explicit 2-symplectic structure `(span{e₁, e₂, e₄, e₃ + e₆}, θ₁, θ₂)` on `𝔫₁(2, 2)`
(`main.tex:590-592`). -/
def n1TwoSymplecticStructure : KSymplecticStructure 2 LieAlgN1 := by
  let ω := n1DualBasis
  let θ₁ := wedgeDual (ω 0) (ω 2) - wedgeDual (ω 0) (ω 4) - wedgeDual (ω 0) (ω 5) +
    wedgeDual (ω 2) (ω 3) + wedgeDual (ω 2) (ω 5) + wedgeDual (ω 3) (ω 5)
  let θ₂ := wedgeDual (ω 0) (ω 2) - wedgeDual (ω 0) (ω 4) - wedgeDual (ω 0) (ω 5) +
    (2 : ℝ) • wedgeDual (ω 1) (ω 4) - wedgeDual (ω 2) (ω 3) + wedgeDual (ω 2) (ω 5) -
    wedgeDual (ω 3) (ω 5)
  let hLie : LieSubalgebra ℝ LieAlgN1 :=
    { carrier := {x | x.mid.vec 3 = 0 ∧ x.mid.vec 1 = DoubleExt.coordBar x}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      smul_mem' c _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩
      lie_mem' {u v} _ _ := by
        obtain ⟨-, -, hm1, -, hm3, hb⟩ := lieAlgN1_bracket_coords u v
        exact ⟨hm3, hm1.trans hb.symm⟩ }
  let eH : (Fin 4 → ℝ) ≃ₗ[ℝ] hLie :=
    { toFun c := ⟨DoubleExt.mk (c 0) ⟨![c 1, c 3, c 2, 0]⟩ (c 3), ⟨rfl, rfl⟩⟩
      map_add' a b := Subtype.ext (DoubleExt.ext (by simp)
        (AbelianLieSpace.ext (funext fun j ↦ by fin_cases j <;> simp)) (by simp))
      map_smul' r a := Subtype.ext (DoubleExt.ext (by simp)
        (AbelianLieSpace.ext (funext fun j ↦ by fin_cases j <;> simp)) (by simp))
      invFun z := ![DoubleExt.coordE z.1, z.1.mid.vec 0, z.1.mid.vec 2, DoubleExt.coordBar z.1]
      left_inv c := by ext j; fin_cases j <;> simp
      right_inv z := by
        apply Subtype.ext
        refine DoubleExt.ext (by simp) ?_ (by simp)
        ext j
        fin_cases j
        · simp
        · exact z.2.2.symm
        · simp
        · exact z.2.1.symm }
  refine
    { rankFactor := 2
      hk := by decide
      hrankFactor := by decide
      finrank_eq := by rw [DoubleExt.finrank_eq, AbelianLieSpace.finrank_eq]
      subalg := hLie
      finrank_subalg := by
        change Module.finrank ℝ hLie = 2 * 2
        rw [← eH.finrank_eq, Module.finrank_fin_fun]
      forms := ![θ₁, θ₂]
      isCocycle := fun i ↦ by
        fin_cases i
        · refine
            { isAlt u := by simp [θ₁]
              cocycle_cyclic := LinearMap.BilinForm.isLieTwoCocycle_iff.mpr fun u v w ↦ by
                obtain ⟨uE, -, um1, um2, um3, ub⟩ := lieAlgN1_bracket_coords u v
                obtain ⟨vE, -, vm1, vm2, vm3, vb⟩ := lieAlgN1_bracket_coords v w
                obtain ⟨wE, -, wm1, wm2, wm3, wb⟩ := lieAlgN1_bracket_coords w u
                simp only [Fin.zero_eta, Matrix.cons_val_zero, θ₁, LinearMap.add_apply,
                  LinearMap.sub_apply, wedgeDual_apply, ω, n1DualBasis, LinearMap.coe_mk,
                  AddHom.coe_mk, uE, um1, um2, um3, ub, vE, vm1, vm2, vm3, vb,
                  wE, wm1, wm2, wm3, wb]
                ring }
        · refine
            { isAlt u := by simp [θ₂]
              cocycle_cyclic := LinearMap.BilinForm.isLieTwoCocycle_iff.mpr fun u v w ↦ by
                obtain ⟨uE, um0, um1, um2, um3, ub⟩ := lieAlgN1_bracket_coords u v
                obtain ⟨vE, vm0, vm1, vm2, vm3, vb⟩ := lieAlgN1_bracket_coords v w
                obtain ⟨wE, wm0, wm1, wm2, wm3, wb⟩ := lieAlgN1_bracket_coords w u
                simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, θ₂,
                  LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
                  wedgeDual_apply, ω, n1DualBasis, LinearMap.coe_mk, AddHom.coe_mk,
                  uE, um0, um1, um2, um3, ub, vE, vm0, vm1, vm2, vm3, vb,
                  wE, wm0, wm1, wm2, wm3, wb]
                ring }
      iInf_ker_eq_bot := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_iInf] at hx
        have h0 := LinearMap.mem_ker.mp (hx 0)
        have h1 := LinearMap.mem_ker.mp (hx 1)
        have a0 := LinearMap.congr_fun h0 DoubleExt.eVec
        have a2 := LinearMap.congr_fun h0 (DoubleExt.ofMid ⟨![0, 1, 0, 0]⟩)
        have a3 := LinearMap.congr_fun h0 (DoubleExt.ofMid ⟨![0, 0, 1, 0]⟩)
        have a4 := LinearMap.congr_fun h0 (DoubleExt.ofMid ⟨![0, 0, 0, 1]⟩)
        have a5 := LinearMap.congr_fun h0 DoubleExt.barVec
        have b1 := LinearMap.congr_fun h1 (DoubleExt.ofMid ⟨![1, 0, 0, 0]⟩)
        have b2 := LinearMap.congr_fun h1 (DoubleExt.ofMid ⟨![0, 1, 0, 0]⟩)
        have b4 := LinearMap.congr_fun h1 (DoubleExt.ofMid ⟨![0, 0, 0, 1]⟩)
        refine DoubleExt.ext
          (by simp [θ₁, θ₂, ω, n1DualBasis] at a0 a2 a3 a4 a5 b1 b2 b4 ⊢; linarith) ?_
          (by simp [θ₁, θ₂, ω, n1DualBasis] at a0 a2 a3 a4 a5 b1 b2 b4 ⊢; linarith)
        ext j
        fin_cases j <;>
          { simp [θ₁, θ₂, ω, n1DualBasis] at a0 a2 a3 a4 a5 b1 b2 b4 ⊢; linarith }
      isotropic := fun i {u v} hu hv ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, θ₁, LinearMap.add_apply,
            LinearMap.sub_apply, wedgeDual_apply, ω, n1DualBasis, LinearMap.coe_mk,
            AddHom.coe_mk, hu.1, hu.2, hv.1, hv.2]
          ring
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, θ₂,
            LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
            wedgeDual_apply, ω, n1DualBasis, LinearMap.coe_mk, AddHom.coe_mk,
            hu.1, hu.2, hv.1, hv.2]
          ring }

/-- `𝔫₁(2, 2)` admits no 5-symplectic structure (`main.tex:590`). -/
theorem isEmpty_fiveSymplecticStructure_n1 :
    IsEmpty (KSymplecticStructure 5 LieAlgN1) := by
  refine ⟨fun S ↦ ?_⟩
  have hdim : Module.finrank ℝ LieAlgN1 = 6 := by
    rw [DoubleExt.finrank_eq, AbelianLieSpace.finrank_eq]
  have hab : IsLieAbelian LieAlgN1 :=
    isLieAbelian_of_dim_sub_one_symplectic
      (DoubleExt.metric (AbelianLieSpace.matrixForm nNeutralMatrixM) n1SkewDeriv) hdim S
  let x₁ : LieAlgN1 := DoubleExt.ofMid ⟨![0, 1, 0, 0]⟩
  let x₂ : LieAlgN1 := DoubleExt.ofMid ⟨![0, 0, 0, 1]⟩
  have h0 : DoubleExt.coordE ⁅x₁, x₂⁆ = 0 := by rw [trivial_lie_zero]; simp
  have h1 := (lieAlgN1_bracket_coords x₁ x₂).1
  rw [h0] at h1
  simp [x₁, x₂] at h1

/-- Sharp classification on `𝔫₁(2, 2)`: a $k$-symplectic structure exists if and only if
`k = 1` or `k = 2`. -/
theorem nonempty_kSymplecticStructure_n1_iff (k : ℕ) :
    Nonempty (KSymplecticStructure k LieAlgN1) ↔ k = 1 ∨ k = 2 := by
  constructor
  · rintro ⟨S⟩
    have hdim : Module.finrank ℝ LieAlgN1 = 6 := by
      rw [DoubleExt.finrank_eq, AbelianLieSpace.finrank_eq]
    have hprod : S.rankFactor * (k + 1) = 6 := S.finrank_eq.symm.trans hdim
    have hk_pos : 0 < k := S.hk
    have hrf_pos : 0 < S.rankFactor := S.hrankFactor
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 5 := by
      generalize S.rankFactor = rf at hprod hrf_pos
      rcases rf with _ | _ | _ | _ | r
      · omega
      · right; right; omega
      · right; left; omega
      · left; omega
      · exfalso; nlinarith
    rcases hk_cases with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (isEmpty_fiveSymplecticStructure_n1.false S)
  · rintro (rfl | rfl)
    · exact ⟨n1OneSymplecticStructure⟩
    · exact ⟨n1TwoSymplecticStructure⟩

/-! ### Dimension 6: Lorentz Lie algebra $\mathfrak{so}(3, 1)$ -/

/-- Carrier of the 6-dimensional Lorentz Lie algebra `𝔰𝔬(3, 1)` in the Table 4 basis
`(e₁, …, e₆)` (`main.tex:892-897`). -/
@[ext]
structure SO31LieAlgebra where
  /-- Coordinate vector in `Fin 6 → ℝ`. -/
  vec : Fin 6 → ℝ

namespace SO31LieAlgebra

instance : Zero SO31LieAlgebra := ⟨⟨0⟩⟩
instance : Add SO31LieAlgebra := ⟨fun x y ↦ ⟨x.vec + y.vec⟩⟩
instance : Neg SO31LieAlgebra := ⟨fun x ↦ ⟨-x.vec⟩⟩
instance : Sub SO31LieAlgebra := ⟨fun x y ↦ ⟨x.vec - y.vec⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S SO31LieAlgebra := ⟨fun c x ↦ ⟨c • x.vec⟩⟩

@[simp] lemma zero_vec : (0 : SO31LieAlgebra).vec = 0 := (rfl)
@[simp] lemma add_vec (x y : SO31LieAlgebra) : (x + y).vec = x.vec + y.vec := (rfl)
@[simp] lemma neg_vec (x : SO31LieAlgebra) : (-x).vec = -x.vec := (rfl)
@[simp] lemma sub_vec (x y : SO31LieAlgebra) : (x - y).vec = x.vec - y.vec := (rfl)
@[simp] lemma smul_vec {S : Type*} [SMul S ℝ] (c : S) (x : SO31LieAlgebra) :
    (c • x).vec = c • x.vec := (rfl)

instance : AddCommGroup SO31LieAlgebra where
  add_assoc _ _ _ := SO31LieAlgebra.ext (add_assoc _ _ _)
  zero_add _ := SO31LieAlgebra.ext (zero_add _)
  add_zero _ := SO31LieAlgebra.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := SO31LieAlgebra.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := SO31LieAlgebra.ext (sub_eq_add_neg _ _)
  add_comm _ _ := SO31LieAlgebra.ext (add_comm _ _)

instance : Module ℝ SO31LieAlgebra where
  one_smul _ := SO31LieAlgebra.ext (one_smul ℝ _)
  mul_smul r s _ := SO31LieAlgebra.ext (mul_smul r s _)
  smul_zero r := SO31LieAlgebra.ext (smul_zero r)
  smul_add r _ _ := SO31LieAlgebra.ext (smul_add r _ _)
  add_smul r s _ := SO31LieAlgebra.ext (add_smul r s _)
  zero_smul _ := SO31LieAlgebra.ext (zero_smul ℝ _)

/-- Linear equivalence `SO31LieAlgebra ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
def equivFun : SO31LieAlgebra ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x := x.vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Standard basis `(e₁, …, e₆)` of `SO31LieAlgebra`. -/
def stdBasis : Module.Basis (Fin 6) ℝ SO31LieAlgebra :=
  Module.Basis.ofEquivFun equivFun

instance : FiniteDimensional ℝ SO31LieAlgebra :=
  Module.Finite.equiv equivFun.symm

lemma finrank_eq : Module.finrank ℝ SO31LieAlgebra = 6 := by
  rw [equivFun.finrank_eq, Module.finrank_fin_fun]

/-- Lie bracket of `𝔰𝔬(3, 1)` matching Table 4 (`main.tex:892-897`). -/
instance : Bracket SO31LieAlgebra SO31LieAlgebra where
  bracket u v :=
    ⟨![u.vec 1 * v.vec 2 - u.vec 2 * v.vec 1 - u.vec 3 * v.vec 4 + u.vec 4 * v.vec 3,
       u.vec 2 * v.vec 0 - u.vec 0 * v.vec 2 - u.vec 3 * v.vec 5 + u.vec 5 * v.vec 3,
       u.vec 0 * v.vec 1 - u.vec 1 * v.vec 0 - u.vec 4 * v.vec 5 + u.vec 5 * v.vec 4,
       u.vec 4 * v.vec 0 - u.vec 0 * v.vec 4 + u.vec 5 * v.vec 1 - u.vec 1 * v.vec 5,
       u.vec 0 * v.vec 3 - u.vec 3 * v.vec 0 + u.vec 5 * v.vec 2 - u.vec 2 * v.vec 5,
       u.vec 1 * v.vec 3 - u.vec 3 * v.vec 1 + u.vec 2 * v.vec 4 - u.vec 4 * v.vec 2]⟩

@[simp]
lemma vec_lie (u v : SO31LieAlgebra) :
    (⁅u, v⁆).vec =
      ![u.vec 1 * v.vec 2 - u.vec 2 * v.vec 1 - u.vec 3 * v.vec 4 + u.vec 4 * v.vec 3,
        u.vec 2 * v.vec 0 - u.vec 0 * v.vec 2 - u.vec 3 * v.vec 5 + u.vec 5 * v.vec 3,
        u.vec 0 * v.vec 1 - u.vec 1 * v.vec 0 - u.vec 4 * v.vec 5 + u.vec 5 * v.vec 4,
        u.vec 4 * v.vec 0 - u.vec 0 * v.vec 4 + u.vec 5 * v.vec 1 - u.vec 1 * v.vec 5,
        u.vec 0 * v.vec 3 - u.vec 3 * v.vec 0 + u.vec 5 * v.vec 2 - u.vec 2 * v.vec 5,
        u.vec 1 * v.vec 3 - u.vec 3 * v.vec 1 + u.vec 2 * v.vec 4 - u.vec 4 * v.vec 2] := (rfl)

instance : LieRing SO31LieAlgebra where
  add_lie x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_add x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_self x := by ext i; fin_cases i <;> simp <;> ring
  leibniz_lie x y z := by ext i; fin_cases i <;> simp <;> ring

instance : LieAlgebra ℝ SO31LieAlgebra where
  lie_smul c x y := by ext i; fin_cases i <;> simp <;> ring

/-- Invariant signature-(3,3) metric `diag(1, 1, 1, -1, -1, -1)` on `𝔰𝔬(3, 1)` (`main.tex:893-895`).
-/
def metric : LinearMap.BilinForm ℝ SO31LieAlgebra where
  toFun u :=
    { toFun v := u.vec 0 * v.vec 0 + u.vec 1 * v.vec 1 + u.vec 2 * v.vec 2 -
        u.vec 3 * v.vec 3 - u.vec 4 * v.vec 4 - u.vec 5 * v.vec 5
      map_add' v₁ v₂ := by simp; ring
      map_smul' c v := by simp; ring }
  map_add' u₁ u₂ := by ext v; simp; ring
  map_smul' c u := by ext v; simp; ring

instance : IsQuadraticLieForm metric where
  isSymm := ⟨fun u v ↦ by simp [metric]; ring⟩
  nondegenerate := by
    have hsep : metric.SeparatingLeft := by
      intro u hu
      ext i
      fin_cases i
      · simpa [metric] using hu ⟨![1, 0, 0, 0, 0, 0]⟩
      · simpa [metric] using hu ⟨![0, 1, 0, 0, 0, 0]⟩
      · simpa [metric] using hu ⟨![0, 0, 1, 0, 0, 0]⟩
      · have h := hu ⟨![0, 0, 0, 1, 0, 0]⟩; simp [metric] at h ⊢; linarith
      · have h := hu ⟨![0, 0, 0, 0, 1, 0]⟩; simp [metric] at h ⊢; linarith
      · have h := hu ⟨![0, 0, 0, 0, 0, 1]⟩; simp [metric] at h ⊢; linarith
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
      rw [show metric v u = metric u v by simp [metric]; ring]; exact hv u⟩
  lieInvariant x y z := by simp [metric]; ring

/-- Invariant complex structure `J` on `𝔰𝔬(3, 1)` (`J(e₁, e₂, e₃) = (e₆, -e₅, e₄)`, `J² = -id`)
realizing `𝔰𝔬(3, 1) ≅ 𝔰𝔩(2, ℂ)_ℝ`. -/
def complexStruct : SO31LieAlgebra ≃ₗ[ℝ] SO31LieAlgebra where
  toFun x := ⟨![-x.vec 5, x.vec 4, -x.vec 3, x.vec 2, -x.vec 1, x.vec 0]⟩
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  invFun x := ⟨![x.vec 5, -x.vec 4, x.vec 3, -x.vec 2, x.vec 1, -x.vec 0]⟩
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

lemma complexStruct_sq (x : SO31LieAlgebra) :
    complexStruct (complexStruct x) = -x := by
  ext i; fin_cases i <;> simp [complexStruct]

lemma lie_complexStruct_right (x y : SO31LieAlgebra) :
    ⁅x, complexStruct y⁆ = complexStruct ⁅x, y⁆ := by
  ext i; fin_cases i <;> simp [complexStruct] <;> ring

lemma lie_complexStruct_left (x y : SO31LieAlgebra) :
    ⁅complexStruct x, y⁆ = complexStruct ⁅x, y⁆ := by
  ext i; fin_cases i <;> simp [complexStruct] <;> ring

/-- `SO31LieAlgebra` is a simple real Lie algebra. -/
instance instIsSimple : LieAlgebra.IsSimple ℝ SO31LieAlgebra where
  eq_bot_or_eq_top I := by
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨z, hzI, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun h ↦ hbot ((LieSubmodule.toSubmodule_eq_bot _).mp h))
      let e : Fin 6 → SO31LieAlgebra := fun i ↦ ⟨Pi.single i 1⟩
      have hspan_top : (∀ i : Fin 6, e i ∈ I) → I = ⊤ := fun hall ↦ by
        rw [eq_top_iff]
        intro x _
        have hx : x = x.vec 0 • e 0 + x.vec 1 • e 1 + x.vec 2 • e 2 +
            x.vec 3 • e 3 + x.vec 4 • e 4 + x.vec 5 • e 5 := by
          ext i; fin_cases i <;> simp [e]
        rw [hx]
        exact add_mem (add_mem (add_mem (add_mem (add_mem
          (I.smul_mem _ (hall 0)) (I.smul_mem _ (hall 1)))
          (I.smul_mem _ (hall 2))) (I.smul_mem _ (hall 3)))
          (I.smul_mem _ (hall 4))) (I.smul_mem _ (hall 5))
      have hall_of_e0 : e 0 ∈ I → I = ⊤ := fun h0 ↦ hspan_top fun i ↦ by
        have h2 : e 2 ∈ I := by
          have hm := I.lie_mem (x := e 1) h0
          have heq : ⁅e 1, e 0⁆ = -e 2 := by ext j; fin_cases j <;> simp [e]
          rw [heq] at hm; exact neg_mem_iff.mp hm
        have h1 : e 1 ∈ I := by
          have hm := I.lie_mem (x := e 2) h0
          have heq : ⁅e 2, e 0⁆ = e 1 := by ext j; fin_cases j <;> simp [e]
          rwa [heq] at hm
        have h4 : e 4 ∈ I := by
          have hm := I.lie_mem (x := e 3) h0
          have heq : ⁅e 3, e 0⁆ = -e 4 := by ext j; fin_cases j <;> simp [e]
          rw [heq] at hm; exact neg_mem_iff.mp hm
        have h3 : e 3 ∈ I := by
          have hm := I.lie_mem (x := e 4) h0
          have heq : ⁅e 4, e 0⁆ = e 3 := by ext j; fin_cases j <;> simp [e]
          rwa [heq] at hm
        have h5 : e 5 ∈ I := by
          have hm := I.lie_mem (x := e 1) h3
          have heq : ⁅e 1, e 3⁆ = e 5 := by ext j; fin_cases j <;> simp [e]
          rwa [heq] at hm
        fin_cases i <;> assumption
      have h05_of_nz : ∀ w ∈ I, (w.vec 0 ≠ 0 ∨ w.vec 5 ≠ 0) →
          w.vec 1 = 0 → w.vec 2 = 0 → w.vec 3 = 0 → w.vec 4 = 0 → I = ⊤ := by
        intro w hw hnz hw1 hw2 hw3 hw4
        let a := w.vec 0
        let b := w.vec 5
        have hab_pos : 0 < a ^ 2 + b ^ 2 := by
          rcases hnz with ha | hb
          · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
          · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
        have hw_eq : w = a • e 0 + b • e 5 := by
          ext j; fin_cases j <;> simp [e, a, b, hw1, hw2, hw3, hw4]
        have hm2 : ⁅e 4, ⁅e 1, w⁆⁆ ∈ I := I.lie_mem (x := e 4) (I.lie_mem (x := e 1) hw)
        have heq2 : ⁅e 4, ⁅e 1, w⁆⁆ = (-b) • e 0 + a • e 5 := by
          rw [hw_eq]; ext j; fin_cases j <;> simp [e]
        have he0_comb : (a ^ 2 + b ^ 2) • e 0 = a • w - b • ⁅e 4, ⁅e 1, w⁆⁆ := by
          rw [heq2, hw_eq]; ext j; fin_cases j <;> simp [e] <;> ring
        have hmem0 : (a ^ 2 + b ^ 2) • e 0 ∈ I := by
          rw [he0_comb]; exact sub_mem (I.smul_mem a hw) (I.smul_mem b hm2)
        have he0 := I.smul_mem (a ^ 2 + b ^ 2)⁻¹ hmem0
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hab_pos), one_smul] at he0
        exact hall_of_e0 he0
      by_cases h14 : z.vec 1 ≠ 0 ∨ z.vec 4 ≠ 0
      · let w' := ⁅e 1, ⁅e 0, z⁆⁆
        have hw'I : w' ∈ I := I.lie_mem (x := e 1) (I.lie_mem (x := e 0) hzI)
        have hw'_vec : w' = z.vec 1 • e 0 + (-z.vec 4) • e 5 := by
          ext j; fin_cases j <;> simp [w', e]
        exact h05_of_nz w' hw'I (by
          rw [hw'_vec]; rcases h14 with h1 | h4
          · left; simp [e, h1]
          · right; simp [e, h4])
          (by rw [hw'_vec]; simp [e]) (by rw [hw'_vec]; simp [e])
          (by rw [hw'_vec]; simp [e]) (by rw [hw'_vec]; simp [e])
      · push Not at h14
        by_cases h23 : z.vec 2 ≠ 0 ∨ z.vec 3 ≠ 0
        · let w' := ⁅e 2, ⁅e 0, z⁆⁆
          have hw'I : w' ∈ I := I.lie_mem (x := e 2) (I.lie_mem (x := e 0) hzI)
          have hw'_vec : w' = z.vec 2 • e 0 + z.vec 3 • e 5 := by
            ext j; fin_cases j <;> simp [w', e]
          exact h05_of_nz w' hw'I (by
            rw [hw'_vec]; rcases h23 with h2 | h3
            · left; simp [e, h2]
            · right; simp [e, h3])
            (by rw [hw'_vec]; simp [e]) (by rw [hw'_vec]; simp [e])
            (by rw [hw'_vec]; simp [e]) (by rw [hw'_vec]; simp [e])
        · push Not at h23
          have h05 : z.vec 0 ≠ 0 ∨ z.vec 5 ≠ 0 := by
            by_contra! hall
            apply hz_ne
            ext j; fin_cases j <;> simp [hall.1, hall.2, h14.1, h14.2, h23.1, h23.2]
          exact h05_of_nz z hzI h05 h14.1 h23.1 h23.2 h14.2
  non_abelian := by
    intro hab
    let x₁ : SO31LieAlgebra := ⟨![1, 0, 0, 0, 0, 0]⟩
    let x₂ : SO31LieAlgebra := ⟨![0, 1, 0, 0, 0, 0]⟩
    have h0 : (⁅x₁, x₂⁆).vec 2 = 0 := by rw [trivial_lie_zero]; rfl
    simp [x₁, x₂] at h0

/-- Dual basis `(e₁*, …, e₆*)` of `SO31LieAlgebra`. -/
def dualBasis (i : Fin 6) : Module.Dual ℝ SO31LieAlgebra where
  toFun x := x.vec i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SO31LieAlgebra

/-- `𝔰𝔬(3, 1)` possesses no 5-dimensional real Lie subalgebra (`main.tex:604`). -/
theorem not_finrank_eq_five_lieSubalgebra_so31 (H : LieSubalgebra ℝ SO31LieAlgebra) :
    Module.finrank ℝ H ≠ 5 := by
  intro hdim5
  let J := SO31LieAlgebra.complexStruct
  let V : Submodule ℝ SO31LieAlgebra := H.toSubmodule ⊓ H.toSubmodule.map J.toLinearMap
  have hJ_mem_V : ∀ v ∈ V, J v ∈ V := by
    rintro v ⟨hvH, w, hwH, hJw⟩
    refine ⟨?_, ⟨v, hvH, rfl⟩⟩
    rw [← hJw]
    change J (J w) ∈ H.toSubmodule
    rw [SO31LieAlgebra.complexStruct_sq]
    exact H.toSubmodule.neg_mem hwH
  have hdim_map : Module.finrank ℝ (H.toSubmodule.map J.toLinearMap) = 5 := by
    rw [LinearEquiv.finrank_map_eq]
    exact hdim5
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H.toSubmodule
    (H.toSubmodule.map J.toLinearMap)
  have hsup_le : Module.finrank ℝ ↥(H.toSubmodule ⊔ H.toSubmodule.map J.toLinearMap) ≤ 6 :=
    (Submodule.finrank_le _).trans (le_of_eq SO31LieAlgebra.finrank_eq)
  have hdimV_ge4 : 4 ≤ Module.finrank ℝ V := by
    change 4 ≤ Module.finrank ℝ ↥(H.toSubmodule ⊓ H.toSubmodule.map J.toLinearMap)
    change Module.finrank ℝ H.toSubmodule = 5 at hdim5
    omega
  have hV_lt_H : V < H.toSubmodule := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
    have hJH : ∀ x ∈ H.toSubmodule, J x ∈ H.toSubmodule := fun x hx ↦ by
      rw [← heq] at hx; exact (hJ_mem_V x hx).1
    let fH : H.toSubmodule →ₗ[ℝ] H.toSubmodule :=
      { toFun x := ⟨J x.1, hJH x.1 x.2⟩
        map_add' x y := Subtype.ext (map_add J x.1 y.1)
        map_smul' c x := Subtype.ext (map_smul J c x.1) }
    have hfH_sq : fH * fH = -1 :=
      LinearMap.ext fun x ↦ Subtype.ext (SO31LieAlgebra.complexStruct_sq x.1)
    have hdet := congrArg LinearMap.det hfH_sq
    rw [map_mul, ← sq] at hdet
    have hdet_neg : LinearMap.det (-1 : Module.End ℝ H.toSubmodule) = -1 := by
      have hb := Module.finBasis ℝ H.toSubmodule
      have hd : Module.finrank ℝ H.toSubmodule = 5 := hdim5
      rw [← LinearMap.det_toMatrix hb]
      simp [Matrix.det_neg, hd]
      norm_num
    rw [hdet_neg] at hdet
    nlinarith [sq_nonneg (LinearMap.det fH)]
  have hdimV_lt5 : Module.finrank ℝ V < 5 := by
    have hf := Submodule.finrank_lt_finrank_of_lt hV_lt_H
    rwa [show Module.finrank ℝ H.toSubmodule = 5 from hdim5] at hf
  have hdimV : Module.finrank ℝ V = 4 := by omega
  obtain ⟨h₀, hh₀H, hh₀V⟩ : ∃ h₀ ∈ H.toSubmodule, h₀ ∉ V := by
    by_contra! hall
    exact ne_of_lt hV_lt_H (le_antisymm inf_le_left hall)
  have hlin_ind : ∀ a b : ℝ, a • h₀ + b • J h₀ ∈ V → a = 0 ∧ b = 0 := by
    intro a b hxV
    by_contra! hab
    have hpos : 0 < a ^ 2 + b ^ 2 := by
      by_cases ha : a = 0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero (hab ha))
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    have hJxV : J (a • h₀ + b • J h₀) ∈ V := hJ_mem_V _ hxV
    rw [map_add, map_smul, map_smul, SO31LieAlgebra.complexStruct_sq, smul_neg] at hJxV
    have hcomb : (a ^ 2 + b ^ 2) • h₀ =
        a • (a • h₀ + b • J h₀) - b • (a • J h₀ + -(b • h₀)) := by module
    have hm : (a ^ 2 + b ^ 2) • h₀ ∈ V := by
      rw [hcomb]; exact sub_mem (V.smul_mem a hxV) (V.smul_mem b hJxV)
    have hh₀_in := V.smul_mem (a ^ 2 + b ^ 2)⁻¹ hm
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul] at hh₀_in
    exact hh₀V hh₀_in
  let W : Submodule ℝ SO31LieAlgebra := Submodule.span ℝ {h₀, J h₀}
  have hVW_disj : Disjoint V W := by
    rw [Submodule.disjoint_def]
    intro x hxV hxW
    have hmem : ∀ z ∈ W, ∃ a b : ℝ, z = a • h₀ + b • J h₀ := fun z hz ↦ by
      refine Submodule.span_induction (p := fun z _ ↦ ∃ a b : ℝ, z = a • h₀ + b • J h₀)
        ?_ ⟨0, 0, by simp⟩
        (fun p q _ _ ⟨a₁, b₁, hp⟩ ⟨a₂, b₂, hq⟩ ↦ ⟨a₁ + a₂, b₁ + b₂, by
          rw [hp, hq, add_smul, add_smul]; abel⟩)
        (fun c p _ ⟨a, b, hp⟩ ↦ ⟨c * a, c * b, by
          rw [hp, smul_add, mul_smul, mul_smul]⟩) hz
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz
      · exact ⟨1, 0, by simp [hz]⟩
      · exact ⟨0, 1, by simp [hz]⟩
    obtain ⟨a, b, rfl⟩ := hmem x hxW
    obtain ⟨rfl, rfl⟩ := hlin_ind a b hxV
    simp
  let φ : (Fin 2 → ℝ) →ₗ[ℝ] W :=
    { toFun c := ⟨c 0 • h₀ + c 1 • J h₀, add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
      map_add' a b := Subtype.ext (by simp [add_smul]; abel)
      map_smul' r a := Subtype.ext (by simp [smul_add, mul_smul]) }
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ hc
    have h0 : φ (c₁ - c₂) = 0 := by rw [map_sub, hc, sub_self]
    have hv : (c₁ 0 - c₂ 0) • h₀ + (c₁ 1 - c₂ 1) • J h₀ = 0 := congrArg Subtype.val h0
    have hV0 : (c₁ 0 - c₂ 0) • h₀ + (c₁ 1 - c₂ 1) • J h₀ ∈ V := by
      rw [hv]; exact V.zero_mem
    obtain ⟨hd0, hd1⟩ := hlin_ind _ _ hV0
    ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have hdimW_ge2 : 2 ≤ Module.finrank ℝ W := by
    have hle := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rwa [Module.finrank_fin_fun] at hle
  have hgrassVW := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hinfVW : Module.finrank ℝ ↥(V ⊓ W) = 0 := by rw [hVW_disj.eq_bot, finrank_bot]
  have hsupVW_le : Module.finrank ℝ ↥(V ⊔ W) ≤ 6 :=
    (Submodule.finrank_le _).trans (le_of_eq SO31LieAlgebra.finrank_eq)
  have hsupVW_top : V ⊔ W = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((by omega : Module.finrank ℝ ↥(V ⊔ W) = 6).trans
      SO31LieAlgebra.finrank_eq.symm)
  have hH_lie_V : ∀ u ∈ H, ∀ v ∈ V, ⁅u, v⁆ ∈ V := by
    intro u hu v hv
    have hJv : J v ∈ V := hJ_mem_V v hv
    have h1 : ⁅u, v⁆ ∈ H := H.lie_mem hu hv.1
    have h2 : J ⁅u, v⁆ ∈ H := by
      rw [← SO31LieAlgebra.lie_complexStruct_right]
      exact H.lie_mem hu hJv.1
    refine ⟨h1, ⟨-J ⁅u, v⁆, H.neg_mem h2, ?_⟩⟩
    change J (-J ⁅u, v⁆) = ⁅u, v⁆
    rw [map_neg, SO31LieAlgebra.complexStruct_sq, neg_neg]
  have hW_lie_V : ∀ w ∈ W, ∀ v ∈ V, ⁅w, v⁆ ∈ V := fun w hw v hv ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ ⁅w, v⁆ ∈ V) ?_ (by simp [V.zero_mem])
      (fun p q _ _ hp hq ↦ by rw [add_lie]; exact add_mem hp hq)
      (fun c p _ hp ↦ by rw [smul_lie]; exact V.smul_mem c hp) hw
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · rw [hz]; exact hH_lie_V h₀ hh₀H v hv
    · rw [hz, SO31LieAlgebra.lie_complexStruct_left]
      exact hJ_mem_V _ (hH_lie_V h₀ hh₀H v hv)
  let idealV : LieIdeal ℝ SO31LieAlgebra :=
    { V with
      lie_mem {x v} hv := by
        have hx : x ∈ V ⊔ W := by rw [hsupVW_top]; exact Submodule.mem_top
        obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
        rw [add_lie]
        exact add_mem (hH_lie_V u hu.1 v hv) (hW_lie_V w hw v hv) }
  have hdimI : Module.finrank ℝ idealV.toSubmodule = 4 := hdimV
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top idealV with hbot | htop
  · have hb : idealV.toSubmodule = ⊥ := by rw [hbot]; rfl
    rw [hb, finrank_bot] at hdimI
    norm_num at hdimI
  · have ht : idealV.toSubmodule = ⊤ := by rw [htop]; rfl
    rw [ht, finrank_top, SO31LieAlgebra.finrank_eq] at hdimI
    omega

/-- Explicit 2-symplectic structure `(span{e₃, e₄, e₁ + e₅, e₂ + e₆}, θ₁, θ₂)` on `𝔰𝔬(3, 1)`
(`main.tex:601-604`). -/
def so31TwoSymplecticStructure : KSymplecticStructure 2 SO31LieAlgebra := by
  let ω := SO31LieAlgebra.dualBasis
  let θ₁ := -wedgeDual (ω 0) (ω 1) - wedgeDual (ω 0) (ω 3) + wedgeDual (ω 1) (ω 2) +
    wedgeDual (ω 2) (ω 5) - wedgeDual (ω 3) (ω 4) + wedgeDual (ω 4) (ω 5)
  let θ₂ := wedgeDual (ω 0) (ω 2) - wedgeDual (ω 0) (ω 4) + wedgeDual (ω 1) (ω 3) -
    wedgeDual (ω 1) (ω 5) + wedgeDual (ω 2) (ω 4) + wedgeDual (ω 3) (ω 5)
  have hθ₁_exact : θ₁ = exactBilinForm (-ω 0 + ω 2 + ω 4) := by
    ext u v
    simp [θ₁, exactBilinForm_apply, ω, SO31LieAlgebra.dualBasis]
    ring
  have hθ₂_exact : θ₂ = exactBilinForm (ω 1 - ω 3 - ω 5) := by
    ext u v
    simp [θ₂, exactBilinForm_apply, ω, SO31LieAlgebra.dualBasis]
    ring
  let hLie : LieSubalgebra ℝ SO31LieAlgebra :=
    { carrier := {x | x.vec 0 = x.vec 4 ∧ x.vec 1 = x.vec 5}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      smul_mem' c _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩
      lie_mem' {u v} hu hv := by
        obtain ⟨hu0, hu1⟩ := hu
        obtain ⟨hv0, hv1⟩ := hv
        refine ⟨?_, ?_⟩
        · change u.vec 1 * v.vec 2 - u.vec 2 * v.vec 1 - u.vec 3 * v.vec 4 + u.vec 4 * v.vec 3 =
            u.vec 0 * v.vec 3 - u.vec 3 * v.vec 0 + u.vec 5 * v.vec 2 - u.vec 2 * v.vec 5
          rw [hu0, hu1, hv0, hv1]; ring
        · change u.vec 2 * v.vec 0 - u.vec 0 * v.vec 2 - u.vec 3 * v.vec 5 + u.vec 5 * v.vec 3 =
            u.vec 1 * v.vec 3 - u.vec 3 * v.vec 1 + u.vec 2 * v.vec 4 - u.vec 4 * v.vec 2
          rw [hu0, hu1, hv0, hv1]; ring }
  let eH : (Fin 4 → ℝ) ≃ₗ[ℝ] hLie :=
    { toFun c := ⟨⟨![c 0, c 1, c 2, c 3, c 0, c 1]⟩, ⟨rfl, rfl⟩⟩
      map_add' a b := Subtype.ext (by ext j; fin_cases j <;> simp)
      map_smul' r a := Subtype.ext (by ext j; fin_cases j <;> simp)
      invFun z := ![z.1.vec 0, z.1.vec 1, z.1.vec 2, z.1.vec 3]
      left_inv c := by ext j; fin_cases j <;> rfl
      right_inv z := Subtype.ext <| by
        ext j
        fin_cases j
        · rfl
        · rfl
        · rfl
        · rfl
        · exact z.2.1
        · exact z.2.2 }
  refine
    { rankFactor := 2
      hk := by decide
      hrankFactor := by decide
      finrank_eq := SO31LieAlgebra.finrank_eq
      subalg := hLie
      finrank_subalg := by
        change Module.finrank ℝ hLie = 2 * 2
        rw [← eH.finrank_eq, Module.finrank_fin_fun]
      forms := ![θ₁, θ₂]
      isCocycle := fun i ↦ by
        fin_cases i
        · simpa [hθ₁_exact] using isLieTwoCocycle_exactBilinForm (-ω 0 + ω 2 + ω 4)
        · simpa [hθ₂_exact] using isLieTwoCocycle_exactBilinForm (ω 1 - ω 3 - ω 5)
      iInf_ker_eq_bot := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_iInf] at hx
        have h0 := LinearMap.mem_ker.mp (hx 0)
        have h1 := LinearMap.mem_ker.mp (hx 1)
        have a0 := LinearMap.congr_fun h0 ⟨![1, 0, 0, 0, 0, 0]⟩
        have a4 := LinearMap.congr_fun h0 ⟨![0, 0, 0, 0, 1, 0]⟩
        have a5 := LinearMap.congr_fun h0 ⟨![0, 0, 0, 0, 0, 1]⟩
        have b0 := LinearMap.congr_fun h1 ⟨![1, 0, 0, 0, 0, 0]⟩
        have b4 := LinearMap.congr_fun h1 ⟨![0, 0, 0, 0, 1, 0]⟩
        have b5 := LinearMap.congr_fun h1 ⟨![0, 0, 0, 0, 0, 1]⟩
        ext j
        fin_cases j <;>
          { simp [θ₁, θ₂, ω, SO31LieAlgebra.dualBasis] at a0 a4 a5 b0 b4 b5 ⊢; linarith }
      isotropic := fun i {u v} hu hv ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, θ₁, LinearMap.add_apply,
            LinearMap.sub_apply, LinearMap.neg_apply, wedgeDual_apply, ω,
            SO31LieAlgebra.dualBasis, LinearMap.coe_mk, AddHom.coe_mk,
            hu.1, hu.2, hv.1, hv.2]
          ring
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, θ₂,
            LinearMap.add_apply, LinearMap.sub_apply, wedgeDual_apply, ω,
            SO31LieAlgebra.dualBasis, LinearMap.coe_mk, AddHom.coe_mk,
            hu.1, hu.2, hv.1, hv.2]
          ring }

/-- `𝔰𝔬(3, 1)` admits no 1-symplectic structure (`main.tex:600`). -/
theorem isEmpty_oneSymplecticStructure_so31 :
    IsEmpty (KSymplecticStructure 1 SO31LieAlgebra) := by
  refine ⟨fun S ↦ ?_⟩
  have hnil : LieRing.IsNilpotent SO31LieAlgebra :=
    isNilpotent_of_symplecticStructure SO31LieAlgebra.metric S.toSymplecticStructure
  have hsolv : LieAlgebra.IsSolvable SO31LieAlgebra := inferInstance
  have hrad_top : LieAlgebra.radical ℝ SO31LieAlgebra = ⊤ :=
    LieAlgebra.radical_eq_top_of_isSolvable ℝ _
  have hrad_bot : LieAlgebra.radical ℝ SO31LieAlgebra = ⊥ :=
    LieAlgebra.HasTrivialRadical.radical_eq_bot
  have he0_mem : SO31LieAlgebra.stdBasis 0 ∈ (⊥ : LieIdeal ℝ SO31LieAlgebra).toSubmodule := by
    change SO31LieAlgebra.stdBasis 0 ∈ (⊥ : LieIdeal ℝ SO31LieAlgebra)
    rw [← hrad_bot, hrad_top]
    exact LieSubmodule.mem_top _
  rw [LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at he0_mem
  exact SO31LieAlgebra.stdBasis.ne_zero 0 he0_mem

/-- `𝔰𝔬(3, 1)` admits no 5-symplectic structure (`main.tex:604`). -/
theorem isEmpty_fiveSymplecticStructure_so31 :
    IsEmpty (KSymplecticStructure 5 SO31LieAlgebra) := by
  refine ⟨fun S ↦ ?_⟩
  have hprod : S.rankFactor * 6 = 6 := S.finrank_eq.symm.trans SO31LieAlgebra.finrank_eq
  have hrf : S.rankFactor = 1 := by omega
  have hdim5 : Module.finrank ℝ S.subalg = 5 := by rw [S.finrank_subalg, hrf, one_mul]
  exact not_finrank_eq_five_lieSubalgebra_so31 S.subalg hdim5

/-- Sharp classification on `𝔰𝔬(3, 1)`: a $k$-symplectic structure exists if and only if
`k = 2`. -/
theorem nonempty_kSymplecticStructure_so31_iff (k : ℕ) :
    Nonempty (KSymplecticStructure k SO31LieAlgebra) ↔ k = 2 := by
  constructor
  · rintro ⟨S⟩
    have hprod : S.rankFactor * (k + 1) = 6 := S.finrank_eq.symm.trans SO31LieAlgebra.finrank_eq
    have hk_pos : 0 < k := S.hk
    have hrf_pos : 0 < S.rankFactor := S.hrankFactor
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 5 := by
      generalize S.rankFactor = rf at hprod hrf_pos
      rcases rf with _ | _ | _ | _ | r
      · omega
      · right; right; omega
      · right; left; omega
      · left; omega
      · exfalso; nlinarith
    rcases hk_cases with rfl | rfl | rfl
    · exact False.elim (isEmpty_oneSymplecticStructure_so31.false S)
    · rfl
    · exact False.elim (isEmpty_fiveSymplecticStructure_so31.false S)
  · rintro rfl
    exact ⟨so31TwoSymplecticStructure⟩

end Papers.arxiv_2302_09660
