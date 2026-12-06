module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, "Nonlinear Boundary
   Conditions for Initial Boundary Value Problems with Applications in Computational Fluid
   Dynamics", arXiv:2306.01297, https://arxiv.org/abs/2306.01297, DOI:
   https://doi.org/10.1016/j.jcp.2023.112685. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01297.EnergyMethod
public import PaperLib.LinearAlgebra.Matrix.AlbertSchur
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Nonlinear Boundary Condition Theory and Block Diagonalization

Formalizes Section 4 (`BC_theory`) of Jan Nordström, "Nonlinear Boundary Conditions for Initial
Boundary Value Problems with Applications in Computational Fluid Dynamics" (`arXiv:2306.01297v2`,
`BC_CFD_NEW_VISC_V10.tex`): rotated characteristic variables and Sylvester inertia, the linear
Dirichlet digression (Subsection 4.1), spectral Neumann series and the general nonlinear boundary
condition lemma (Subsection 4.2, Lemma 4.2 `lemma:GenBC`), continuous strong and weak lifting IBVP
energy bounds, and viscous second-derivative block diagonalization with rank-deficiency reduction
(Subsection 4.3).

## Source correspondence

* `arXiv:2306.01297v2` (`BC_CFD_NEW_VISC_V10.tex`): Section 4 (`BC_theory`), Remark 4.1
  (`Sylvester`), Subsection 4.1 (`summary_BC_theory`), Subsection 4.2 Lemma 4.2 (`lemma:GenBC`)
  and Eq. (4.16) (`Gen_BC_form_expanded`), and Subsection 4.3 (`nonlinear_BC_visc`).
-/

public section
noncomputable section
namespace Papers.arxiv_2306_01297

open Filter Matrix MeasureTheory Set TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Interval

/-! ### 1. Rotated Variables, Diagonal Splitting, and Sylvester Inertia -/

section RotatedVariables
variable {n mPos mNeg : ℕ}

/-- Entrywise square-root diagonal matrix `diag(√(d_i))`. -/
@[expose] def sqrtDiagMat {m : ℕ} (d : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (d i))
theorem sqrtDiagMat_def {m : ℕ} (d : Fin m → ℝ) :
    sqrtDiagMat d = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := rfl
@[simp, grind =] theorem sqrtDiagMat_apply {m : ℕ} (d : Fin m → ℝ) (i j : Fin m) :
    sqrtDiagMat d i j = if i = j then Real.sqrt (d i) else 0 := by
  simp [sqrtDiagMat, Matrix.diagonal_apply]
/-- Symmetry of the diagonal square-root matrix `sqrtDiagMat d`. -/
theorem sqrtDiagMat_isSymm {m : ℕ} (d : Fin m → ℝ) : (sqrtDiagMat d).IsSymm :=
  Matrix.isSymm_diagonal _
/-- Squaring `sqrtDiagMat d` recovers `Matrix.diagonal d` when `0 ≤ d`. -/
theorem sqrtDiagMat_sq {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) :
    sqrtDiagMat d * sqrtDiagMat d = Matrix.diagonal d := by
  rw [sqrtDiagMat, Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hd i)

/-- Quadratic form identity `(√D w)ᵀ (√D w) = wᵀ D w` for nonnegative `d`. -/
theorem dotProduct_sqrtDiagMat_mulVec {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (w : Fin m → ℝ) :
    (sqrtDiagMat d *ᵥ w) ⬝ᵥ (sqrtDiagMat d *ᵥ w) = w ⬝ᵥ (Matrix.diagonal d *ᵥ w) := by
  simp only [sqrtDiagMat, Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc Real.sqrt (d i) * w i * (Real.sqrt (d i) * w i)
      = (Real.sqrt (d i) * Real.sqrt (d i)) * (w i * w i) := by ring
    _ = w i * (d i * w i) := by rw [Real.mul_self_sqrt (hd i)]; ring

/-- Symmetric-part reformulation of a real quadratic form:
`uᵀ A u = uᵀ ((A + Aᵀ) / 2) u`. -/
theorem quadForm_eq_symmPart (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    u ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ u) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, add_mulVec, dotProduct_add,
    Matrix.dotProduct_transpose_mulVec, dotProduct_comm u]; ring

/-- Quadratic form expansion for `fromBlocks A B C D` evaluated on `Sum.elim x y`. -/
theorem dotProduct_fromBlocks_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (C : Matrix β α ℝ) (D : Matrix β β ℝ)
    (x : α → ℝ) (y : β → ℝ) :
    Sum.elim x y ⬝ᵥ (Matrix.fromBlocks A B C D *ᵥ Sum.elim x y) =
      x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (B *ᵥ y) + y ⬝ᵥ (C *ᵥ x) + y ⬝ᵥ (D *ᵥ y) := by
  simp only [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  change (∑ i, x i * (A *ᵥ x) i + ∑ i, x i * (B *ᵥ y) i) +
      (∑ j, y j * (C *ᵥ x) j + ∑ j, y j * (D *ᵥ y) j) = _; ring

private lemma dotProduct_mulVec_quad {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec]

private lemma dotProduct_quadForm_split_eq {lamPos : Fin mPos → ℝ} {lamNeg : Fin mNeg → ℝ}
    (hPos : ∀ i, 0 ≤ lamPos i) (hNeg : ∀ j, lamNeg j ≤ 0)
    (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ) :
    wPos ⬝ᵥ (Matrix.diagonal lamPos *ᵥ wPos) + wNeg ⬝ᵥ (Matrix.diagonal lamNeg *ᵥ wNeg) =
      (sqrtDiagMat lamPos *ᵥ wPos) ⬝ᵥ (sqrtDiagMat lamPos *ᵥ wPos) -
        (sqrtDiagMat (-lamNeg) *ᵥ wNeg) ⬝ᵥ (sqrtDiagMat (-lamNeg) *ᵥ wNeg) := by
  rw [dotProduct_sqrtDiagMat_mulVec hPos,
    dotProduct_sqrtDiagMat_mulVec (d := -lamNeg) (fun j ↦ neg_nonneg.mpr (hNeg j)),
    show Matrix.diagonal (-lamNeg) = -Matrix.diagonal lamNeg by
      ext i j; by_cases h : i = j <;> simp [h],
    Matrix.neg_mulVec, dotProduct_neg, sub_neg_eq_add]

/-- Square-root splitting of a congruence-diagonalized boundary quadratic form:
`uᵀ Atilde u = ‖√Λ⁺ w⁺‖² - ‖√|Λ⁻| w⁻‖²`. -/
theorem quadForm_congruence_split (Atilde : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin mPos ⊕ Fin mNeg) ℝ) {lamPos : Fin mPos → ℝ} {lamNeg : Fin mNeg → ℝ}
    (hPos : ∀ i, 0 ≤ lamPos i) (hNeg : ∀ j, lamNeg j ≤ 0)
    (hdiag : Tᵀ * Atilde * T =
      Matrix.fromBlocks (Matrix.diagonal lamPos) 0 0 (Matrix.diagonal lamNeg))
    (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ) (u : Fin n → ℝ)
    (hu : u = T *ᵥ Sum.elim wPos wNeg) :
    u ⬝ᵥ (Atilde *ᵥ u) =
      (sqrtDiagMat lamPos *ᵥ wPos) ⬝ᵥ (sqrtDiagMat lamPos *ᵥ wPos) -
        (sqrtDiagMat (-lamNeg) *ᵥ wNeg) ⬝ᵥ (sqrtDiagMat (-lamNeg) *ᵥ wNeg) := by
  rw [hu, dotProduct_mulVec_quad, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag,
    dotProduct_fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, dotProduct_zero,
    dotProduct_zero, add_zero, add_zero, dotProduct_quadForm_split_eq hPos hNeg]

private def coordSubmodule (p : Fin n → Prop) : Submodule ℝ (Fin n → ℝ) where
  carrier := {w | ∀ i, ¬ p i → w i = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' _ _ hx i hi := by simp [hx i hi]

private lemma finrank_map_coordSubmodule {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T)
    (p : Fin n → Prop) [DecidablePred p] :
    Module.finrank ℝ ((coordSubmodule p).map (Matrix.toLin' T)) =
      Fintype.card {i : Fin n // p i} := by
  have hTinj : Function.Injective (Matrix.toLin' T) := fun x y hxy ↦ by
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT)] using
      congrArg (fun z ↦ T⁻¹ *ᵥ z) hxy
  let e : coordSubmodule p ≃ₗ[ℝ] ({i : Fin n // p i} → ℝ) :=
    { toFun := fun w i ↦ w.1 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun i ↦ if h : p i then f ⟨i, h⟩ else 0, fun i hi ↦ by simp [hi]⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        ext i; dsimp; split_ifs with h <;> first | rfl | exact (hw i h).symm
      right_inv := fun f ↦ by ext ⟨i, hi⟩; simp [hi] }
  rw [(Submodule.equivMapOfInjective (Matrix.toLin' T) hTinj _).symm.finrank_eq, e.finrank_eq,
    Module.finrank_pi]

private lemma sylvester_neg_count_le {A T Q : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) (hQ : IsUnit Q) {lam mu : Fin n → ℝ}
    (hTdiag : Tᵀ * A * T = Matrix.diagonal lam) (hQdiag : Qᵀ * A * Q = Matrix.diagonal mu) :
    Fintype.card {i : Fin n // lam i < 0} ≤ Fintype.card {j : Fin n // mu j < 0} := by
  let U₁ := (coordSubmodule (fun i ↦ lam i < 0)).map (Matrix.toLin' T)
  let U₂ := (coordSubmodule (fun j ↦ ¬ mu j < 0)).map (Matrix.toLin' Q)
  have hq : ∀ {M : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ},
      Mᵀ * A * M = Matrix.diagonal d → ∀ w, (M *ᵥ w) ⬝ᵥ (A *ᵥ (M *ᵥ w)) = ∑ i, d i * (w i * w i) :=
    fun hd w ↦ by
      rw [dotProduct_mulVec_quad, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hd]
      simp only [Matrix.mulVec_diagonal, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinf : U₁ ⊓ U₂ = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨⟨w, hw, rfl⟩, ⟨v, hv, hvx⟩⟩; rw [Submodule.mem_bot]; by_contra hx0
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, w i₀ ≠ 0 := by
      by_contra h; push Not at h
      exact hx0 (by ext a; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, h])
    have hlt : (Matrix.toLin' T w) ⬝ᵥ (A *ᵥ Matrix.toLin' T w) < 0 := by
      rw [Matrix.toLin'_apply, hq hTdiag]
      have hlam₀ : lam i₀ < 0 := by by_contra h; exact hi₀ (hw i₀ h)
      simpa using Finset.sum_lt_sum (s := Finset.univ)
        (f := fun i ↦ lam i * (w i * w i)) (g := fun _ ↦ (0 : ℝ))
        (fun i _ ↦ by
          by_cases hi : lam i < 0
          · exact mul_nonpos_of_nonpos_of_nonneg hi.le (mul_self_nonneg (w i))
          · simp [hw i hi])
        ⟨i₀, Finset.mem_univ i₀, mul_neg_of_neg_of_pos hlam₀ (mul_self_pos.mpr hi₀)⟩
    have hge : 0 ≤ (Matrix.toLin' Q v) ⬝ᵥ (A *ᵥ Matrix.toLin' Q v) := by
      rw [Matrix.toLin'_apply, hq hQdiag]; refine Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hj : mu j < 0
      · simp [hv j (not_not.mpr hj)]
      · exact mul_nonneg (not_lt.mp hj) (mul_self_nonneg (v j))
    rw [hvx] at hge; linarith
  have hsum_le : Module.finrank ℝ U₁ + Module.finrank ℝ U₂ ≤ n := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    rw [hinf, finrank_bot, add_zero] at h1; rw [← h1]
    simpa [Module.finrank_pi] using Submodule.finrank_le (U₁ ⊔ U₂)
  rw [finrank_map_coordSubmodule hT, finrank_map_coordSubmodule hQ] at hsum_le
  have hcompl := Fintype.card_subtype_compl (p := fun j : Fin n ↦ mu j < 0)
  have hle_n := Fintype.card_subtype_le (p := fun j : Fin n ↦ mu j < 0)
  simp only [Fintype.card_fin] at hcompl hle_n; omega

/-- **Sylvester's law of inertia for negative entries**: any two nonsingular congruence
diagonalizations `Tᵀ A T = diag(lam)` and `Qᵀ A Q = diag(mu)` have the same number of strictly
negative diagonal entries. -/
theorem sylvester_neg_count_eq {A T Q : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) (hQ : IsUnit Q) {lam mu : Fin n → ℝ}
    (hTdiag : Tᵀ * A * T = Matrix.diagonal lam) (hQdiag : Qᵀ * A * Q = Matrix.diagonal mu) :
    Fintype.card {i : Fin n // lam i < 0} = Fintype.card {j : Fin n // mu j < 0} :=
  le_antisymm (sylvester_neg_count_le hT hQ hTdiag hQdiag)
    (sylvester_neg_count_le hQ hT hQdiag hTdiag)

end RotatedVariables

/-! ### 2. Linear Dirichlet Boundary Condition Digression (Section 3.1) -/

/-- Pointwise linear Dirichlet boundary bound: specifying `w⁻ = g` yields
`-(Gᵀ G) ≤ (w⁺)ᵀ Λ⁺ w⁺ + (w⁻)ᵀ Λ⁻ w⁻` with `G = √|Λ⁻| g`. -/
theorem linear_dirichlet_strong_bound {mPos mNeg : ℕ}
    {lamPos : Fin mPos → ℝ} {lamNeg : Fin mNeg → ℝ}
    (hPos : ∀ i, 0 ≤ lamPos i) (hNeg : ∀ j, lamNeg j ≤ 0)
    (wPos : Fin mPos → ℝ) (wNeg g : Fin mNeg → ℝ) (hbc : wNeg = g) :
    -((sqrtDiagMat (-lamNeg) *ᵥ g) ⬝ᵥ (sqrtDiagMat (-lamNeg) *ᵥ g)) ≤
      wPos ⬝ᵥ (Matrix.diagonal lamPos *ᵥ wPos) + wNeg ⬝ᵥ (Matrix.diagonal lamNeg *ᵥ wNeg) := by
  rw [dotProduct_quadForm_split_eq hPos hNeg, hbc]
  have h1 : 0 ≤ (sqrtDiagMat lamPos *ᵥ wPos) ⬝ᵥ (sqrtDiagMat lamPos *ᵥ wPos) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  linarith

/-! ### 3. Neumann Series and General Nonlinear Boundary Condition Theory -/
section GeneralNonlinearBC
variable {mPos mNeg p : ℕ}

/-- Weak homogeneous boundary matrix condition `I - Rᵀ R ≥ 0`. -/
@[expose] def WeakRCondition (R : Matrix (Fin mNeg) (Fin mPos) ℝ) : Prop := (1 - Rᵀ * R).PosSemidef
@[simp, grind =] theorem weakRCondition_iff (R : Matrix (Fin mNeg) (Fin mPos) ℝ) :
    WeakRCondition R ↔ (1 - Rᵀ * R).PosSemidef := Iff.rfl
/-- Strict inhomogeneous boundary matrix condition `I - Rᵀ R > 0`. -/
@[expose] def StrongRCondition (R : Matrix (Fin mNeg) (Fin mPos) ℝ) : Prop := (1 - Rᵀ * R).PosDef
@[simp, grind =] theorem strongRCondition_iff (R : Matrix (Fin mNeg) (Fin mPos) ℝ) :
    StrongRCondition R ↔ (1 - Rᵀ * R).PosDef := Iff.rfl
/-- Positive definiteness of `I - Rᵀ R` implies positive semidefiniteness. -/
theorem StrongRCondition.weak {R : Matrix (Fin mNeg) (Fin mPos) ℝ} (hR : StrongRCondition R) :
    WeakRCondition R := hR.posSemidef
/-- Inhomogeneous scaling condition `I - Sᵀ S - (Rᵀ S)ᵀ (∑_{k=0}^∞ (Rᵀ R)^k) (Rᵀ S) ≥ 0`. -/
@[expose]
def SCondition (R : Matrix (Fin mNeg) (Fin mPos) ℝ) (S : Matrix (Fin mNeg) (Fin p) ℝ) : Prop :=
  (1 - Sᵀ * S - (Rᵀ * S)ᵀ * (∑' k : ℕ, (Rᵀ * R) ^ k) * (Rᵀ * S)).PosSemidef
theorem sCondition_iff (R : Matrix (Fin mNeg) (Fin mPos) ℝ) (S : Matrix (Fin mNeg) (Fin p) ℝ) :
    SCondition R S ↔
      (1 - Sᵀ * S - (Rᵀ * S)ᵀ * (∑' k : ℕ, (Rᵀ * R) ^ k) * (Rᵀ * S)).PosSemidef := Iff.rfl

/-- **Spectral Neumann series identity**: whenever `1 - Rᵀ R` is positive definite,
`∑_{k=0}^∞ (Rᵀ R)^k` converges to `(1 - Rᵀ R)⁻¹`. -/
theorem neumannSeries_hasSum {R : Matrix (Fin mNeg) (Fin mPos) ℝ} (hR : StrongRCondition R) :
    HasSum (fun k : ℕ ↦ (Rᵀ * R) ^ k) (1 - Rᵀ * R)⁻¹ := by
  let M : Matrix (Fin mPos) (Fin mPos) ℝ := Rᵀ * R
  have hM_psd : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self R
  have hM_herm := hM_psd.isHermitian; let e := hM_herm.eigenvalues
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin mPos) (Fin mPos) ℝ) hM_herm.eigenvectorUnitary
  have hM_spec : M = Φ (Matrix.diagonal e) := by simpa [Φ, e] using hM_herm.spectral_theorem
  have h1M_spec : 1 - M = Φ (Matrix.diagonal (fun i ↦ 1 - e i)) := by
    rw [hM_spec, ← map_one Φ, ← map_sub Φ]; congr 1; ext i j; by_cases h : i = j <;> simp [h]
  have he_lt_one : ∀ i, e i < 1 := fun i ↦ by
    have hdiag_pd : (Matrix.diagonal (fun i ↦ 1 - e i)).PosDef := by
      have h1M_pd : (1 - M).PosDef := hR; rw [h1M_spec] at h1M_pd
      simpa [Φ, Unitary.conjStarAlgAut_apply,
        Unitary.isUnit_coe.posDef_star_right_conjugate_iff] using h1M_pd
    linarith [(Matrix.posDef_diagonal_iff.mp hdiag_pd) i]
  have hdiag_sum : HasSum (fun k : ℕ ↦ Matrix.diagonal (fun i : Fin mPos ↦ e i ^ k))
      (Matrix.diagonal (fun i : Fin mPos ↦ (1 - e i)⁻¹)) :=
    (Pi.hasSum.mpr fun i ↦
      hasSum_geometric_of_lt_one (hM_psd.eigenvalues_nonneg i) (he_lt_one i)).matrix_diagonal
  have hpow : ∀ k : ℕ, M ^ k = Φ (Matrix.diagonal (fun i ↦ e i ^ k)) := fun k ↦ by
    rw [hM_spec, ← map_pow Φ, Matrix.diagonal_pow]; rfl
  have hinv : Φ (Matrix.diagonal (fun i ↦ (1 - e i)⁻¹)) = (1 - M)⁻¹ := by
    symm; refine Matrix.inv_eq_right_inv ?_
    rw [h1M_spec, ← map_mul Φ, Matrix.diagonal_mul_diagonal,
      show Matrix.diagonal (fun i ↦ (1 - e i) * (1 - e i)⁻¹) = 1 by
        ext i j; by_cases h : i = j
        · subst h; simp [sub_ne_zero.mpr (ne_of_gt (he_lt_one i))]
        · simp [h], map_one Φ]
  have hsum_Φ : HasSum (fun k : ℕ ↦ Φ (Matrix.diagonal (fun i ↦ e i ^ k)))
      (Φ (Matrix.diagonal (fun i ↦ (1 - e i)⁻¹))) :=
    hdiag_sum.map Φ.toAddMonoidHom ((continuous_const.mul continuous_id).mul continuous_const)
  simpa only [M, ← hpow, hinv] using hsum_Φ

/-- Summability of the Neumann series `∑ (Rᵀ R)^k` under `StrongRCondition R`. -/
theorem neumannSeries_summable {R : Matrix (Fin mNeg) (Fin mPos) ℝ} (hR : StrongRCondition R) :
    Summable (fun k : ℕ ↦ (Rᵀ * R) ^ k) := (neumannSeries_hasSum hR).summable
/-- Neumann series sum identity `∑' k, (Rᵀ R)^k = (1 - Rᵀ R)⁻¹`. -/
theorem neumannSeries_eq_inv_one_sub {R : Matrix (Fin mNeg) (Fin mPos) ℝ}
    (hR : StrongRCondition R) :
    ∑' k : ℕ, (Rᵀ * R) ^ k = (1 - Rᵀ * R)⁻¹ := (neumannSeries_hasSum hR).tsum_eq

/-- Under `StrongRCondition R`, `SCondition R S` equals the Schur-complement condition. -/
theorem sCondition_iff_inv {R : Matrix (Fin mNeg) (Fin mPos) ℝ} (hR : StrongRCondition R)
    (S : Matrix (Fin mNeg) (Fin p) ℝ) :
    SCondition R S ↔ (1 - Sᵀ * S - (Rᵀ * S)ᵀ * (1 - Rᵀ * R)⁻¹ * (Rᵀ * S)).PosSemidef := by
  rw [sCondition_iff, neumannSeries_eq_inv_one_sub hR]

/-- Equivalence between `SCondition R S` and PSD of the `2 × 2` boundary block matrix, proved
via Schur complement (`Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁`). -/
theorem genBC_blockMatrix_posSemidef_iff {R : Matrix (Fin mNeg) (Fin mPos) ℝ}
    (hR : StrongRCondition R) (S : Matrix (Fin mNeg) (Fin p) ℝ) :
    (Matrix.fromBlocks (1 - Rᵀ * R) (-(Rᵀ * S)) (-(Sᵀ * R)) (1 - Sᵀ * S)).PosSemidef ↔
      SCondition R S := by
  have h21 : (-(Rᵀ * S))ᴴ = -(Sᵀ * R) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hschur := Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ hR (-(Rᵀ * S)) (1 - Sᵀ * S)
  rw [h21] at hschur; rw [hschur, sCondition_iff_inv hR S]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose]
/-- Positive semidefiniteness of the boundary block matrix under `StrongRCondition` and
`SCondition`. -/
theorem genBC_blockMatrix_posSemidef {R : Matrix (Fin mNeg) (Fin mPos) ℝ}
    {S : Matrix (Fin mNeg) (Fin p) ℝ} (hR : StrongRCondition R) (hS : SCondition R S) :
    (Matrix.fromBlocks (1 - Rᵀ * R) (-(Rᵀ * S)) (-(Sᵀ * R)) (1 - Sᵀ * S)).PosSemidef :=
  (genBC_blockMatrix_posSemidef_iff hR S).mpr hS

private lemma genBC_blockMatrix_quadForm_eq (R : Matrix (Fin mNeg) (Fin mPos) ℝ)
    (S : Matrix (Fin mNeg) (Fin p) ℝ) (x : Fin mPos → ℝ) (g : Fin p → ℝ) :
    Sum.elim x g ⬝ᵥ
        (Matrix.fromBlocks (1 - Rᵀ * R) (-(Rᵀ * S)) (-(Sᵀ * R)) (1 - Sᵀ * S) *ᵥ Sum.elim x g) -
        g ⬝ᵥ g =
      x ⬝ᵥ x - (R *ᵥ x + S *ᵥ g) ⬝ᵥ (R *ᵥ x + S *ᵥ g) := by
  rw [dotProduct_fromBlocks_mulVec]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, dotProduct_sub,
    dotProduct_neg, ← Matrix.mulVec_mulVec, ← dotProduct_mulVec_quad, add_dotProduct,
    dotProduct_add]; ring

section LemmaGenBC
variable {lamPos : Fin mPos → ℝ} {lamNeg : Fin mNeg → ℝ}
  (hPos : ∀ i, 0 ≤ lamPos i) (hNeg : ∀ j, lamNeg j ≤ 0)
include hPos hNeg

/-- Strong homogeneous nonlinear boundary condition bound: under `I - Rᵀ R ≥ 0` and
`√|Λ⁻| w⁻ = R √Λ⁺ w⁺`, the boundary quadratic form is nonnegative. -/
theorem genBC_strong_homogeneous {R : Matrix (Fin mNeg) (Fin mPos) ℝ} (hR : WeakRCondition R)
    (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ)
    (hbc : sqrtDiagMat (-lamNeg) *ᵥ wNeg = R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos)) :
    0 ≤ wPos ⬝ᵥ (Matrix.diagonal lamPos *ᵥ wPos) + wNeg ⬝ᵥ (Matrix.diagonal lamNeg *ᵥ wNeg) := by
  rw [dotProduct_quadForm_split_eq hPos hNeg, hbc]
  have h := hR.dotProduct_mulVec_nonneg (sqrtDiagMat lamPos *ᵥ wPos)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    ← Matrix.mulVec_mulVec, ← dotProduct_mulVec_quad] at h; exact h

/-- Algebraic block-matrix identity for strong inhomogeneous boundary conditions. -/
theorem genBC_strong_inhomogeneous_eq (R : Matrix (Fin mNeg) (Fin mPos) ℝ)
    (S : Matrix (Fin mNeg) (Fin p) ℝ) (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ) (g : Fin p → ℝ)
    (hbc : sqrtDiagMat (-lamNeg) *ᵥ wNeg = R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos) + S *ᵥ g) :
    wPos ⬝ᵥ (Matrix.diagonal lamPos *ᵥ wPos) + wNeg ⬝ᵥ (Matrix.diagonal lamNeg *ᵥ wNeg) =
      Sum.elim (sqrtDiagMat lamPos *ᵥ wPos) g ⬝ᵥ
        (Matrix.fromBlocks (1 - Rᵀ * R) (-(Rᵀ * S)) (-(Sᵀ * R)) (1 - Sᵀ * S) *ᵥ
          Sum.elim (sqrtDiagMat lamPos *ᵥ wPos) g) - g ⬝ᵥ g := by
  rw [dotProduct_quadForm_split_eq hPos hNeg, hbc, genBC_blockMatrix_quadForm_eq]

/-- Strong inhomogeneous nonlinear boundary condition bound: under `StrongRCondition R` and
`SCondition R S`, `-(gᵀ g) ≤ (w⁺)ᵀ Λ⁺ w⁺ + (w⁻)ᵀ Λ⁻ w⁻`. -/
theorem genBC_strong_inhomogeneous {R : Matrix (Fin mNeg) (Fin mPos) ℝ}
    {S : Matrix (Fin mNeg) (Fin p) ℝ} (hR : StrongRCondition R) (hS : SCondition R S)
    (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ) (g : Fin p → ℝ)
    (hbc : sqrtDiagMat (-lamNeg) *ᵥ wNeg = R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos) + S *ᵥ g) :
    -(g ⬝ᵥ g) ≤
      wPos ⬝ᵥ (Matrix.diagonal lamPos *ᵥ wPos) + wNeg ⬝ᵥ (Matrix.diagonal lamNeg *ᵥ wNeg) := by
  rw [genBC_strong_inhomogeneous_eq hPos hNeg R S wPos wNeg g hbc]
  have h := (genBC_blockMatrix_posSemidef hR hS).dotProduct_mulVec_nonneg
    (Sum.elim (sqrtDiagMat lamPos *ᵥ wPos) g); simp only [star_trivial] at h; linarith

/-- Weak homogeneous nonlinear boundary condition bound with penalty matrix `Σ = √|Λ⁻|`. -/
theorem genBC_weak_homogeneous {R : Matrix (Fin mNeg) (Fin mPos) ℝ} (hR : WeakRCondition R)
    (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ) :
    0 ≤ (wPos ⬝ᵥ (Matrix.diagonal lamPos *ᵥ wPos) + wNeg ⬝ᵥ (Matrix.diagonal lamNeg *ᵥ wNeg)) +
      2 * (wNeg ⬝ᵥ (sqrtDiagMat (-lamNeg) *ᵥ
        (sqrtDiagMat (-lamNeg) *ᵥ wNeg - R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos)))) := by
  set x := sqrtDiagMat lamPos *ᵥ wPos; set y := sqrtDiagMat (-lamNeg) *ᵥ wNeg
  have hpen : wNeg ⬝ᵥ (sqrtDiagMat (-lamNeg) *ᵥ (y - R *ᵥ x)) = y ⬝ᵥ (y - R *ᵥ x) := by
    rw [← (sqrtDiagMat_isSymm (-lamNeg)).eq, ← dotProduct_mulVec_quad]
  have hid : (wPos ⬝ᵥ (Matrix.diagonal lamPos *ᵥ wPos) + wNeg ⬝ᵥ (Matrix.diagonal lamNeg *ᵥ wNeg)) +
      2 * (wNeg ⬝ᵥ (sqrtDiagMat (-lamNeg) *ᵥ (y - R *ᵥ x))) =
      x ⬝ᵥ ((1 - Rᵀ * R) *ᵥ x) + (y - R *ᵥ x) ⬝ᵥ (y - R *ᵥ x) := by
    rw [dotProduct_quadForm_split_eq hPos hNeg, hpen]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_dotProduct,
      ← Matrix.mulVec_mulVec, ← dotProduct_mulVec_quad, dotProduct_comm (R *ᵥ x) y]; ring
  rw [hid]
  exact add_nonneg (by simpa using hR.dotProduct_mulVec_nonneg x)
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Algebraic identity for weak inhomogeneous BCs with penalty matrix `Σ = √|Λ⁻|`. -/
theorem genBC_weak_inhomogeneous_eq (R : Matrix (Fin mNeg) (Fin mPos) ℝ)
    (S : Matrix (Fin mNeg) (Fin p) ℝ) (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ) (g : Fin p → ℝ) :
    (wPos ⬝ᵥ (Matrix.diagonal lamPos *ᵥ wPos) + wNeg ⬝ᵥ (Matrix.diagonal lamNeg *ᵥ wNeg)) +
        2 * (wNeg ⬝ᵥ (sqrtDiagMat (-lamNeg) *ᵥ
          (sqrtDiagMat (-lamNeg) *ᵥ wNeg - R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos) - S *ᵥ g))) =
      (sqrtDiagMat (-lamNeg) *ᵥ wNeg - R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos) - S *ᵥ g) ⬝ᵥ
        (sqrtDiagMat (-lamNeg) *ᵥ wNeg - R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos) - S *ᵥ g) +
        Sum.elim (sqrtDiagMat lamPos *ᵥ wPos) g ⬝ᵥ
          (Matrix.fromBlocks (1 - Rᵀ * R) (-(Rᵀ * S)) (-(Sᵀ * R)) (1 - Sᵀ * S) *ᵥ
            Sum.elim (sqrtDiagMat lamPos *ᵥ wPos) g) - g ⬝ᵥ g := by
  set x := sqrtDiagMat lamPos *ᵥ wPos; set y := sqrtDiagMat (-lamNeg) *ᵥ wNeg
  set z := R *ᵥ x + S *ᵥ g
  have hsub : y - R *ᵥ x - S *ᵥ g = y - z := by ext i; simp [z, sub_sub]
  have hpen : wNeg ⬝ᵥ (sqrtDiagMat (-lamNeg) *ᵥ (y - R *ᵥ x - S *ᵥ g)) = y ⬝ᵥ (y - z) := by
    rw [hsub, ← (sqrtDiagMat_isSymm (-lamNeg)).eq, ← dotProduct_mulVec_quad]
  rw [dotProduct_quadForm_split_eq hPos hNeg, hpen, hsub, add_sub_assoc,
    genBC_blockMatrix_quadForm_eq R S x g]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm z y]; ring

/-- Weak inhomogeneous nonlinear boundary condition bound with penalty matrix `Σ = √|Λ⁻|`. -/
theorem genBC_weak_inhomogeneous {R : Matrix (Fin mNeg) (Fin mPos) ℝ}
    {S : Matrix (Fin mNeg) (Fin p) ℝ} (hR : StrongRCondition R) (hS : SCondition R S)
    (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ) (g : Fin p → ℝ) :
    -(g ⬝ᵥ g) ≤
      (wPos ⬝ᵥ (Matrix.diagonal lamPos *ᵥ wPos) + wNeg ⬝ᵥ (Matrix.diagonal lamNeg *ᵥ wNeg)) +
        2 * (wNeg ⬝ᵥ (sqrtDiagMat (-lamNeg) *ᵥ
          (sqrtDiagMat (-lamNeg) *ᵥ wNeg - R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos) - S *ᵥ g))) := by
  rw [genBC_weak_inhomogeneous_eq hPos hNeg R S wPos wNeg g]
  have h1 : 0 ≤ (sqrtDiagMat (-lamNeg) *ᵥ wNeg - R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos) - S *ᵥ g) ⬝ᵥ _ :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have h2 := (genBC_blockMatrix_posSemidef hR hS).dotProduct_mulVec_nonneg
    (Sum.elim (sqrtDiagMat lamPos *ᵥ wPos) g); simp only [star_trivial] at h2; linarith

end LemmaGenBC

/-- Expanded original-variable boundary operator identity:
`S⁻¹ (I⁻ √|Λ| T⁻¹ u - R I⁺ √|Λ| T⁻¹ u) = (S⁻¹ (I⁻ - R I⁺) √|Λ| T⁻¹) u`. -/
theorem genBC_form_expanded_eq {n : ℕ}
    (S : Matrix (Fin mNeg) (Fin mNeg) ℝ) (R : Matrix (Fin mNeg) (Fin mPos) ℝ)
    (IMinus : Matrix (Fin mNeg) (Fin n) ℝ) (IPlus : Matrix (Fin mPos) (Fin n) ℝ)
    (lam : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    S⁻¹ *ᵥ (IMinus *ᵥ (sqrtDiagMat (fun i ↦ |lam i|) *ᵥ (T⁻¹ *ᵥ u)) -
        R *ᵥ (IPlus *ᵥ (sqrtDiagMat (fun i ↦ |lam i|) *ᵥ (T⁻¹ *ᵥ u)))) =
      (S⁻¹ * (IMinus - R * IPlus) * sqrtDiagMat (fun i ↦ |lam i|) * T⁻¹) *ᵥ u := by
  simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]

end GeneralNonlinearBC

/-! ### 4. Continuous IBVP Bridges (Strong and Weak Lifting Formulations) -/

section ContinuousBridges
variable {k n mPos mNeg p : ℕ}

/-- Weakly-enforced inviscid skew-form IBVP:
`P U_t + (A_i(V) U)_{x_i} + B_i(V) U_{x_i} + C(V) U + L_C = 0` on `Ω`, `U(0, ·) = F`. -/
@[expose] def SolvesWeakLiftedSkewFormIBVP (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ) (A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (L_C V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) : Prop :=
  (∀ x ∈ Ω, U 0 x = F x) ∧ ∀ t ≥ (0 : ℝ), ∀ x ∈ Ω,
    P *ᵥ timeDeriv U t x + (∑ i : Fin k, spacePartial i (fun y ↦ A i (V t y) *ᵥ U t y) x) +
      (∑ i : Fin k, B i (V t x) *ᵥ spacePartial i (U t) x) + C (V t x) *ᵥ U t x + L_C t x = 0

/-- Equivalence characterization for `SolvesWeakLiftedSkewFormIBVP`. -/
theorem solvesWeakLiftedSkewFormIBVP_iff (Ω : Set (EuclideanSpace ℝ (Fin k)))
    (P : Matrix (Fin n) (Fin n) ℝ) (A B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (L_C V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ))
    (F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)) :
    SolvesWeakLiftedSkewFormIBVP Ω P A B C L_C V U F ↔
      (∀ x ∈ Ω, U 0 x = F x) ∧ ∀ t ≥ (0 : ℝ), ∀ x ∈ Ω,
        P *ᵥ timeDeriv U t x +
          (∑ i : Fin k, spacePartial i (fun y ↦ A i (V t y) *ᵥ U t y) x) +
          (∑ i : Fin k, B i (V t x) *ᵥ spacePartial i (U t) x) +
          C (V t x) *ᵥ U t x + L_C t x = 0 := Iff.rfl

/-- Weak boundary penalty integrand `2 (w⁻)ᵀ √|Λ⁻| (√|Λ⁻| w⁻ - R √Λ⁺ w⁺ - S g)`. -/
@[expose] def weakBCPenalty (lamPos : Fin mPos → ℝ) (lamNeg : Fin mNeg → ℝ)
    (R : Matrix (Fin mNeg) (Fin mPos) ℝ) (S : Matrix (Fin mNeg) (Fin p) ℝ)
    (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ) (g : Fin p → ℝ) : ℝ :=
  2 * (wNeg ⬝ᵥ (sqrtDiagMat (-lamNeg) *ᵥ
    (sqrtDiagMat (-lamNeg) *ᵥ wNeg - R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos) - S *ᵥ g)))

@[simp, grind =] theorem weakBCPenalty_def (lamPos : Fin mPos → ℝ) (lamNeg : Fin mNeg → ℝ)
    (R : Matrix (Fin mNeg) (Fin mPos) ℝ) (S : Matrix (Fin mNeg) (Fin p) ℝ)
    (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ) (g : Fin p → ℝ) :
    weakBCPenalty lamPos lamNeg R S wPos wNeg g =
      2 * (wNeg ⬝ᵥ (sqrtDiagMat (-lamNeg) *ᵥ
        (sqrtDiagMat (-lamNeg) *ᵥ wNeg - R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos) - S *ᵥ g))) := rfl

variable (hk : 2 ≤ k) {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : IsSmoothBoundedDomain Ω)
  {ρ : EuclideanSpace ℝ (Fin k) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
  {A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
  (hA : ∀ i a b, ContDiff ℝ 1 (fun v ↦ A i v a b))
  {V U : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
  (hV : ContDiff ℝ 1 V.uncurry) (hU : ContDiff ℝ 1 U.uncurry)

include hk hΩ in
private lemma integrable_surfaceMeasure_of_continuous {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hf : Continuous f) : Integrable f (surfaceMeasure Ω) := by
  have := isFiniteMeasure_surfaceMeasure hk hΩ
  obtain ⟨C, hC⟩ := ((hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).image hf.norm).bddAbove
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx; exact hC (Set.mem_image_of_mem _ hx)

include hρ_cd hA hV hU in
private lemma continuous_normalBoundaryQuadForm (t : ℝ) :
    Continuous (fun x ↦ U t x ⬝ᵥ (normalCoeffMat A (V t x) (-gradient ρ x) *ᵥ U t x)) := by
  have hUt : Continuous (U t) := (hU.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hVt : Continuous (V t) := (hV.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hgrad : Continuous (fun x ↦ -gradient ρ x) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))).symm.continuous.comp
      (hρ_cd.continuous_fderiv (by simp))).neg
  refine hUt.dotProduct ((continuous_matrix fun a b ↦ ?_).matrix_mulVec hUt)
  have heq : (fun x ↦ normalCoeffMat A (V t x) (-gradient ρ x) a b) =
      fun x ↦ ∑ i : Fin k, (-gradient ρ x) i * A i (V t x) a b := by
    ext x; simp [normalCoeffMat_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq]; exact continuous_finsetSum _ fun i _ ↦
    ((EuclideanSpace.proj i).continuous.comp hgrad).mul ((hA i a b).continuous.comp hVt)

include hk hΩ hρ_cd hA hV hU in
private lemma surface_neg_data_le_flux {m : ℕ} {G : ℝ → EuclideanSpace ℝ (Fin k) → Fin m → ℝ}
    (hG : Continuous G.uncurry) {τ : ℝ}
    (hpt : ∀ x ∈ frontier Ω, -(G τ x ⬝ᵥ G τ x) ≤
      U τ x ⬝ᵥ (normalCoeffMat A (V τ x) (-gradient ρ x) *ᵥ U τ x)) :
    -boundaryDataNormSq Ω G τ ≤ boundaryEnergyFlux Ω ρ A V U τ := by
  have hGτ : Continuous (G τ) := hG.comp (continuous_const.prodMk continuous_id)
  rw [boundaryDataNormSq_def, boundaryEnergyFlux_def, ← integral_neg]
  refine integral_mono_ae (integrable_surfaceMeasure_of_continuous hk hΩ (hGτ.dotProduct hGτ).neg)
    (integrable_surfaceMeasure_of_continuous hk hΩ
      (continuous_normalBoundaryQuadForm hρ_cd hA hV hU τ)) ?_
  filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx; exact hpt x hx

variable (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
  (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
  {B : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
  (hskew : IsSkewSymmetricSystem A B C) {F : EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
include hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hskew hV hU

/-- Energy rate identity for the weakly-lifted skew-symmetric inviscid IBVP:
`d/dt ‖U‖_P^2 = -2 * (∮_{∂Ω} Uᵀ (n_i A_i(V)) U ds + ∫_Ω Uᵀ L_C dx)`. -/
theorem weakLifted_energy_rate_identity {L_C : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hL_C : ∀ t ≥ (0 : ℝ), Continuous (L_C t))
    (hsol : SolvesWeakLiftedSkewFormIBVP Ω P A B C L_C V U F) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (energyNormSq Ω P U)
      (-2 * (boundaryEnergyFlux Ω ρ A V U t + ∫ x in Ω, U t x ⬝ᵥ L_C t x)) t := by
  have hUt_cd : ContDiff ℝ 1 (U t) := hU.comp (contDiff_const.prodMk contDiff_id)
  have hVt_cd : ContDiff ℝ 1 (V t) := hV.comp (contDiff_const.prodMk contDiff_id)
  have hint1 := integrableOn_timeDeriv_dotProduct hΩ P hU t
  have hint2 := integrableOn_div_A_mulVec hΩ hA hVt_cd hUt_cd
  have hint12 : IntegrableOn (fun x ↦ U t x ⬝ᵥ (P *ᵥ timeDeriv U t x) +
      ∑ i : Fin k, (spacePartial i (U t) x ⬝ᵥ (A i (V t x) *ᵥ U t x) +
        U t x ⬝ᵥ spacePartial i (fun y ↦ A i (V t y) *ᵥ U t y) x)) Ω := hint1.add hint2
  have hint3 : IntegrableOn (fun x ↦ U t x ⬝ᵥ L_C t x) Ω :=
    ((hUt_cd.continuous.dotProduct (hL_C t ht)).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hzero : ((∫ x in Ω, U t x ⬝ᵥ (P *ᵥ timeDeriv U t x)) + boundaryEnergyFlux Ω ρ A V U t) +
      ∫ x in Ω, U t x ⬝ᵥ L_C t x = 0 := by
    rw [boundaryEnergyFlux_def, ← integral_div_A_mulVec_eq hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm hA
      hVt_cd hUt_cd, ← integral_add hint1 hint2, ← integral_add hint12 hint3]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hdot := congrArg (fun w ↦ U t x ⬝ᵥ w) (hsol.2 t ht x hx)
    simp only [dotProduct_add, dotProduct_sum, dotProduct_zero] at hdot
    have hvol := skew_volume_terms_zero hskew (V t x) (U t x) (fun i ↦ spacePartial i (U t) x)
    rw [Finset.sum_add_distrib]; rw [Finset.sum_sub_distrib] at hvol; linarith
  exact (hasDerivAt_energyNormSq hΩ hP hU t).congr_deriv (by linarith)

private lemma weakLifted_stronglyEnergyBounded_of_ge {m : ℕ}
    {L_C : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)} (hL_C : ∀ t ≥ (0 : ℝ), Continuous (L_C t))
    (hsol : SolvesWeakLiftedSkewFormIBVP Ω P A B C L_C V U F)
    {G : ℝ → EuclideanSpace ℝ (Fin k) → Fin m → ℝ} (hG : Continuous G.uncurry)
    (hbd : ∀ τ ≥ (0 : ℝ), -boundaryDataNormSq Ω G τ ≤
      boundaryEnergyFlux Ω ρ A V U τ + ∫ x in Ω, U τ x ⬝ᵥ L_C τ x) :
    IsStronglyEnergyBounded Ω P U F G := fun t ht ↦ by
  have hGc := continuous_boundaryDataNormSq hk hΩ hG
  let E : ℝ → ℝ := fun s ↦ energyNormSq Ω P U s - 2 * ∫ τ in (0 : ℝ)..s, boundaryDataNormSq Ω G τ
  have hd : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt E
      (-2 * (boundaryEnergyFlux Ω ρ A V U τ + ∫ x in Ω, U τ x ⬝ᵥ L_C τ x) -
        2 * boundaryDataNormSq Ω G τ) τ := fun τ hτ ↦
    (weakLifted_energy_rate_identity hk hΩ hρ_cd hA hV hU hρ_pos hρ_zero hρ_norm hP hskew hL_C hsol
      hτ.1).sub ((intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 τ)
        (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt).const_mul 2)
  have hle := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
    (fun τ hτ ↦ (hd τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hd τ (interior_subset hτ)).hasDerivWithinAt)
    (fun τ hτ ↦ by have hb := hbd τ (interior_subset hτ).1; linarith))
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [E, intervalIntegral.integral_same, mul_zero, sub_zero,
    energyNormSq_eq_initial hΩ P hsol.1] at hle; linarith

section BoundarySplits
variable {lamPos : ℝ → EuclideanSpace ℝ (Fin k) → Fin mPos → ℝ}
  {lamNeg : ℝ → EuclideanSpace ℝ (Fin k) → Fin mNeg → ℝ}
  {wPos : ℝ → EuclideanSpace ℝ (Fin k) → Fin mPos → ℝ}
  {wNeg : ℝ → EuclideanSpace ℝ (Fin k) → Fin mNeg → ℝ}
  (hPos : ∀ t ≥ (0 : ℝ), ∀ x ∈ frontier Ω, ∀ i, 0 ≤ lamPos t x i)
  (hNeg : ∀ t ≥ (0 : ℝ), ∀ x ∈ frontier Ω, ∀ j, lamNeg t x j ≤ 0)
  (hsplit : ∀ t ≥ (0 : ℝ), ∀ x ∈ frontier Ω,
    U t x ⬝ᵥ (normalCoeffMat A (V t x) (-gradient ρ x) *ᵥ U t x) =
      wPos t x ⬝ᵥ (Matrix.diagonal (lamPos t x) *ᵥ wPos t x) +
        wNeg t x ⬝ᵥ (Matrix.diagonal (lamNeg t x) *ᵥ wNeg t x))
include hPos hNeg hsplit

/-- Continuous IBVP corollary of the linear Dirichlet boundary bound. -/
theorem continuous_linear_dirichlet_stronglyEnergyBounded
    (hsol : SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) V U F)
    {g : ℝ → EuclideanSpace ℝ (Fin k) → Fin mNeg → ℝ}
    (hbc : ∀ t ≥ (0 : ℝ), ∀ x ∈ frontier Ω, wNeg t x = g t x)
    (hG : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin k) ↦
      sqrtDiagMat (-lamNeg p.1 p.2) *ᵥ g p.1 p.2)) :
    IsStronglyEnergyBounded Ω P U F (fun t x ↦ sqrtDiagMat (-lamNeg t x) *ᵥ g t x) :=
  inviscid_stronglyEnergyBounded hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hskew hV hU hsol hG
    fun τ hτ ↦ surface_neg_data_le_flux hk hΩ hρ_cd hA hV hU
      (G := fun t x ↦ sqrtDiagMat (-lamNeg t x) *ᵥ g t x) hG fun x hx ↦ by
        rw [hsplit τ hτ x hx]
        exact linear_dirichlet_strong_bound (hPos τ hτ x hx) (hNeg τ hτ x hx)
          (wPos τ x) (wNeg τ x) (g τ x) (hbc τ hτ x hx)

/-- Continuous strong homogeneous IBVP bridge: homogeneous nonlinear BCs imply `IsEnergyBounded`. -/
theorem continuous_genBC_strong_energyBounded
    (hsol : SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) V U F)
    {R : ℝ → EuclideanSpace ℝ (Fin k) → Matrix (Fin mNeg) (Fin mPos) ℝ}
    (hR : ∀ t ≥ (0 : ℝ), ∀ x ∈ frontier Ω, WeakRCondition (R t x))
    (hbc : ∀ t ≥ (0 : ℝ), ∀ x ∈ frontier Ω,
      sqrtDiagMat (-lamNeg t x) *ᵥ wNeg t x = R t x *ᵥ (sqrtDiagMat (lamPos t x) *ᵥ wPos t x)) :
    IsEnergyBounded Ω P U F :=
  inviscid_energyBounded hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hskew hV hU hsol fun τ hτ ↦ by
    rw [boundaryEnergyFlux_def]; refine integral_nonneg_of_ae ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    rw [hsplit τ hτ x hx]
    exact genBC_strong_homogeneous (hPos τ hτ x hx) (hNeg τ hτ x hx) (hR τ hτ x hx)
      (wPos τ x) (wNeg τ x) (hbc τ hτ x hx)

/-- Continuous strong inhomogeneous IBVP bridge: inhomogeneous nonlinear BCs imply
`IsStronglyEnergyBounded`. -/
theorem continuous_genBC_strong_stronglyEnergyBounded
    (hsol : SolvesSkewFormIBVP Ω P A B C 0 (fun _ _ _ ↦ 0) V U F)
    {R : ℝ → EuclideanSpace ℝ (Fin k) → Matrix (Fin mNeg) (Fin mPos) ℝ}
    {S : ℝ → EuclideanSpace ℝ (Fin k) → Matrix (Fin mNeg) (Fin p) ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin k) → Fin p → ℝ} (hG : Continuous G.uncurry)
    (hR : ∀ t ≥ (0 : ℝ), ∀ x ∈ frontier Ω, StrongRCondition (R t x))
    (hS : ∀ t ≥ (0 : ℝ), ∀ x ∈ frontier Ω, SCondition (R t x) (S t x))
    (hbc : ∀ t ≥ (0 : ℝ), ∀ x ∈ frontier Ω,
      sqrtDiagMat (-lamNeg t x) *ᵥ wNeg t x =
        R t x *ᵥ (sqrtDiagMat (lamPos t x) *ᵥ wPos t x) + S t x *ᵥ G t x) :
    IsStronglyEnergyBounded Ω P U F G :=
  inviscid_stronglyEnergyBounded hk hΩ hρ_cd hρ_pos hρ_zero hρ_norm hP hA hskew hV hU hsol hG
    fun τ hτ ↦ surface_neg_data_le_flux hk hΩ hρ_cd hA hV hU hG fun x hx ↦ by
      rw [hsplit τ hτ x hx]
      exact genBC_strong_inhomogeneous (hPos τ hτ x hx) (hNeg τ hτ x hx) (hR τ hτ x hx)
        (hS τ hτ x hx) (wPos τ x) (wNeg τ x) (G τ x) (hbc τ hτ x hx)

/-- Continuous weak homogeneous IBVP bridge with lifting `L_C`. -/
theorem continuous_genBC_weak_energyBounded {L_C : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)}
    (hL_C : ∀ t ≥ (0 : ℝ), Continuous (L_C t))
    (hsol : SolvesWeakLiftedSkewFormIBVP Ω P A B C L_C V U F)
    {R : ℝ → EuclideanSpace ℝ (Fin k) → Matrix (Fin mNeg) (Fin mPos) ℝ}
    (hR : ∀ t ≥ (0 : ℝ), ∀ x ∈ frontier Ω, WeakRCondition (R t x))
    (hpen_int : ∀ t ≥ (0 : ℝ), Integrable (fun x ↦
      weakBCPenalty (lamPos t x) (lamNeg t x) (R t x) (0 : Matrix _ (Fin 0) ℝ)
        (wPos t x) (wNeg t x) 0) (surfaceMeasure Ω))
    (hlift : ∀ t ≥ (0 : ℝ), ∫ x in Ω, U t x ⬝ᵥ L_C t x = ∫ x,
      weakBCPenalty (lamPos t x) (lamNeg t x) (R t x) (0 : Matrix _ (Fin 0) ℝ)
        (wPos t x) (wNeg t x) 0 ∂(surfaceMeasure Ω)) :
    IsEnergyBounded Ω P U F := fun t ht ↦ by
  have hstrong := weakLifted_stronglyEnergyBounded_of_ge hk hΩ hρ_cd hA hV hU hρ_pos hρ_zero
    hρ_norm hP hskew hL_C hsol (G := fun _ _ ↦ (0 : Fin 0 → ℝ)) continuous_const fun τ hτ ↦ by
      have h0 : boundaryDataNormSq Ω (fun _ _ ↦ (0 : Fin 0 → ℝ)) τ = 0 := by
        simp [boundaryDataNormSq_def]
      rw [h0, neg_zero, boundaryEnergyFlux_def, hlift τ hτ,
        ← integral_add (integrable_surfaceMeasure_of_continuous hk hΩ
          (continuous_normalBoundaryQuadForm hρ_cd hA hV hU τ)) (hpen_int τ hτ)]
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
      rw [hsplit τ hτ x hx]; simp only [weakBCPenalty_def, Matrix.zero_mulVec, sub_zero]
      exact genBC_weak_homogeneous (hPos τ hτ x hx) (hNeg τ hτ x hx) (hR τ hτ x hx)
        (wPos τ x) (wNeg τ x)
  simpa [boundaryDataNormSq_def] using hstrong t ht

/-- Continuous weak inhomogeneous IBVP bridge with lifting `L_C`. -/
theorem continuous_genBC_weak_stronglyEnergyBounded
    {L_C : ℝ → EuclideanSpace ℝ (Fin k) → (Fin n → ℝ)} (hL_C : ∀ t ≥ (0 : ℝ), Continuous (L_C t))
    (hsol : SolvesWeakLiftedSkewFormIBVP Ω P A B C L_C V U F)
    {R : ℝ → EuclideanSpace ℝ (Fin k) → Matrix (Fin mNeg) (Fin mPos) ℝ}
    {S : ℝ → EuclideanSpace ℝ (Fin k) → Matrix (Fin mNeg) (Fin p) ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin k) → Fin p → ℝ} (hG : Continuous G.uncurry)
    (hR : ∀ t ≥ (0 : ℝ), ∀ x ∈ frontier Ω, StrongRCondition (R t x))
    (hS : ∀ t ≥ (0 : ℝ), ∀ x ∈ frontier Ω, SCondition (R t x) (S t x))
    (hpen_int : ∀ t ≥ (0 : ℝ), Integrable (fun x ↦
      weakBCPenalty (lamPos t x) (lamNeg t x) (R t x) (S t x) (wPos t x) (wNeg t x) (G t x))
      (surfaceMeasure Ω))
    (hlift : ∀ t ≥ (0 : ℝ), ∫ x in Ω, U t x ⬝ᵥ L_C t x = ∫ x,
      weakBCPenalty (lamPos t x) (lamNeg t x) (R t x) (S t x) (wPos t x) (wNeg t x) (G t x)
      ∂(surfaceMeasure Ω)) :
    IsStronglyEnergyBounded Ω P U F G :=
  weakLifted_stronglyEnergyBounded_of_ge hk hΩ hρ_cd hA hV hU hρ_pos hρ_zero hρ_norm hP hskew hL_C
    hsol hG fun τ hτ ↦ by
      have hGτ : Continuous (G τ) := hG.comp (continuous_const.prodMk continuous_id)
      have hintB := integrable_surfaceMeasure_of_continuous hk hΩ
        (continuous_normalBoundaryQuadForm hρ_cd hA hV hU τ)
      rw [boundaryDataNormSq_def, boundaryEnergyFlux_def, hlift τ hτ, ← integral_neg,
        ← integral_add hintB (hpen_int τ hτ)]
      refine integral_mono_ae (integrable_surfaceMeasure_of_continuous hk hΩ
        (hGτ.dotProduct hGτ).neg) (hintB.add (hpen_int τ hτ)) ?_
      filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
      rw [hsplit τ hτ x hx, weakBCPenalty_def]
      exact genBC_weak_inhomogeneous (hPos τ hτ x hx) (hNeg τ hτ x hx) (hR τ hτ x hx)
        (hS τ hτ x hx) (wPos τ x) (wNeg τ x) (G τ x)

end BoundarySplits
end ContinuousBridges

/-! ### 5. Second-Derivative Viscous Block Diagonalization (Section 3.3) -/

section ViscousBlockDiagonalization

/-- Symmetric `2 × 2` block reformulation of the viscous boundary flux. -/
theorem viscous_block_symmetric_form {n : ℕ}
    (Atilde : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (u Ftilde : Fin n → ℝ) :
    u ⬝ᵥ (Atilde *ᵥ u) - ε * (u ⬝ᵥ ((2 : ℝ) • Ftilde)) =
      Sum.elim u (ε • Ftilde) ⬝ᵥ
        (Matrix.fromBlocks ((1 / 2 : ℝ) • (Atilde + Atildeᵀ)) (-1) (-1) 0 *ᵥ
          Sum.elim u (ε • Ftilde)) := by
  rw [dotProduct_fromBlocks_mulVec, ← quadForm_eq_symmPart Atilde u]
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, dotProduct_neg,
    dotProduct_zero, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm Ftilde u]; ring

/-- Block-diagonal congruence of the viscous `2 × 2` block form for symmetric nonsingular
`symA`. -/
theorem viscous_block_diagonalized {n : ℕ} {symA : Matrix (Fin n) (Fin n) ℝ}
    (hsym : symA.IsSymm) (hunit : IsUnit symA) (ε : ℝ) (u Ftilde : Fin n → ℝ) :
    Sum.elim u (ε • Ftilde) ⬝ᵥ (Matrix.fromBlocks symA (-1) (-1) 0 *ᵥ Sum.elim u (ε • Ftilde)) =
      Sum.elim (u - ε • (symA⁻¹ *ᵥ Ftilde)) (ε • Ftilde) ⬝ᵥ
        (Matrix.fromBlocks symA 0 0 (-symA⁻¹) *ᵥ
          Sum.elim (u - ε • (symA⁻¹ *ᵥ Ftilde)) (ε • Ftilde)) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det symA).mp hunit
  have h1 : symA *ᵥ (symA⁻¹ *ᵥ Ftilde) = Ftilde := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv symA hdet, Matrix.one_mulVec]
  have h2 : (symA⁻¹ *ᵥ Ftilde) ⬝ᵥ (symA *ᵥ u) = Ftilde ⬝ᵥ u := by
    rw [dotProduct_mulVec_quad, Matrix.transpose_nonsing_inv, hsym.eq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul symA hdet, Matrix.one_mulVec]
  rw [dotProduct_fromBlocks_mulVec, dotProduct_fromBlocks_mulVec]
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_neg, dotProduct_zero,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, h1, h2, dotProduct_comm Ftilde u,
    dotProduct_comm (symA⁻¹ *ᵥ Ftilde) Ftilde]; ring

/-- Characteristic viscous block diagonalization with `fromBlocks Λ 0 0 (-Λ⁻¹)`. -/
theorem viscous_characteristic_block_form_inv {n : ℕ} {symA T Λ : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) (hΛ : IsUnit Λ) (hΛsym : Λ.IsSymm) (hcong : Tᵀ * symA * T = Λ)
    (ε : ℝ) (u Ftilde : Fin n → ℝ) :
    let w := T⁻¹ *ᵥ u
    Sum.elim u (ε • Ftilde) ⬝ᵥ (Matrix.fromBlocks symA (-1) (-1) 0 *ᵥ Sum.elim u (ε • Ftilde)) =
      Sum.elim (w - ε • (Λ⁻¹ *ᵥ (Tᵀ *ᵥ Ftilde))) (ε • (Tᵀ *ᵥ Ftilde)) ⬝ᵥ
        (Matrix.fromBlocks Λ 0 0 (-Λ⁻¹) *ᵥ
          Sum.elim (w - ε • (Λ⁻¹ *ᵥ (Tᵀ *ᵥ Ftilde))) (ε • (Tᵀ *ᵥ Ftilde))) := by
  dsimp only; have hTdet := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTtdet : IsUnit Tᵀ.det := by rwa [Matrix.det_transpose]
  have hΛdet := (Matrix.isUnit_iff_isUnit_det Λ).mp hΛ
  have hsymA_eq : symA = Tᵀ⁻¹ * Λ * T⁻¹ := by
    rw [← hcong]; simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv T hTdet, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Tᵀ hTtdet, Matrix.one_mul]
  have hsymA_inv : symA⁻¹ = T * Λ⁻¹ * Tᵀ := Matrix.inv_eq_right_inv <| by
    calc symA * (T * Λ⁻¹ * Tᵀ) = Tᵀ⁻¹ * (Λ * (T⁻¹ * T) * Λ⁻¹) * Tᵀ := by
            rw [hsymA_eq]; simp [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.nonsing_inv_mul T hTdet, Matrix.mul_one, Matrix.mul_nonsing_inv Λ hΛdet,
              Matrix.mul_one, Matrix.nonsing_inv_mul Tᵀ hTtdet]
  have hsymA_unit : IsUnit symA := by
    rw [Matrix.isUnit_iff_isUnit_det, hsymA_eq, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_nonsing_inv, Matrix.det_nonsing_inv]
    exact (hTtdet.ringInverse.mul hΛdet).mul hTdet.ringInverse
  have hsymA_sym : symA.IsSymm := by
    rw [Matrix.IsSymm, hsymA_eq, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_nonsing_inv, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      hΛsym.eq, Matrix.mul_assoc]
  rw [viscous_block_diagonalized hsymA_sym hsymA_unit ε u Ftilde,
    dotProduct_fromBlocks_mulVec, dotProduct_fromBlocks_mulVec]
  set v := T⁻¹ *ᵥ u - ε • (Λ⁻¹ *ᵥ (Tᵀ *ᵥ Ftilde))
  have h1 : (u - ε • (symA⁻¹ *ᵥ Ftilde)) ⬝ᵥ (symA *ᵥ (u - ε • (symA⁻¹ *ᵥ Ftilde))) =
      v ⬝ᵥ (Λ *ᵥ v) := by
    rw [show u - ε • (symA⁻¹ *ᵥ Ftilde) = T *ᵥ v by
        simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv T hTdet, Matrix.one_mulVec, hsymA_inv, Matrix.mul_assoc],
      dotProduct_mulVec_quad, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcong]
  have h2 : (ε • Ftilde) ⬝ᵥ ((-symA⁻¹) *ᵥ (ε • Ftilde)) =
      (ε • (Tᵀ *ᵥ Ftilde)) ⬝ᵥ ((-Λ⁻¹) *ᵥ (ε • (Tᵀ *ᵥ Ftilde))) := by
    rw [hsymA_inv]; simp only [Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, ← Matrix.mulVec_mulVec]
    rw [dotProduct_mulVec_quad, Matrix.transpose_transpose]
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero, h1, h2]

/-- Characteristic viscous block diagonalization with `fromBlocks Λ 0 0 (-Λ)`. -/
theorem viscous_characteristic_block_form {n : ℕ} {symA T Λ : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) (hΛ : IsUnit Λ) (hΛsym : Λ.IsSymm) (hcong : Tᵀ * symA * T = Λ)
    (ε : ℝ) (u Ftilde : Fin n → ℝ) :
    let w := T⁻¹ *ᵥ u
    Sum.elim u (ε • Ftilde) ⬝ᵥ (Matrix.fromBlocks symA (-1) (-1) 0 *ᵥ Sum.elim u (ε • Ftilde)) =
      Sum.elim (w - ε • (Λ⁻¹ *ᵥ (Tᵀ *ᵥ Ftilde))) (-(ε • (Λ⁻¹ *ᵥ (Tᵀ *ᵥ Ftilde)))) ⬝ᵥ
        (Matrix.fromBlocks Λ 0 0 (-Λ) *ᵥ
          Sum.elim (w - ε • (Λ⁻¹ *ᵥ (Tᵀ *ᵥ Ftilde))) (-(ε • (Λ⁻¹ *ᵥ (Tᵀ *ᵥ Ftilde))))) := by
  dsimp only; have hΛdet := (Matrix.isUnit_iff_isUnit_det Λ).mp hΛ
  rw [viscous_characteristic_block_form_inv hT hΛ hΛsym hcong ε u Ftilde,
    dotProduct_fromBlocks_mulVec, dotProduct_fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero]; congr 1
  set z := ε • (Tᵀ *ᵥ Ftilde)
  have hz : -(ε • (Λ⁻¹ *ᵥ (Tᵀ *ᵥ Ftilde))) = -(Λ⁻¹ *ᵥ z) := by simp [z, Matrix.mulVec_smul]
  rw [hz]; rw [Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, dotProduct_neg,
    neg_dotProduct, neg_inj, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Λ hΛdet,
    Matrix.one_mulVec, dotProduct_mulVec_quad, Matrix.transpose_nonsing_inv, hΛsym.eq]

/-- Rank-deficiency block contraction for incompletely parabolic viscous systems when `Ftilde`
vanishes on the complementary subspace. -/
theorem viscous_rank_deficiency_reduction {mAct mZero : ℕ}
    (Λ₁ : Matrix (Fin mAct) (Fin mAct) ℝ) (Λ₂ : Matrix (Fin mZero) (Fin mZero) ℝ)
    (w₁ : Fin mAct ⊕ Fin mZero → ℝ) (vAct : Fin mAct → ℝ) :
    let Λ := Matrix.fromBlocks Λ₁ 0 0 Λ₂
    Sum.elim w₁ (Sum.elim vAct (0 : Fin mZero → ℝ)) ⬝ᵥ
        (Matrix.fromBlocks Λ 0 0 (-Λ) *ᵥ Sum.elim w₁ (Sum.elim vAct (0 : Fin mZero → ℝ))) =
      Sum.elim w₁ vAct ⬝ᵥ (Matrix.fromBlocks Λ 0 0 (-Λ₁) *ᵥ Sum.elim w₁ vAct) := by
  dsimp only; rw [dotProduct_fromBlocks_mulVec, dotProduct_fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero, Matrix.neg_mulVec, dotProduct_neg]
  congr 2; rw [dotProduct_fromBlocks_mulVec]; simp

/-- Diagonal-index version of rank-deficiency reduction on active viscous indices `s`. -/
theorem viscous_rank_deficiency_diagonal {n : ℕ}
    (lam v : Fin n → ℝ) (s : Finset (Fin n)) (hv : ∀ i, i ∉ s → v i = 0) :
    v ⬝ᵥ (-(Matrix.diagonal lam) *ᵥ v) =
      (fun i : s ↦ v i.1) ⬝ᵥ (-(Matrix.diagonal (fun i : s ↦ lam i.1)) *ᵥ (fun i : s ↦ v i.1)) := by
  rw [Matrix.neg_mulVec, Matrix.neg_mulVec, dotProduct_neg, dotProduct_neg, neg_inj]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [hv i hi])]
  exact (Finset.sum_coe_sort s (fun i ↦ v i * (lam i * v i))).symm

end ViscousBlockDiagonalization
end Papers.arxiv_2306_01297
