module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian P. C. Lim, "An unitary
   representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$",
   arXiv:2303.00156 (v1), https://arxiv.org/abs/2303.00156. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2303_00156.LorentzGroup

import Mathlib.Tactic.FinCases

/-!
# Spinor Covering Homomorphism $\mathrm{SL}(2, \mathbb{C}) \to L_+^\uparrow$

Formalizes the Pauli matrix correspondence between $\mathbb{R}^4$ and $2 \times 2$ complex
Hermitian matrices, path-connectedness of $\mathrm{SL}(2, \mathbb{C})$, the continuous onto
spinor covering homomorphism $Y : \mathrm{SL}(2, \mathbb{C}) \to L_+^\uparrow$, connectedness of
$L_+^\uparrow$, and triviality of continuous finite-dimensional unitary representations of
$\mathrm{SL}(2, \mathbb{C})$ from Section 2 of Adrian P. C. Lim, *An unitary representation of
inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ using surfaces in $\mathbb{R}^4$*
(`arXiv:2303.00156v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_00156

open scoped Matrix

/-- Hermitian $2 \times 2$ Pauli matrix associated with a spacetime vector $x \in \mathbb{R}^4$. -/
noncomputable def pauliMatrix (x : Spacetime) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![((x 0 + x 3 : ℝ) : ℂ), (x 1 : ℂ) - Complex.I * (x 2 : ℂ)],
    ![(x 1 : ℂ) + Complex.I * (x 2 : ℂ), ((x 0 - x 3 : ℝ) : ℂ)]]

theorem pauliMatrix_def (x : Spacetime) :
    pauliMatrix x = Matrix.of ![![((x 0 + x 3 : ℝ) : ℂ), (x 1 : ℂ) - Complex.I * (x 2 : ℂ)],
      ![(x 1 : ℂ) + Complex.I * (x 2 : ℂ), ((x 0 - x 3 : ℝ) : ℂ)]] := by rfl
@[simp] theorem pauliMatrix_apply_00 (x : Spacetime) :
    pauliMatrix x 0 0 = ((x 0 + x 3 : ℝ) : ℂ) := by rfl
@[simp] theorem pauliMatrix_apply_01 (x : Spacetime) :
    pauliMatrix x 0 1 = (x 1 : ℂ) - Complex.I * (x 2 : ℂ) := by rfl
@[simp] theorem pauliMatrix_apply_10 (x : Spacetime) :
    pauliMatrix x 1 0 = (x 1 : ℂ) + Complex.I * (x 2 : ℂ) := by rfl
@[simp] theorem pauliMatrix_apply_11 (x : Spacetime) :
    pauliMatrix x 1 1 = ((x 0 - x 3 : ℝ) : ℂ) := by rfl

theorem isHermitian_pauliMatrix (x : Spacetime) : (pauliMatrix x).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMatrix_def, sub_eq_add_neg]

theorem det_pauliMatrix (x : Spacetime) : (pauliMatrix x).det = -(minkowskiInner x x : ℂ) := by
  rw [Matrix.det_fin_two, minkowskiInner_def]
  simp only [pauliMatrix_apply_00, pauliMatrix_apply_01, pauliMatrix_apply_10, pauliMatrix_apply_11]
  push_cast; ring_nf; simp [Complex.I_sq]; ring

@[simp] theorem pauliMatrix_e₀ : pauliMatrix e₀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Real-linear inverse map reconstructing $x \in \mathbb{R}^4$ from a $2 \times 2$ Hermitian
matrix. -/
noncomputable def pauliInv (H : Matrix (Fin 2) (Fin 2) ℂ) : Spacetime :=
  WithLp.toLp 2 ![(H 0 0 + H 1 1).re / 2, (H 0 1 + H 1 0).re / 2,
    (H 1 0 - H 0 1).im / 2, (H 0 0 - H 1 1).re / 2]

theorem pauliInv_def (H : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliInv H = WithLp.toLp 2 ![(H 0 0 + H 1 1).re / 2, (H 0 1 + H 1 0).re / 2,
      (H 1 0 - H 0 1).im / 2, (H 0 0 - H 1 1).re / 2] := by rfl
@[simp] theorem pauliInv_apply_0 (H : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliInv H 0 = (H 0 0 + H 1 1).re / 2 := by rfl
@[simp] theorem pauliInv_apply_1 (H : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliInv H 1 = (H 0 1 + H 1 0).re / 2 := by rfl
@[simp] theorem pauliInv_apply_2 (H : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliInv H 2 = (H 1 0 - H 0 1).im / 2 := by rfl
@[simp] theorem pauliInv_apply_3 (H : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliInv H 3 = (H 0 0 - H 1 1).re / 2 := by rfl
@[simp] theorem pauliInv_pauliMatrix (x : Spacetime) : pauliInv (pauliMatrix x) = x := by
  ext i; fin_cases i <;> simp

theorem pauliMatrix_pauliInv {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    pauliMatrix (pauliInv H) = H := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) hH.eq
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 1 1).im) hH.eq
  have h01r := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).re) hH.eq
  have h01i := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) hH.eq
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im]
    at h00 h11 h01r h01i
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> linarith

private theorem sl2_ext_iff {M N : Matrix.SpecialLinearGroup (Fin 2) ℂ} :
    M = N ↔ ∀ i j : Fin 2, M.1 i j = N.1 i j :=
  ⟨fun h i j ↦ congrArg (fun X : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ X.1 i j) h,
    fun h ↦ Subtype.ext (Matrix.ext h)⟩

private theorem sl2_mul_apply (M N : Matrix.SpecialLinearGroup (Fin 2) ℂ) (i j : Fin 2) :
    (M * N).1 i j = M.1 i 0 * N.1 0 j + M.1 i 1 * N.1 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private def sl2Upper (z : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![1, z], ![0, 1]], by simp [Matrix.det_fin_two]⟩
private def sl2Lower (z : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![1, 0], ![z, 1]], by simp [Matrix.det_fin_two]⟩

private theorem sl2_factorization_of_ne_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hc : A.1 1 0 ≠ 0) :
    ∃ z₁ z₂ z₃ : ℂ, A = sl2Upper z₁ * sl2Lower z₂ * sl2Upper z₃ := by
  set a := A.1 0 0; set b := A.1 0 1; set c := A.1 1 0; set d := A.1 1 1
  have hdet : a * d - b * c = 1 := by have hd := A.2; rw [Matrix.det_fin_two] at hd; exact hd
  refine ⟨(a - 1) / c, c, (d - 1) / c, ?_⟩
  rw [sl2_ext_iff]; intro i j; rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
  fin_cases i <;> fin_cases j <;> dsimp [sl2Upper, sl2Lower]
  · change a = _; field_simp [hc]; ring
  · change b = _; field_simp [hc]; linear_combination -hdet
  · change c = _; ring
  · change d = _; field_simp [hc]; ring

private theorem sl2_factorization (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (∃ z₁ z₂ z₃ : ℂ, A = sl2Upper z₁ * sl2Lower z₂ * sl2Upper z₃) ∨
      (∃ z₀ z₁ z₂ z₃ : ℂ, A = sl2Lower z₀ * (sl2Upper z₁ * sl2Lower z₂ * sl2Upper z₃)) := by
  by_cases hc : A.1 1 0 ≠ 0
  · exact Or.inl (sl2_factorization_of_ne_zero A hc)
  · right; push Not at hc
    have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
      have hd := A.2; rw [Matrix.det_fin_two] at hd; exact hd
    rw [hc, mul_zero, sub_zero] at hdet
    let B := sl2Lower 1 * A
    have hB : B.1 1 0 ≠ 0 := by
      change (sl2Lower 1 * A).1 1 0 ≠ 0
      rw [sl2_mul_apply]; dsimp [sl2Lower]; simpa [hc] using left_ne_zero_of_mul_eq_one hdet
    obtain ⟨z₁, z₂, z₃, hfacB⟩ := sl2_factorization_of_ne_zero B hB
    refine ⟨-1, z₁, z₂, z₃, ?_⟩
    rw [← hfacB, sl2_ext_iff]; intro i j
    change A.1 i j = (sl2Lower (-1) * (sl2Lower 1 * A)).1 i j
    rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
    fin_cases i <;> fin_cases j <;> dsimp [sl2Lower] <;> ring

private theorem joined_one_sl2Upper (z : ℂ) : Joined 1 (sl2Upper z) :=
  ⟨{ toFun := fun t ↦ sl2Upper ((t.1 : ℂ) * z)
     continuous_toFun := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
       fin_cases i <;> fin_cases j <;> dsimp [sl2Upper] <;> try exact continuous_const
       exact (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const) _
     source' := by rw [sl2_ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [sl2Upper]
     target' := by rw [sl2_ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [sl2Upper] }⟩

private theorem joined_one_sl2Lower (z : ℂ) : Joined 1 (sl2Lower z) :=
  ⟨{ toFun := fun t ↦ sl2Lower ((t.1 : ℂ) * z)
     continuous_toFun := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
       fin_cases i <;> fin_cases j <;> dsimp [sl2Lower] <;> try exact continuous_const
       exact (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const) _
     source' := by rw [sl2_ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [sl2Lower]
     target' := by rw [sl2_ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [sl2Lower] }⟩

private theorem joined_one_mul {g h : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg : Joined 1 g) (hh : Joined 1 h) : Joined 1 (g * h) := by
  rcases hg with ⟨γ₁⟩; rcases hh with ⟨γ₂⟩
  exact ⟨{ toFun := fun t ↦ γ₁ t * γ₂ t
           continuous_toFun := γ₁.continuous.mul γ₂.continuous
           source' := by simp
           target' := by simp }⟩

private theorem joined_one_sl2C (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Joined 1 A := by
  rcases sl2_factorization A with ⟨z₁, z₂, z₃, rfl⟩ | ⟨z₀, z₁, z₂, z₃, rfl⟩
  · exact joined_one_mul (joined_one_mul (joined_one_sl2Upper _) (joined_one_sl2Lower _))
      (joined_one_sl2Upper _)
  · exact joined_one_mul (joined_one_sl2Lower _)
      (joined_one_mul (joined_one_mul (joined_one_sl2Upper _) (joined_one_sl2Lower _))
        (joined_one_sl2Upper _))

/-- The group $\mathrm{SL}(2, \mathbb{C})$ is path-connected. -/
theorem isPathConnected_univ_sl2C :
    IsPathConnected (Set.univ : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)) := by
  let hpc : PathConnectedSpace (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
    ⟨⟨1⟩, fun x y ↦ (joined_one_sl2C x).symm.trans (joined_one_sl2C y)⟩
  exact @isPathConnected_univ _ _ hpc

private noncomputable def spinorAct (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : Spacetime) :
    Spacetime := pauliInv (M.1 * pauliMatrix x * M.1ᴴ)

private theorem isHermitian_conj_pauli (M : Matrix (Fin 2) (Fin 2) ℂ) (x : Spacetime) :
    (M * pauliMatrix x * Mᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (isHermitian_pauliMatrix x).eq, Matrix.mul_assoc]

private theorem spinorAct_one (x : Spacetime) : spinorAct 1 x = x := by simp [spinorAct]

private theorem spinorAct_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : Spacetime) :
    spinorAct (M * N) x = spinorAct M (spinorAct N x) := by
  simp only [spinorAct, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul]
  rw [pauliMatrix_pauliInv (isHermitian_conj_pauli N.1 x)]; simp only [Matrix.mul_assoc]

private theorem spinorAct_add (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x y : Spacetime) :
    spinorAct M (x + y) = spinorAct M x + spinorAct M y := by
  have hp : pauliMatrix (x + y) = pauliMatrix x + pauliMatrix y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  simp only [spinorAct, hp, Matrix.mul_add, Matrix.add_mul]
  ext k; fin_cases k <;> simp <;> ring

private theorem spinorAct_smul (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (c : ℝ) (x : Spacetime) :
    spinorAct M (c • x) = c • spinorAct M x := by
  have hp : pauliMatrix (c • x) = (c : ℂ) • pauliMatrix x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  simp only [spinorAct, hp, Matrix.mul_smul, Matrix.smul_mul]
  ext k; fin_cases k <;> simp <;> ring

private theorem spinorAct_quad (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : Spacetime) :
    minkowskiInner (spinorAct M x) (spinorAct M x) = minkowskiInner x x := by
  apply Complex.ofReal_injective
  rw [← neg_inj, ← det_pauliMatrix, ← det_pauliMatrix, spinorAct,
    pauliMatrix_pauliInv (isHermitian_conj_pauli M.1 x), Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, M.2]; simp

private noncomputable def spinorToFullLorentz :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →* LorentzGroup4 where
  toFun M :=
    ⟨LinearEquiv.toContinuousLinearEquiv
      { toFun := spinorAct M
        invFun := spinorAct M⁻¹
        map_add' := spinorAct_add M
        map_smul' := spinorAct_smul M
        left_inv := fun x ↦ by rw [← spinorAct_mul, inv_mul_cancel, spinorAct_one]
        right_inv := fun x ↦ by rw [← spinorAct_mul, mul_inv_cancel, spinorAct_one] },
      fun x y ↦ by
        change minkowskiInner (spinorAct M x) (spinorAct M y) = minkowskiInner x y
        have hxy := spinorAct_quad M (x + y)
        rw [spinorAct_add] at hxy
        simp only [minkowskiInner_add_left, minkowskiInner_add_right,
          minkowskiInner_comm y x, minkowskiInner_comm (spinorAct M y) (spinorAct M x)] at hxy
        linarith [spinorAct_quad M x, spinorAct_quad M y]⟩
  map_one' := by ext x i; exact congrArg (fun v : Spacetime ↦ v i) (spinorAct_one x)
  map_mul' M N := by ext x i; exact congrArg (fun v : Spacetime ↦ v i) (spinorAct_mul M N x)

private theorem continuous_spinorToFullLorentz : Continuous spinorToFullLorentz := by
  rw [continuous_lorentzGroup4_iff]; refine continuous_matrix fun i j ↦ ?_
  have hM : Continuous (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ M.1) :=
    continuous_subtype_val
  have hentry (r s : Fin 2) : Continuous fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
      (M.1 * pauliMatrix (stdBasis j) * M.1ᴴ) r s :=
    ((hM.mul continuous_const).mul hM.matrix_conjTranspose).matrix_elem r s
  simp only [Function.comp_apply, lorentzToMatrix_apply]
  change Continuous fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
    pauliInv (M.1 * pauliMatrix (stdBasis j) * M.1ᴴ) i
  fin_cases i
  · exact (Complex.continuous_re.comp ((hentry 0 0).add (hentry 1 1))).div_const 2
  · exact (Complex.continuous_re.comp ((hentry 0 1).add (hentry 1 0))).div_const 2
  · exact (Complex.continuous_im.comp ((hentry 1 0).sub (hentry 0 1))).div_const 2
  · exact (Complex.continuous_re.comp ((hentry 0 0).sub (hentry 1 1))).div_const 2

private theorem isClopen_pos {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hne : ∀ x, f x ≠ 0) : IsClopen { x | 0 < f x } := by
  have hc : { x | 0 < f x }ᶜ = { x | f x < 0 } := by
    ext x; change ¬ 0 < f x ↔ f x < 0; rw [not_lt]
    exact ⟨fun h ↦ lt_of_le_of_ne h (hne x), le_of_lt⟩
  exact ⟨isOpen_compl_iff.mp (hc ▸ isOpen_Iio.preimage hf), isOpen_Ioi.preimage hf⟩

private theorem spinorToFullLorentz_mem_restricted (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    spinorToFullLorentz M ∈ RestrictedLorentzGroup4 := by
  refine ⟨?_, ?_⟩
  · let f (N : Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
      (lorentzToMatrix (spinorToFullLorentz N)).det
    have hsq (N) : f N ^ 2 = 1 := det_lorentzToMatrix_sq (spinorToFullLorentz N)
    have hcl : IsClopen { N | 0 < f N } := isClopen_pos
      (continuous_lorentzToMatrix.matrix_det.comp continuous_spinorToFullLorentz)
      (fun N h0 ↦ by have := hsq N; nlinarith)
    have h1 : (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) ∈ { N | 0 < f N } := by
      change 0 < (lorentzToMatrix (spinorToFullLorentz 1)).det
      rw [map_one, lorentzToMatrix_one, Matrix.det_one]; exact zero_lt_one
    let hpre : PreconnectedSpace (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
      ⟨isPathConnected_univ_sl2C.isConnected.isPreconnected⟩
    have hpos : 0 < f M :=
      Set.eq_univ_iff_forall.mp (@IsClopen.eq_univ _ _ hpre _ hcl ⟨1, h1⟩) M
    rcases sq_eq_one_iff.mp (hsq M) with h | h
    · simpa [f, det_lorentzToMatrix] using h
    · linarith
  · have hnonneg : 0 ≤ (spinorToFullLorentz M : Spacetime → Spacetime) e₀ 0 := by
      change 0 ≤ pauliInv (M.1 * pauliMatrix e₀ * M.1ᴴ) 0
      rw [pauliMatrix_e₀, Matrix.mul_one, pauliInv_apply_0]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        RCLike.star_def, Complex.mul_conj, Complex.add_re, Complex.ofReal_re]
      linarith [Complex.normSq_nonneg (M.1 0 0), Complex.normSq_nonneg (M.1 0 1),
        Complex.normSq_nonneg (M.1 1 0), Complex.normSq_nonneg (M.1 1 1)]
    nlinarith [one_le_time_entry_sq (spinorToFullLorentz M)]

/-- The spinor group homomorphism $Y : \mathrm{SL}(2, \mathbb{C}) \to L_+^\uparrow$ acting via
$x \mapsto \mathrm{pauliInv}(M \, \mathrm{pauliMatrix}(x) \, M^\dagger)$. -/
noncomputable def spinorToLorentz :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →* RestrictedLorentzGroup4 where
  toFun M := ⟨spinorToFullLorentz M, spinorToFullLorentz_mem_restricted M⟩
  map_one' := Subtype.ext spinorToFullLorentz.map_one
  map_mul' M N := Subtype.ext (spinorToFullLorentz.map_mul M N)

@[simp] theorem spinorToLorentz_apply (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : Spacetime) :
    ((spinorToLorentz M : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime) x =
      pauliInv (M.1 * pauliMatrix x * M.1ᴴ) := by rfl
theorem continuous_spinorToLorentz : Continuous spinorToLorentz :=
  Continuous.subtype_mk continuous_spinorToFullLorentz _

private theorem mat2_mul3_apply (A B C : Matrix (Fin 2) (Fin 2) ℂ) (r s : Fin 2) :
    (A * B * C) r s = (A r 0 * B 0 0 + A r 1 * B 1 0) * C 0 s +
      (A r 0 * B 0 1 + A r 1 * B 1 1) * C 1 s := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mostowBoost_apply_coords (t : ℝ) (x : Spacetime) :
    ((orthochronousToMostow.symm (TauCeti.Mostow.LorentzGroup.boost t)).1 :
      Spacetime ≃L[ℝ] Spacetime) x = WithLp.toLp 2
      ![Real.cosh t * x 0 + Real.sinh t * x 1,
        Real.sinh t * x 0 + Real.cosh t * x 1, x 2, x 3] := by
  rw [orthochronousToMostow_symm_apply, spacetimeSplitCLE_apply,
    TauCeti.Mostow.LorentzGroup.boost_apply, spatialPart_apply]
  ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i
  rw [spacetimeSplitCLE_symm_apply_succ]; refine Fin.cases (by simp) (fun k ↦ ?_) j
  rw [TauCeti.Mostow.hypConsCLM_succ, TauCeti.Mostow.hypTailCLM_apply]; fin_cases k <;> simp

private noncomputable def sl2Boost1 (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(Real.cosh (t / 2) : ℂ), (Real.sinh (t / 2) : ℂ)],
      ![(Real.sinh (t / 2) : ℂ), (Real.cosh (t / 2) : ℂ)]], by
    rw [Matrix.det_fin_two]; dsimp; norm_cast
    linear_combination Real.cosh_sq_sub_sinh_sq (t / 2)⟩

private theorem spinorToLorentz_sl2Boost1 (t : ℝ) :
    (spinorToLorentz (sl2Boost1 t)).1 =
      (orthochronousToMostow.symm (TauCeti.Mostow.LorentzGroup.boost t)).1 := by
  ext x i
  rw [show ((spinorToLorentz (sl2Boost1 t)).1 : Spacetime ≃L[ℝ] Spacetime) x =
    pauliInv ((sl2Boost1 t).1 * pauliMatrix x * (sl2Boost1 t).1ᴴ) from rfl,
    mostowBoost_apply_coords]
  set ch := Real.cosh (t / 2); set sh := Real.sinh (t / 2)
  have ht : t = 2 * (t / 2) := by ring
  have hch : Real.cosh t = ch ^ 2 + sh ^ 2 := by conv_lhs => rw [ht, Real.cosh_two_mul]
  have hsh : Real.sinh t = 2 * sh * ch := by conv_lhs => rw [ht, Real.sinh_two_mul]
  have hcs : ch ^ 2 - sh ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (t / 2)
  have hM : (sl2Boost1 t).1 = Matrix.of ![![(ch : ℂ), (sh : ℂ)], ![(sh : ℂ), (ch : ℂ)]] := rfl
  fin_cases i <;> dsimp only
  · change pauliInv _ 0 = _
    rw [pauliInv_apply_0, mat2_mul3_apply, mat2_mul3_apply, hM]; simp [hch, hsh]; ring
  · change pauliInv _ 1 = _
    rw [pauliInv_apply_1, mat2_mul3_apply, mat2_mul3_apply, hM]; simp [hch, hsh]; ring
  · change pauliInv _ 2 = _
    rw [pauliInv_apply_2, mat2_mul3_apply, mat2_mul3_apply, hM]; simp; linear_combination x 2 * hcs
  · change pauliInv _ 3 = _
    rw [pauliInv_apply_3, mat2_mul3_apply, mat2_mul3_apply, hM]; simp; linear_combination x 3 * hcs

private noncomputable def rot02Iso (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.isometryOfInner
    { toFun := fun v ↦ WithLp.toLp 2
        ![Real.cos θ * v 0 + Real.sin θ * v 2, v 1, -Real.sin θ * v 0 + Real.cos θ * v 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }
    (fun u v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_three, star_trivial]; dsimp
      linear_combination (u 0 * v 0 + u 2 * v 2) * Real.cos_sq_add_sin_sq θ)
  |>.toLinearIsometryEquiv rfl
@[simp] private theorem rot02Iso_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rot02Iso θ v = WithLp.toLp 2
      ![Real.cos θ * v 0 + Real.sin θ * v 2, v 1, -Real.sin θ * v 0 + Real.cos θ * v 2] := rfl

private noncomputable def sl2Rot01 (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I, 0],
      ![0, (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I]], by
    set c := Real.cos (θ / 2); set s := Real.sin (θ / 2)
    rw [Matrix.det_fin_two]; dsimp
    have h : ((c : ℂ) - (s : ℂ) * Complex.I) * ((c : ℂ) + (s : ℂ) * Complex.I) - 0 * 0 =
        ((c ^ 2 + s ^ 2 : ℝ) : ℂ) := by push_cast; ring_nf; simp [Complex.I_sq]
    rw [h, Real.cos_sq_add_sin_sq, Complex.ofReal_one]⟩

private noncomputable def sl2Rot02 (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ)],
      ![(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]], by
    rw [Matrix.det_fin_two]; dsimp; norm_cast
    linear_combination Real.cos_sq_add_sin_sq (θ / 2)⟩

private theorem half_angle_cos_sin (θ : ℝ) :
    Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 ∧
      Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 ∧
      Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  have ht : θ = 2 * (θ / 2) := by ring
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by conv_lhs => rw [ht, Real.cos_two_mul]
  refine ⟨Real.cos_sq_add_sin_sq _, by linarith [Real.cos_sq_add_sin_sq (θ / 2)], ?_⟩
  conv_lhs => rw [ht, Real.sin_two_mul]

private theorem spinorToLorentz_sl2Rot01 (θ : ℝ) :
    (spinorToLorentz (sl2Rot01 θ)).1 = ofSpatialOrthogonal (rot01Iso θ) := by
  ext x i; obtain ⟨hcs, hc2, hs2⟩ := half_angle_cos_sin θ
  set c := Real.cos (θ / 2); set s := Real.sin (θ / 2)
  have hM : (sl2Rot01 θ).1 = Matrix.of ![![(c : ℂ) - (s : ℂ) * Complex.I, 0],
    ![0, (c : ℂ) + (s : ℂ) * Complex.I]] := rfl
  rw [show ((spinorToLorentz (sl2Rot01 θ)).1 : Spacetime ≃L[ℝ] Spacetime) x =
    pauliInv ((sl2Rot01 θ).1 * pauliMatrix x * (sl2Rot01 θ).1ᴴ) from rfl]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [ofSpatialOrthogonal_apply_zero, pauliInv_apply_0, mat2_mul3_apply, mat2_mul3_apply, hM]
    simp; linear_combination x 0 * hcs
  · rw [ofSpatialOrthogonal_apply_succ]; fin_cases j <;> dsimp only
    · change pauliInv _ 1 = _
      rw [pauliInv_apply_1, mat2_mul3_apply, mat2_mul3_apply, hM]; simp [hc2, hs2]; ring
    · change pauliInv _ 2 = _
      rw [pauliInv_apply_2, mat2_mul3_apply, mat2_mul3_apply, hM]; simp [hc2, hs2]; ring
    · change pauliInv _ 3 = _
      rw [pauliInv_apply_3, mat2_mul3_apply, mat2_mul3_apply, hM]
      simp; linear_combination x 3 * hcs

private theorem spinorToLorentz_sl2Rot02 (θ : ℝ) :
    (spinorToLorentz (sl2Rot02 θ)).1 = ofSpatialOrthogonal (rot02Iso θ) := by
  ext x i; obtain ⟨hcs, hc2, hs2⟩ := half_angle_cos_sin θ
  set c := Real.cos (θ / 2); set s := Real.sin (θ / 2)
  have hM : (sl2Rot02 θ).1 = Matrix.of ![![(c : ℂ), -(s : ℂ)], ![(s : ℂ), (c : ℂ)]] := rfl
  rw [show ((spinorToLorentz (sl2Rot02 θ)).1 : Spacetime ≃L[ℝ] Spacetime) x =
    pauliInv ((sl2Rot02 θ).1 * pauliMatrix x * (sl2Rot02 θ).1ᴴ) from rfl]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [ofSpatialOrthogonal_apply_zero, pauliInv_apply_0, mat2_mul3_apply, mat2_mul3_apply, hM]
    simp; linear_combination x 0 * hcs
  · rw [ofSpatialOrthogonal_apply_succ]; fin_cases j <;> dsimp only
    · change pauliInv _ 1 = _
      rw [pauliInv_apply_1, mat2_mul3_apply, mat2_mul3_apply, hM]; simp [hc2, hs2]; ring
    · change pauliInv _ 2 = _
      rw [pauliInv_apply_2, mat2_mul3_apply, mat2_mul3_apply, hM]
      simp; linear_combination x 2 * hcs
    · change pauliInv _ 3 = _
      rw [pauliInv_apply_3, mat2_mul3_apply, mat2_mul3_apply, hM]; simp [hc2, hs2]; ring

private theorem rot01Iso_apply_neg (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rot01Iso θ (rot01Iso (-θ) v) = v := by
  ext i; fin_cases i <;> simp
  · linear_combination v 0 * Real.cos_sq_add_sin_sq θ
  · linear_combination v 1 * Real.cos_sq_add_sin_sq θ

private theorem rot02Iso_neg_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rot02Iso (-θ) (rot02Iso θ v) = v := by
  ext i; fin_cases i <;> simp
  · linear_combination v 0 * Real.cos_sq_add_sin_sq θ
  · linear_combination v 2 * Real.cos_sq_add_sin_sq θ

private theorem exists_polar_rot (a b : ℝ) :
    ∃ θ : ℝ, Real.cos θ * a + Real.sin θ * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -Real.sin θ * a + Real.cos θ * b = 0 := by
  let z : ℂ := ⟨a, b⟩
  have ha : a = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hb : b = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  have hn : ‖z‖ = Real.sqrt (a ^ 2 + b ^ 2) := by rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  refine ⟨z.arg, ?_, by rw [ha, hb]; ring⟩
  calc Real.cos z.arg * a + Real.sin z.arg * b
      = ‖z‖ * (Real.cos z.arg ^ 2 + Real.sin z.arg ^ 2) := by rw [ha, hb]; ring
    _ = Real.sqrt (a ^ 2 + b ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one, hn]

private theorem det_rot02Iso (θ : ℝ) : LinearMap.det (rot02Iso θ).toLinearMap = 1 := by
  rw [← det_ofSpatialOrthogonal, ← spinorToLorentz_sl2Rot02]; exact (spinorToLorentz _).2.1

private theorem orth_e3_coord (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {i j : Fin 3} (hij : i ≠ j) (hAj : A (EuclideanSpace.single j 1) = EuclideanSpace.single j 1) :
    A (EuclideanSpace.single i 1) j = 0 := by
  have hi := A.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [hAj, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.single, PiLp.single_apply,
    ite_eq_right_iff.mpr fun h ↦ (hij h.symm).elim] at hi
  simpa using hi

private theorem so3_mem_range_spinor
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hU : LinearMap.det U.toLinearMap = 1) :
    ofSpatialSpecialOrthogonal U hU ∈ spinorToLorentz.range := by
  let e30 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e31 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e32 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  set w := U e32
  have hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have hn : ‖w‖ ^ 2 = 1 := by simp [w, e32]
    rw [EuclideanSpace.norm_sq_eq] at hn; simpa [Fin.sum_univ_three] using hn
  obtain ⟨θ₁, hθ₁a, hθ₁b⟩ := exists_polar_rot (w 0) (w 1)
  obtain ⟨θ₂, hθ₂a, hθ₂b⟩ := exists_polar_rot (Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) (w 2)
  rw [show Real.sqrt (Real.sqrt (w 0 ^ 2 + w 1 ^ 2) ^ 2 + w 2 ^ 2) = 1 by
    rw [Real.sq_sqrt (by positivity), hw, Real.sqrt_one]] at hθ₂a
  let V := U.trans ((rot01Iso (-θ₁)).trans (rot02Iso (θ₂ - Real.pi / 2)))
  have hV_e2 : V e32 = e32 := by
    change rot02Iso (θ₂ - Real.pi / 2) (rot01Iso (-θ₁) w) = e32
    have hc : Real.cos (θ₂ - Real.pi / 2) = Real.sin θ₂ := by
      rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hs : Real.sin (θ₂ - Real.pi / 2) = -Real.cos θ₂ := by
      rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    ext i; fin_cases i <;> simp [e32, EuclideanSpace.single, hc, hs]
    · linear_combination -hθ₂b + Real.sin θ₂ * hθ₁a
    · linear_combination hθ₁b
    · linear_combination hθ₂a + Real.cos θ₂ * hθ₁a
  set u := V e30
  have hu2 : u 2 = 0 := orth_e3_coord V (by decide) hV_e2
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hn : ‖u‖ ^ 2 = 1 := by simp [u, e30]
    rw [EuclideanSpace.norm_sq_eq] at hn
    have hsum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by simpa [Fin.sum_univ_three] using hn
    linarith [show u 2 ^ 2 = 0 by simp [hu2]]
  obtain ⟨θ₃, hθ₃a, hθ₃b⟩ := exists_polar_rot (u 0) (u 1)
  rw [hu_sq, Real.sqrt_one] at hθ₃a
  let W := V.trans (rot01Iso (-θ₃))
  have hW_e2 : W e32 = e32 := by
    change rot01Iso (-θ₃) (V e32) = e32; rw [hV_e2]
    ext i; fin_cases i <;> simp [e32, EuclideanSpace.single]
  have hW_e0 : W e30 = e30 := by
    change rot01Iso (-θ₃) u = e30; ext i; fin_cases i <;> simp [e30, EuclideanSpace.single, hu2]
    · linear_combination hθ₃a
    · linear_combination hθ₃b
  have hdetW : LinearMap.det W.toLinearMap = 1 := by
    change LinearMap.det ((rot01Iso (-θ₃)).toLinearMap.comp
      ((rot02Iso (θ₂ - Real.pi / 2)).toLinearMap.comp
        ((rot01Iso (-θ₁)).toLinearMap.comp U.toLinearMap))) = 1
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp, det_rot01Iso, det_rot02Iso,
      det_rot01Iso, hU]; norm_num
  have hW_e1 : W e31 = e31 := by
    set z := W e31
    have hz0 : z 0 = 0 := orth_e3_coord W (by decide) hW_e0
    have hz2 : z 2 = 0 := orth_e3_coord W (by decide) hW_e2
    let b3 : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b3 W.toLinearMap, Matrix.det_fin_three] at hdetW
    have hb0 : W.toLinearMap (b3 0) = e30 := by
      change W (b3 0) = e30; rwa [show b3 0 = e30 by simp [b3, e30]]
    have hb1 : W.toLinearMap (b3 1) = z := by
      change W (b3 1) = z; rw [show b3 1 = e31 by simp [b3, e31]]
    have hb2 : W.toLinearMap (b3 2) = e32 := by
      change W (b3 2) = e32; rwa [show b3 2 = e32 by simp [b3, e32]]
    simp only [LinearMap.toMatrix_apply, hb0, hb1, hb2] at hdetW
    have hz1 : z 1 = 1 := by simpa [b3, z, hz0, hz2, e30, e32, EuclideanSpace.single] using hdetW
    ext i; fin_cases i <;> simp [z, hz0, hz1, hz2, e31, EuclideanSpace.single]
  have hU_eq : U = (rot01Iso θ₃).trans ((rot02Iso (-(θ₂ - Real.pi / 2))).trans (rot01Iso θ₁)) := by
    ext v i
    have hWv : rot01Iso (-θ₃) (rot02Iso (θ₂ - Real.pi / 2) (rot01Iso (-θ₁) (U v))) = v := by
      change W v = v
      have hv : v = v 0 • e30 + v 1 • e31 + v 2 • e32 := by
        ext k; fin_cases k <;> simp [e30, e31, e32, EuclideanSpace.single]
      conv_lhs => rw [hv, map_add, map_add, map_smul, map_smul, map_smul, hW_e0, hW_e1, hW_e2]
      exact hv.symm
    have h1 := congrArg (rot01Iso θ₁ ∘ rot02Iso (-(θ₂ - Real.pi / 2)) ∘ rot01Iso θ₃) hWv
    dsimp only [Function.comp_apply] at h1
    rw [rot01Iso_apply_neg, rot02Iso_neg_apply, rot01Iso_apply_neg] at h1
    exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) h1
  refine ⟨sl2Rot01 θ₁ * sl2Rot02 (-(θ₂ - Real.pi / 2)) * sl2Rot01 θ₃, Subtype.ext ?_⟩
  rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, spinorToLorentz_sl2Rot01,
    spinorToLorentz_sl2Rot02, spinorToLorentz_sl2Rot01, coe_ofSpatialSpecialOrthogonal, hU_eq,
    ofSpatialOrthogonal_mul, ofSpatialOrthogonal_mul, mul_assoc]

private noncomputable def spatialReflY :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.isometryOfInner
    { toFun := fun (v : EuclideanSpace ℝ (Fin 3)) ↦
        (WithLp.toLp 2 ![v 0, -v 1, v 2] : EuclideanSpace ℝ (Fin 3))
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
    (fun u v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_three, star_trivial]; dsimp; ring)
  |>.toLinearIsometryEquiv rfl

@[simp] private theorem spatialReflY_apply (v : EuclideanSpace ℝ (Fin 3)) :
    spatialReflY v = WithLp.toLp 2 ![v 0, -v 1, v 2] := rfl

private theorem ofSpatialOrthogonal_spatialReflY_apply (x : Spacetime) :
    (ofSpatialOrthogonal spatialReflY : Spacetime ≃L[ℝ] Spacetime) x =
      WithLp.toLp 2 ![x 0, x 1, -x 2, x 3] := by
  ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i
  rw [ofSpatialOrthogonal_apply_succ]; fin_cases j <;> simp

private theorem det_spatialReflY : LinearMap.det spatialReflY.toLinearMap = -1 := by
  let b3 : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b3 spatialReflY.toLinearMap, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, b3, EuclideanSpace.single]

/-- The spinor homomorphism $Y : \mathrm{SL}(2, \mathbb{C}) \to L_+^\uparrow$ is surjective. -/
theorem spinorToLorentz_surjective : Function.Surjective spinorToLorentz := by
  intro Λ₀
  obtain ⟨U₁, U₂, t, hcart⟩ := TauCeti.Mostow.LorentzGroup.cartan_decomposition
    (orthochronousToMostow ⟨Λ₀.1, Λ₀.2.2⟩)
  let B4 : LorentzGroup4 := (orthochronousToMostow.symm (TauCeti.Mostow.LorentzGroup.boost t)).1
  have hB4 : B4 = (spinorToLorentz (sl2Boost1 t)).1 := (spinorToLorentz_sl2Boost1 t).symm
  have hΛ₀_eq : Λ₀.1 = ofSpatialOrthogonal U₁ * B4 * ofSpatialOrthogonal U₂ := by
    have hsymm := congrArg (fun X ↦ (orthochronousToMostow.symm X).1) hcart
    rw [MulEquiv.symm_apply_apply, map_mul, map_mul] at hsymm
    have hcoe (x y : { Λ : LorentzGroup4 // 0 < (Λ : Spacetime → Spacetime) e₀ 0 }) :
        (x * y).1 = x.1 * y.1 := rfl
    simpa only [hcoe, ← ofSpatialOrthogonal_def] using hsymm
  have hdetB4 : LinearMap.det (B4 : Spacetime ≃L[ℝ] Spacetime).toLinearMap = 1 :=
    hB4 ▸ (spinorToLorentz (sl2Boost1 t)).2.1
  have hdet_prod : LinearMap.det U₁.toLinearMap * LinearMap.det U₂.toLinearMap = 1 := by
    have hd := Λ₀.2.1; rw [hΛ₀_eq] at hd
    change LinearMap.det ((ofSpatialOrthogonal U₁ : Spacetime ≃L[ℝ] Spacetime).toLinearMap.comp
      ((B4 : Spacetime ≃L[ℝ] Spacetime).toLinearMap.comp
        (ofSpatialOrthogonal U₂ : Spacetime ≃L[ℝ] Spacetime).toLinearMap)) = 1 at hd
    rwa [LinearMap.det_comp, LinearMap.det_comp, det_ofSpatialOrthogonal,
      det_ofSpatialOrthogonal, hdetB4, one_mul] at hd
  have hU1_sq : LinearMap.det U₁.toLinearMap ^ 2 = 1 := by
    rw [← det_ofSpatialOrthogonal, ← det_lorentzToMatrix]
    exact det_lorentzToMatrix_sq (ofSpatialOrthogonal U₁)
  rcases sq_eq_one_iff.mp hU1_sq with hd1 | hd1
  · have hd2 : LinearMap.det U₂.toLinearMap = 1 := by
      rw [hd1, one_mul] at hdet_prod; exact hdet_prod
    obtain ⟨M₁, hM₁⟩ := so3_mem_range_spinor U₁ hd1
    obtain ⟨M₂, hM₂⟩ := so3_mem_range_spinor U₂ hd2
    refine ⟨M₁ * sl2Boost1 t * M₂, Subtype.ext ?_⟩
    rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, hM₁, hM₂,
      coe_ofSpatialSpecialOrthogonal, coe_ofSpatialSpecialOrthogonal, ← hB4, ← hΛ₀_eq]
  · have hd2 : LinearMap.det U₂.toLinearMap = -1 := by rw [hd1, neg_one_mul] at hdet_prod; linarith
    let U₁' := spatialReflY.trans U₁; let U₂' := U₂.trans spatialReflY
    have hd1' : LinearMap.det U₁'.toLinearMap = 1 := by
      change LinearMap.det (U₁.toLinearMap.comp spatialReflY.toLinearMap) = 1
      rw [LinearMap.det_comp, hd1, det_spatialReflY]; ring
    have hd2' : LinearMap.det U₂'.toLinearMap = 1 := by
      change LinearMap.det (spatialReflY.toLinearMap.comp U₂.toLinearMap) = 1
      rw [LinearMap.det_comp, det_spatialReflY, hd2]; ring
    have hrefl_inv : ofSpatialOrthogonal spatialReflY * ofSpatialOrthogonal spatialReflY = 1 := by
      rw [← ofSpatialOrthogonal_mul,
        show spatialReflY.trans spatialReflY = LinearIsometryEquiv.refl ℝ _ by
          ext v i; fin_cases i <;> simp]
      ext x i; refine Fin.cases (by simp; rfl) (fun j ↦ by simp; rfl) i
    have hcomm : ofSpatialOrthogonal spatialReflY * B4 = B4 * ofSpatialOrthogonal spatialReflY := by
      ext x i
      change (ofSpatialOrthogonal spatialReflY : Spacetime ≃L[ℝ] Spacetime)
        ((B4 : Spacetime ≃L[ℝ] Spacetime) x) i =
        (B4 : Spacetime ≃L[ℝ] Spacetime)
          ((ofSpatialOrthogonal spatialReflY : Spacetime ≃L[ℝ] Spacetime) x) i
      rw [mostowBoost_apply_coords, ofSpatialOrthogonal_spatialReflY_apply,
        ofSpatialOrthogonal_spatialReflY_apply, mostowBoost_apply_coords]
      fin_cases i <;> simp
    obtain ⟨M₁, hM₁⟩ := so3_mem_range_spinor U₁' hd1'
    obtain ⟨M₂, hM₂⟩ := so3_mem_range_spinor U₂' hd2'
    refine ⟨M₁ * sl2Boost1 t * M₂, Subtype.ext ?_⟩
    rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, hM₁, hM₂,
      coe_ofSpatialSpecialOrthogonal, coe_ofSpatialSpecialOrthogonal, ← hB4,
      show ofSpatialOrthogonal U₁' = ofSpatialOrthogonal U₁ * ofSpatialOrthogonal spatialReflY
        from ofSpatialOrthogonal_mul spatialReflY U₁,
      show ofSpatialOrthogonal U₂' = ofSpatialOrthogonal spatialReflY * ofSpatialOrthogonal U₂
        from ofSpatialOrthogonal_mul U₂ spatialReflY]
    calc ofSpatialOrthogonal U₁ * ofSpatialOrthogonal spatialReflY * B4 *
          (ofSpatialOrthogonal spatialReflY * ofSpatialOrthogonal U₂)
        = ofSpatialOrthogonal U₁ * (ofSpatialOrthogonal spatialReflY * B4) *
            ofSpatialOrthogonal spatialReflY * ofSpatialOrthogonal U₂ := by group
      _ = ofSpatialOrthogonal U₁ * B4 *
            (ofSpatialOrthogonal spatialReflY * ofSpatialOrthogonal spatialReflY) *
            ofSpatialOrthogonal U₂ := by rw [hcomm]; group
      _ = Λ₀.1 := by rw [hrefl_inv, mul_one, ← hΛ₀_eq]

theorem isConnected_range_spinorToLorentz :
    IsConnected (Set.range (Subtype.val ∘ spinorToLorentz)) := by
  rw [← Set.image_univ]
  exact (isPathConnected_univ_sl2C.image
    (continuous_subtype_val.comp continuous_spinorToLorentz)).isConnected

theorem range_spinorToLorentz_eq :
    Set.range (Subtype.val ∘ spinorToLorentz) = (RestrictedLorentzGroup4 : Set LorentzGroup4) := by
  ext Λ; refine ⟨by rintro ⟨M, rfl⟩; exact (spinorToLorentz M).2, fun hΛ ↦ ?_⟩
  obtain ⟨M, hM⟩ := spinorToLorentz_surjective ⟨Λ, hΛ⟩
  exact ⟨M, congrArg Subtype.val hM⟩

theorem isConnected_restrictedLorentzGroup4 :
    IsConnected (RestrictedLorentzGroup4 : Set LorentzGroup4) :=
  range_spinorToLorentz_eq ▸ isConnected_range_spinorToLorentz

private noncomputable def sl2Diag (c : ℂ) (hc : c ≠ 0) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![c, 0], ![0, c⁻¹]], by simp [Matrix.det_fin_two, mul_inv_cancel₀ hc]⟩

private theorem sl2Diag_inv (c : ℂ) (hc : c ≠ 0) :
    (sl2Diag c hc)⁻¹ = sl2Diag c⁻¹ (inv_ne_zero hc) := by
  apply inv_eq_of_mul_eq_one_left
  rw [sl2_ext_iff]; intro i j; rw [sl2_mul_apply]
  fin_cases i <;> fin_cases j <;> dsimp [sl2Diag] <;> simp [hc]

private theorem sl2Diag_conj_upper (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    sl2Diag c hc * sl2Upper z * (sl2Diag c hc)⁻¹ = sl2Upper (c ^ 2 * z) := by
  rw [sl2Diag_inv, sl2_ext_iff]; intro i j; simp only [sl2_mul_apply]
  fin_cases i <;> fin_cases j <;> dsimp [sl2Diag, sl2Upper] <;> field_simp [hc] <;> ring

private theorem sl2Diag_conj_lower (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    (sl2Diag c hc)⁻¹ * sl2Lower z * sl2Diag c hc = sl2Lower (c ^ 2 * z) := by
  rw [sl2Diag_inv, sl2_ext_iff]; intro i j; simp only [sl2_mul_apply]
  fin_cases i <;> fin_cases j <;> dsimp [sl2Diag, sl2Lower] <;> field_simp [hc] <;> ring

private theorem frobenius_trace_unitary_conj {n : ℕ} (V : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace ((V.1 * A * (V⁻¹).1)ᴴ * (V.1 * A * (V⁻¹).1)) = Matrix.trace (Aᴴ * A) := by
  have hVi : (V⁻¹).1 = V.1ᴴ := rfl
  have hVV : V.1ᴴ * V.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
  rw [hVi, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc Matrix.trace (V.1 * (Aᴴ * V.1ᴴ) * (V.1 * A * V.1ᴴ))
      = Matrix.trace (V.1 * (Aᴴ * (V.1ᴴ * V.1) * A) * V.1ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace (V.1ᴴ * (V.1 * (Aᴴ * A))) := by
        rw [hVV, Matrix.mul_one, Matrix.trace_mul_comm]
    _ = Matrix.trace (Aᴴ * A) := by rw [← Matrix.mul_assoc, hVV, Matrix.one_mul]

private theorem trace_conjTranspose_mul_self_re {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.trace (Aᴴ * A)).re = ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (A j i) := by
  have hterm (z : ℂ) : (starRingEnd ℂ z * z).re = Complex.normSq z := by
    simp [Complex.mul_re, Complex.normSq_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Complex.re_sum, hterm]

private theorem unitary_conj_eq_one_of_tendsto {n : ℕ}
    (ρ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin n) ℂ)
    (hρ : Continuous ρ) {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (V : ℕ → Matrix.unitaryGroup (Fin n) ℂ) (s : ℕ → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hconj : ∀ k : ℕ, ρ (s k) = V k * ρ g * (V k)⁻¹)
    (htend : Filter.Tendsto s Filter.atTop (nhds 1)) :
    ρ g = 1 := by
  have hval : Filter.Tendsto (fun k : ℕ ↦ (ρ (s k)).1 - 1) Filter.atTop (nhds 0) := by
    have hcont : Continuous (fun X : Matrix.unitaryGroup (Fin n) ℂ ↦ X.1 - 1) :=
      continuous_subtype_val.sub continuous_const
    simpa [Function.comp_def] using
      (hcont.continuousAt.tendsto.comp (hρ.continuousAt.tendsto.comp htend))
  have htr : Filter.Tendsto
      (fun k : ℕ ↦ (Matrix.trace (((ρ (s k)).1 - 1)ᴴ * ((ρ (s k)).1 - 1))).re)
      Filter.atTop (nhds 0) := by
    have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (Matrix.trace (Mᴴ * M)).re) :=
      Complex.continuous_re.comp (Continuous.matrix_trace (continuous_id.matrix_conjTranspose.mul
        continuous_id))
    simpa [Function.comp_def] using (hc.continuousAt.tendsto.comp hval)
  have hconst : ∀ k : ℕ, (Matrix.trace (((ρ (s k)).1 - 1)ᴴ * ((ρ (s k)).1 - 1))).re =
      (Matrix.trace (((ρ g).1 - 1)ᴴ * ((ρ g).1 - 1))).re := by
    intro k
    have hs' : (ρ (s k)).1 - 1 = (V k).1 * ((ρ g).1 - 1) * ((V k)⁻¹).1 := by
      have h1 : (ρ (s k)).1 = (V k).1 * (ρ g).1 * ((V k)⁻¹).1 := congrArg Subtype.val (hconj k)
      have hVV : (V k).1 * ((V k)⁻¹).1 = 1 := by
        rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
      rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVV]
    rw [hs', frobenius_trace_unitary_conj]
  have hzero : (Matrix.trace (((ρ g).1 - 1)ᴴ * ((ρ g).1 - 1))).re = 0 :=
    tendsto_const_nhds_iff.mp (by simpa only [hconst] using htr)
  rw [trace_conjTranspose_mul_self_re] at hzero
  have hentry : ∀ i j : Fin n, ((ρ g).1 - 1) j i = 0 := by
    intro i j
    have hle : Complex.normSq (((ρ g).1 - 1) j i) ≤
        ∑ a : Fin n, ∑ b : Fin n, Complex.normSq (((ρ g).1 - 1) b a) :=
      le_trans
        (Finset.single_le_sum (f := fun b : Fin n ↦ Complex.normSq (((ρ g).1 - 1) b i))
          (fun b _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun a : Fin n ↦ ∑ b : Fin n, Complex.normSq (((ρ g).1 - 1) b a))
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i))
    have hns : Complex.normSq (((ρ g).1 - 1) j i) = 0 :=
      le_antisymm (hzero ▸ hle) (Complex.normSq_nonneg _)
    exact Complex.normSq_eq_zero.mp hns
  apply Subtype.ext; ext j i; exact sub_eq_zero.mp (hentry i j)

/-- Every continuous finite-dimensional unitary representation of $\mathrm{SL}(2, \mathbb{C})$ is
trivial (cf. Knapp, Theorem 16.2). -/
theorem knapp_sl2C_finiteDim_unitary_trivial {n : ℕ}
    (ρ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin n) ℂ)
    (hρ : Continuous ρ) (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) : ρ M = 1 := by
  have hk_ne (k : ℕ) : ((1 : ℂ) / ((k : ℂ) + 1)) ≠ 0 := by
    apply one_div_ne_zero; exact_mod_cast (Nat.succ_ne_zero k)
  have hbase : Filter.Tendsto (fun k : ℕ ↦ (1 : ℂ) / ((k : ℂ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hupper : ∀ z : ℂ, ρ (sl2Upper z) = 1 := by
    intro z
    refine unitary_conj_eq_one_of_tendsto ρ hρ
      (fun k ↦ ρ (sl2Diag (1 / ((k : ℂ) + 1)) (hk_ne k)))
      (fun k ↦ sl2Upper ((1 / ((k : ℂ) + 1)) ^ 2 * z))
      (fun k ↦ by rw [← sl2Diag_conj_upper _ (hk_ne k) z, map_mul, map_mul, map_inv]) ?_
    have hsq : Filter.Tendsto (fun k : ℕ ↦ ((1 : ℂ) / ((k : ℂ) + 1)) ^ 2 * z)
        Filter.atTop (nhds 0) := by
      simpa using (hbase.pow 2).mul tendsto_const_nhds
    have hcont : Continuous (fun w : ℂ ↦ sl2Upper w) :=
      Continuous.subtype_mk (continuous_matrix fun i j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [sl2Upper] <;>
          first | exact continuous_id | exact continuous_const) _
    have h1 : sl2Upper 0 = 1 := by
      rw [sl2_ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [sl2Upper]
    simpa [h1, Function.comp_def] using (hcont.continuousAt.tendsto.comp hsq)
  have hlower : ∀ z : ℂ, ρ (sl2Lower z) = 1 := by
    intro z
    refine unitary_conj_eq_one_of_tendsto ρ hρ
      (fun k ↦ (ρ (sl2Diag (1 / ((k : ℂ) + 1)) (hk_ne k)))⁻¹)
      (fun k ↦ sl2Lower ((1 / ((k : ℂ) + 1)) ^ 2 * z))
      (fun k ↦ by rw [← sl2Diag_conj_lower _ (hk_ne k) z, map_mul, map_mul, map_inv, inv_inv]) ?_
    have hsq : Filter.Tendsto (fun k : ℕ ↦ ((1 : ℂ) / ((k : ℂ) + 1)) ^ 2 * z)
        Filter.atTop (nhds 0) := by
      simpa using (hbase.pow 2).mul tendsto_const_nhds
    have hcont : Continuous (fun w : ℂ ↦ sl2Lower w) :=
      Continuous.subtype_mk (continuous_matrix fun i j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [sl2Lower] <;>
          first | exact continuous_id | exact continuous_const) _
    have h1 : sl2Lower 0 = 1 := by
      rw [sl2_ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [sl2Lower]
    simpa [h1, Function.comp_def] using (hcont.continuousAt.tendsto.comp hsq)
  rcases sl2_factorization M with ⟨z₁, z₂, z₃, rfl⟩ | ⟨z₀, z₁, z₂, z₃, rfl⟩
  · simp [map_mul, hupper, hlower]
  · simp [map_mul, hupper, hlower]

end Papers.arxiv_2303_00156
