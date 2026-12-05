module

public import Papers.arxiv_2311_03109.LanczosBidiag

/-!
# Ritz Augmentation and Restarted Einstein Lanczos Bidiagonalization (Algorithm LBR)

Formalization of Section 3.3 (`\label{sec 3}`, equations
`\eqref{Ritz 1}`–`\eqref{neq res}`, and Algorithm 2) of
*Tensor Golub Kahan based on Einstein product* (`arXiv:2311.03109`,
`Tsvds-Einstein_V4.tex`):

1. **Repaired Ritz normal eigenvalue equation (line 446)**:
   `(Aᵀ *_N A) *_M Ṽ_{m,i} = s̃_{m,i}^2 Ṽ_{m,i} + s̃_{m,i} ((R_m ∘ e_m) ×_{M+1} u_{m,i}^T)`,
   repairing the missing square on `s̃_{m,i}` in the first term of line 446.
2. **Factorization state and non-breakdown positivity of `\widecheck{\alpha}_{k+1}`**:
   `Matrix.LanczosFactorization`, `Matrix.IsLanczosFactorization`, `Matrix.elbFactorization`,
   and the downward-induction theorem showing that every left singular vector of an unreduced
   upper bidiagonal matrix has nonzero bottom entry `u_{m,i}(m) ≠ 0`, so
   `\widecheck{\alpha}_{k+1} > 0` holds automatically after `ELB` whenever `0 < k < m` and
   `β_m ≠ 0`.
3. **Ritz initialization and one-step extension (`\eqref{Ritz 1}`–`\eqref{neq res}`)**:
   `Matrix.ritzRho`, `Matrix.ritzInitP`, `Matrix.ritzResK`, `Matrix.ritzAlphaInit`,
   `Matrix.ritzInitQ`, `Matrix.ritzInitMat`, `Matrix.ritzFInit`, equations `\eqref{eq Ritz 1}` and
   `\eqref{eq Ritz 2}`, the general Lanczos extension step `Matrix.ritzExtendStep`, exact
   arrow-bidiagonal matrix `Matrix.ritzFullMatrix` (`\eqref{Ritz 6}`), and equations
   `\eqref{eq Ritz 3}`, `\eqref{eq Ritz 4}`, `\eqref{Ritz 4}`, `\eqref{Ritz 5}`, and
   `\eqref{neq res}`.
4. **Algorithm 2 (`\label{alg Ritz}`, LBR)**:
   `Matrix.ritzAugment`, `Matrix.lbrStep`, and `Matrix.lbrIter`, preserving
   `Matrix.IsLanczosFactorization` across restart cycles.

## Main declarations

* `Matrix.einsteinMulVec_transpose_mul_self_approxRightSingular_eq` (repaired line 446).
* `Matrix.LanczosFactorization`, `Matrix.IsLanczosFactorization`, `Matrix.elbFactorization`,
  `Matrix.isLanczosFactorization_elb`.
* `Matrix.last_leftSingular_ne_zero_of_upperBidiag`, `Matrix.ritzAlphaInit_pos_of_elb`.
* `Matrix.ritzRho`, `Matrix.ritzInitP`, `Matrix.ritzResK`, `Matrix.ritzAlphaInit`,
  `Matrix.ritzInitQ`, `Matrix.ritzInitMat`, `Matrix.ritzFInit`,
  `Matrix.ritz_eq_ritz1`, `Matrix.ritz_eq_ritz2`.
* `Matrix.ritzExtendStep`, `Matrix.isLanczosFactorization_ritzExtendStep`,
  `Matrix.ritzExtendLoop`, `Matrix.ritzFullMatrix`, `Matrix.ritzAugment`,
  `Matrix.ritzAugment_isLanczosFactorization`, `Matrix.lbrStep`, `Matrix.lbrIter`.

## Source correspondence

Corresponds to `Tsvds-Einstein_V4.tex`, Section 3.3 (lines 441–619):
* Ritz eigenvalue equation (line 446, repaired):
  `Matrix.einsteinMulVec_transpose_mul_self_approxRightSingular_eq`.
* Ritz compression `\eqref{Ritz 1}`–`\eqref{eq Ritz 2}` (lines 458–520):
  `Matrix.ritzInitP`, `Matrix.ritzInitQ`, `Matrix.ritzInitMat`, `Matrix.ritz_eq_ritz1`,
  `Matrix.ritz_eq_ritz2`.
* Ritz extension `\eqref{eq Ritz 3}`–`\eqref{neq res}` (lines 522–586):
  `Matrix.ritzExtendStep`, `Matrix.isLanczosFactorization_ritzExtendStep`,
  `Matrix.ritzExtendLoop`, `Matrix.ritzFullMatrix`, `Matrix.ritzAugment_isLanczosFactorization`.
* Algorithm 2 (`\label{alg Ritz}`, lines 590–619): `Matrix.lbrStep`, `Matrix.lbrIter`,
  `Matrix.lbrStep_converged_spec`.

## Formalization Notes

Line 446 prints `Aᵀ *_N A *_M Ṽ_{m,i} = Ṽ_{i,m} s̃_{m,i} + (R_m ∘ e_m) ×_{M+1} u_i^T s̃_{m,i}`,
omitting the square on `s̃_{m,i}` in the first term; the true identity uses `s̃_{m,i}^2` (disproved
as written in `WitnessesAndErrata`). Minor typographical slips in the derivation prose on lines
541, 560, 566, and 574 do not affect the equations `\eqref{eq Ritz 3}`–`\eqref{neq res}`.
-/

@[expose] public section

namespace Papers.arxiv_2311_03109

open Matrix PaperLib.Matrix

/-! ### 1. Repaired Ritz Eigenvalue Equation (Line 446) -/

section RepairedRitzEigen

/-- **Repaired Ritz Normal Eigenvalue Equation (line 446)**:
under `\eqref{LB 1}` and `\eqref{LB 2}` (`0 < m`),
`(Aᵀ *_N A) *_M \widetilde{V}_{m,i} = \widetilde{s}_{m,i}^2 \widetilde{V}_{m,i} +
\widetilde{s}_{m,i} ((R_m ∘ e_m) ×_{M+1} u_{m,i}^T)`. -/
theorem einsteinMulVec_transpose_mul_self_approxRightSingular_eq {N M m : ℕ}
    {I : Fin N → ℕ} {J : Fin M → ℕ} {A : EinsteinTensor I J ℝ}
    {P : Matrix (MultiIdx J) (Fin m) ℝ} {Q : Matrix (MultiIdx I) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin m) ℝ} {R : MultiIdx J → ℝ} {D : FullSVD m m} (hm : 0 < m)
    (hLB1 : einsteinMulStack A (tensorStack P) = modeProdLast Bᵀ (tensorStack Q))
    (hLB2 : einsteinMulStack (einsteinTranspose A) (tensorStack Q) =
      modeProdLast B (tensorStack P) +
        tensorVecOuter R (Pi.single ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ 1))
    (hD : D.IsFullSVD B) (i : Fin m) :
    let uCol : Fin m → ℝ := fun r ↦ D.U r i
    let em : Fin m → ℝ := Pi.single ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ 1
    einsteinMulVec (einsteinMul (einsteinTranspose A) A) (approxRightSingular P D i) =
        (approxSingularVal D i ^ 2) • approxRightSingular P D i +
          approxSingularVal D i • tensorStackSlice
            (modeProdLast (Matrix.replicateRow (Fin 1) uCol) (tensorVecOuter R em)) 0 ∧
      einsteinMulVec (einsteinMul (einsteinTranspose A) A) (approxRightSingular P D i) =
        (approxSingularVal D i ^ 2) • approxRightSingular P D i +
          (approxSingularVal D i * uCol ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) • R := by
  intro uCol em
  have h1 := einsteinMulVec_approxRightSingular_eq hLB1 hD i
  have h2 := einsteinMulVec_transpose_approxLeftSingular_eq hm hLB2 hD i
  constructor
  · rw [einsteinMulVec_einsteinMul, h1, einsteinMulVec_smul, h2.1, smul_add, smul_smul, ← sq]
  · rw [einsteinMulVec_einsteinMul, h1, einsteinMulVec_smul, h2.2, smul_add, smul_smul, smul_smul,
      ← sq]

end RepairedRitzEigen

/-! ### 2. Lanczos Factorization Object and Unreduced Bidiagonal Eigenvector Positivity -/

section FactorizationState

/-- Concrete `m`-step Einstein Lanczos factorization `(P, Q, B, res)` with
`P : Matrix (MultiIdx J) (Fin m) ℝ`, `Q : Matrix (MultiIdx I) (Fin m) ℝ`,
`B : Matrix (Fin m) (Fin m) ℝ`, and right residual `res : MultiIdx J → ℝ`. -/
@[ext]
structure LanczosFactorization {N M : ℕ} (I : Fin N → ℕ) (J : Fin M → ℕ) (m : ℕ) where
  /-- Orthonormal right tensor basis matrix `P ∈ ℝ^{d_J × m}`. -/
  P : Matrix (MultiIdx J) (Fin m) ℝ
  /-- Orthonormal left tensor basis matrix `Q ∈ ℝ^{d_I × m}`. -/
  Q : Matrix (MultiIdx I) (Fin m) ℝ
  /-- Projection matrix `B ∈ ℝ^{m × m}` (bidiagonal or arrow-bidiagonal). -/
  B : Matrix (Fin m) (Fin m) ℝ
  /-- Residual tensor `R ∈ ℝ^{J}` orthogonal to all columns of `P`. -/
  res : MultiIdx J → ℝ

/-- Invariant predicate asserting `F : LanczosFactorization I J m` (`0 < m`) has orthonormal
columns `P`, `Q`, residual orthogonal to `P`, and satisfies `\eqref{LB 1}`–`\eqref{LB 2}`. -/
def IsLanczosFactorization {N M m : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (A : EinsteinTensor I J ℝ) (F : LanczosFactorization I J m) : Prop :=
  0 < m ∧
    F.P.IsOrthonormalCols ∧
    F.Q.IsOrthonormalCols ∧
    (∀ j : Fin m, frobeniusInner F.res (fun i ↦ F.P i j) = 0) ∧
    einsteinMulStack A (tensorStack F.P) = modeProdLast F.Bᵀ (tensorStack F.Q) ∧
    einsteinMulStack (einsteinTranspose A) (tensorStack F.Q) =
      modeProdLast F.B (tensorStack F.P) +
        (if hm : 0 < m then
          tensorVecOuter F.res (Pi.single ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ 1)
        else 0)

/-- Definitional expansion of `Matrix.IsLanczosFactorization`. -/
theorem isLanczosFactorization_def {N M m : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (A : EinsteinTensor I J ℝ) (F : LanczosFactorization I J m) :
    IsLanczosFactorization A F ↔
      0 < m ∧ F.P.IsOrthonormalCols ∧ F.Q.IsOrthonormalCols ∧
        (∀ j : Fin m, frobeniusInner F.res (fun i ↦ F.P i j) = 0) ∧
        einsteinMulStack A (tensorStack F.P) = modeProdLast F.Bᵀ (tensorStack F.Q) ∧
        einsteinMulStack (einsteinTranspose A) (tensorStack F.Q) =
          modeProdLast F.B (tensorStack F.P) +
            (if hm : 0 < m then
              tensorVecOuter F.res (Pi.single ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ 1)
            else 0) := Iff.rfl

/-- Positivity `0 < m` for any valid `Matrix.IsLanczosFactorization`. -/
theorem IsLanczosFactorization.pos {N M m : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    {A : EinsteinTensor I J ℝ} {F : LanczosFactorization I J m}
    (hF : IsLanczosFactorization A F) : 0 < m := hF.1

/-- First Lanczos bidiagonalization identity `A *_M ℙ_m = ℚ_m ×_{N+1} B_m^T` (`\eqref{LB 1}`)
extracted from `Matrix.IsLanczosFactorization`. -/
theorem IsLanczosFactorization.eq_lb1 {N M m : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    {A : EinsteinTensor I J ℝ} {F : LanczosFactorization I J m}
    (hF : IsLanczosFactorization A F) :
    einsteinMulStack A (tensorStack F.P) = modeProdLast F.Bᵀ (tensorStack F.Q) := hF.2.2.2.2.1

/-- Second Lanczos bidiagonalization identity `Aᵀ *_N ℚ_m = ℙ_m ×_{M+1} B_m + R_m ∘ e_m`
(`\eqref{LB 2}`) extracted from `Matrix.IsLanczosFactorization`. -/
theorem IsLanczosFactorization.eq_lb2 {N M m : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    {A : EinsteinTensor I J ℝ} {F : LanczosFactorization I J m}
    (hF : IsLanczosFactorization A F) :
    einsteinMulStack (einsteinTranspose A) (tensorStack F.Q) =
      modeProdLast F.B (tensorStack F.P) +
        tensorVecOuter F.res (Pi.single ⟨m - 1, Nat.sub_lt hF.pos zero_lt_one⟩ 1) := by
  have h := hF.2.2.2.2.2
  rwa [dite_eq_left hF.pos] at h

/-- Constructive `LanczosFactorization` produced by `m` steps of Algorithm 1 (`ELB`). -/
noncomputable def elbFactorization {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (A : EinsteinTensor I J ℝ) (P₁ : MultiIdx J → ℝ) (m : ℕ) : LanczosFactorization I J m :=
  ⟨elbPMat A P₁ m, elbQMat A P₁ m, elbBidiag A P₁ m, elbRes A P₁ m⟩

/-- Definitional expansion of `Matrix.elbFactorization`. -/
theorem elbFactorization_def {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (A : EinsteinTensor I J ℝ) (P₁ : MultiIdx J → ℝ) (m : ℕ) :
    elbFactorization A P₁ m =
      ⟨elbPMat A P₁ m, elbQMat A P₁ m, elbBidiag A P₁ m, elbRes A P₁ m⟩ := rfl

/-- Under `Matrix.IsElbNonBreakdown A P₁ m`, `Matrix.elbFactorization` satisfies
`Matrix.IsLanczosFactorization`. -/
theorem isLanczosFactorization_elb {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    {A : EinsteinTensor I J ℝ} {P₁ : MultiIdx J → ℝ} {m : ℕ}
    (hnb : IsElbNonBreakdown A P₁ m) :
    IsLanczosFactorization A (elbFactorization A P₁ m) := by
  refine ⟨hnb.pos, isOrthonormalCols_elbPMat hnb, isOrthonormalCols_elbQMat hnb,
    fun j ↦ frobeniusInner_elbRes_elbP hnb j, (elb_eq_lb1 hnb).1, ?_⟩
  rw [dite_eq_left hnb.pos]
  exact (elb_eq_lb2 hnb).1

/-- For an unreduced upper bidiagonal matrix `B = upperBidiag α β` (`0 < m`, `∀ j, α j ≠ 0`,
`∀ j, β j ≠ 0`) and any full SVD `D : FullSVD m m`, every left singular vector has nonzero
bottom component `D.U ⟨m - 1, _⟩ i ≠ 0`. -/
theorem last_leftSingular_ne_zero_of_upperBidiag {m : ℕ} (hm : 0 < m)
    {α : Fin m → ℝ} {β : Fin (m - 1) → ℝ}
    (hα : ∀ j, α j ≠ 0) (hβ : ∀ j, β j ≠ 0) {D : FullSVD m m}
    (hD : D.IsFullSVD (upperBidiag α β)) (i : Fin m) :
    D.U ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ i ≠ 0 := by
  let B := upperBidiag α β
  have hB_upper : B.IsUpperBidiagonal := isUpperBidiagonal_upperBidiag α β
  let uCol : Fin m → ℝ := fun r ↦ D.U r i
  let vCol : Fin m → ℝ := fun r ↦ D.V r i
  let sVal : ℝ := D.s (Fin.cast (min_self m).symm i)
  have hcolU : (fun r ↦ D.toThin.U r (Fin.cast (min_self m).symm i)) = uCol := by
    ext r; rw [FullSVD.toThin_U]; exact congrArg (D.U r) (Fin.ext rfl)
  have hcolV : (fun r ↦ D.toThin.V r (Fin.cast (min_self m).symm i)) = vCol := by
    ext r; rw [FullSVD.toThin_V]; exact congrArg (D.V r) (Fin.ext rfl)
  have hBv : B *ᵥ vCol = sVal • uCol := by
    have hmul := hD.toOrderedThinSVD.1.mulVec_col_V (Fin.cast (min_self m).symm i)
    rwa [hcolU, hcolV, FullSVD.toThin_s] at hmul
  have hBtu : Bᵀ *ᵥ uCol = sVal • vCol := by
    have hmul := hD.toOrderedThinSVD.1.transpose_mulVec_col_U (Fin.cast (min_self m).symm i)
    rwa [hcolU, hcolV, FullSVD.toThin_s] at hmul
  intro hlast
  have hdown : ∀ (t : ℕ) (r : Fin m), m - 1 - t ≤ r.1 → vCol r = 0 ∧ uCol r = 0 := by
    intro t
    induction t with
    | zero =>
        intro r hr
        rw [Nat.sub_zero] at hr
        have hreq : r = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
          Fin.ext (by have := r.2; dsimp; omega)
        subst hreq
        have hu0 : uCol ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = 0 := hlast
        have hrow := congrFun hBv ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hu0, mul_zero] at hrow
        rw [Finset.sum_eq_single ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩] at hrow
        · rw [show B = upperBidiag α β from rfl, upperBidiag_apply_self] at hrow
          exact ⟨(mul_eq_zero.mp hrow).resolve_left (hα _), hu0⟩
        · intro c _ hc
          have hne1 : (c : ℕ) ≠ m - 1 := fun h ↦ hc (Fin.ext h)
          have hne2 : (c : ℕ) ≠ (m - 1) + 1 := by have := c.2; omega
          rw [hB_upper ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ c ⟨hne1, hne2⟩, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | succ t ih =>
        intro r hr
        by_cases hprev : m - 1 - t ≤ r.1
        · exact ih r hprev
        · have hreq : r.1 + 1 = m - 1 - t := by omega
          have hr1_lt : r.1 + 1 < m := by omega
          have hr_lt : r.1 < m - 1 := Nat.lt_sub_of_add_lt hr1_lt
          let r₁ : Fin m := ⟨r.1 + 1, hr1_lt⟩
          have hr1_eq : m - 1 - t ≤ r₁.1 := by dsimp [r₁]; omega
          have ih1 := ih r₁ hr1_eq
          have hrowT := congrFun hBtu r₁
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply,
            smul_eq_mul, ih1.1, mul_zero] at hrowT
          rw [Finset.sum_eq_single r] at hrowT
          · have hsup : B r r₁ = β ⟨r.1, hr_lt⟩ := by
              rw [show B = upperBidiag α β from rfl,
                upperBidiag_apply_of_eq_add_one _ _ (by dsimp [r₁])]
            rw [hsup] at hrowT
            have hu0 : uCol r = 0 := (mul_eq_zero.mp hrowT).resolve_left (hβ _)
            have hrow := congrFun hBv r
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hu0,
              mul_zero] at hrow
            rw [Finset.sum_eq_single r] at hrow
            · rw [show B = upperBidiag α β from rfl, upperBidiag_apply_self] at hrow
              exact ⟨(mul_eq_zero.mp hrow).resolve_left (hα _), hu0⟩
            · intro c _ hc
              by_cases hcr1 : c = r₁
              · subst hcr1; rw [ih1.1, mul_zero]
              · have hne1 : (c : ℕ) ≠ (r : ℕ) := fun h ↦ hc (Fin.ext h)
                have hne2 : (c : ℕ) ≠ (r : ℕ) + 1 := fun h ↦
                  hcr1 (Fin.ext (by dsimp [r₁]; exact h))
                rw [hB_upper r c ⟨hne1, hne2⟩, zero_mul]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro c _ hc
            by_cases hcr1 : c = r₁
            · subst hcr1; rw [ih1.2, mul_zero]
            · have hne1 : (r₁ : ℕ) ≠ (c : ℕ) := fun h ↦ hcr1 (Fin.ext h.symm)
              have hne2 : (r₁ : ℕ) ≠ (c : ℕ) + 1 := fun h ↦
                hc (Fin.ext (by dsimp [r₁] at h; omega))
              rw [hB_upper c r₁ ⟨hne1, hne2⟩, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hall : ∀ r : Fin m, uCol r = 0 := fun r ↦ (hdown (m - 1) r (by omega)).2
  have hnorm1 := hD.toOrderedThinSVD.1.dotProduct_col_U (Fin.cast (min_self m).symm i)
    (Fin.cast (min_self m).symm i)
  rw [ite_eq_left rfl, hcolU] at hnorm1
  have h0 : uCol ⬝ᵥ uCol = 0 := by
    simp only [dotProduct]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hall r, zero_mul]
  rw [h0] at hnorm1
  exact zero_ne_one hnorm1

end FactorizationState

/-! ### 3. Ritz Initialization and Compression Identities (Eqs. Ritz 1–Ritz 2) -/

section RitzInit

variable {N M m k : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- Normalized residual direction `P_{m+1} = β_m⁻¹ • R_m` (`\eqref{beta_m}`). -/
noncomputable def ritzLastP (R : MultiIdx J → ℝ) : MultiIdx J → ℝ :=
  (frobeniusNorm R)⁻¹ • R

/-- Definitional expansion of `Matrix.ritzLastP`. -/
theorem ritzLastP_def (R : MultiIdx J → ℝ) : ritzLastP R = (frobeniusNorm R)⁻¹ • R := rfl

/-- Gram coupling scalars `ρ_i = β_m * u_{m,i}(m)` (`0 ≤ i < k ≤ m`, lines 470–473). -/
noncomputable def ritzRho (F : LanczosFactorization I J m) (D : FullSVD m m) (hk : k ≤ m)
    (hm : 0 < m) : Fin k → ℝ :=
  fun i ↦ frobeniusNorm F.res * D.U ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ (Fin.castLE hk i)

/-- Definitional expansion of `Matrix.ritzRho`. -/
theorem ritzRho_def (F : LanczosFactorization I J m) (D : FullSVD m m) (hk : k ≤ m)
    (hm : 0 < m) (i : Fin k) :
    ritzRho F D hk hm i =
      frobeniusNorm F.res * D.U ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ (Fin.castLE hk i) := rfl

/-- Exact inner-product identity `⟨\widetilde{U}_{m,i}, A *_M P_{m+1}⟩ = ρ_i` (lines 470–473). -/
theorem frobeniusInner_approxLeftSingular_mulVec_ritzLastP {A : EinsteinTensor I J ℝ}
    {F : LanczosFactorization I J m} (hF : IsLanczosFactorization A F)
    {D : FullSVD m m} (hD : D.IsFullSVD F.B) (hk : k ≤ m)
    (hβ : frobeniusNorm F.res ≠ 0) (i : Fin k) :
    frobeniusInner (approxLeftSingular F.Q D (Fin.castLE hk i))
        (einsteinMulVec A (ritzLastP F.res)) =
      ritzRho F D hk hF.pos i := by
  have heq := (einsteinMulVec_transpose_approxLeftSingular_eq hF.pos hF.eq_lb2 hD
    (Fin.castLE hk i)).2
  rw [frobeniusInner_comm, frobeniusInner_einsteinMulVec_left, frobeniusInner_comm, heq,
    frobeniusInner_add_left, frobeniusInner_smul_left, frobeniusInner_smul_left]
  have hVP : frobeniusInner (approxRightSingular F.P D (Fin.castLE hk i)) (ritzLastP F.res) =
      0 := by
    rw [approxRightSingular_eq_mulVec, ritzLastP_def, frobeniusInner_smul_right,
      frobeniusInner_def]
    simp only [Matrix.mulVec, dotProduct]
    have hsum : (∑ x : MultiIdx J, (∑ j : Fin m, F.P x j * D.V j (Fin.castLE hk i)) * F.res x) =
        ∑ j : Fin m, D.V j (Fin.castLE hk i) * frobeniusInner F.res (fun x ↦ F.P x j) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [frobeniusInner_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    have hz : (∑ j : Fin m, D.V j (Fin.castLE hk i) * frobeniusInner F.res (fun x ↦ F.P x j)) =
        0 := Finset.sum_eq_zero fun j _ ↦ by rw [hF.2.2.2.1 j, mul_zero]
    rw [hz, mul_zero]
  have hRP : frobeniusInner F.res (ritzLastP F.res) = frobeniusNorm F.res := by
    rw [ritzLastP_def, frobeniusInner_smul_right, ← sq_frobeniusNorm, sq,
      ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]
  rw [hRP, hVP, mul_zero, zero_add, ritzRho_def, mul_comm]

/-- Initial Ritz-augmented right tensor matrix
`\widecheck{\mathbb{P}}_{k+1} = [\widetilde{V}_{m,1}, ..., \widetilde{V}_{m,k}, P_{m+1}]`
(`\eqref{Ritz 1}`, line 459). -/
noncomputable def ritzInitP (F : LanczosFactorization I J m) (D : FullSVD m m) (hk : k ≤ m) :
    Matrix (MultiIdx J) (Fin (k + 1)) ℝ :=
  Matrix.of fun x j ↦
    if hj : j.1 < k then approxRightSingular F.P D ⟨j.1, lt_of_lt_of_le hj hk⟩ x
    else ritzLastP F.res x

/-- Definitional expansion of `Matrix.ritzInitP`. -/
theorem ritzInitP_def (F : LanczosFactorization I J m) (D : FullSVD m m) (hk : k ≤ m) :
    ritzInitP F D hk = Matrix.of fun x j ↦
      if hj : j.1 < k then approxRightSingular F.P D ⟨j.1, lt_of_lt_of_le hj hk⟩ x
      else ritzLastP F.res x := rfl

@[simp, grind =] theorem ritzInitP_apply (F : LanczosFactorization I J m) (D : FullSVD m m)
    (hk : k ≤ m) (x : MultiIdx J) (j : Fin (k + 1)) :
    ritzInitP F D hk x j =
      if hj : j.1 < k then approxRightSingular F.P D ⟨j.1, lt_of_lt_of_le hj hk⟩ x
      else ritzLastP F.res x := rfl

/-- Residual tensor `\widecheck{\mathcal{R}}_k = A *_M P_{m+1} - ∑_{i < k} ρ_i \widetilde{U}_{m,i}`
(line 467). -/
noncomputable def ritzResK (A : EinsteinTensor I J ℝ) (F : LanczosFactorization I J m)
    (D : FullSVD m m) (hk : k ≤ m) (hm : 0 < m) : MultiIdx I → ℝ :=
  einsteinMulVec A (ritzLastP F.res) -
    ∑ i : Fin k, ritzRho F D hk hm i • approxLeftSingular F.Q D (Fin.castLE hk i)

/-- Definitional expansion of `Matrix.ritzResK`. -/
theorem ritzResK_def (A : EinsteinTensor I J ℝ) (F : LanczosFactorization I J m)
    (D : FullSVD m m) (hk : k ≤ m) (hm : 0 < m) :
    ritzResK A F D hk hm = einsteinMulVec A (ritzLastP F.res) -
      ∑ i : Fin k, ritzRho F D hk hm i • approxLeftSingular F.Q D (Fin.castLE hk i) := rfl

/-- Normalization scalar `\widecheck{\alpha}_{k+1} = ‖\widecheck{\mathcal{R}}_k‖_F` (line 475).
-/
noncomputable def ritzAlphaInit (A : EinsteinTensor I J ℝ) (F : LanczosFactorization I J m)
    (D : FullSVD m m) (hk : k ≤ m) (hm : 0 < m) : ℝ :=
  frobeniusNorm (ritzResK A F D hk hm)

/-- Definitional expansion of `Matrix.ritzAlphaInit`. -/
theorem ritzAlphaInit_def (A : EinsteinTensor I J ℝ) (F : LanczosFactorization I J m)
    (D : FullSVD m m) (hk : k ≤ m) (hm : 0 < m) :
    ritzAlphaInit A F D hk hm = frobeniusNorm (ritzResK A F D hk hm) := rfl

/-- **Automatic non-vanishing of `\widecheck{\alpha}_{k+1}` after ELB**: when `0 < k < m`,
`IsElbNonBreakdown A P₁ m`, and `β_m ≠ 0`, `\widecheck{\alpha}_{k+1} > 0` holds unconditionally.
-/
theorem ritzAlphaInit_pos_of_elb {A : EinsteinTensor I J ℝ} {P₁ : MultiIdx J → ℝ}
    (hk : k < m) (hnb : IsElbNonBreakdown A P₁ m) (hβm : elbBeta A P₁ (m - 1) ≠ 0)
    {D : FullSVD m m} (hD : D.IsFullSVD (elbBidiag A P₁ m)) :
    0 < ritzAlphaInit A (elbFactorization A P₁ m) D hk.le hnb.pos := by
  let F := elbFactorization A P₁ m
  have hF : IsLanczosFactorization A F := isLanczosFactorization_elb hnb
  have hβ_res : frobeniusNorm F.res = elbBeta A P₁ (m - 1) := by
    dsimp only [F]; rw [elbFactorization_def, elbRes_def, elbBeta_eq]
  have hβ_ne : frobeniusNorm F.res ≠ 0 := hβ_res ▸ hβm
  have hα_ne : ritzAlphaInit A F D hk.le hnb.pos ≠ 0 := by
    intro hzero
    rw [ritzAlphaInit_def, frobeniusNorm_eq_zero, ritzResK_def, sub_eq_zero] at hzero
    let i₀ : Fin m := ⟨k, hk⟩
    have hdot := congrArg (frobeniusInner (approxLeftSingular F.Q D i₀)) hzero
    have hlhs : frobeniusInner (approxLeftSingular F.Q D i₀)
        (einsteinMulVec A (ritzLastP F.res)) =
        frobeniusNorm F.res * D.U ⟨m - 1, Nat.sub_lt hnb.pos zero_lt_one⟩ i₀ := by
      have hi₀ := frobeniusInner_approxLeftSingular_mulVec_ritzLastP hF hD (le_refl m)
        hβ_ne i₀
      simpa [ritzRho_def] using hi₀
    have hrhs : frobeniusInner (approxLeftSingular F.Q D i₀)
        (∑ i : Fin k, ritzRho F D hk.le hnb.pos i •
          approxLeftSingular F.Q D (Fin.castLE hk.le i)) = 0 := by
      rw [frobeniusInner_sum_right]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [frobeniusInner_smul_right, frobeniusInner_approxLeftSingular hF.2.2.1 hD]
      have hne : i₀ ≠ Fin.castLE hk.le i := fun h ↦ by
        have := congrArg Fin.val h
        dsimp [i₀] at this; omega
      rw [ite_eq_right hne, mul_zero]
    rw [hlhs, hrhs] at hdot
    have hu_ne : D.U ⟨m - 1, Nat.sub_lt hnb.pos zero_lt_one⟩ i₀ ≠ 0 :=
      last_leftSingular_ne_zero_of_upperBidiag hnb.pos
        (fun j ↦ hnb.2.2.1 j.1 j.2) (fun j ↦ hnb.2.2.2 j.1 (by omega)) hD i₀
    exact (mul_ne_zero hβ_ne hu_ne) hdot
  exact lt_of_le_of_ne (frobeniusNorm_nonneg _) hα_ne.symm

/-- Initial Ritz-augmented left tensor matrix
`\widecheck{\mathbb{Q}}_{k+1} =
[\widetilde{U}_{m,1}, ..., \widetilde{U}_{m,k}, \widecheck{\mathcal{R}}_k']`
(`\eqref{Ritz 2}`, line 477). -/
noncomputable def ritzInitQ (A : EinsteinTensor I J ℝ) (F : LanczosFactorization I J m)
    (D : FullSVD m m) (hk : k ≤ m) (hm : 0 < m) :
    Matrix (MultiIdx I) (Fin (k + 1)) ℝ :=
  Matrix.of fun y j ↦
    if hj : j.1 < k then approxLeftSingular F.Q D ⟨j.1, lt_of_lt_of_le hj hk⟩ y
    else ((ritzAlphaInit A F D hk hm)⁻¹ • ritzResK A F D hk hm) y

/-- Definitional expansion of `Matrix.ritzInitQ`. -/
theorem ritzInitQ_def (A : EinsteinTensor I J ℝ) (F : LanczosFactorization I J m)
    (D : FullSVD m m) (hk : k ≤ m) (hm : 0 < m) :
    ritzInitQ A F D hk hm = Matrix.of fun y j ↦
      if hj : j.1 < k then approxLeftSingular F.Q D ⟨j.1, lt_of_lt_of_le hj hk⟩ y
      else ((ritzAlphaInit A F D hk hm)⁻¹ • ritzResK A F D hk hm) y := rfl

@[simp, grind =] theorem ritzInitQ_apply (A : EinsteinTensor I J ℝ)
    (F : LanczosFactorization I J m) (D : FullSVD m m) (hk : k ≤ m) (hm : 0 < m)
    (y : MultiIdx I) (j : Fin (k + 1)) :
    ritzInitQ A F D hk hm y j =
      if hj : j.1 < k then approxLeftSingular F.Q D ⟨j.1, lt_of_lt_of_le hj hk⟩ y
      else ((ritzAlphaInit A F D hk hm)⁻¹ • ritzResK A F D hk hm) y := rfl

/-- Arrow-head upper triangular `(k + 1) × (k + 1)` matrix `\widecheck{B}_{k+1}`
(`\eqref{Ritz 3}`, lines 481–486). -/
noncomputable def ritzInitMat (A : EinsteinTensor I J ℝ) (F : LanczosFactorization I J m)
    (D : FullSVD m m) (hk : k ≤ m) (hm : 0 < m) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦
    if _hi : i.1 < k then
      if _hj : j.1 < k then
        if i.1 = j.1 then approxSingularVal D ⟨i.1, lt_of_lt_of_le _hi hk⟩ else 0
      else ritzRho F D hk hm ⟨i.1, _hi⟩
    else if j.1 = k then ritzAlphaInit A F D hk hm else 0

/-- Definitional expansion of `Matrix.ritzInitMat`. -/
theorem ritzInitMat_def (A : EinsteinTensor I J ℝ) (F : LanczosFactorization I J m)
    (D : FullSVD m m) (hk : k ≤ m) (hm : 0 < m) :
    ritzInitMat A F D hk hm = Matrix.of fun i j ↦
      if _hi : i.1 < k then
        if _hj : j.1 < k then
          if i.1 = j.1 then approxSingularVal D ⟨i.1, lt_of_lt_of_le _hi hk⟩ else 0
        else ritzRho F D hk hm ⟨i.1, _hi⟩
      else if j.1 = k then ritzAlphaInit A F D hk hm else 0 := rfl

@[simp, grind =] theorem ritzInitMat_apply (A : EinsteinTensor I J ℝ)
    (F : LanczosFactorization I J m) (D : FullSVD m m) (hk : k ≤ m) (hm : 0 < m)
    (i j : Fin (k + 1)) :
    ritzInitMat A F D hk hm i j =
      if _hi : i.1 < k then
        if _hj : j.1 < k then
          if i.1 = j.1 then approxSingularVal D ⟨i.1, lt_of_lt_of_le _hi hk⟩ else 0
        else ritzRho F D hk hm ⟨i.1, _hi⟩
      else if j.1 = k then ritzAlphaInit A F D hk hm else 0 := rfl

/-- Remainder tensor
`\mathcal{F}_{k+1} = Aᵀ *_N \widecheck{\mathcal{R}}_k' - \widecheck{\alpha}_{k+1} P_{m+1}`
(line 509). -/
noncomputable def ritzFInit (A : EinsteinTensor I J ℝ) (F : LanczosFactorization I J m)
    (D : FullSVD m m) (hk : k ≤ m) (hm : 0 < m) : MultiIdx J → ℝ :=
  einsteinMulVec (einsteinTranspose A)
      ((ritzAlphaInit A F D hk hm)⁻¹ • ritzResK A F D hk hm) -
    ritzAlphaInit A F D hk hm • ritzLastP F.res

/-- Definitional expansion of `Matrix.ritzFInit`. -/
theorem ritzFInit_def (A : EinsteinTensor I J ℝ) (F : LanczosFactorization I J m)
    (D : FullSVD m m) (hk : k ≤ m) (hm : 0 < m) :
    ritzFInit A F D hk hm =
      einsteinMulVec (einsteinTranspose A)
          ((ritzAlphaInit A F D hk hm)⁻¹ • ritzResK A F D hk hm) -
        ritzAlphaInit A F D hk hm • ritzLastP F.res := rfl

/-- Orthonormality of `\widecheck{\mathbb{P}}_{k+1}` (`ritzInitP`). -/
theorem isOrthonormalCols_ritzInitP {A : EinsteinTensor I J ℝ} {F : LanczosFactorization I J m}
    (hF : IsLanczosFactorization A F) {D : FullSVD m m} (hD : D.IsFullSVD F.B)
    (hk : k ≤ m) (hβ : frobeniusNorm F.res ≠ 0) :
    (ritzInitP F D hk).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff_frobeniusInner]
  intro a b
  have hcol : ∀ (c : Fin (k + 1)), (fun x ↦ ritzInitP F D hk x c) =
      if hc : c.1 < k then approxRightSingular F.P D ⟨c.1, lt_of_lt_of_le hc hk⟩
      else ritzLastP F.res := fun c ↦ by
    ext x; rw [ritzInitP_apply]; split_ifs <;> rfl
  have hp_norm : frobeniusInner (ritzLastP F.res) (ritzLastP F.res) = 1 := by
    have hpos : 0 < frobeniusNorm F.res := lt_of_le_of_ne (frobeniusNorm_nonneg _) hβ.symm
    rw [← sq_frobeniusNorm, ritzLastP_def, frobeniusNorm_smul, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hβ, one_pow]
  have hp_orth : ∀ i : Fin m,
      frobeniusInner (approxRightSingular F.P D i) (ritzLastP F.res) = 0 := fun i ↦ by
    rw [approxRightSingular_eq_mulVec, ritzLastP_def, frobeniusInner_smul_right,
      frobeniusInner_def]
    simp only [Matrix.mulVec, dotProduct]
    have hsum : (∑ x : MultiIdx J, (∑ j : Fin m, F.P x j * D.V j i) * F.res x) =
        ∑ j : Fin m, D.V j i * frobeniusInner F.res (fun x ↦ F.P x j) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [frobeniusInner_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    have hz : (∑ j : Fin m, D.V j i * frobeniusInner F.res (fun x ↦ F.P x j)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hF.2.2.2.1 j, mul_zero]
    rw [hz, mul_zero]
  rw [hcol a, hcol b]
  by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
  · rw [dite_eq_left ha, dite_eq_left hb, frobeniusInner_approxRightSingular hF.2.1 hD]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : (⟨a.1, lt_of_lt_of_le ha hk⟩ : Fin m) ≠ ⟨b.1, lt_of_lt_of_le hb hk⟩ :=
        fun h ↦ hab (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
      rw [ite_eq_right hne, ite_eq_right hab]
  · have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
    rw [dite_eq_left ha, dite_eq_right hb, ite_eq_right hne, hp_orth]
  · have hne : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
    rw [dite_eq_right ha, dite_eq_left hb, ite_eq_right hne, frobeniusInner_comm, hp_orth]
  · have ha_eq : a = Fin.last k := Fin.ext (by have := a.2; rw [Fin.val_last]; omega)
    have hb_eq : b = Fin.last k := Fin.ext (by have := b.2; rw [Fin.val_last]; omega)
    rw [dite_eq_right ha, dite_eq_right hb, ha_eq, hb_eq, ite_eq_left rfl, hp_norm]

/-- Orthonormality of `\widecheck{\mathbb{Q}}_{k+1}` (`ritzInitQ`). -/
theorem isOrthonormalCols_ritzInitQ {A : EinsteinTensor I J ℝ} {F : LanczosFactorization I J m}
    (hF : IsLanczosFactorization A F) {D : FullSVD m m} (hD : D.IsFullSVD F.B)
    (hk : k ≤ m) (hβ : frobeniusNorm F.res ≠ 0)
    (hα : ritzAlphaInit A F D hk hF.pos ≠ 0) :
    (ritzInitQ A F D hk hF.pos).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff_frobeniusInner]
  intro a b
  let rUnit := (ritzAlphaInit A F D hk hF.pos)⁻¹ • ritzResK A F D hk hF.pos
  have hcol : ∀ c : Fin (k + 1), (fun y ↦ ritzInitQ A F D hk hF.pos y c) =
      if hc : c.1 < k then approxLeftSingular F.Q D ⟨c.1, lt_of_lt_of_le hc hk⟩
      else rUnit := fun c ↦ by
    ext y; rw [ritzInitQ_apply]; split_ifs <;> rfl
  have hr_norm : frobeniusInner rUnit rUnit = 1 := by
    have hpos : 0 < ritzAlphaInit A F D hk hF.pos :=
      lt_of_le_of_ne (frobeniusNorm_nonneg _) hα.symm
    rw [← sq_frobeniusNorm, frobeniusNorm_smul, abs_of_pos (inv_pos.mpr hpos),
      ← ritzAlphaInit_def, inv_mul_cancel₀ hα, one_pow]
  have hr_orth : ∀ i : Fin k,
      frobeniusInner (approxLeftSingular F.Q D (Fin.castLE hk i)) rUnit = 0 := fun i ↦ by
    rw [frobeniusInner_smul_right, ritzResK_def, frobeniusInner_sub_right,
      frobeniusInner_approxLeftSingular_mulVec_ritzLastP hF hD hk hβ i,
      frobeniusInner_sum_right]
    have hsum : (∑ j : Fin k, frobeniusInner (approxLeftSingular F.Q D (Fin.castLE hk i))
        (ritzRho F D hk hF.pos j • approxLeftSingular F.Q D (Fin.castLE hk j))) =
        ritzRho F D hk hF.pos i := by
      rw [Finset.sum_eq_single i]
      · rw [frobeniusInner_smul_right, frobeniusInner_approxLeftSingular hF.2.2.1 hD,
          ite_eq_left rfl, mul_one]
      · intro j _ hj
        rw [frobeniusInner_smul_right, frobeniusInner_approxLeftSingular hF.2.2.1 hD]
        have hne : Fin.castLE hk i ≠ Fin.castLE hk j := fun h ↦
          hj (Fin.ext (by have hv := congrArg Fin.val h; exact hv.symm))
        rw [ite_eq_right hne, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum, sub_self, mul_zero]
  rw [hcol a, hcol b]
  by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
  · rw [dite_eq_left ha, dite_eq_left hb, frobeniusInner_approxLeftSingular hF.2.2.1 hD]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hne : (⟨a.1, lt_of_lt_of_le ha hk⟩ : Fin m) ≠ ⟨b.1, lt_of_lt_of_le hb hk⟩ :=
        fun h ↦ hab (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
      rw [ite_eq_right hne, ite_eq_right hab]
  · have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
    rw [dite_eq_left ha, dite_eq_right hb, ite_eq_right hne]
    exact hr_orth ⟨a.1, ha⟩
  · have hne : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
    rw [dite_eq_right ha, dite_eq_left hb, ite_eq_right hne, frobeniusInner_comm]
    exact hr_orth ⟨b.1, hb⟩
  · have ha_eq : a = Fin.last k := Fin.ext (by have := a.2; rw [Fin.val_last]; omega)
    have hb_eq : b = Fin.last k := Fin.ext (by have := b.2; rw [Fin.val_last]; omega)
    rw [dite_eq_right ha, dite_eq_right hb, ha_eq, hb_eq, ite_eq_left rfl, hr_norm]

/-- **Equation `\eqref{eq Ritz 1}` (line 494)**:
`A *_M \widecheck{\mathbb{P}}_{k+1} = \widecheck{\mathbb{Q}}_{k+1} ×_{N+1} \widecheck{B}_{k+1}^T`.
-/
theorem ritz_eq_ritz1 {A : EinsteinTensor I J ℝ} {F : LanczosFactorization I J m}
    (hF : IsLanczosFactorization A F) {D : FullSVD m m} (hD : D.IsFullSVD F.B)
    (hk : k ≤ m) (hα : ritzAlphaInit A F D hk hF.pos ≠ 0) :
    einsteinMulStack A (tensorStack (ritzInitP F D hk)) =
      modeProdLast (ritzInitMat A F D hk hF.pos)ᵀ (tensorStack (ritzInitQ A F D hk hF.pos)) := by
  rw [einsteinMulStack_tensorStack, modeProdLast_tensorStack, Matrix.transpose_transpose]
  congr 1
  ext y j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs : ∑ x : MultiIdx J, A y x * ritzInitP F D hk x j =
      einsteinMulVec A (fun x ↦ ritzInitP F D hk x j) y :=
    (einsteinMulVec_apply A (fun x ↦ ritzInitP F D hk x j) y).symm
  rw [hlhs]
  by_cases hj : j.1 < k
  · have hj_col : (fun x ↦ ritzInitP F D hk x j) =
        approxRightSingular F.P D ⟨j.1, lt_of_lt_of_le hj hk⟩ := by
      ext x; rw [ritzInitP_apply, dite_eq_left hj]
    rw [hj_col, einsteinMulVec_approxRightSingular_eq hF.eq_lb1 hD]
    let r₀ : Fin (k + 1) := ⟨j.1, Nat.lt_succ_of_lt hj⟩
    rw [Finset.sum_eq_single r₀]
    · have hr₀_lt : r₀.1 < k := hj
      rw [ritzInitQ_apply, dite_eq_left hr₀_lt, ritzInitMat_apply,
        dite_eq_left hr₀_lt, dite_eq_left hj, ite_eq_left rfl, Pi.smul_apply, smul_eq_mul,
        mul_comm]
    · intro r _ hr
      have hentry : ritzInitMat A F D hk hF.pos r j = 0 := by
        rw [ritzInitMat_apply]
        by_cases hrl : r.1 < k
        · rw [dite_eq_left hrl, dite_eq_left hj, ite_eq_right (fun h ↦ hr (Fin.ext h))]
        · rw [dite_eq_right hrl, ite_eq_right (by omega)]
      rw [hentry, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hj_eq : j = Fin.last k := Fin.ext (by have := j.2; rw [Fin.val_last]; omega)
    subst hj_eq
    have hj_col : (fun x ↦ ritzInitP F D hk x (Fin.last k)) = ritzLastP F.res := by
      ext x; rw [ritzInitP_apply, Fin.val_last, dite_eq_right (lt_irrefl k)]
    rw [hj_col]
    have hexp : einsteinMulVec A (ritzLastP F.res) y =
        (∑ i : Fin k, ritzRho F D hk hF.pos i *
            approxLeftSingular F.Q D (Fin.castLE hk i) y) +
          ritzAlphaInit A F D hk hF.pos *
            ((ritzAlphaInit A F D hk hF.pos)⁻¹ • ritzResK A F D hk hF.pos) y := by
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hα, one_mul,
        ritzResK_def, Pi.sub_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hexp, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ritzInitQ_apply, Fin.val_castSucc, dite_eq_left i.2, ritzInitMat_apply,
        Fin.val_castSucc, dite_eq_left i.2, Fin.val_last, dite_eq_right (lt_irrefl k), mul_comm]
      rfl
    · rw [ritzInitQ_apply, Fin.val_last, dite_eq_right (lt_irrefl k), ritzInitMat_apply,
        Fin.val_last, dite_eq_right (lt_irrefl k), ite_eq_left rfl, mul_comm]

/-- Orthogonality of `\mathcal{F}_{k+1}` (`ritzFInit`) against `\widecheck{\mathbb{P}}_{k+1}`
(lines 507–511) and **Equation `\eqref{eq Ritz 2}` (line 519)**:
`Aᵀ *_N \widecheck{\mathbb{Q}}_{k+1} = \widecheck{\mathbb{P}}_{k+1} ×_{M+1} \widecheck{B}_{k+1} +
\mathcal{F}_{k+1} ∘ e_{k+1}`. -/
theorem ritz_eq_ritz2 {A : EinsteinTensor I J ℝ} {F : LanczosFactorization I J m}
    (hF : IsLanczosFactorization A F) {D : FullSVD m m} (hD : D.IsFullSVD F.B)
    (hk : k ≤ m) (hβ : frobeniusNorm F.res ≠ 0)
    (hα : ritzAlphaInit A F D hk hF.pos ≠ 0) :
    (∀ j : Fin (k + 1),
        frobeniusInner (ritzFInit A F D hk hF.pos) (fun x ↦ ritzInitP F D hk x j) = 0) ∧
      einsteinMulStack (einsteinTranspose A) (tensorStack (ritzInitQ A F D hk hF.pos)) =
        modeProdLast (ritzInitMat A F D hk hF.pos) (tensorStack (ritzInitP F D hk)) +
          tensorVecOuter (ritzFInit A F D hk hF.pos) (Pi.single (Fin.last k) 1) := by
  let rUnit := (ritzAlphaInit A F D hk hF.pos)⁻¹ • ritzResK A F D hk hF.pos
  have hQ_init := isOrthonormalCols_ritzInitQ hF hD hk hβ hα
  have hrUnit_orth : ∀ i : Fin k,
      frobeniusInner rUnit (approxLeftSingular F.Q D (Fin.castLE hk i)) = 0 := fun i ↦ by
    have hdot := (isOrthonormalCols_iff_frobeniusInner _).mp hQ_init (Fin.last k) i.castSucc
    rw [ite_eq_right (by simp [Fin.ext_iff]; omega)] at hdot
    have h1 : (fun y ↦ ritzInitQ A F D hk hF.pos y (Fin.last k)) = rUnit := by
      ext y; rw [ritzInitQ_apply, Fin.val_last, dite_eq_right (lt_irrefl k)]
    have h2 : (fun y ↦ ritzInitQ A F D hk hF.pos y i.castSucc) =
        approxLeftSingular F.Q D (Fin.castLE hk i) := by
      ext y; rw [ritzInitQ_apply, Fin.val_castSucc, dite_eq_left i.2]; rfl
    rwa [h1, h2] at hdot
  have hrUnit_norm : frobeniusInner rUnit rUnit = 1 := by
    have hdot := (isOrthonormalCols_iff_frobeniusInner _).mp hQ_init (Fin.last k) (Fin.last k)
    rw [ite_eq_left rfl] at hdot
    have h1 : (fun y ↦ ritzInitQ A F D hk hF.pos y (Fin.last k)) = rUnit := by
      ext y; rw [ritzInitQ_apply, Fin.val_last, dite_eq_right (lt_irrefl k)]
    rwa [h1] at hdot
  have hP_init := isOrthonormalCols_ritzInitP hF hD hk hβ
  have hForth : ∀ j : Fin (k + 1),
      frobeniusInner (ritzFInit A F D hk hF.pos) (fun x ↦ ritzInitP F D hk x j) = 0 := by
    intro j
    rw [ritzFInit_def, frobeniusInner_sub_left, frobeniusInner_einsteinMulVec_left,
      einsteinTranspose_einsteinTranspose]
    by_cases hj : j.1 < k
    · have hj_col : (fun x ↦ ritzInitP F D hk x j) =
          approxRightSingular F.P D ⟨j.1, lt_of_lt_of_le hj hk⟩ := by
        ext x; rw [ritzInitP_apply, dite_eq_left hj]
      have hp_orth : frobeniusInner (ritzLastP F.res) (fun x ↦ ritzInitP F D hk x j) = 0 := by
        have hdot := (isOrthonormalCols_iff_frobeniusInner _).mp hP_init (Fin.last k) j
        rw [ite_eq_right (fun h ↦ by
          have hv := congrArg Fin.val h; rw [Fin.val_last] at hv; omega)] at hdot
        have h1 : (fun x ↦ ritzInitP F D hk x (Fin.last k)) = ritzLastP F.res := by
          ext x; rw [ritzInitP_apply, Fin.val_last, dite_eq_right (lt_irrefl k)]
        rwa [h1] at hdot
      rw [frobeniusInner_smul_left, frobeniusInner_smul_left, hp_orth, mul_zero, sub_zero, hj_col,
        einsteinMulVec_approxRightSingular_eq hF.eq_lb1 hD, frobeniusInner_smul_right]
      have ho := hrUnit_orth ⟨j.1, hj⟩
      change frobeniusInner rUnit (approxLeftSingular F.Q D (Fin.castLE hk ⟨j.1, hj⟩)) = 0 at ho
      have hres_orth : frobeniusInner (ritzResK A F D hk hF.pos)
          (approxLeftSingular F.Q D ⟨j.1, lt_of_lt_of_le hj hk⟩) = 0 := by
        have hinv : (ritzAlphaInit A F D hk hF.pos)⁻¹ *
            frobeniusInner (ritzResK A F D hk hF.pos)
              (approxLeftSingular F.Q D ⟨j.1, lt_of_lt_of_le hj hk⟩) = 0 := by
          simpa [rUnit, frobeniusInner_smul_left] using ho
        exact (mul_eq_zero.mp hinv).resolve_left (inv_ne_zero hα)
      rw [hres_orth, mul_zero, mul_zero]
    · have hj_eq : j = Fin.last k := Fin.ext (by have := j.2; rw [Fin.val_last]; omega)
      subst hj_eq
      have hj_col : (fun x ↦ ritzInitP F D hk x (Fin.last k)) = ritzLastP F.res := by
        ext x; rw [ritzInitP_apply, Fin.val_last, dite_eq_right (lt_irrefl k)]
      have hp_norm : frobeniusInner (ritzLastP F.res) (ritzLastP F.res) = 1 := by
        have hdot := (isOrthonormalCols_iff_frobeniusInner _).mp hP_init (Fin.last k) (Fin.last k)
        rw [ite_eq_left rfl] at hdot
        rwa [hj_col] at hdot
      rw [hj_col, frobeniusInner_smul_left, frobeniusInner_smul_left, hp_norm, mul_one]
      have hexp : einsteinMulVec A (ritzLastP F.res) =
          (∑ i : Fin k, ritzRho F D hk hF.pos i • approxLeftSingular F.Q D (Fin.castLE hk i)) +
            ritzAlphaInit A F D hk hF.pos • rUnit := by
        dsimp only [rUnit]
        rw [smul_smul, mul_inv_cancel₀ hα, one_smul, ritzResK_def]
        abel
      have hres_ip : frobeniusInner (ritzResK A F D hk hF.pos)
          (einsteinMulVec A (ritzLastP F.res)) = ritzAlphaInit A F D hk hF.pos ^ 2 := by
        have hdot : frobeniusInner rUnit (einsteinMulVec A (ritzLastP F.res)) =
            ritzAlphaInit A F D hk hF.pos := by
          rw [hexp, frobeniusInner_add_right, frobeniusInner_sum_right]
          have hsum0 : (∑ i : Fin k, frobeniusInner rUnit
              (ritzRho F D hk hF.pos i • approxLeftSingular F.Q D (Fin.castLE hk i))) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [frobeniusInner_smul_right, hrUnit_orth i, mul_zero]
          rw [hsum0, zero_add, frobeniusInner_smul_right, hrUnit_norm, mul_one]
        have hdot' : (ritzAlphaInit A F D hk hF.pos)⁻¹ *
            frobeniusInner (ritzResK A F D hk hF.pos) (einsteinMulVec A (ritzLastP F.res)) =
            ritzAlphaInit A F D hk hF.pos := by
          simpa [rUnit, frobeniusInner_smul_left] using hdot
        have hm := congrArg (ritzAlphaInit A F D hk hF.pos * ·) hdot'
        rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul, ← sq] at hm
        exact hm
      rw [hres_ip, sq, ← mul_assoc, inv_mul_cancel₀ hα, one_mul, sub_self]
  refine ⟨hForth, ?_⟩
  rw [einsteinMulStack_tensorStack, modeProdLast_tensorStack, tensorVecOuter_def]
  rw [← tensorStackEquiv_def ℝ J (ritzInitP F D hk * (ritzInitMat A F D hk hF.pos)ᵀ),
    ← tensorStackEquiv_def ℝ J
      (Matrix.vecMulVec (ritzFInit A F D hk hF.pos) (Pi.single (Fin.last k) 1)),
    ← map_add, tensorStackEquiv_def]
  congr 1
  ext x j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  simp only [Matrix.transpose_apply]
  have hlhs : ∑ y : MultiIdx I, einsteinTranspose A x y * ritzInitQ A F D hk hF.pos y j =
      einsteinMulVec (einsteinTranspose A) (fun y ↦ ritzInitQ A F D hk hF.pos y j) x :=
    (einsteinMulVec_apply (einsteinTranspose A) (fun y ↦ ritzInitQ A F D hk hF.pos y j) x).symm
  rw [hlhs]
  by_cases hj : j.1 < k
  · have hj_col : (fun y ↦ ritzInitQ A F D hk hF.pos y j) =
        approxLeftSingular F.Q D ⟨j.1, lt_of_lt_of_le hj hk⟩ := by
      ext y; rw [ritzInitQ_apply, dite_eq_left hj]
    have he2 := (einsteinMulVec_transpose_approxLeftSingular_eq hF.pos hF.eq_lb2 hD
      ⟨j.1, lt_of_lt_of_le hj hk⟩).2
    have hr_last : D.U ⟨m - 1, Nat.sub_lt hF.pos zero_lt_one⟩ ⟨j.1, lt_of_lt_of_le hj hk⟩ •
        F.res = ritzRho F D hk hF.pos ⟨j.1, hj⟩ • ritzLastP F.res := by
      rw [ritzRho_def, ritzLastP_def, smul_smul, mul_assoc, mul_comm (D.U _ _), ← mul_assoc,
        mul_inv_cancel₀ hβ, one_mul]
      rfl
    have hsingle : (Pi.single (Fin.last k) 1 : Fin (k + 1) → ℝ) j = 0 :=
      Pi.single_eq_of_ne (fun h ↦ by
        have hv := congrArg Fin.val h; rw [Fin.val_last] at hv; omega) _
    rw [hj_col, he2, hr_last, hsingle, mul_zero, add_zero, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, Fin.sum_univ_castSucc]
    have hpre : (∑ r : Fin k, ritzInitP F D hk x r.castSucc *
        ritzInitMat A F D hk hF.pos j r.castSucc) =
        ritzInitP F D hk x j * approxSingularVal D ⟨j.1, lt_of_lt_of_le hj hk⟩ := by
      let j₀ : Fin k := ⟨j.1, hj⟩
      rw [Finset.sum_eq_single j₀]
      · rw [ritzInitMat_apply, dite_eq_left hj, Fin.val_castSucc, dite_eq_left j₀.2,
          ite_eq_left rfl]
        rfl
      · intro r _ hr
        have hne : (j : ℕ) ≠ (r : ℕ) := fun h ↦ hr (Fin.ext h.symm)
        rw [ritzInitMat_apply, dite_eq_left hj, Fin.val_castSucc, dite_eq_left r.2,
          ite_eq_right hne, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hj_P : ritzInitP F D hk x j =
        approxRightSingular F.P D ⟨j.1, lt_of_lt_of_le hj hk⟩ x := by
      rw [ritzInitP_apply, dite_eq_left hj]
    have hlast_P : ritzInitP F D hk x (Fin.last k) = ritzLastP F.res x := by
      rw [ritzInitP_apply, Fin.val_last, dite_eq_right (lt_irrefl k)]
    have hlast_M : ritzInitMat A F D hk hF.pos j (Fin.last k) =
        ritzRho F D hk hF.pos ⟨j.1, hj⟩ := by
      rw [ritzInitMat_apply, dite_eq_left hj, Fin.val_last, dite_eq_right (lt_irrefl k)]
    rw [hpre, hj_P, hlast_P, hlast_M]
    ring
  · have hj_eq : j = Fin.last k := Fin.ext (by have := j.2; rw [Fin.val_last]; omega)
    subst hj_eq
    have hj_col : (fun y ↦ ritzInitQ A F D hk hF.pos y (Fin.last k)) = rUnit := by
      ext y; rw [ritzInitQ_apply, Fin.val_last, dite_eq_right (lt_irrefl k)]
    rw [hj_col, Pi.single_eq_same, mul_one, Fin.sum_univ_castSucc]
    have hsum0 : (∑ r : Fin k, ritzInitP F D hk x r.castSucc *
        ritzInitMat A F D hk hF.pos (Fin.last k) r.castSucc) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [ritzInitMat_apply, Fin.val_last, dite_eq_right (lt_irrefl k),
          ite_eq_right (by rw [Fin.val_castSucc]; omega), mul_zero]
    rw [hsum0, zero_add]
    have hlast_P : ritzInitP F D hk x (Fin.last k) = ritzLastP F.res x := by
      rw [ritzInitP_apply, Fin.val_last, dite_eq_right (lt_irrefl k)]
    have hlast_M : ritzInitMat A F D hk hF.pos (Fin.last k) (Fin.last k) =
        ritzAlphaInit A F D hk hF.pos := by
      rw [ritzInitMat_apply, Fin.val_last, dite_eq_right (lt_irrefl k), ite_eq_left rfl]
    rw [hlast_P, hlast_M, ritzFInit_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change einsteinMulVec (einsteinTranspose A) rUnit x =
      ritzLastP F.res x * ritzAlphaInit A F D hk hF.pos +
        (einsteinMulVec (einsteinTranspose A) rUnit x -
          ritzAlphaInit A F D hk hF.pos * ritzLastP F.res x)
    ring

end RitzInit

/-! ### 4. Extension to Step `m`, Arrow-Bidiagonal Matrix (Ritz 6), and Algorithm 2 (LBR) -/

section RitzExtendAndLBR

variable {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- One Lanczos-type extension step advancing `F : LanczosFactorization I J n` (`0 < n`) to
`LanczosFactorization I J (n + 1)` (`\eqref{eq Ritz 3}`, `\eqref{eq Ritz 4}`). -/
noncomputable def ritzExtendStep (A : EinsteinTensor I J ℝ) {n : ℕ} (hn : 0 < n)
    (F : LanczosFactorization I J n) : LanczosFactorization I J (n + 1) :=
  let beta := frobeniusNorm F.res
  let pNew := beta⁻¹ • F.res
  let qLast : MultiIdx I → ℝ := fun y ↦ F.Q y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let qRaw := einsteinMulVec A pNew - beta • qLast
  let alpha := frobeniusNorm qRaw
  let qNew := alpha⁻¹ • qRaw
  let rNew := einsteinMulVec (einsteinTranspose A) qNew - alpha • pNew
  let PNew : Matrix (MultiIdx J) (Fin (n + 1)) ℝ := Matrix.of fun x j ↦
    if hj : j.1 < n then F.P x ⟨j.1, hj⟩ else pNew x
  let QNew : Matrix (MultiIdx I) (Fin (n + 1)) ℝ := Matrix.of fun y j ↦
    if hj : j.1 < n then F.Q y ⟨j.1, hj⟩ else qNew y
  let BNew : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦
    if hi : i.1 < n then
      if hj : j.1 < n then F.B ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else if i.1 = n - 1 then beta else 0
    else if j.1 = n then alpha else 0
  ⟨PNew, QNew, BNew, rNew⟩

@[simp, grind =] theorem ritzExtendStep_P (A : EinsteinTensor I J ℝ) {n : ℕ} (hn : 0 < n)
    (F : LanczosFactorization I J n) (x : MultiIdx J) (j : Fin (n + 1)) :
    (ritzExtendStep A hn F).P x j =
      if hj : j.1 < n then F.P x ⟨j.1, hj⟩ else ((frobeniusNorm F.res)⁻¹ • F.res) x := rfl

@[simp, grind =] theorem ritzExtendStep_Q (A : EinsteinTensor I J ℝ) {n : ℕ} (hn : 0 < n)
    (F : LanczosFactorization I J n) (y : MultiIdx I) (j : Fin (n + 1)) :
    (ritzExtendStep A hn F).Q y j =
      if hj : j.1 < n then F.Q y ⟨j.1, hj⟩
      else
        let beta := frobeniusNorm F.res
        let pNew := beta⁻¹ • F.res
        let qLast : MultiIdx I → ℝ := fun z ↦ F.Q z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        let qRaw := einsteinMulVec A pNew - beta • qLast
        ((frobeniusNorm qRaw)⁻¹ • qRaw) y := rfl

@[simp, grind =] theorem ritzExtendStep_B (A : EinsteinTensor I J ℝ) {n : ℕ} (hn : 0 < n)
    (F : LanczosFactorization I J n) (i j : Fin (n + 1)) :
    (ritzExtendStep A hn F).B i j =
      if hi : i.1 < n then
        if hj : j.1 < n then F.B ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else if i.1 = n - 1 then frobeniusNorm F.res else 0
      else if j.1 = n then
        frobeniusNorm (einsteinMulVec A ((frobeniusNorm F.res)⁻¹ • F.res) -
          frobeniusNorm F.res • fun z ↦ F.Q z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      else 0 := rfl

@[simp, grind =] theorem ritzExtendStep_res (A : EinsteinTensor I J ℝ) {n : ℕ} (hn : 0 < n)
    (F : LanczosFactorization I J n) :
    (ritzExtendStep A hn F).res =
      let beta := frobeniusNorm F.res
      let pNew := beta⁻¹ • F.res
      let qLast : MultiIdx I → ℝ := fun z ↦ F.Q z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      let qRaw := einsteinMulVec A pNew - beta • qLast
      let alpha := frobeniusNorm qRaw
      einsteinMulVec (einsteinTranspose A) (alpha⁻¹ • qRaw) - alpha • pNew := rfl

/-- `Matrix.ritzExtendStep` preserves `Matrix.IsLanczosFactorization` whenever the residual norm
`β` and new diagonal norm `α` are nonzero (`\eqref{eq Ritz 3}` and `\eqref{eq Ritz 4}`). -/
theorem isLanczosFactorization_ritzExtendStep {A : EinsteinTensor I J ℝ} {n : ℕ} (hn : 0 < n)
    {F : LanczosFactorization I J n} (hF : IsLanczosFactorization A F)
    (hβ : frobeniusNorm F.res ≠ 0)
    (hα : (ritzExtendStep A hn F).B (Fin.last n) (Fin.last n) ≠ 0) :
    IsLanczosFactorization A (ritzExtendStep A hn F) := by
  let beta := frobeniusNorm F.res
  let pNew := beta⁻¹ • F.res
  let qLast : MultiIdx I → ℝ := fun y ↦ F.Q y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let qRaw := einsteinMulVec A pNew - beta • qLast
  let alpha := frobeniusNorm qRaw
  let qNew := alpha⁻¹ • qRaw
  let rNew := einsteinMulVec (einsteinTranspose A) qNew - alpha • pNew
  have hα_ne : alpha ≠ 0 := by
    rw [ritzExtendStep_B, Fin.val_last, dite_eq_right (lt_irrefl n), ite_eq_left rfl] at hα
    exact hα
  have hp_norm : frobeniusInner pNew pNew = 1 := by
    have hpos : 0 < beta := lt_of_le_of_ne (frobeniusNorm_nonneg _) hβ.symm
    rw [← sq_frobeniusNorm, frobeniusNorm_smul, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hβ, one_pow]
  have hp_orth : ∀ j : Fin n, frobeniusInner pNew (fun x ↦ F.P x j) = 0 := fun j ↦ by
    rw [frobeniusInner_smul_left, hF.2.2.2.1 j, mul_zero]
  have hP_orth : (ritzExtendStep A hn F).P.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff_frobeniusInner]
    intro a b
    have hcol : ∀ c : Fin (n + 1), (fun x ↦ (ritzExtendStep A hn F).P x c) =
        if hc : c.1 < n then (fun x ↦ F.P x ⟨c.1, hc⟩) else pNew := fun c ↦ by
      ext x; rw [ritzExtendStep_P]; split_ifs <;> rfl
    rw [hcol a, hcol b]
    by_cases ha : a.1 < n <;> by_cases hb : b.1 < n
    · rw [dite_eq_left ha, dite_eq_left hb,
        (isOrthonormalCols_iff_frobeniusInner _).mp hF.2.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩]
      by_cases hab : a = b
      · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (fun h ↦ hab (Fin.ext (by have hv := congrArg Fin.val h; exact hv))),
          ite_eq_right hab]
    · have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
      rw [dite_eq_left ha, dite_eq_right hb, ite_eq_right hne, frobeniusInner_comm, hp_orth]
    · have hne : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
      rw [dite_eq_right ha, dite_eq_left hb, ite_eq_right hne, hp_orth]
    · have ha_eq : a = Fin.last n := Fin.ext (by have := a.2; rw [Fin.val_last]; omega)
      have hb_eq : b = Fin.last n := Fin.ext (by have := b.2; rw [Fin.val_last]; omega)
      rw [dite_eq_right ha, dite_eq_right hb, ha_eq, hb_eq, ite_eq_left rfl, hp_norm]
  have hslice_add : ∀ (T₁ T₂ : MultiIdx (snocDim J n) → ℝ) (c : Fin n),
      tensorStackSlice (T₁ + T₂) c = tensorStackSlice T₁ c + tensorStackSlice T₂ c :=
    fun _ _ _ ↦ by ext; simp [tensorStackSlice_apply]
  have hqRaw_orth : ∀ j : Fin n, frobeniusInner qRaw (fun y ↦ F.Q y j) = 0 := fun j ↦ by
    rw [frobeniusInner_sub_left, frobeniusInner_einsteinMulVec_left, frobeniusInner_smul_left]
    let en : Fin n → ℝ := Pi.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1
    have hQj' : einsteinMulVec (einsteinTranspose A) (fun y ↦ F.Q y j) =
        (∑ r : Fin n, F.B j r • fun x ↦ F.P x r) + (en j) • F.res := by
      have hslice := congrArg (fun T ↦ tensorStackSlice T j) hF.eq_lb2
      rw [tensorStackSlice_einsteinMulStack, tensorStackSlice_tensorStack, hslice_add,
        tensorStackSlice_modeProdLast, tensorStackSlice_tensorVecOuter] at hslice
      ext x
      have hx := congrFun hslice x
      simpa [Finset.sum_apply] using hx
    rw [hQj', frobeniusInner_smul_left, frobeniusInner_add_right, frobeniusInner_sum_right]
    have hsum0 : (∑ r : Fin n, frobeniusInner F.res (F.B j r • fun x ↦ F.P x r)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [frobeniusInner_smul_right, hF.2.2.2.1 r, mul_zero]
    rw [hsum0, zero_add, frobeniusInner_smul_right]
    by_cases hj : j = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    · subst hj
      have henj : en ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1 := Pi.single_eq_same _ _
      rw [henj, one_mul,
        (isOrthonormalCols_iff_frobeniusInner _).mp hF.2.2.1 ⟨n - 1, _⟩ ⟨n - 1, _⟩,
        ite_eq_left rfl, mul_one, ← sq_frobeniusNorm, sq]
      change beta⁻¹ * (beta * beta) - beta = 0
      rw [← mul_assoc, inv_mul_cancel₀ hβ, one_mul, sub_self]
    · have henj : en j = 0 := Pi.single_eq_of_ne hj _
      rw [henj, zero_mul, mul_zero,
        (isOrthonormalCols_iff_frobeniusInner _).mp hF.2.2.1 ⟨n - 1, _⟩ j,
        ite_eq_right (Ne.symm hj), mul_zero, sub_self]
  have hqNew_orth : ∀ j : Fin n, frobeniusInner qNew (fun y ↦ F.Q y j) = 0 := fun j ↦ by
    rw [frobeniusInner_smul_left, hqRaw_orth j, mul_zero]
  have hqNew_norm : frobeniusInner qNew qNew = 1 := by
    have hpos : 0 < alpha := lt_of_le_of_ne (frobeniusNorm_nonneg _) hα_ne.symm
    rw [← sq_frobeniusNorm, frobeniusNorm_smul, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hα_ne, one_pow]
  have hQ_orth : (ritzExtendStep A hn F).Q.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff_frobeniusInner]
    intro a b
    have hcol : ∀ c : Fin (n + 1), (fun y ↦ (ritzExtendStep A hn F).Q y c) =
        if hc : c.1 < n then (fun y ↦ F.Q y ⟨c.1, hc⟩) else qNew := fun c ↦ by
      ext y; rw [ritzExtendStep_Q]; split_ifs <;> rfl
    rw [hcol a, hcol b]
    by_cases ha : a.1 < n <;> by_cases hb : b.1 < n
    · rw [dite_eq_left ha, dite_eq_left hb,
        (isOrthonormalCols_iff_frobeniusInner _).mp hF.2.2.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩]
      by_cases hab : a = b
      · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (fun h ↦ hab (Fin.ext (by have hv := congrArg Fin.val h; exact hv))),
          ite_eq_right hab]
    · have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
      rw [dite_eq_left ha, dite_eq_right hb, ite_eq_right hne, frobeniusInner_comm, hqNew_orth]
    · have hne : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
      rw [dite_eq_right ha, dite_eq_left hb, ite_eq_right hne, hqNew_orth]
    · have ha_eq : a = Fin.last n := Fin.ext (by have := a.2; rw [Fin.val_last]; omega)
      have hb_eq : b = Fin.last n := Fin.ext (by have := b.2; rw [Fin.val_last]; omega)
      rw [dite_eq_right ha, dite_eq_right hb, ha_eq, hb_eq, ite_eq_left rfl, hqNew_norm]
  have hrNew_orth : ∀ j : Fin (n + 1),
      frobeniusInner (ritzExtendStep A hn F).res (fun x ↦ (ritzExtendStep A hn F).P x j) = 0 := by
    intro j
    have hres_eq : (ritzExtendStep A hn F).res = rNew := rfl
    rw [hres_eq]
    by_cases hj : j.1 < n
    · have hj_col : (fun x ↦ (ritzExtendStep A hn F).P x j) = (fun x ↦ F.P x ⟨j.1, hj⟩) := by
        ext x; rw [ritzExtendStep_P, dite_eq_left hj]
      rw [hj_col, frobeniusInner_sub_left, frobeniusInner_einsteinMulVec_left,
        einsteinTranspose_einsteinTranspose, frobeniusInner_smul_left,
        frobeniusInner_smul_left, hp_orth ⟨j.1, hj⟩, mul_zero, sub_zero]
      have hPj := congrArg (fun T ↦ tensorStackSlice T ⟨j.1, hj⟩) hF.eq_lb1
      have hPj' : einsteinMulVec A (fun x ↦ F.P x ⟨j.1, hj⟩) =
          ∑ r : Fin n, F.B r ⟨j.1, hj⟩ • fun y ↦ F.Q y r := by
        ext y
        have hy := congrFun hPj y
        rw [tensorStackSlice_einsteinMulStack, tensorStackSlice_tensorStack,
          modeProdLast_tensorStack, tensorStackSlice_tensorStack] at hy
        simpa [Matrix.mul_apply, Finset.sum_apply, mul_comm] using hy
      rw [hPj', frobeniusInner_sum_right]
      have hsum0 : (∑ r : Fin n, frobeniusInner qRaw (F.B r ⟨j.1, hj⟩ • fun y ↦ F.Q y r)) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [frobeniusInner_smul_right, hqRaw_orth r, mul_zero]
      rw [hsum0, mul_zero]
    · have hj_eq : j = Fin.last n := Fin.ext (by have := j.2; rw [Fin.val_last]; omega)
      subst hj_eq
      have hj_col : (fun x ↦ (ritzExtendStep A hn F).P x (Fin.last n)) = pNew := by
        ext x; rw [ritzExtendStep_P, Fin.val_last, dite_eq_right (lt_irrefl n)]
      have hAp : einsteinMulVec A pNew = alpha • qNew + beta • qLast := by
        change einsteinMulVec A pNew = alpha • (alpha⁻¹ • qRaw) + beta • qLast
        rw [smul_smul, mul_inv_cancel₀ hα_ne, one_smul]
        dsimp only [qRaw]; abel
      have hqNew_ip : frobeniusInner qNew (einsteinMulVec A pNew) = alpha := by
        rw [hAp, frobeniusInner_add_right, frobeniusInner_smul_right, hqNew_norm, mul_one,
          frobeniusInner_smul_right, hqNew_orth ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, mul_zero,
          add_zero]
      rw [hj_col, frobeniusInner_sub_left, frobeniusInner_einsteinMulVec_left,
        einsteinTranspose_einsteinTranspose, hqNew_ip, frobeniusInner_smul_left, hp_norm, mul_one,
        sub_self]
  have hLB1_new : einsteinMulStack A (tensorStack (ritzExtendStep A hn F).P) =
      modeProdLast (ritzExtendStep A hn F).Bᵀ (tensorStack (ritzExtendStep A hn F).Q) := by
    rw [einsteinMulStack_tensorStack, modeProdLast_tensorStack, Matrix.transpose_transpose]
    congr 1
    ext y j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    by_cases hj : j.1 < n
    · have hj_P : (fun x ↦ (ritzExtendStep A hn F).P x j) = (fun x ↦ F.P x ⟨j.1, hj⟩) := by
        ext x; rw [ritzExtendStep_P, dite_eq_left hj]
      have hPj := congrFun (congrArg (fun T ↦ tensorStackSlice T ⟨j.1, hj⟩) hF.eq_lb1) y
      rw [tensorStackSlice_einsteinMulStack, tensorStackSlice_tensorStack,
        modeProdLast_tensorStack, tensorStackSlice_tensorStack] at hPj
      have hPj_sum : einsteinMulVec A (fun x ↦ F.P x ⟨j.1, hj⟩) y =
          ∑ r : Fin n, F.Q y r * F.B r ⟨j.1, hj⟩ := by
        simpa [Matrix.mul_apply] using hPj
      have hlhs : ∑ x : MultiIdx J, A y x * (ritzExtendStep A hn F).P x j =
          einsteinMulVec A (fun x ↦ F.P x ⟨j.1, hj⟩) y := by
        rw [← hj_P, einsteinMulVec_apply]
      rw [hlhs, hPj_sum, Fin.sum_univ_castSucc]
      have hlast0 : (ritzExtendStep A hn F).Q y (Fin.last n) *
          (ritzExtendStep A hn F).B (Fin.last n) j = 0 := by
        rw [ritzExtendStep_B, Fin.val_last, dite_eq_right (lt_irrefl n),
          ite_eq_right (by omega), mul_zero]
      rw [hlast0, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ritzExtendStep_Q, Fin.val_castSucc, dite_eq_left r.2,
        ritzExtendStep_B, Fin.val_castSucc, dite_eq_left r.2, dite_eq_left hj]
    · have hj_eq : j = Fin.last n := Fin.ext (by have := j.2; rw [Fin.val_last]; omega)
      subst hj_eq
      have hj_P : (fun x ↦ (ritzExtendStep A hn F).P x (Fin.last n)) = pNew := by
        ext x; rw [ritzExtendStep_P, Fin.val_last, dite_eq_right (lt_irrefl n)]
      have hAp : einsteinMulVec A pNew y = alpha * qNew y + beta * qLast y := by
        have h : einsteinMulVec A pNew = alpha • qNew + beta • qLast := by
          change einsteinMulVec A pNew = alpha • (alpha⁻¹ • qRaw) + beta • qLast
          rw [smul_smul, mul_inv_cancel₀ hα_ne, one_smul]
          dsimp only [qRaw]; abel
        exact congrFun h y
      rw [← einsteinMulVec_apply A (fun x ↦ (ritzExtendStep A hn F).P x (Fin.last n)) y]
      rw [hj_P, hAp, Fin.sum_univ_castSucc]
      have hpref : (∑ r : Fin n, (ritzExtendStep A hn F).Q y r.castSucc *
          (ritzExtendStep A hn F).B r.castSucc (Fin.last n)) = beta * qLast y := by
        rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]
        · rw [ritzExtendStep_Q, Fin.val_castSucc, dite_eq_left (Nat.sub_lt hn zero_lt_one),
            ritzExtendStep_B, Fin.val_castSucc, dite_eq_left (Nat.sub_lt hn zero_lt_one),
            Fin.val_last, dite_eq_right (lt_irrefl n), ite_eq_left rfl, mul_comm]
        · intro r _ hr
          have hne : r.1 ≠ n - 1 := fun h ↦ hr (Fin.ext h)
          rw [ritzExtendStep_B, Fin.val_castSucc, dite_eq_left r.2,
            Fin.val_last, dite_eq_right (lt_irrefl n), ite_eq_right hne, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hlast_Q : (ritzExtendStep A hn F).Q y (Fin.last n) = qNew y := by
        rw [ritzExtendStep_Q, Fin.val_last, dite_eq_right (lt_irrefl n)]
      have hlast_B : (ritzExtendStep A hn F).B (Fin.last n) (Fin.last n) = alpha := by
        rw [ritzExtendStep_B, Fin.val_last, dite_eq_right (lt_irrefl n), ite_eq_left rfl]
      rw [hpref, hlast_Q, hlast_B]
      ring
  have hLB2_new : einsteinMulStack (einsteinTranspose A) (tensorStack (ritzExtendStep A hn F).Q) =
      modeProdLast (ritzExtendStep A hn F).B (tensorStack (ritzExtendStep A hn F).P) +
        tensorVecOuter (ritzExtendStep A hn F).res (Pi.single (Fin.last n) 1) := by
    rw [einsteinMulStack_tensorStack, modeProdLast_tensorStack, tensorVecOuter_def]
    rw [← tensorStackEquiv_def ℝ J ((ritzExtendStep A hn F).P * (ritzExtendStep A hn F).Bᵀ),
      ← tensorStackEquiv_def ℝ J
        (Matrix.vecMulVec (ritzExtendStep A hn F).res (Pi.single (Fin.last n) 1)),
      ← map_add, tensorStackEquiv_def]
    congr 1
    ext x j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
    simp only [Matrix.transpose_apply]
    by_cases hj : j.1 < n
    · have hj_Q : (fun y ↦ (ritzExtendStep A hn F).Q y j) = (fun y ↦ F.Q y ⟨j.1, hj⟩) := by
        ext y; rw [ritzExtendStep_Q, dite_eq_left hj]
      have hslice := congrArg (fun T ↦ tensorStackSlice T ⟨j.1, hj⟩) hF.eq_lb2
      rw [tensorStackSlice_einsteinMulStack, tensorStackSlice_tensorStack, hslice_add,
        tensorStackSlice_modeProdLast, tensorStackSlice_tensorVecOuter] at hslice
      have hQj := congrFun hslice x
      rw [Pi.add_apply] at hQj
      have hlhs : ∑ y : MultiIdx I, einsteinTranspose A x y * (ritzExtendStep A hn F).Q y j =
          einsteinMulVec (einsteinTranspose A) (fun y ↦ F.Q y ⟨j.1, hj⟩) x := by
        rw [← hj_Q, einsteinMulVec_apply]
      have hsingle : (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ) j = 0 :=
        Pi.single_eq_of_ne (fun h ↦ by
          have hv := congrArg Fin.val h; rw [Fin.val_last] at hv; omega) _
      rw [hlhs, hQj, hsingle, mul_zero, add_zero, Fin.sum_univ_castSucc]
      have hlast_P : (ritzExtendStep A hn F).P x (Fin.last n) = pNew x := by
        rw [ritzExtendStep_P, Fin.val_last, dite_eq_right (lt_irrefl n)]
      have hlast_B : (ritzExtendStep A hn F).B j (Fin.last n) =
          if j.1 = n - 1 then beta else 0 := by
        rw [ritzExtendStep_B, dite_eq_left hj, Fin.val_last, dite_eq_right (lt_irrefl n)]
      have hpref : (∑ r : Fin n, (ritzExtendStep A hn F).P x r.castSucc *
          (ritzExtendStep A hn F).B j r.castSucc) =
          ∑ r : Fin n, F.B ⟨j.1, hj⟩ r * F.P x r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ritzExtendStep_P, Fin.val_castSucc, dite_eq_left r.2,
          ritzExtendStep_B, dite_eq_left hj, Fin.val_castSucc, dite_eq_left r.2, mul_comm]
      rw [hpref, hlast_P, hlast_B]
      by_cases hlast : j.1 = n - 1
      · have hj_last : (⟨j.1, hj⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext hlast
        rw [hj_last, Pi.single_eq_same, ite_eq_left hlast, one_smul]
        change (∑ r : Fin n, F.B ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ r * F.P x r) + F.res x =
          (∑ r : Fin n, F.B ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ r * F.P x r) +
            ((beta⁻¹ * F.res x) * beta)
        rw [mul_assoc, mul_comm (F.res x) beta, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]
      · have hne : (⟨j.1, hj⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
          fun h ↦ hlast (congrArg Fin.val h)
        rw [Pi.single_eq_of_ne hne, ite_eq_right hlast, zero_smul, Pi.zero_apply, add_zero,
          mul_zero, add_zero]
    · have hj_eq : j = Fin.last n := Fin.ext (by have := j.2; rw [Fin.val_last]; omega)
      subst hj_eq
      have hj_Q : (fun y ↦ (ritzExtendStep A hn F).Q y (Fin.last n)) = qNew := by
        ext y; rw [ritzExtendStep_Q, Fin.val_last, dite_eq_right (lt_irrefl n)]
      have hlast_P : (ritzExtendStep A hn F).P x (Fin.last n) = pNew x := by
        rw [ritzExtendStep_P, Fin.val_last, dite_eq_right (lt_irrefl n)]
      have hlast_B : (ritzExtendStep A hn F).B (Fin.last n) (Fin.last n) = alpha := by
        rw [ritzExtendStep_B, Fin.val_last, dite_eq_right (lt_irrefl n), ite_eq_left rfl]
      rw [← einsteinMulVec_apply (einsteinTranspose A)
        (fun y ↦ (ritzExtendStep A hn F).Q y (Fin.last n)) x]
      rw [hj_Q, Pi.single_eq_same, mul_one, Fin.sum_univ_castSucc]
      have hpref0 : (∑ r : Fin n, (ritzExtendStep A hn F).P x r.castSucc *
          (ritzExtendStep A hn F).B (Fin.last n) r.castSucc) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [ritzExtendStep_B, Fin.val_last, dite_eq_right (lt_irrefl n),
            ite_eq_right (by rw [Fin.val_castSucc]; omega), mul_zero]
      rw [hpref0, zero_add, hlast_P, hlast_B]
      change einsteinMulVec (einsteinTranspose A) qNew x =
        pNew x * alpha + (einsteinMulVec (einsteinTranspose A) qNew x - alpha * pNew x)
      ring
  refine ⟨Nat.succ_pos n, hP_orth, hQ_orth, hrNew_orth, hLB1_new, ?_⟩
  rw [dite_eq_left (Nat.succ_pos n)]
  simpa [Fin.last] using hLB2_new

/-- Repeated `t`-step Lanczos extension starting from `F : LanczosFactorization I J n` (`0 < n`),
yielding `LanczosFactorization I J (n + t)` (`\eqref{eq Ritz 3}`–`\eqref{Ritz 5}`). -/
noncomputable def ritzExtendLoop (A : EinsteinTensor I J ℝ) :
    (n : ℕ) → 0 < n → LanczosFactorization I J n → (t : ℕ) → LanczosFactorization I J (n + t)
  | _, _, F, 0 => F
  | n, hn, F, t + 1 => ritzExtendStep A (Nat.add_pos_left hn t) (ritzExtendLoop A n hn F t)

private lemma isLanczosFactorization_cast {A : EinsteinTensor I J ℝ} {n m : ℕ} (h : n = m)
    {F : LanczosFactorization I J n} (hF : IsLanczosFactorization A F) :
    IsLanczosFactorization A
      ⟨F.P.submatrix id (Fin.cast h.symm), F.Q.submatrix id (Fin.cast h.symm),
        F.B.submatrix (Fin.cast h.symm) (Fin.cast h.symm), F.res⟩ := by
  subst h
  simpa using hF

/-- Closed-form `m × m` upper arrow-bidiagonal matrix `\widecheck{B}_m` (`\eqref{Ritz 6}`,
lines 573–581) built from `k` singular values `s`, coupling vector `ρ`, diagonal tail `α`, and
superdiagonal tail `β`. -/
def ritzFullMatrix {m k : ℕ} (hk : k < m) (s ρ : Fin k → ℝ)
    (α : Fin (m - k) → ℝ) (β : Fin (m - k - 1) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < k then
      if hj : j.1 < k then if i.1 = j.1 then s ⟨i.1, hi⟩ else 0
      else if j.1 = k then ρ ⟨i.1, hi⟩ else 0
    else
      if _hi_eq : i.1 = j.1 then α ⟨i.1 - k, by omega⟩
      else if _hj_eq : j.1 = i.1 + 1 then β ⟨i.1 - k, by omega⟩
      else 0

/-- Definitional expansion of `Matrix.ritzFullMatrix`. -/
theorem ritzFullMatrix_def {m k : ℕ} (hk : k < m) (s ρ : Fin k → ℝ)
    (α : Fin (m - k) → ℝ) (β : Fin (m - k - 1) → ℝ) :
    ritzFullMatrix hk s ρ α β = Matrix.of fun i j ↦
      if hi : i.1 < k then
        if hj : j.1 < k then if i.1 = j.1 then s ⟨i.1, hi⟩ else 0
        else if j.1 = k then ρ ⟨i.1, hi⟩ else 0
      else
        if _hi_eq : i.1 = j.1 then α ⟨i.1 - k, by omega⟩
        else if _hj_eq : j.1 = i.1 + 1 then β ⟨i.1 - k, by omega⟩
        else 0 := rfl

/-- Upper-triangularity of `Matrix.ritzFullMatrix`: every subdiagonal entry `j < i` vanishes. -/
theorem ritzFullMatrix_eq_zero_of_lt {m k : ℕ} (hk : k < m) (s ρ : Fin k → ℝ)
    (α : Fin (m - k) → ℝ) (β : Fin (m - k - 1) → ℝ) {i j : Fin m} (hij : j < i) :
    ritzFullMatrix hk s ρ α β i j = 0 := by
  rw [ritzFullMatrix_def, Matrix.of_apply]
  have hval : (j : ℕ) < (i : ℕ) := hij
  by_cases hi : i.1 < k
  · have hj : j.1 < k := lt_trans hval hi
    rw [dite_eq_left hi, dite_eq_left hj, ite_eq_right hval.ne']
  · rw [dite_eq_right hi, dite_eq_right hval.ne', dite_eq_right (by omega)]

/-- Complete one-cycle Ritz augmentation (`\label{alg Ritz}` lines 611–612), compressing
`F : LanczosFactorization I J m` to `k + 1` via the top `k` SVD triplets and extending back to
`m` steps (`(k + 1) + (m - (k + 1)) = m`). -/
noncomputable def ritzAugment (A : EinsteinTensor I J ℝ) {m k : ℕ} (hk : k < m)
    (F : LanczosFactorization I J m) (D : FullSVD m m) : LanczosFactorization I J m :=
  let hm : 0 < m := Nat.zero_lt_of_lt hk
  let P₀ := ritzInitP F D hk.le
  let Q₀ := ritzInitQ A F D hk.le hm
  let B₀ := ritzInitMat A F D hk.le hm
  let R₀ := ritzFInit A F D hk.le hm
  let F₀ : LanczosFactorization I J (k + 1) := ⟨P₀, Q₀, B₀, R₀⟩
  let Fm := ritzExtendLoop A (k + 1) (Nat.succ_pos k) F₀ (m - (k + 1))
  let hlen : k + 1 + (m - (k + 1)) = m := Nat.add_sub_of_le hk
  ⟨Fm.P.submatrix id (Fin.cast hlen.symm),
    Fm.Q.submatrix id (Fin.cast hlen.symm),
    Fm.B.submatrix (Fin.cast hlen.symm) (Fin.cast hlen.symm),
    Fm.res⟩

/-- **Equations `\eqref{Ritz 4}`, `\eqref{Ritz 5}`, and `\eqref{neq res}` (lines 568–586)**:
under non-breakdown at initialization and extension steps, `Matrix.ritzAugment` preserves
`Matrix.IsLanczosFactorization A`, yielding orthonormal stacks `\widecheck{\mathbb{P}}_m`,
`\widecheck{\mathbb{Q}}_m` and the exact augmented Lanczos identities. -/
theorem ritzAugment_isLanczosFactorization {A : EinsteinTensor I J ℝ} {m k : ℕ} (hk : k < m)
    {F : LanczosFactorization I J m} (hF : IsLanczosFactorization A F)
    {D : FullSVD m m} (hD : D.IsFullSVD F.B) (hβ : frobeniusNorm F.res ≠ 0)
    (hα₀ : ritzAlphaInit A F D hk.le hF.pos ≠ 0)
    (hExt : ∀ t : ℕ, t < m - (k + 1) →
      let F₀ : LanczosFactorization I J (k + 1) :=
        ⟨ritzInitP F D hk.le, ritzInitQ A F D hk.le hF.pos, ritzInitMat A F D hk.le hF.pos,
          ritzFInit A F D hk.le hF.pos⟩
      let Ft := ritzExtendLoop A (k + 1) (Nat.succ_pos k) F₀ t
      frobeniusNorm Ft.res ≠ 0 ∧
        (ritzExtendStep A (Nat.add_pos_left (Nat.succ_pos k) t) Ft).B
          (Fin.last (k + 1 + t)) (Fin.last (k + 1 + t)) ≠ 0) :
    IsLanczosFactorization A (ritzAugment A hk F D) := by
  let F₀ : LanczosFactorization I J (k + 1) :=
    ⟨ritzInitP F D hk.le, ritzInitQ A F D hk.le hF.pos, ritzInitMat A F D hk.le hF.pos,
      ritzFInit A F D hk.le hF.pos⟩
  have hF₀ : IsLanczosFactorization A F₀ := by
    have h2 := ritz_eq_ritz2 hF hD hk.le hβ hα₀
    refine ⟨Nat.succ_pos k, isOrthonormalCols_ritzInitP hF hD hk.le hβ,
      isOrthonormalCols_ritzInitQ hF hD hk.le hβ hα₀, h2.1,
      ritz_eq_ritz1 hF hD hk.le hα₀, ?_⟩
    rw [dite_eq_left (Nat.succ_pos k)]
    simpa [Fin.last] using h2.2
  have hloop : ∀ (t : ℕ), t ≤ m - (k + 1) →
      IsLanczosFactorization A (ritzExtendLoop A (k + 1) (Nat.succ_pos k) F₀ t) := by
    intro t
    induction t with
    | zero => intro _; exact hF₀
    | succ t ih =>
        intro ht
        have hlt : t < m - (k + 1) := Nat.lt_of_succ_le ht
        have hFt := ih hlt.le
        have hstep := hExt t hlt
        exact isLanczosFactorization_ritzExtendStep (Nat.add_pos_left (Nat.succ_pos k) t)
          hFt hstep.1 hstep.2
  exact isLanczosFactorization_cast (Nat.add_sub_of_le hk) (hloop (m - (k + 1)) le_rfl)

/-- Single check-and-restart iteration of **Algorithm 2 (`\label{alg Ritz}`, LBR, lines 590–617)**:
computes the SVD of `F.B`, tests `\eqref{err}` (`‖F.res‖_F |u_{m,i}(m)| ≤ ε` for all `i < k`),
and either returns `(true, F)` upon convergence or performs `Matrix.ritzAugment` to return
`(false, ritzAugment A hk F D)`. -/
noncomputable def lbrStep (A : EinsteinTensor I J ℝ) {m k : ℕ} (hk : k < m) (ε : ℝ)
    (F : LanczosFactorization I J m) : Bool × LanczosFactorization I J m := by
  classical
  have hm : 0 < m := Nat.zero_lt_of_lt hk
  let D := canonicalFullSVD F.B
  let converged := ∀ i : Fin k,
    frobeniusNorm F.res * |D.U ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ (Fin.castLE hk.le i)| ≤ ε
  exact if converged then (true, F) else (false, ritzAugment A hk F D)

/-- Multi-step **Algorithm 2 (`\label{alg Ritz}`, LBR)** starting from `ELB` and running up to
`maxIter` Ritz-augmented restart cycles, returning the final factorization and the first `k`
approximated singular triplets `(s̃_{m,i}, Ũ_{m,i}, Ṽ_{m,i})`. -/
noncomputable def lbrIter (A : EinsteinTensor I J ℝ) (P₁ : MultiIdx J → ℝ)
    {m k : ℕ} (hk : k < m) (ε : ℝ) :
    ℕ → LanczosFactorization I J m ×
      (Fin k → ℝ × (MultiIdx I → ℝ) × (MultiIdx J → ℝ))
  | 0 =>
      let F := elbFactorization A P₁ m
      let D := canonicalFullSVD F.B
      (F, fun i ↦
        (approxSingularVal D (Fin.castLE hk.le i),
          approxLeftSingular F.Q D (Fin.castLE hk.le i),
          approxRightSingular F.P D (Fin.castLE hk.le i)))
  | n + 1 =>
      let prev := (lbrIter A P₁ hk ε n).1
      let next := (lbrStep A hk ε prev).2
      let D := canonicalFullSVD next.B
      (next, fun i ↦
        (approxSingularVal D (Fin.castLE hk.le i),
          approxLeftSingular next.Q D (Fin.castLE hk.le i),
          approxRightSingular next.P D (Fin.castLE hk.le i)))

/-- Base-case initialization of `Matrix.lbrIter` matches Algorithm `ELB` + `AELB`. -/
theorem lbrIter_zero (A : EinsteinTensor I J ℝ) (P₁ : MultiIdx J → ℝ)
    {m k : ℕ} (hk : k < m) (ε : ℝ) :
    (lbrIter A P₁ hk ε 0).1 = elbFactorization A P₁ m := rfl

/-- When `Matrix.lbrStep` stops (`(lbrStep A hk ε F).1 = true`), every desired singular triplet
`(s̃_{m,i}, Ũ_{m,i}, Ṽ_{m,i})` (`i < k`) satisfies `A *_M Ṽ = s̃ Ũ` and
`‖Aᵀ *_N Ũ - s̃ Ṽ‖_F ≤ ε`. -/
theorem lbrStep_converged_spec {A : EinsteinTensor I J ℝ} {m k : ℕ} (hk : k < m) {ε : ℝ}
    {F : LanczosFactorization I J m} (hF : IsLanczosFactorization A F)
    (hconv : (lbrStep A hk ε F).1 = true) (i : Fin k) :
    let D := canonicalFullSVD F.B
    let idx := Fin.castLE hk.le i
    einsteinMulVec A (approxRightSingular F.P D idx) =
        approxSingularVal D idx • approxLeftSingular F.Q D idx ∧
      frobeniusNorm (einsteinMulVec (einsteinTranspose A) (approxLeftSingular F.Q D idx) -
        approxSingularVal D idx • approxRightSingular F.P D idx) ≤ ε := by
  classical
  have hD := isFullSVD_canonicalFullSVD F.B
  refine ⟨einsteinMulVec_approxRightSingular_eq hF.eq_lb1 hD _, ?_⟩
  have herr : ∀ j : Fin k,
      frobeniusNorm F.res *
        |(canonicalFullSVD F.B).U ⟨m - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) zero_lt_one⟩
          (Fin.castLE hk.le j)| ≤ ε := by
    by_contra hnot
    dsimp only [lbrStep] at hconv
    rw [ite_eq_right hnot] at hconv
    exact Bool.false_ne_true hconv
  exact approxResidual_le_of_err_le hF.pos hF.eq_lb2 hD _ (herr i)

end RitzExtendAndLBR

end Papers.arxiv_2311_03109
