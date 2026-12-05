module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Lyu, Chao Zhou, Shimin Gong, Dinh Thai
   Hoang, Ying-chang Liang, "Robust Secure Transmission for Active RIS Enabled Symbiotic Radio
   Multicast Communications", arXiv:2304.02398 (v1), https://arxiv.org/abs/2304.02398. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ComplexSLemma
public import Papers.arxiv_2304_02398.SystemModel

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Bounded-CSI S-Procedure LMIs and Transmit Beamforming SDR (`P2`, `P3`)

Formalization of Section 3 Lemma 1 and Section 3.1
(`\label{ActiveBeamBounded}`: lifted constraints `C6`–`C11`, quadratic matrix inequality `(14)`,
S-Procedure LMI `(15)`, and Problems **P2** and **P3**) from Bin Lyu, Chao Zhou, Shimin Gong,
Dinh Thai Hoang, and Ying-Chang
Liang, *Robust Secure Transmission for Active RIS Enabled Symbiotic Radio Multicast Communications*,
`arXiv:2304.02398v1` (`FINAL_VERSION.tex`), formalized under standard Lean axioms.

## Main declarations

- **Complex S-Procedure and shared Eve block LMI**: `sProcedure_complex_iff`, `tildeBlockMat`,
  `eveLmiBlock`, `eveLmiBlock_isHermitian`, `varpi_nonneg_of_eveLmiBlock_posSemidef`,
  `eveLmiBlock_implies_quad_le`, `eveLmiBlock_slater_iff`, `jointBall_iff_exists_eveLmiBlock`.
- **Transmit beamforming SDR (`P2`, `P3`)**: `ConstraintC6`–`ConstraintC11`,
  `ConstraintC2JointBall`, `wTildeMat`, `ConstraintC2Qmi`, `wHatMat`, `objectiveP2`, `FeasibleP2`,
  `IsOptimalP2`, `FeasibleP3`, `IsOptimalP3`, `constraintC9_implies_constraintC2`,
  `constraintC2JointBall_iff_constraintC9`, `exists_outerProd_eq_of_posSemidef_rank_le_one`,
  `feasibleP1_of_feasibleP2`.
- **Erratum counterexample**: `exists_constraintC2_not_constraintC9`.

## Source correspondence

- Section 3, Lemma 1 (`\label{S-Procedure}`, `FINAL_VERSION.tex` lines 290–312):
  `sProcedure_complex_iff`.
- Section 3.1 (`\label{ActiveBeamBounded}`, `FINAL_VERSION.tex` lines 313–397):
  `ConstraintC6`–`ConstraintC11`, `ConstraintC2Qmi` `(\eqref{QMI})`, `wHatMat`,
  `FeasibleP2`, `IsOptimalP2`, `FeasibleP3`, `IsOptimalP3`.

## Formalization Notes

- **Section 3.1 (`FINAL_VERSION.tex` lines 332–335 and 368–373)**: Equation `(\eqref{QMI})`
  replaces the product of two separate Euclidean error balls
  $\|\Delta\bm{h}_{e,q}\|_2 \le \xi_{h,q},\; \|\Delta\bm{g}_{e,q}\|_2 \le \xi_{g,q}$ from `C2` by
  the larger combined Euclidean ball
  $\|\Delta\bm{x}_q\|_2^2 \le \xi_{h,q}^2 + \xi_{g,q}^2$, and line 368 describes the resulting
  S-Procedure LMI `C9` as equivalent to `C2`. Because the product ball is strictly contained in the
  combined ball whenever $\xi_{h,q} > 0$ and $\xi_{g,q} > 0$, `C9` is a conservative sufficient
  condition (`constraintC9_implies_constraintC2`), equivalent to `ConstraintC2JointBall`
  (`constraintC2JointBall_iff_constraintC9`), rather than equivalent to `C2`; the theorem
  `exists_constraintC2_not_constraintC9` exhibits a `FeasibleP1` point where `ConstraintC2` holds
  while `ConstraintC2JointBall` and `ConstraintC9` fail for every $\varpi \in \mathbb{R}$.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ComplexConjugate Matrix MatrixOrder

namespace Papers.arxiv_2304_02398

/-! ### 1. Complex S-Procedure (Lemma 1) and Shared Eve Block LMI -/

/-- Complex Hermitian S-Procedure: under Slater strict feasibility for the first inhomogeneous
Hermitian quadratic form, the quadratic implication holds on all of `n → ℂ` if and only if the
homogenized block LMI holds for some `varpi ≥ 0`. -/
theorem sProcedure_complex_iff {n : Type*} [Fintype n] {F₁ F₂ : Matrix n n ℂ}
    (hF₁ : F₁.IsHermitian) (hF₂ : F₂.IsHermitian) {g₁ g₂ : n → ℂ} {h₁ h₂ : ℝ}
    (hSlater : ∃ x₀ : n → ℂ, Matrix.complexInhomogQuad F₁ g₁ h₁ x₀ < 0) :
    (∀ x : n → ℂ, Matrix.complexInhomogQuad F₁ g₁ h₁ x ≤ 0 →
        Matrix.complexInhomogQuad F₂ g₂ h₂ x ≤ 0) ↔
      ∃ varpi : ℝ, 0 ≤ varpi ∧ (varpi • Matrix.complexHomogQuadMatrix F₁ g₁ h₁ -
        Matrix.complexHomogQuadMatrix F₂ g₂ h₂).PosSemidef :=
  Matrix.complex_sLemma_inhomog_lmi_iff hF₁ hF₂ hSlater

/-- Block-diagonal `(M + N) × (M + N)` matrix `diag(J, W)` on `Fin M ⊕ Fin N`. -/
def tildeBlockMat {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ := Matrix.fromBlocks J 0 0 W

/-- Definitional formula for `tildeBlockMat`. -/
theorem tildeBlockMat_def {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) : tildeBlockMat J W = Matrix.fromBlocks J 0 0 W := rfl

/-- `tildeBlockMat J W` is Hermitian whenever `J` and `W` are Hermitian. -/
theorem tildeBlockMat_isHermitian {N M : ℕ} {J : Matrix (Fin M) (Fin M) ℂ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hJ : J.IsHermitian) (hW : W.IsHermitian) :
    (tildeBlockMat J W).IsHermitian := by
  simp only [tildeBlockMat_def, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hJ.eq, hW.eq,
    Matrix.conjTranspose_zero]

private lemma tildeBlockMat_re_quad {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (u : Fin M → ℂ) (v : Fin N → ℂ) :
    (star (Sum.elim u v) ⬝ᵥ (tildeBlockMat J W *ᵥ Sum.elim u v)).re =
      (star u ⬝ᵥ (J *ᵥ u)).re + (star v ⬝ᵥ (W *ᵥ v)).re := by
  rw [tildeBlockMat_def, Matrix.fromBlocks_mulVec, Function.star_sumElim,
    sumElim_dotProduct_sumElim]
  have h1 : J *ᵥ ((Sum.elim u v) ∘ Sum.inl) + (0 : Matrix (Fin M) (Fin N) ℂ) *ᵥ
      ((Sum.elim u v) ∘ Sum.inr) = J *ᵥ u := by ext m; simp [Matrix.zero_mulVec]
  have h2 : (0 : Matrix (Fin N) (Fin M) ℂ) *ᵥ ((Sum.elim u v) ∘ Sum.inl) +
      W *ᵥ ((Sum.elim u v) ∘ Sum.inr) = W *ᵥ v := by ext n; simp [Matrix.zero_mulVec]
  rw [h1, h2, Complex.add_re]

/-- Shared `(Fin M ⊕ Fin N) ⊕ Unit` Hermitian LMI block for worst-case Eve SNR constraints. -/
def eveLmiBlock {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (γe σeSq ξh ξg varpi : ℝ) :
    Matrix ((Fin M ⊕ Fin N) ⊕ Unit) ((Fin M ⊕ Fin N) ⊕ Unit) ℂ :=
  let T := tildeBlockMat J W
  let xHat := Sum.elim gHat hHat
  Matrix.fromBlocks ((varpi : ℂ) • 1 - T) (Matrix.of fun i _ ↦ -(T *ᵥ xHat) i)
    (Matrix.of fun _ j ↦ -(star xHat ᵥ* T) j)
    (Matrix.of fun _ _ ↦ -(varpi : ℂ) * ((ξh ^ 2 + ξg ^ 2 : ℝ) : ℂ) -
      (star xHat ⬝ᵥ (T *ᵥ xHat)) + (γe * σeSq : ℂ))

/-- Definitional formula for `eveLmiBlock`. -/
theorem eveLmiBlock_def {N M : ℕ} (J : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (γe σeSq ξh ξg varpi : ℝ) :
    eveLmiBlock J W gHat hHat γe σeSq ξh ξg varpi =
      let T := tildeBlockMat J W
      let xHat := Sum.elim gHat hHat
      Matrix.fromBlocks ((varpi : ℂ) • 1 - T) (Matrix.of fun i _ ↦ -(T *ᵥ xHat) i)
        (Matrix.of fun _ j ↦ -(star xHat ᵥ* T) j)
        (Matrix.of fun _ _ ↦ -(varpi : ℂ) * ((ξh ^ 2 + ξg ^ 2 : ℝ) : ℂ) -
          (star xHat ⬝ᵥ (T *ᵥ xHat)) + (γe * σeSq : ℂ)) := rfl

/-- `eveLmiBlock` is Hermitian whenever `J` and `W` are Hermitian. -/
theorem eveLmiBlock_isHermitian {N M : ℕ} {J : Matrix (Fin M) (Fin M) ℂ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hJ : J.IsHermitian) (hW : W.IsHermitian)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (γe σeSq ξh ξg varpi : ℝ) :
    (eveLmiBlock J W gHat hHat γe σeSq ξh ξg varpi).IsHermitian := by
  have hT := tildeBlockMat_isHermitian hJ hW
  rw [eveLmiBlock_def]
  refine Matrix.IsHermitian.ext fun p q ↦ ?_
  rcases p with i | ⟨⟩ <;> rcases q with j | ⟨⟩
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hconj : (starRingEnd ℂ) (tildeBlockMat J W j i) = tildeBlockMat J W i j := hT.apply i j
    by_cases hij : i = j
    · subst hij; simpa using hconj
    · simp [hij, Ne.symm hij, hconj]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, star_neg,
      Matrix.vecMul, dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hconj : star (tildeBlockMat J W k i) = tildeBlockMat J W i k := hT.apply i k
    rw [hconj, mul_comm]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, star_neg,
      Matrix.mulVec, dotProduct, star_sum, star_mul, Pi.star_apply]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hconj : star (tildeBlockMat J W j k) = tildeBlockMat J W k j := hT.apply k j
    dsimp only; rw [hconj]; simp only [Pi.star_apply]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, star_add, star_sub, star_neg,
      star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hT.star_dotProduct_mulVec_comm]; ring

/-- Nonnegativity of `varpi` follows from PSD of `eveLmiBlock` when `0 < N` and `W.PosSemidef`. -/
theorem varpi_nonneg_of_eveLmiBlock_posSemidef {N M : ℕ} (hN : 0 < N)
    {J : Matrix (Fin M) (Fin M) ℂ} {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef)
    {gHat : Fin M → ℂ} {hHat : Fin N → ℂ} {γe σeSq ξh ξg varpi : ℝ}
    (hLMI : (eveLmiBlock J W gHat hHat γe σeSq ξh ξg varpi).PosSemidef) : 0 ≤ varpi := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hdiagLMI : (0 : ℝ) ≤ (eveLmiBlock J W gHat hHat γe σeSq ξh ξg varpi
      (Sum.inl (Sum.inr i₀)) (Sum.inl (Sum.inr i₀))).re :=
    (RCLike.nonneg_iff.mp (hLMI.diag_nonneg (i := Sum.inl (Sum.inr i₀)))).1
  have hdiagW : (0 : ℝ) ≤ (W i₀ i₀).re := (RCLike.nonneg_iff.mp (hW.diag_nonneg (i := i₀))).1
  rw [eveLmiBlock_def] at hdiagLMI
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, smul_eq_mul, mul_one, tildeBlockMat_def, Matrix.fromBlocks_apply₂₂,
    Complex.sub_re, Complex.ofReal_re] at hdiagLMI
  linarith

private lemma eveLmiBlock_eq_sub_complexHomogQuadMatrix {N M : ℕ}
    {J : Matrix (Fin M) (Fin M) ℂ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hJ : J.IsHermitian) (hW : W.IsHermitian) (gHat : Fin M → ℂ) (hHat : Fin N → ℂ)
    (γe σeSq ξh ξg varpi : ℝ) :
    eveLmiBlock J W gHat hHat γe σeSq ξh ξg varpi =
      varpi • Matrix.complexHomogQuadMatrix (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) 0
          (-(ξh ^ 2 + ξg ^ 2)) -
        Matrix.complexHomogQuadMatrix (tildeBlockMat J W) (tildeBlockMat J W *ᵥ Sum.elim gHat hHat)
          ((star (Sum.elim gHat hHat) ⬝ᵥ (tildeBlockMat J W *ᵥ Sum.elim gHat hHat)).re -
            γe * σeSq) := by
  have hT := tildeBlockMat_isHermitian hJ hW
  rw [eveLmiBlock_def]; ext p q; rcases p with i | ⟨⟩ <;> rcases q with j | ⟨⟩
  · simp [Complex.real_smul]
  · simp
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.complexHomogQuadMatrix_inr_inl, Pi.zero_apply, star_zero, smul_zero, zero_sub, neg_inj]
    exact (by rw [Matrix.star_mulVec, hT.eq] : star (tildeBlockMat J W *ᵥ Sum.elim gHat hHat) j =
      (star (Sum.elim gHat hHat) ᵥ* tildeBlockMat J W) j).symm
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.complexHomogQuadMatrix_inr_inr, Complex.real_smul, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul]
    rw [Complex.conj_eq_iff_re.mp (hT.star_dotProduct_mulVec_comm _ _)]; ring

private lemma tildeBlockMat_complexInhomogQuad_eq {N M : ℕ} {J : Matrix (Fin M) (Fin M) ℂ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hJ : J.IsHermitian) (hW : W.IsHermitian)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (γe σeSq : ℝ) (Δg : Fin M → ℂ) (Δh : Fin N → ℂ) :
    Matrix.complexInhomogQuad (tildeBlockMat J W) (tildeBlockMat J W *ᵥ Sum.elim gHat hHat)
        ((star (Sum.elim gHat hHat) ⬝ᵥ (tildeBlockMat J W *ᵥ Sum.elim gHat hHat)).re -
          γe * σeSq) (Sum.elim Δg Δh) =
      (star (hHat + Δh) ⬝ᵥ (W *ᵥ (hHat + Δh))).re +
        (star (gHat + Δg) ⬝ᵥ (J *ᵥ (gHat + Δg))).re - γe * σeSq := by
  have hT := tildeBlockMat_isHermitian hJ hW
  set T := tildeBlockMat J W; set xHat := Sum.elim gHat hHat; set Δx := Sum.elim Δg Δh
  have hcross : (star (T *ᵥ xHat) ⬝ᵥ Δx).re = (star xHat ⬝ᵥ T *ᵥ Δx).re := by
    rw [Matrix.star_mulVec, hT.eq, Matrix.dotProduct_mulVec]
  have hsymm : (star Δx ⬝ᵥ T *ᵥ xHat).re = (star xHat ⬝ᵥ T *ᵥ Δx).re := by
    rw [← hT.star_dotProduct_mulVec_comm Δx xHat, Complex.star_def, Complex.conj_re]
  have hsum : star (xHat + Δx) ⬝ᵥ T *ᵥ (xHat + Δx) = star xHat ⬝ᵥ T *ᵥ xHat +
      star xHat ⬝ᵥ T *ᵥ Δx + star Δx ⬝ᵥ T *ᵥ xHat + star Δx ⬝ᵥ T *ᵥ Δx := by
    simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]; ring
  have hre_sum : (star (xHat + Δx) ⬝ᵥ T *ᵥ (xHat + Δx)).re =
      (star (hHat + Δh) ⬝ᵥ W *ᵥ (hHat + Δh)).re + (star (gHat + Δg) ⬝ᵥ J *ᵥ (gHat + Δg)).re := by
    have hadd : xHat + Δx = Sum.elim (gHat + Δg) (hHat + Δh) := by ext (m | n) <;> rfl
    rw [hadd, tildeBlockMat_re_quad, add_comm]
  rw [Matrix.complexInhomogQuad_apply, hcross]
  have hre2 := congrArg Complex.re hsum; simp only [Complex.add_re] at hre2; linarith

private lemma complexInhomogQuad_one_ball_eq {N M : ℕ} (ξh ξg : ℝ)
    (Δg : Fin M → ℂ) (Δh : Fin N → ℂ) :
    Matrix.complexInhomogQuad (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) 0 (-(ξh ^ 2 + ξg ^ 2))
        (Sum.elim Δg Δh) = l2NormSq Δh + l2NormSq Δg - (ξh ^ 2 + ξg ^ 2) := by
  rw [Matrix.complexInhomogQuad_apply, Matrix.one_mulVec, Function.star_sumElim,
    sumElim_dotProduct_sumElim, star_zero, zero_dotProduct, Complex.zero_re, mul_zero, add_zero,
    Complex.add_re, ← l2NormSq_eq_re_dotProduct, ← l2NormSq_eq_re_dotProduct]; ring

private lemma isHermitian_subblock_of_eveLmiBlock {N M : ℕ} {n : Type*} [DecidableEq n]
    {varpi : ℝ} {A : Matrix n n ℂ}
    {L : Matrix ((Fin M ⊕ Fin N) ⊕ Unit) ((Fin M ⊕ Fin N) ⊕ Unit) ℂ}
    (hH : L.IsHermitian) (f : n → Fin M ⊕ Fin N) (hdiag : ∀ i j,
      L (Sum.inl (f i)) (Sum.inl (f j)) = (if i = j then (varpi : ℂ) else 0) - A i j) :
    A.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  have hij := hH.apply (Sum.inl (f i)) (Sum.inl (f j))
  rw [hdiag j i, hdiag i j, star_sub] at hij
  by_cases heq : i = j <;> simp_all [Ne.symm]

private lemma tildeBlockMat_isHermitian_of_eveLmiBlock_posSemidef {N M : ℕ}
    {J : Matrix (Fin M) (Fin M) ℂ} {W : Matrix (Fin N) (Fin N) ℂ}
    {gHat : Fin M → ℂ} {hHat : Fin N → ℂ} {γe σeSq ξh ξg varpi : ℝ}
    (hLMI : (eveLmiBlock J W gHat hHat γe σeSq ξh ξg varpi).PosSemidef) :
    J.IsHermitian ∧ W.IsHermitian := by
  refine ⟨isHermitian_subblock_of_eveLmiBlock (varpi := varpi) hLMI.isHermitian Sum.inl
      fun i j ↦ ?_, isHermitian_subblock_of_eveLmiBlock (varpi := varpi) hLMI.isHermitian Sum.inr
      fun i j ↦ ?_⟩ <;> simp [eveLmiBlock_def, tildeBlockMat_def, Matrix.one_apply]

/-- Any PSD `eveLmiBlock` with `0 ≤ varpi` implies the worst-case Eve quadratic inequality on the
combined CSI error ball `l2NormSq Δh + l2NormSq Δg ≤ ξh ^ 2 + ξg ^ 2`. -/
theorem eveLmiBlock_implies_quad_le {N M : ℕ} {J : Matrix (Fin M) (Fin M) ℂ}
    {W : Matrix (Fin N) (Fin N) ℂ} {gHat : Fin M → ℂ} {hHat : Fin N → ℂ}
    {γe σeSq ξh ξg varpi : ℝ}
    (hLMI : (eveLmiBlock J W gHat hHat γe σeSq ξh ξg varpi).PosSemidef) (hvarpi : 0 ≤ varpi)
    {Δh : Fin N → ℂ} {Δg : Fin M → ℂ}
    (hball : l2NormSq Δh + l2NormSq Δg ≤ ξh ^ 2 + ξg ^ 2) :
    (star (hHat + Δh) ⬝ᵥ (W *ᵥ (hHat + Δh))).re +
        (star (gHat + Δg) ⬝ᵥ (J *ᵥ (gHat + Δg))).re ≤ γe * σeSq := by
  obtain ⟨hJ, hW⟩ := tildeBlockMat_isHermitian_of_eveLmiBlock_posSemidef hLMI
  have hsub : (varpi • Matrix.complexHomogQuadMatrix
      (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) 0 (-(ξh ^ 2 + ξg ^ 2)) -
    Matrix.complexHomogQuadMatrix (tildeBlockMat J W)
      (tildeBlockMat J W *ᵥ Sum.elim gHat hHat)
      ((star (Sum.elim gHat hHat) ⬝ᵥ (tildeBlockMat J W *ᵥ Sum.elim gHat hHat)).re -
        γe * σeSq)).PosSemidef := by
    rwa [← eveLmiBlock_eq_sub_complexHomogQuadMatrix hJ hW]
  have hquad := Matrix.complexInhomogQuad_nonpos_of_lmi hvarpi hsub (Sum.elim Δg Δh)
    (by rw [complexInhomogQuad_one_ball_eq]; linarith)
  rw [tildeBlockMat_complexInhomogQuad_eq hJ hW] at hquad
  linarith

/-- Under `0 < ξh ^ 2 + ξg ^ 2` and Hermitian `J, W`, the worst-case Eve quadratic inequality on
the combined ball holds iff `eveLmiBlock` is PSD for some `varpi ≥ 0`. -/
theorem eveLmiBlock_slater_iff {N M : ℕ} {J : Matrix (Fin M) (Fin M) ℂ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hJ : J.IsHermitian) (hW : W.IsHermitian)
    (gHat : Fin M → ℂ) (hHat : Fin N → ℂ) (γe σeSq ξh ξg : ℝ) (hξ : 0 < ξh ^ 2 + ξg ^ 2) :
    (∀ (Δh : Fin N → ℂ) (Δg : Fin M → ℂ), l2NormSq Δh + l2NormSq Δg ≤ ξh ^ 2 + ξg ^ 2 →
      (star (hHat + Δh) ⬝ᵥ (W *ᵥ (hHat + Δh))).re +
        (star (gHat + Δg) ⬝ᵥ (J *ᵥ (gHat + Δg))).re ≤ γe * σeSq) ↔
      ∃ varpi : ℝ, 0 ≤ varpi ∧ (eveLmiBlock J W gHat hHat γe σeSq ξh ξg varpi).PosSemidef := by
  have hSlater : ∃ x₀ : Fin M ⊕ Fin N → ℂ, Matrix.complexInhomogQuad
      (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) 0 (-(ξh ^ 2 + ξg ^ 2)) x₀ < 0 :=
    ⟨0, by rw [Matrix.complexInhomogQuad_zero]; linarith⟩
  have himp : (∀ (Δh : Fin N → ℂ) (Δg : Fin M → ℂ),
      l2NormSq Δh + l2NormSq Δg ≤ ξh ^ 2 + ξg ^ 2 →
        (star (hHat + Δh) ⬝ᵥ (W *ᵥ (hHat + Δh))).re +
          (star (gHat + Δg) ⬝ᵥ (J *ᵥ (gHat + Δg))).re ≤ γe * σeSq) ↔
        ∀ x : Fin M ⊕ Fin N → ℂ, Matrix.complexInhomogQuad
            (1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) 0 (-(ξh ^ 2 + ξg ^ 2)) x ≤ 0 →
          Matrix.complexInhomogQuad (tildeBlockMat J W) (tildeBlockMat J W *ᵥ Sum.elim gHat hHat)
            ((star (Sum.elim gHat hHat) ⬝ᵥ (tildeBlockMat J W *ᵥ Sum.elim gHat hHat)).re -
              γe * σeSq) x ≤ 0 := by
    refine ⟨fun h x hx ↦ ?_, fun h Δh Δg hball ↦ ?_⟩
    · have hsp : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (m | n) <;> rfl
      rw [hsp] at hx ⊢; rw [complexInhomogQuad_one_ball_eq, sub_nonpos] at hx
      rw [tildeBlockMat_complexInhomogQuad_eq hJ hW, sub_nonpos]
      exact h (x ∘ Sum.inr) (x ∘ Sum.inl) hx
    · have hq := h (Sum.elim Δg Δh) (by
        rw [complexInhomogQuad_one_ball_eq, sub_nonpos]; exact hball)
      rw [tildeBlockMat_complexInhomogQuad_eq hJ hW, sub_nonpos] at hq; exact hq
  rw [himp, sProcedure_complex_iff Matrix.isHermitian_one (tildeBlockMat_isHermitian hJ hW) hSlater]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    rw [eveLmiBlock_eq_sub_complexHomogQuadMatrix hJ hW]

/-! ### 2. Transmit Beamforming Optimization (Section 3.1: `C6`–`C11`, QMI, `P2`, `P3`) -/

section TransmitBounded

variable {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q)
  (pt : PowerThresholds)

section TransmitDefs

variable (v : Fin M → ℂ) (W : Matrix (Fin N) (Fin N) ℂ)

/-- Constraint `C6`: primary-user SNR threshold in the lifted transmit matrix `W`. -/
def ConstraintC6 : Prop := ∀ k : Fin K, pt.γs * kappaTerm (ch.gPU k) v (nc.σpSq k) nc.σISq ≤
  Matrix.hermTraceInner (hMat (ch.hPU k)) W + Matrix.hermTraceInner (gMat (ch.gPU k) ch.G v) W

/-- Definitional equivalence for `ConstraintC6`. -/
theorem constraintC6_def : ConstraintC6 ch nc pt v W ↔ ∀ k : Fin K,
    pt.γs * kappaTerm (ch.gPU k) v (nc.σpSq k) nc.σISq ≤
      Matrix.hermTraceInner (hMat (ch.hPU k)) W +
        Matrix.hermTraceInner (gMat (ch.gPU k) ch.G v) W := Iff.rfl

/-- Constraint `C7`: SU primary-decoding SNR threshold in the lifted transmit matrix `W`. -/
def ConstraintC7 : Prop := pt.γs * kappaTerm ch.gSU v nc.σsSq nc.σISq ≤
  Matrix.hermTraceInner (hMat ch.hSU) W + Matrix.hermTraceInner (gMat ch.gSU ch.G v) W

/-- Definitional equivalence for `ConstraintC7`. -/
theorem constraintC7_def : ConstraintC7 ch nc pt v W ↔
    pt.γs * kappaTerm ch.gSU v nc.σsSq nc.σISq ≤
      Matrix.hermTraceInner (hMat ch.hSU) W + Matrix.hermTraceInner (gMat ch.gSU ch.G v) W :=
  Iff.rfl

/-- Constraint `C8`: SU secondary-decoding SNR threshold in the lifted transmit matrix `W`. -/
def ConstraintC8 : Prop := pt.γc * kappaTerm ch.gSU v nc.σsSq nc.σISq ≤
  (pt.L : ℝ) * Matrix.hermTraceInner (gMat ch.gSU ch.G v) W

/-- Definitional equivalence for `ConstraintC8`. -/
theorem constraintC8_def : ConstraintC8 ch nc pt v W ↔
    pt.γc * kappaTerm ch.gSU v nc.σsSq nc.σISq ≤
      (pt.L : ℝ) * Matrix.hermTraceInner (gMat ch.gSU ch.G v) W := Iff.rfl

end TransmitDefs

private lemma kappaTerm_pos {g v : Fin M → ℂ} {σSq σISq : ℝ}
    (hσ : 0 < σSq) (hσI : 0 ≤ σISq) : 0 < kappaTerm g v σSq σISq := by
  rw [kappaTerm_def]; linarith [mul_nonneg hσI (l2NormSq_nonneg (star g ᵥ* reflectionDiag v))]

/-- For `W = outerProd w`, `ConstraintC6` is equivalent to `ConstraintC1`. -/
theorem constraintC6_outerProd_iff (w : Fin N → ℂ) (v : Fin M → ℂ)
    (hσp : ∀ k : Fin K, 0 < nc.σpSq k) (hσI : 0 ≤ nc.σISq) :
    ConstraintC6 ch nc pt v (outerProd w) ↔ ConstraintC1 ch nc pt w v := by
  rw [constraintC6_def, constraintC1_def]; refine forall_congr' fun k ↦ ?_
  rw [puSnr_def, avgBpskSnr_reflectionDiag_eq_trace_W, hermTraceInner_hMat_outerProd,
    hermTraceInner_gMat_outerProd, re_trace_mul_hMat_outerProd, re_trace_mul_gMat_outerProd,
    le_div_iff₀ (kappaTerm_pos (hσp k) hσI)]

/-- For `W = outerProd w`, `ConstraintC7` is equivalent to `ConstraintC3`. -/
theorem constraintC7_outerProd_iff (w : Fin N → ℂ) (v : Fin M → ℂ)
    (hσs : 0 < nc.σsSq) (hσI : 0 ≤ nc.σISq) :
    ConstraintC7 ch nc pt v (outerProd w) ↔ ConstraintC3 ch nc pt w v := by
  rw [constraintC7_def, constraintC3_def, suPrimarySnr_def,
    avgBpskSnr_reflectionDiag_eq_trace_W, hermTraceInner_hMat_outerProd,
    hermTraceInner_gMat_outerProd, re_trace_mul_hMat_outerProd, re_trace_mul_gMat_outerProd,
    le_div_iff₀ (kappaTerm_pos hσs hσI)]

/-- For `W = outerProd w`, `ConstraintC8` is equivalent to `ConstraintC4`. -/
theorem constraintC8_outerProd_iff (w : Fin N → ℂ) (v : Fin M → ℂ)
    (hσs : 0 < nc.σsSq) (hσI : 0 ≤ nc.σISq) :
    ConstraintC8 ch nc pt v (outerProd w) ↔ ConstraintC4 ch nc pt w v := by
  rw [constraintC8_def, constraintC4_def, suSecondarySnr_reflectionDiag_eq_trace_W,
    hermTraceInner_gMat_outerProd, re_trace_mul_gMat_outerProd,
    le_div_iff₀ (kappaTerm_pos hσs hσI)]

/-- Combined-ball worst-case eavesdropper SNR constraint `l2NormSq Δh + l2NormSq Δg ≤ ξh² + ξg²`. -/
def ConstraintC2JointBall (ξh ξg : Fin Q → ℝ) (w : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  ∀ q : Fin Q, ∀ Δh : Fin N → ℂ, ∀ Δg : Fin M → ℂ,
    l2NormSq Δh + l2NormSq Δg ≤ ξh q ^ 2 + ξg q ^ 2 →
      eveSnr ch nc (reflectionDiag v) w q Δh Δg ≤ pt.γe

/-- Definitional equivalence for `ConstraintC2JointBall`. -/
theorem constraintC2JointBall_def (ξh ξg : Fin Q → ℝ) (w : Fin N → ℂ) (v : Fin M → ℂ) :
    ConstraintC2JointBall ch nc pt ξh ξg w v ↔ ∀ q Δh Δg,
      l2NormSq Δh + l2NormSq Δg ≤ ξh q ^ 2 + ξg q ^ 2 →
        eveSnr ch nc (reflectionDiag v) w q Δh Δg ≤ pt.γe := Iff.rfl

/-- `ConstraintC2JointBall` implies `ConstraintC2`. -/
theorem constraintC2JointBall_implies_constraintC2 (ξh ξg : Fin Q → ℝ)
    {w : Fin N → ℂ} {v : Fin M → ℂ} (h : ConstraintC2JointBall ch nc pt ξh ξg w v) :
    ConstraintC2 ch nc pt ξh ξg w v :=
  fun q Δh Δg hball ↦ h q Δh Δg (boundedCsiBall_sum_l2NormSq_le hball)

/-- Transmit-side block matrix $\tilde{\bm{W}} = \mathrm{diag}(\bm{J}_w, \bm{W})$ on
`Fin M ⊕ Fin N`. -/
def wTildeMat (v : Fin M → ℂ) (W : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ := tildeBlockMat (jwMat ch.G v W pt.γe nc.σISq) W

/-- Definitional formula for `wTildeMat`. -/
theorem wTildeMat_def (v : Fin M → ℂ) (W : Matrix (Fin N) (Fin N) ℂ) :
    wTildeMat ch nc pt v W = tildeBlockMat (jwMat ch.G v W pt.γe nc.σISq) W := rfl

/-- `wTildeMat` is Hermitian whenever `W` is Hermitian. -/
theorem wTildeMat_isHermitian (v : Fin M → ℂ) {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.IsHermitian) : (wTildeMat ch nc pt v W).IsHermitian :=
  tildeBlockMat_isHermitian (jwMat_isHermitian ch.G v hW pt.γe nc.σISq) hW

/-- QMI reformulation of worst-case eavesdropper SNR over the combined error ball. -/
def ConstraintC2Qmi (ξh ξg : Fin Q → ℝ) (v : Fin M → ℂ) (W : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ q : Fin Q, ∀ Δh : Fin N → ℂ, ∀ Δg : Fin M → ℂ,
    (star (Sum.elim Δg Δh) ⬝ᵥ Sum.elim Δg Δh).re ≤ ξh q ^ 2 + ξg q ^ 2 →
      let T := wTildeMat ch nc pt v W
      let xHat := Sum.elim (ch.gEveHat q) (ch.hEveHat q)
      let Δx := Sum.elim Δg Δh
      (star Δx ⬝ᵥ T *ᵥ Δx + star Δx ⬝ᵥ T *ᵥ xHat + star xHat ⬝ᵥ T *ᵥ Δx +
        star xHat ⬝ᵥ T *ᵥ xHat).re ≤ pt.γe * nc.σeSq q

/-- Definitional equivalence for `ConstraintC2Qmi`. -/
theorem constraintC2Qmi_def (ξh ξg : Fin Q → ℝ) (v : Fin M → ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) : ConstraintC2Qmi ch nc pt ξh ξg v W ↔
      ∀ q Δh Δg, (star (Sum.elim Δg Δh) ⬝ᵥ Sum.elim Δg Δh).re ≤ ξh q ^ 2 + ξg q ^ 2 →
        let T := wTildeMat ch nc pt v W
        let xHat := Sum.elim (ch.gEveHat q) (ch.hEveHat q)
        let Δx := Sum.elim Δg Δh
        (star Δx ⬝ᵥ T *ᵥ Δx + star Δx ⬝ᵥ T *ᵥ xHat + star xHat ⬝ᵥ T *ᵥ Δx +
          star xHat ⬝ᵥ T *ᵥ xHat).re ≤ pt.γe * nc.σeSq q := Iff.rfl

private lemma re_dotProduct_sumElim_eq {a : Fin M → ℂ} {b : Fin N → ℂ} :
    (star (Sum.elim a b) ⬝ᵥ Sum.elim a b).re = l2NormSq b + l2NormSq a := by
  rw [Function.star_sumElim, sumElim_dotProduct_sumElim, Complex.add_re,
    ← l2NormSq_eq_re_dotProduct, ← l2NormSq_eq_re_dotProduct, add_comm]

/-- For `W = outerProd w`, `ConstraintC2Qmi` is equivalent to `ConstraintC2JointBall`. -/
theorem constraintC2Qmi_outerProd_iff (ξh ξg : Fin Q → ℝ) (w : Fin N → ℂ) (v : Fin M → ℂ)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) :
    ConstraintC2Qmi ch nc pt ξh ξg v (outerProd w) ↔
      ConstraintC2JointBall ch nc pt ξh ξg w v := by
  rw [constraintC2Qmi_def, constraintC2JointBall_def]
  refine forall_congr' fun q ↦ forall₂_congr fun Δh Δg ↦ ?_
  rw [re_dotProduct_sumElim_eq, eveSnr_le_iff_jwMat ch nc pt v w q (hσe q) hσI Δh Δg]
  refine imp_congr_right fun _ ↦ ?_; dsimp only
  set T := wTildeMat ch nc pt v (outerProd w)
  set xHat := Sum.elim (ch.gEveHat q) (ch.hEveHat q); set Δx := Sum.elim Δg Δh
  have hsum : star (xHat + Δx) ⬝ᵥ T *ᵥ (xHat + Δx) = star Δx ⬝ᵥ T *ᵥ Δx +
      star Δx ⬝ᵥ T *ᵥ xHat + star xHat ⬝ᵥ T *ᵥ Δx + star xHat ⬝ᵥ T *ᵥ xHat := by
    simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]; ring
  have hadd : xHat + Δx = Sum.elim (ch.gEveHat q + Δg) (ch.hEveHat q + Δh) := by
    ext (m | n) <;> rfl
  have hre : (star Δx ⬝ᵥ T *ᵥ Δx + star Δx ⬝ᵥ T *ᵥ xHat + star xHat ⬝ᵥ T *ᵥ Δx +
      star xHat ⬝ᵥ T *ᵥ xHat).re =
      (star (ch.hEveHat q + Δh) ⬝ᵥ (outerProd w *ᵥ (ch.hEveHat q + Δh))).re +
        (star (ch.gEveHat q + Δg) ⬝ᵥ
          (jwMat ch.G v (outerProd w) pt.γe nc.σISq *ᵥ (ch.gEveHat q + Δg))).re := by
    rw [← hsum, hadd]; dsimp only [T]; rw [wTildeMat_def, tildeBlockMat_re_quad, add_comm]
  rw [hre]

/-- Transmit-side Eve LMI matrix $\hat{\bm{W}}_q$ for constraint `C9`. -/
def wHatMat (ξh ξg : Fin Q → ℝ) (v : Fin M → ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (q : Fin Q) (varpiq : ℝ) : Matrix ((Fin M ⊕ Fin N) ⊕ Unit) ((Fin M ⊕ Fin N) ⊕ Unit) ℂ :=
  eveLmiBlock (jwMat ch.G v W pt.γe nc.σISq) W (ch.gEveHat q) (ch.hEveHat q)
    pt.γe (nc.σeSq q) (ξh q) (ξg q) varpiq

/-- Definitional formula for `wHatMat`. -/
theorem wHatMat_def (ξh ξg : Fin Q → ℝ) (v : Fin M → ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (q : Fin Q) (varpiq : ℝ) : wHatMat ch nc pt ξh ξg v W q varpiq =
      eveLmiBlock (jwMat ch.G v W pt.γe nc.σISq) W (ch.gEveHat q) (ch.hEveHat q)
        pt.γe (nc.σeSq q) (ξh q) (ξg q) varpiq := rfl

/-- `wHatMat` is Hermitian whenever `W` is Hermitian. -/
theorem wHatMat_isHermitian (ξh ξg : Fin Q → ℝ) (v : Fin M → ℂ) {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.IsHermitian) (q : Fin Q) (varpiq : ℝ) :
    (wHatMat ch nc pt ξh ξg v W q varpiq).IsHermitian :=
  eveLmiBlock_isHermitian (jwMat_isHermitian ch.G v hW pt.γe nc.σISq) hW
    (ch.gEveHat q) (ch.hEveHat q) pt.γe (nc.σeSq q) (ξh q) (ξg q) varpiq

/-- Constraint `C9`: PSD of $\hat{\bm{W}}_q$ for all eavesdroppers `q : Fin Q` (together with
`0 < N` and `C11: W ⪰ 0`, this automatically forces `0 ≤ varpi q`). -/
def ConstraintC9 (ξh ξg : Fin Q → ℝ) (v : Fin M → ℂ) (W : Matrix (Fin N) (Fin N) ℂ)
    (varpi : Fin Q → ℝ) : Prop := ∀ q : Fin Q, (wHatMat ch nc pt ξh ξg v W q (varpi q)).PosSemidef

/-- Definitional equivalence for `ConstraintC9`. -/
theorem constraintC9_def (ξh ξg : Fin Q → ℝ) (v : Fin M → ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) (varpi : Fin Q → ℝ) : ConstraintC9 ch nc pt ξh ξg v W varpi ↔
      ∀ q : Fin Q, (wHatMat ch nc pt ξh ξg v W q (varpi q)).PosSemidef := Iff.rfl

/-- When `0 < N` and `W.PosSemidef`, `ConstraintC9` automatically forces `0 ≤ varpi q` for all
`q`. -/
theorem varpi_nonneg_of_constraintC9 (hN : 0 < N) (ξh ξg : Fin Q → ℝ) (v : Fin M → ℂ)
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef) {varpi : Fin Q → ℝ}
    (hC9 : ConstraintC9 ch nc pt ξh ξg v W varpi) (q : Fin Q) : 0 ≤ varpi q :=
  varpi_nonneg_of_eveLmiBlock_posSemidef hN hW (hC9 q)

/-- Generic S-Procedure equivalence between `ConstraintC2JointBall` and existence of a PSD
`eveLmiBlock` multiplier vector for Hermitian `J q` representing the Eve quadratic form. -/
theorem jointBall_iff_exists_eveLmiBlock (hN : 0 < N) (ξh ξg : Fin Q → ℝ)
    (w : Fin N → ℂ) (v : Fin M → ℂ) (J : Fin Q → Matrix (Fin M) (Fin M) ℂ)
    (hJ : ∀ q, (J q).IsHermitian) (hξ : ∀ q : Fin Q, 0 < ξh q ^ 2 + ξg q ^ 2)
    (heve : ∀ q (Δh : Fin N → ℂ) (Δg : Fin M → ℂ),
      eveSnr ch nc (reflectionDiag v) w q Δh Δg ≤ pt.γe ↔
        (star (ch.hEveHat q + Δh) ⬝ᵥ (outerProd w *ᵥ (ch.hEveHat q + Δh))).re +
          (star (ch.gEveHat q + Δg) ⬝ᵥ (J q *ᵥ (ch.gEveHat q + Δg))).re ≤
          pt.γe * nc.σeSq q) :
    ConstraintC2JointBall ch nc pt ξh ξg w v ↔
      ∃ varpi : Fin Q → ℝ, ∀ q : Fin Q,
        (eveLmiBlock (J q) (outerProd w) (ch.gEveHat q) (ch.hEveHat q)
          pt.γe (nc.σeSq q) (ξh q) (ξg q) (varpi q)).PosSemidef := by
  have hstep (q : Fin Q) :
      (∀ Δh Δg, l2NormSq Δh + l2NormSq Δg ≤ ξh q ^ 2 + ξg q ^ 2 →
          eveSnr ch nc (reflectionDiag v) w q Δh Δg ≤ pt.γe) ↔
        ∃ vp : ℝ, (eveLmiBlock (J q) (outerProd w) (ch.gEveHat q) (ch.hEveHat q)
          pt.γe (nc.σeSq q) (ξh q) (ξg q) vp).PosSemidef := by
    have heq :
        (∀ Δh Δg, l2NormSq Δh + l2NormSq Δg ≤ ξh q ^ 2 + ξg q ^ 2 →
            eveSnr ch nc (reflectionDiag v) w q Δh Δg ≤ pt.γe) ↔
          (∀ Δh Δg, l2NormSq Δh + l2NormSq Δg ≤ ξh q ^ 2 + ξg q ^ 2 →
            (star (ch.hEveHat q + Δh) ⬝ᵥ (outerProd w *ᵥ (ch.hEveHat q + Δh))).re +
              (star (ch.gEveHat q + Δg) ⬝ᵥ (J q *ᵥ (ch.gEveHat q + Δg))).re ≤
              pt.γe * nc.σeSq q) := forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ heve q _ _
    rw [heq, eveLmiBlock_slater_iff (hJ q) (outerProd_isHermitian w)
      (ch.gEveHat q) (ch.hEveHat q) pt.γe (nc.σeSq q) (ξh q) (ξg q) (hξ q)]
    exact ⟨fun ⟨vp, _, hvp⟩ ↦ ⟨vp, hvp⟩, fun ⟨vp, hvp⟩ ↦
      ⟨vp, varpi_nonneg_of_eveLmiBlock_posSemidef hN (outerProd_posSemidef w) hvp, hvp⟩⟩
  exact ⟨fun h ↦ ⟨fun q ↦ Classical.choose ((hstep q).mp (h q)), fun q ↦
      Classical.choose_spec ((hstep q).mp (h q))⟩,
    fun ⟨varpi, hLMI⟩ q ↦ (hstep q).mpr ⟨varpi q, hLMI q⟩⟩

/-- `ConstraintC9` on `W = outerProd w` implies `ConstraintC2`. -/
theorem constraintC9_implies_constraintC2 (hN : 0 < N) (ξh ξg : Fin Q → ℝ)
    {w : Fin N → ℂ} {v : Fin M → ℂ} {varpi : Fin Q → ℝ}
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq)
    (hC9 : ConstraintC9 ch nc pt ξh ξg v (outerProd w) varpi) :
    ConstraintC2 ch nc pt ξh ξg w v := by
  intro q Δh Δg hball; rw [eveSnr_le_iff_jwMat ch nc pt v w q (hσe q) hσI Δh Δg]
  exact eveLmiBlock_implies_quad_le (hC9 q)
    (varpi_nonneg_of_constraintC9 ch nc pt hN ξh ξg v (outerProd_posSemidef w) hC9 q)
    (boundedCsiBall_sum_l2NormSq_le hball)

/-- Under `0 < N` and `0 < ξh q ^ 2 + ξg q ^ 2`, `ConstraintC2JointBall` is equivalent to the
existence of `varpi : Fin Q → ℝ` satisfying `ConstraintC9` at `outerProd w`. -/
theorem constraintC2JointBall_iff_constraintC9 (hN : 0 < N) (ξh ξg : Fin Q → ℝ)
    (w : Fin N → ℂ) (v : Fin M → ℂ) (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq)
    (hξ : ∀ q : Fin Q, 0 < ξh q ^ 2 + ξg q ^ 2) :
    ConstraintC2JointBall ch nc pt ξh ξg w v ↔
      ∃ varpi : Fin Q → ℝ, ConstraintC9 ch nc pt ξh ξg v (outerProd w) varpi :=
  jointBall_iff_exists_eveLmiBlock ch nc pt hN ξh ξg w v
    (fun _ ↦ jwMat ch.G v (outerProd w) pt.γe nc.σISq)
    (fun _ ↦ jwMat_isHermitian ch.G v (outerProd_isHermitian w) pt.γe nc.σISq) hξ
    (fun q Δh Δg ↦ eveSnr_le_iff_jwMat ch nc pt v w q (hσe q) hσI Δh Δg)

/-- Constraint `C10`: rank-one constraint on the transmit beamforming matrix `W`. -/
def ConstraintC10 {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) : Prop := W.rank = 1

/-- Definitional equivalence for `ConstraintC10`. -/
theorem constraintC10_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    ConstraintC10 W ↔ W.rank = 1 := Iff.rfl

/-- Constraint `C11`: positive semidefiniteness of the transmit beamforming matrix `W`. -/
def ConstraintC11 {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) : Prop := W.PosSemidef

/-- Definitional equivalence for `ConstraintC11`. -/
theorem constraintC11_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    ConstraintC11 W ↔ W.PosSemidef := Iff.rfl

/-- Objective function `Tr(W) + Tr(Υ W)` of sub-problems **P2** and **P3**. -/
def objectiveP2 {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (v : Fin M → ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (W.trace).re + Matrix.hermTraceInner (upsilonMat ch.G v) W

/-- Definitional formula for `objectiveP2`. -/
theorem objectiveP2_def {N M K Q : ℕ} (ch : ChannelWeights N M K Q) (v : Fin M → ℂ)
    (W : Matrix (Fin N) (Fin N) ℂ) :
    objectiveP2 ch v W = (W.trace).re + Matrix.hermTraceInner (upsilonMat ch.G v) W := rfl

/-- Total active power equals `objectiveP2` plus the `v`-dependent circuit and thermal terms. -/
theorem totalPowerActive_eq_objectiveP2_add (v : Fin M → ℂ) (w : Fin N → ℂ) :
    totalPowerActive ch.G (reflectionDiag v) w nc.σISq pt.PSW pt.PDC =
      objectiveP2 ch v (outerProd w) + risCircuitPower M pt.PSW pt.PDC + nc.σISq * l2NormSq v := by
  rw [totalPowerActive_eq_trace_W, objectiveP2_def, Matrix.hermTraceInner_def]

section TransmitProblems

variable (ξh ξg : Fin Q → ℝ) (v : Fin M → ℂ)

/-- Feasibility predicate for Problem **P2** (rank-constrained transmit SDR). -/
def FeasibleP2 (W : Matrix (Fin N) (Fin N) ℂ) (varpi : Fin Q → ℝ) : Prop :=
  ConstraintC6 ch nc pt v W ∧ ConstraintC7 ch nc pt v W ∧ ConstraintC8 ch nc pt v W ∧
    ConstraintC9 ch nc pt ξh ξg v W varpi ∧ ConstraintC10 W ∧ ConstraintC11 W

/-- Definitional equivalence for `FeasibleP2`. -/
theorem feasibleP2_def (W : Matrix (Fin N) (Fin N) ℂ) (varpi : Fin Q → ℝ) :
    FeasibleP2 ch nc pt ξh ξg v W varpi ↔
      ConstraintC6 ch nc pt v W ∧ ConstraintC7 ch nc pt v W ∧ ConstraintC8 ch nc pt v W ∧
        ConstraintC9 ch nc pt ξh ξg v W varpi ∧ ConstraintC10 W ∧ ConstraintC11 W := Iff.rfl

/-- Global optimality predicate for Problem **P2**. -/
def IsOptimalP2 (WStar : Matrix (Fin N) (Fin N) ℂ) (varpiStar : Fin Q → ℝ) : Prop :=
  FeasibleP2 ch nc pt ξh ξg v WStar varpiStar ∧
    ∀ W varpi, FeasibleP2 ch nc pt ξh ξg v W varpi → objectiveP2 ch v WStar ≤ objectiveP2 ch v W

/-- Definitional equivalence for `IsOptimalP2`. -/
theorem isOptimalP2_def (WStar : Matrix (Fin N) (Fin N) ℂ) (varpiStar : Fin Q → ℝ) :
    IsOptimalP2 ch nc pt ξh ξg v WStar varpiStar ↔
      FeasibleP2 ch nc pt ξh ξg v WStar varpiStar ∧ ∀ W varpi,
        FeasibleP2 ch nc pt ξh ξg v W varpi → objectiveP2 ch v WStar ≤ objectiveP2 ch v W := Iff.rfl

/-- Feasibility predicate for Problem **P3** (transmit SDP relaxation dropping `C10`). -/
def FeasibleP3 (W : Matrix (Fin N) (Fin N) ℂ) (varpi : Fin Q → ℝ) : Prop :=
  ConstraintC6 ch nc pt v W ∧ ConstraintC7 ch nc pt v W ∧ ConstraintC8 ch nc pt v W ∧
    ConstraintC9 ch nc pt ξh ξg v W varpi ∧ ConstraintC11 W

/-- Definitional equivalence for `FeasibleP3`. -/
theorem feasibleP3_def (W : Matrix (Fin N) (Fin N) ℂ) (varpi : Fin Q → ℝ) :
    FeasibleP3 ch nc pt ξh ξg v W varpi ↔
      ConstraintC6 ch nc pt v W ∧ ConstraintC7 ch nc pt v W ∧ ConstraintC8 ch nc pt v W ∧
        ConstraintC9 ch nc pt ξh ξg v W varpi ∧ ConstraintC11 W := Iff.rfl

/-- Global optimality predicate for Problem **P3**. -/
def IsOptimalP3 (WStar : Matrix (Fin N) (Fin N) ℂ) (varpiStar : Fin Q → ℝ) : Prop :=
  FeasibleP3 ch nc pt ξh ξg v WStar varpiStar ∧
    ∀ W varpi, FeasibleP3 ch nc pt ξh ξg v W varpi → objectiveP2 ch v WStar ≤ objectiveP2 ch v W

/-- Definitional equivalence for `IsOptimalP3`. -/
theorem isOptimalP3_def (WStar : Matrix (Fin N) (Fin N) ℂ) (varpiStar : Fin Q → ℝ) :
    IsOptimalP3 ch nc pt ξh ξg v WStar varpiStar ↔
      FeasibleP3 ch nc pt ξh ξg v WStar varpiStar ∧ ∀ W varpi,
        FeasibleP3 ch nc pt ξh ξg v W varpi → objectiveP2 ch v WStar ≤ objectiveP2 ch v W := Iff.rfl

end TransmitProblems

end TransmitBounded

/-- Every PSD complex matrix of rank at most `1` factors as an outer product `outerProd w`. -/
theorem exists_outerProd_eq_of_posSemidef_rank_le_one {N : ℕ} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.PosSemidef) (hrank : W.rank ≤ 1) : ∃ w : Fin N → ℂ, W = outerProd w := by
  have hle : W.rank ≤ Fintype.card Unit := by simpa using hrank
  obtain ⟨A, rfl⟩ := hW.exists_eq_conjTranspose_mul_self_of_rank_le (m := Unit) hle
  refine ⟨fun i ↦ star (A () i), ?_⟩
  ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, outerProd_apply]

/-- Any `P2`-feasible matrix `W` with `C5`-feasible `v` yields a `P1`-feasible pair `(w, v)`. -/
theorem feasibleP1_of_feasibleP2 {N M K Q : ℕ} (hN : 0 < N)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (ξh ξg : Fin Q → ℝ) {v : Fin M → ℂ} {W : Matrix (Fin N) (Fin N) ℂ} {varpi : Fin Q → ℝ}
    (hσp : ∀ k : Fin K, 0 < nc.σpSq k) (hσs : 0 < nc.σsSq)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq)
    (hC5 : ConstraintC5 pt.η v) (hP2 : FeasibleP2 ch nc pt ξh ξg v W varpi) :
    ∃ w : Fin N → ℂ, W = outerProd w ∧ FeasibleP1 ch nc pt ξh ξg w v := by
  obtain ⟨hC6, hC7, hC8, hC9, hC10, hC11⟩ := hP2
  obtain ⟨w, rfl⟩ := exists_outerProd_eq_of_posSemidef_rank_le_one hC11 hC10.le
  exact ⟨w, rfl, (constraintC6_outerProd_iff ch nc pt w v hσp hσI).mp hC6,
    constraintC9_implies_constraintC2 ch nc pt hN ξh ξg hσe hσI hC9,
    (constraintC7_outerProd_iff ch nc pt w v hσs hσI).mp hC7,
    (constraintC8_outerProd_iff ch nc pt w v hσs hσI).mp hC8, hC5⟩

/-! ### 3. Erratum Counterexample: `ConstraintC2` vs. `ConstraintC2JointBall` and `ConstraintC9` -/

/-- Non-degenerate active-RIS configuration (`N = 2, M = 2, K = 1, Q = 1`, `1 < pt.η`,
`0 < nc.σISq`, `0 < ξh 0`, `0 < ξg 0`) where `(w, v)` is `P1`-feasible (in particular satisfies
`ConstraintC2` over the product error ball `BoundedCsiBall`), yet fails `ConstraintC2JointBall`
and `ConstraintC9` for every multiplier `varpi`. -/
theorem exists_constraintC2_not_constraintC9 :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (ξh ξg : Fin 1 → ℝ) (w v : Fin 2 → ℂ),
      (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        0 < ξh 0 ∧ 0 < ξg 0 ∧ w ≠ 0 ∧ v ≠ 0 ∧
        FeasibleP1 ch nc pt ξh ξg w v ∧
        ¬ ConstraintC2JointBall ch nc pt ξh ξg w v ∧
        ∀ varpi : Fin 1 → ℝ, ¬ ConstraintC9 ch nc pt ξh ξg v (outerProd w) varpi := by
  let e₀ : Fin 2 → ℂ := ![1, 0]
  let ch : ChannelWeights 2 2 1 1 :=
    { G := 1, hPU := fun _ ↦ e₀, hSU := e₀, hEveHat := fun _ ↦ 0,
      gPU := fun _ ↦ e₀, gSU := e₀, gEveHat := fun _ ↦ 0 }
  let nc : NoiseVariances 1 1 := { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 1, σISq := 1 }
  let pt : PowerThresholds := { γs := 1, γc := 4, γe := 1, η := 2, PSW := 1, PDC := 1, L := 10 }
  let ξh : Fin 1 → ℝ := fun _ ↦ 1
  let ξg : Fin 1 → ℝ := fun _ ↦ 1
  have he0_ne : e₀ ≠ 0 := by intro h; have := congrFun h 0; norm_num [e₀] at this
  have hjw_zero : jwMat ch.G e₀ (outerProd e₀) pt.γe nc.σISq = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jwMat_def, ch, e₀, pt, nc, reflectionDiag_def, outerProd_apply, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hge0 : star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀)) = 1 := by
    simp [e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hnorm0 : l2NormSq (star e₀ ᵥ* reflectionDiag e₀) = 1 := by
    rw [l2NormSq_vecMul_reflectionDiag]; simp [e₀, Fin.sum_univ_two]
  have hdot0 : star e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Fin.sum_univ_two]
  have hfeas : FeasibleP1 ch nc pt ξh ξg e₀ e₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k; rw [puSnr_def, avgBpskSnr_eq_parallelogram]
      change (1 : ℝ) ≤ (‖star e₀ ⬝ᵥ e₀‖ ^ 2 +
        ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀))‖ ^ 2) /
        (1 + 1 * l2NormSq (star e₀ ᵥ* reflectionDiag e₀))
      rw [hdot0, hge0, hnorm0]; norm_num
    · intro q Δh Δg hball
      rw [eveSnr_le_iff_jwMat ch nc pt e₀ e₀ q zero_lt_one zero_le_one Δh Δg, hjw_zero]
      have hball' := (boundedCsiBall_iff_l2NormSq zero_le_one zero_le_one Δh Δg).mp hball
      have hle0 : ‖Δh 0‖ ^ 2 ≤ l2NormSq Δh := by
        rw [l2NormSq_eq_sum, Fin.sum_univ_two]; linarith [sq_nonneg ‖Δh 1‖]
      have hquad : (star (ch.hEveHat q + Δh) ⬝ᵥ (outerProd e₀ *ᵥ (ch.hEveHat q + Δh))).re =
          ‖Δh 0‖ ^ 2 := by
        rw [re_dotProduct_outerProd_mulVec]
        have hd : star e₀ ⬝ᵥ (ch.hEveHat q + Δh) = Δh 0 := by
          simp [ch, e₀, dotProduct, Fin.sum_univ_two]
        rw [hd]
      rw [hquad, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, add_zero]
      change ‖Δh 0‖ ^ 2 ≤ 1 * 1
      linarith [hle0.trans hball'.1]
    · rw [constraintC3_def, suPrimarySnr_def, avgBpskSnr_eq_parallelogram]
      change (1 : ℝ) ≤ (‖star e₀ ⬝ᵥ e₀‖ ^ 2 +
        ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀))‖ ^ 2) /
        (1 + 1 * l2NormSq (star e₀ ᵥ* reflectionDiag e₀))
      rw [hdot0, hge0, hnorm0]; norm_num
    · rw [constraintC4_def, suSecondarySnr_def]
      change (4 : ℝ) ≤ ((10 : ℝ) *
        ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀))‖ ^ 2) /
        (1 + 1 * l2NormSq (star e₀ ᵥ* reflectionDiag e₀))
      rw [hge0, hnorm0]; norm_num
    · rw [constraintC5_iff_risNormBound]; intro m; fin_cases m <;> simp [e₀, pt]
  have hnotJoint : ¬ ConstraintC2JointBall ch nc pt ξh ξg e₀ e₀ := by
    intro hJ
    let Δh : Fin 2 → ℂ := ![5 / 4, 0]
    have hball : l2NormSq Δh + l2NormSq (0 : Fin 2 → ℂ) ≤ ξh 0 ^ 2 + ξg 0 ^ 2 := by
      rw [l2NormSq_zero, l2NormSq_eq_sum, Fin.sum_univ_two]
      simp [Δh, ξh, ξg]; norm_num
    have heve := hJ 0 Δh 0 hball
    rw [eveSnr_le_iff_jwMat ch nc pt e₀ e₀ 0 zero_lt_one zero_le_one Δh 0, hjw_zero,
      re_dotProduct_outerProd_mulVec, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re,
      add_zero] at heve
    have hd : star e₀ ⬝ᵥ (ch.hEveHat 0 + Δh) = 5 / 4 := by
      simp [ch, e₀, Δh, dotProduct, Fin.sum_univ_two]
    rw [hd] at heve; norm_num [pt, nc] at heve
  have hnotC9 : ∀ varpi : Fin 1 → ℝ, ¬ ConstraintC9 ch nc pt ξh ξg e₀ (outerProd e₀) varpi := by
    intro varpi hC9
    exact hnotJoint ((constraintC2JointBall_iff_constraintC9 ch nc pt (by norm_num) ξh ξg e₀ e₀
      (fun _ ↦ zero_lt_one) zero_le_one (fun _ ↦ by norm_num [ξh, ξg])).mpr ⟨varpi, hC9⟩)
  exact ⟨ch, nc, pt, ξh, ξg, e₀, e₀, fun _ ↦ zero_lt_one, zero_lt_one, fun _ ↦ zero_lt_one,
    zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, by norm_num, zero_lt_one, zero_lt_one,
    he0_ne, he0_ne, hfeas, hnotJoint, hnotC9⟩

end Papers.arxiv_2304_02398
