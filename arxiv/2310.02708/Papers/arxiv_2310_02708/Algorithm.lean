module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Shanpu Shen, Matteo Nerini,
   Marco Di Renzo, Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Mutual Coupling: Modeling and Optimization", arXiv:2310.02708 (v3),
   https://arxiv.org/abs/2310.02708v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02708.ChannelModel
public import Papers.arxiv_2310_02708.Optimization

/-!
# Architecture Equivalences, Algorithm S1–S6, and Exact Identity `(a)`

Formalizes the fully-connected (`G = 1`) and single-connected (`Mbar = 1`) architecture
characterizations from Section II.A (`line 158`), the matrix-typed SISO bridge (`eq:p0`), the
literal Algorithm S1–S6 state recursion (`lines 367–376`), passivity/invertibility invariants, and
the exact trigonometric surrogate identity `(a)` (`lines 383–385`) of `arXiv:2310.02708v3`.

## Main declarations

- Architecture & SISO bridges:
  `Papers.arxiv_2310_02708.isGroupBDRISImpedance_one_iff`,
  `Papers.arxiv_2310_02708.isGroupBDRISImpedance_diag_iff`,
  `Papers.arxiv_2310_02708.unilateralImpedanceChannel_siso_matrix`,
  `Papers.arxiv_2310_02708.norm_sq_unilateralImpedanceChannel_siso_matrix`.
- Algorithm S1–S6 & exact trigonometric identity `(a)`:
  `Papers.arxiv_2310_02708.bdRisAlgoPair`,
  `Papers.arxiv_2310_02708.bdRisAlgoZ`,
  `Papers.arxiv_2310_02708.bdRisAlgoOmega`,
  `Papers.arxiv_2310_02708.bdRisAlgoZ_succ_eq_bdRisIterSeq`,
  `Papers.arxiv_2310_02708.isStrictlyPassive_bdRisIterSeq`,
  `Papers.arxiv_2310_02708.isUnit_bdRisIterSeq`,
  `Papers.arxiv_2310_02708.bdRisUpdate_zero`,
  `Papers.arxiv_2310_02708.surrogateGain_eq_trig`,
  `Papers.arxiv_2310_02708.surrogateGain_eq_sq_add_sq`,
  `Papers.arxiv_2310_02708.norm_sq_iterCoeffA_le_surrogateGain`.

## Source correspondence

- `FINAL_VERSION.tex` (`arXiv:2310.02708v3`): Section II.A (`line 158`), Section III (`eq:p0`),
  Section III.C.1 (`Algorithm` S1–S6, `lines 367–376`), and Section III.C.3 (`lines 381–385`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section III.C.3 (`lines 389–390`).
-/

public section

namespace Papers.arxiv_2310_02708

open Matrix

/-! ### 1. Fully- and Single-Connected Bridges & General SISO Matrix Form -/

section ArchitectureAndSISO

/-- Fully-connected BD-RIS (`G = 1`) recovers arbitrary symmetric purely imaginary impedance
matrices (`FINAL_VERSION.tex`, line 158). -/
theorem isGroupBDRISImpedance_one_iff {M : ℕ} (Z_I : Matrix (Fin (1 * M)) (Fin (1 * M)) ℂ) :
    IsGroupBDRISImpedance (G := 1) (Mbar := M) Z_I ↔ IsSymmPureImag Z_I := by
  rw [isGroupBDRISImpedance_iff]
  constructor
  · rintro ⟨blocks, rfl, hblk⟩
    have hZ : IsGroupBDRISImpedance (bdRisImpedance blocks) :=
      isGroupBDRISImpedance_iff.mpr ⟨blocks, rfl, hblk⟩
    exact isSymmPureImag_iff.mpr ⟨hZ.transpose_eq, hZ.re_eq_zero⟩
  · intro hZ
    let e : Fin M ≃ Fin (1 * M) :=
      { toFun := fun i ↦ groupEquiv 1 M (i, 0)
        invFun := fun r ↦ ((groupEquiv 1 M).symm r).1
        left_inv := fun i ↦ by simp
        right_inv := fun r ↦ by
          have hg : ((groupEquiv 1 M).symm r).2 = 0 := Subsingleton.elim _ _
          change groupEquiv 1 M (((groupEquiv 1 M).symm r).1, 0) = r
          rw [← hg, Prod.mk.eta, Equiv.apply_symm_apply] }
    let B : Matrix (Fin M) (Fin M) ℂ := Z_I.reindex e.symm e.symm
    refine ⟨fun _ ↦ B, ?_, fun _ ↦ ?_⟩
    · ext r c
      have hg : ((groupEquiv 1 M).symm r).2 = ((groupEquiv 1 M).symm c).2 :=
        Subsingleton.elim _ _
      simp only [bdRisImpedance_apply, hg, ↓reduceIte, B, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm]
      congr 1 <;> exact (e.right_inv _).symm
    · rw [isSymmPureImag_iff]
      refine ⟨?_, ?_⟩
      · ext i j
        have hij := congrFun₂ hZ.transpose_eq (e i) (e j)
        simpa [B, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using hij
      · ext i j
        have hij := congrFun₂ hZ.re_eq_zero (e i) (e j)
        simpa [B, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using hij

/-- Single-connected BD-RIS (`G = M`, i.e. `Mbar = 1`) characterizes purely imaginary diagonal
impedance matrices (`FINAL_VERSION.tex`, line 158). -/
theorem isGroupBDRISImpedance_diag_iff {M : ℕ} (Z_I : Matrix (Fin (M * 1)) (Fin (M * 1)) ℂ) :
    IsGroupBDRISImpedance (G := M) (Mbar := 1) Z_I ↔
      ∃ d : Fin (M * 1) → ℝ, Z_I = Matrix.diagonal fun m ↦ Complex.I * (d m : ℂ) := by
  constructor
  · intro hZ
    rcases isGroupBDRISImpedance_iff.mp hZ with ⟨blocks, rfl, hblk⟩
    refine ⟨fun r ↦ (blocks ((groupEquiv M 1).symm r).2 0 0).im, ?_⟩
    ext r c
    have hi_r : ((groupEquiv M 1).symm r).1 = 0 := Subsingleton.elim _ _
    have hi_c : ((groupEquiv M 1).symm c).1 = 0 := Subsingleton.elim _ _
    have hre : ∀ g, (blocks g 0 0).re = 0 := fun g ↦ congrFun₂ (hblk g).re_eq_zero 0 0
    simp only [bdRisImpedance_apply, Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte, hi_r]
      exact Complex.ext (by simp [hre _]) (by simp)
    · have hne : ((groupEquiv M 1).symm r).2 ≠ ((groupEquiv M 1).symm c).2 := by
        intro hg
        apply hrc
        apply (groupEquiv M 1).symm.injective
        exact Prod.ext (hi_r.trans hi_c.symm) hg
      simp only [hne, hrc, ↓reduceIte]
  · rintro ⟨d, rfl⟩
    exact isGroupBDRISImpedance_diagonal M 1 d

/-- Matrix-typed SISO specialization (`N = K = 1`) of `unilateralImpedanceChannel` for arbitrary
`1 × 1`, `1 × M`, and `M × 1` channel matrices (`eq:p0`). -/
theorem unilateralImpedanceChannel_siso_matrix {M : ℕ} (Z₀ : ℂ)
    (Z_RT : Matrix (Fin 1) (Fin 1) ℂ) (Z_RI : Matrix (Fin 1) (Fin M) ℂ)
    (Z_II Z_I : Matrix (Fin M) (Fin M) ℂ) (Z_IT : Matrix (Fin M) (Fin 1) ℂ) :
    unilateralImpedanceChannel Z₀ Z_RT Z_RI Z_II Z_IT Z_I 0 0 =
      (2 * Z₀)⁻¹ * iterCoeffA (Z_RT 0 0) (fun j ↦ Z_RI 0 j) Z_II Z_I (fun i ↦ Z_IT i 0) := by
  rw [unilateralImpedanceChannel_def, iterCoeffA_def, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  congr 2
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, dotProduct, mulVec]

/-- Squared channel gain equivalence for arbitrary matrix-typed SISO channels (`eq:p0`). -/
theorem norm_sq_unilateralImpedanceChannel_siso_matrix {M : ℕ} (Z₀ : ℂ)
    (Z_RT : Matrix (Fin 1) (Fin 1) ℂ) (Z_RI : Matrix (Fin 1) (Fin M) ℂ)
    (Z_II Z_I : Matrix (Fin M) (Fin M) ℂ) (Z_IT : Matrix (Fin M) (Fin 1) ℂ) :
    ‖unilateralImpedanceChannel Z₀ Z_RT Z_RI Z_II Z_IT Z_I 0 0‖ ^ 2 =
      ‖2 * Z₀‖⁻¹ ^ 2 *
        ‖iterCoeffA (Z_RT 0 0) (fun j ↦ Z_RI 0 j) Z_II Z_I (fun i ↦ Z_IT i 0)‖ ^ 2 := by
  rw [unilateralImpedanceChannel_siso_matrix, norm_mul, norm_inv, mul_pow]

end ArchitectureAndSISO

/-! ### 2. Algorithm S1–S6 Invariants and Exact Trigonometric Identity `(a)` -/

section TrigIdentityAndSteps

/-- Step S1 initialization with `Ω⁰ = 0` leaves `Z_I0` invariant under `bdRisUpdate`. -/
@[simp]
theorem bdRisUpdate_zero {M : ℕ} (Z_I : Matrix (Fin M) (Fin M) ℂ) :
    bdRisUpdate Z_I 0 = Z_I := by
  ext i j
  simp [bdRisUpdate_apply]

/-- Literal Algorithm S1–S6 state pair `(Z_I^l, Ω^l)` (`FINAL_VERSION.tex`, lines 369–376),
initialized at `l = 0` with `(Z_I0, 0)` and updated by `Z_I^{l+1} = bdRisUpdate Z_I^l Ω^l`,
`Ω^{l+1} = optOmegaMatrix ... Z_I^{l+1} ... δ`. -/
noncomputable def bdRisAlgoPair (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) :
    ℕ → Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ ×
      Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ
  | 0 => (Z_I0, 0)
  | l + 1 =>
    let prev := bdRisAlgoPair G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l
    let Z_next := bdRisUpdate prev.1 prev.2
    (Z_next, optOmegaMatrix G Mbar z_RT z_RI Z_II Z_next z_IT δ)

/-- Impedance iterate `Z_I^l` of literal Algorithm S1–S6. -/
noncomputable def bdRisAlgoZ (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) (l : ℕ) :
    Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ :=
  (bdRisAlgoPair G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l).1

/-- Increment iterate `Ω^l` of literal Algorithm S1–S6. -/
noncomputable def bdRisAlgoOmega (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) (l : ℕ) :
    Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ :=
  (bdRisAlgoPair G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l).2

@[simp]
theorem bdRisAlgoZ_zero (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) :
    bdRisAlgoZ G Mbar z_RT z_RI Z_II Z_I0 z_IT δ 0 = Z_I0 := by
  rfl

@[simp]
theorem bdRisAlgoOmega_zero (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) :
    bdRisAlgoOmega G Mbar z_RT z_RI Z_II Z_I0 z_IT δ 0 = 0 := by
  rfl

theorem bdRisAlgoPair_succ_eq_bdRisIterSeq (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) (k : ℕ) :
    bdRisAlgoPair G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (k + 1) =
      (bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ k,
        optOmegaMatrix G Mbar z_RT z_RI Z_II
          (bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ k) z_IT δ) := by
  induction k with
  | zero =>
    simp [bdRisAlgoPair, bdRisIterSeq_zero]
  | succ k ih =>
    rw [bdRisAlgoPair, ih]
    simp [bdRisIterSeq_succ]

/-- For every `k : ℕ`, Step `(k + 1)` of literal Algorithm S1–S6 equals `bdRisIterSeq ... k`. -/
@[simp]
theorem bdRisAlgoZ_succ_eq_bdRisIterSeq (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) (k : ℕ) :
    bdRisAlgoZ G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (k + 1) =
      bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ k := by
  rw [bdRisAlgoZ, bdRisAlgoPair_succ_eq_bdRisIterSeq]

/-- For every `k : ℕ`, `Ω^{k + 1}` of literal Algorithm S1–S6 equals
`optOmegaMatrix ... (bdRisIterSeq ... k)`. -/
@[simp]
theorem bdRisAlgoOmega_succ_eq_optOmega (G Mbar : ℕ) (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) (k : ℕ) :
    bdRisAlgoOmega G Mbar z_RT z_RI Z_II Z_I0 z_IT δ (k + 1) =
      optOmegaMatrix G Mbar z_RT z_RI Z_II
        (bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ k) z_IT δ := by
  rw [bdRisAlgoOmega, bdRisAlgoPair_succ_eq_bdRisIterSeq]

/-- If `Z_II` is strictly passive and `Z_I0` is a group BD-RIS impedance, then every iterate
`Z_II + bdRisIterSeq ... l` remains strictly passive (Steps S1–S6). -/
theorem isStrictlyPassive_bdRisIterSeq {G Mbar : ℕ} (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hII : IsStrictlyPassive Z_II) (hZ₀ : IsGroupBDRISImpedance Z_I0)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) (l : ℕ) :
    IsStrictlyPassive (Z_II + bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l) :=
  isStrictlyPassive_add_of_isGroupBDRIS hII
    (isGroupBDRISImpedance_bdRisIterSeq z_RT z_RI hZ₀ z_IT δ l)

/-- If `Z_II` is strictly passive and `Z_I0` is a group BD-RIS impedance, then every iterate
`Z_II + bdRisIterSeq ... l` is invertible (ensuring Algorithm Steps S3–S5 are well-defined). -/
theorem isUnit_bdRisIterSeq {G Mbar : ℕ} (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    {Z_II Z_I0 : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ}
    (hII : IsStrictlyPassive Z_II) (hZ₀ : IsGroupBDRISImpedance Z_I0)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) (l : ℕ) :
    IsUnit (Z_II + bdRisIterSeq G Mbar z_RT z_RI Z_II Z_I0 z_IT δ l) :=
  isUnit_of_isStrictlyPassive (isStrictlyPassive_bdRisIterSeq z_RT z_RI hII hZ₀ z_IT δ l)

/-- Block-preserving imaginary-part extraction for `reconstructSymmBlock`. -/
theorem map_im_reconstructSymmBlock (Mbar : ℕ) (ω : Fin (Mbar * (Mbar + 1) / 2) → ℂ) :
    (reconstructSymmBlock Mbar ω).map (fun z ↦ (z.im : ℂ)) =
      reconstructSymmBlock Mbar (fun k ↦ ((ω k).im : ℂ)) := by
  ext m n
  simp [Matrix.map_apply, reconstructSymmBlock_apply]

/-- Expresses `surrogateGain` in terms of `iterEP` and the imaginary part of `optOmegaVec`. -/
theorem surrogateGain_eq_norm_sq_iterEP {G Mbar : ℕ} (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) :
    surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ =
      ‖iterCoeffA z_RT z_RI Z_II Z_I z_IT +
        Complex.I * ∑ g : Fin G, iterEP z_RI Z_II Z_I z_IT g ⬝ᵥ
          fun k ↦ ((optOmegaVec δ (iterCoeffA z_RT z_RI Z_II Z_I z_IT)
            (iterEP z_RI Z_II Z_I z_IT g) k).im : ℂ)‖ ^ 2 := by
  rw [surrogateGain_def]
  set a := iterCoeffA z_RT z_RI Z_II Z_I z_IT
  set Ω := optOmegaMatrix G Mbar z_RT z_RI Z_II Z_I z_IT δ
  have hΩmap :
      Complex.I • Ω.map (fun z ↦ (z.im : ℂ)) =
        bdRisImpedance fun g ↦ reconstructSymmBlock Mbar
          fun k ↦ Complex.I * ((optOmegaVec δ a (iterEP z_RI Z_II Z_I z_IT g) k).im : ℂ) := by
    have him :
        Ω.map (fun z ↦ (z.im : ℂ)) =
          bdRisImpedance fun g ↦
            reconstructSymmBlock Mbar fun k ↦
              ((optOmegaVec δ a (iterEP z_RI Z_II Z_I z_IT g) k).im : ℂ) := by
      dsimp only [Ω]
      rw [optOmegaMatrix_def,
        bdRisImpedance_map (fun z : ℂ ↦ (z.im : ℂ)) (by simp), bdRisImpedance_def]
      congr 2
      funext g
      exact map_im_reconstructSymmBlock Mbar _
    rw [him, ← bdRisImpedance_smul]
    congr 1
    funext g
    ext m n
    simp [reconstructSymmBlock_apply]
  rw [hΩmap, surrogate_eq_iterEP]
  congr 2
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma complex_I_mul_mul_im_optOmegaVec (δ : ℝ) (a e : ℂ) :
    Complex.I * e *
        ((optOmegaVec δ a (fun _ : Unit ↦ e) ()).im : ℂ) =
      Complex.exp (Complex.I * ↑(Complex.arg a)) *
        (↑(δ * ‖e‖ * Real.sin (Complex.arg a - Complex.arg e) ^ 2) +
          Complex.I *
            ↑(δ * ‖e‖ * Real.sin (Complex.arg a - Complex.arg e) *
              Real.cos (Complex.arg a - Complex.arg e))) := by
  by_cases he : e = 0
  · subst he
    simp
  · set θ := Complex.arg a - Complex.arg e
    have him :
        (optOmegaVec δ a (fun _ : Unit ↦ e) ()).im = δ * Real.sin θ := by
      rw [optOmegaVec_apply]
      have hexp :
          Complex.exp (Complex.I * ↑θ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        have h := Complex.exp_mul_I (↑θ)
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm (↑θ : ℂ) Complex.I] at h
        exact h
      rw [hexp]
      simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have he_polar :
        e = (‖e‖ : ℂ) * Complex.exp (Complex.I * ↑(Complex.arg a)) *
          Complex.exp (-Complex.I * ↑θ) := by
      have h := (Complex.norm_mul_exp_arg_mul_I e).symm
      rw [mul_comm ↑(Complex.arg e) Complex.I] at h
      conv_lhs => rw [h]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [θ]
      push_cast
      ring
    have hexp_neg :
        Complex.exp (-Complex.I * ↑θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      have h := Complex.exp_mul_I (↑(-θ))
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg, neg_mul, mul_comm (↑θ : ℂ) Complex.I] at h
      simpa [sub_eq_add_neg, neg_mul] using h
    rw [him]
    conv_lhs =>
      arg 1; arg 2; rw [he_polar, hexp_neg]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Exact trigonometric expansion `(a)` (`FINAL_VERSION.tex`, lines 383–384):
`surrogateGain` equals the squared modulus of the rotated sum
`|a| + δ * ∑ ‖eP‖ sin² θ + j δ * ∑ ‖eP‖ sin θ cos θ` for all `δ : ℝ` and all channel inputs. -/
theorem surrogateGain_eq_trig {G Mbar : ℕ} (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) :
    let a := iterCoeffA z_RT z_RI Z_II Z_I z_IT
    let eP := iterEP z_RI Z_II Z_I z_IT
    let θ := fun g i ↦ Complex.arg a - Complex.arg (eP g i)
    surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ =
      ‖Complex.I * (δ : ℂ) *
          ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
            (‖eP g i‖ : ℂ) * Real.sin (θ g i) * Real.cos (θ g i) +
        (‖a‖ : ℂ) +
        (δ : ℂ) *
          ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
            (‖eP g i‖ : ℂ) * Real.sin (θ g i) ^ 2‖ ^ 2 := by
  intro a eP θ
  rw [surrogateGain_eq_norm_sq_iterEP]
  have ha : a = Complex.exp (Complex.I * ↑(Complex.arg a)) * (‖a‖ : ℂ) := by
    have h := (Complex.norm_mul_exp_arg_mul_I a).symm
    rw [mul_comm ↑(Complex.arg a) Complex.I, mul_comm (‖a‖ : ℂ) _] at h
    exact h
  have hterm :
      ∀ (g : Fin G) (k : Fin (Mbar * (Mbar + 1) / 2)),
        Complex.I * (eP g k * ((optOmegaVec δ a (eP g) k).im : ℂ)) =
          Complex.exp (Complex.I * ↑(Complex.arg a)) *
            (↑(δ * ‖eP g k‖ * Real.sin (θ g k) ^ 2) +
              Complex.I * ↑(δ * ‖eP g k‖ * Real.sin (θ g k) * Real.cos (θ g k))) := by
    intro g k
    have h := complex_I_mul_mul_im_optOmegaVec δ a (eP g k)
    simpa [mul_assoc, optOmegaVec_apply, θ] using h
  have hinner :
      a + Complex.I * ∑ g : Fin G, eP g ⬝ᵥ (fun k ↦ ((optOmegaVec δ a (eP g) k).im : ℂ)) =
        Complex.exp (Complex.I * ↑(Complex.arg a)) *
          (Complex.I * (δ : ℂ) *
              ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
                (‖eP g i‖ : ℂ) * Real.sin (θ g i) * Real.cos (θ g i) +
            (‖a‖ : ℂ) +
            (δ : ℂ) *
              ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
                (‖eP g i‖ : ℂ) * Real.sin (θ g i) ^ 2) := by
    simp_rw [dotProduct, Finset.mul_sum, hterm, ← Finset.mul_sum]
    conv_lhs => arg 1; rw [ha]
    rw [← mul_add]
    congr 1
    push_cast
    simp_rw [Finset.sum_add_distrib, mul_assoc (δ : ℂ), ← Finset.mul_sum]
    ring
  rw [hinner, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Explicit real sum-of-squares expansion of `surrogateGain` corresponding to `(a)`. -/
theorem surrogateGain_eq_sq_add_sq {G Mbar : ℕ} (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) (δ : ℝ) :
    let a := iterCoeffA z_RT z_RI Z_II Z_I z_IT
    let eP := iterEP z_RI Z_II Z_I z_IT
    let θ := fun g i ↦ Complex.arg a - Complex.arg (eP g i)
    surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ =
      (‖a‖ + δ * ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
          ‖eP g i‖ * Real.sin (θ g i) ^ 2) ^ 2 +
        (δ * ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
          ‖eP g i‖ * Real.sin (θ g i) * Real.cos (θ g i)) ^ 2 := by
  intro a eP θ
  rw [surrogateGain_eq_trig]
  set R : ℝ :=
    ‖a‖ + δ * ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2), ‖eP g i‖ * Real.sin (θ g i) ^ 2
  set J : ℝ :=
    δ * ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
      ‖eP g i‖ * Real.sin (θ g i) * Real.cos (θ g i)
  have hEq :
      Complex.I * (δ : ℂ) *
          ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
            (‖eP g i‖ : ℂ) * Real.sin (θ g i) * Real.cos (θ g i) +
        (‖a‖ : ℂ) +
        (δ : ℂ) *
          ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
            (‖eP g i‖ : ℂ) * Real.sin (θ g i) ^ 2 = (R : ℂ) + (J : ℂ) * Complex.I := by
    simp only [R, J]
    push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    ring
  rw [hEq, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- Surrogate lower bound `C^l ≥ |a^l|^2` (`FINAL_VERSION.tex`, line 385) for all `0 ≤ δ`,
together with the explicit sine-squared ascent margin. -/
theorem norm_sq_iterCoeffA_le_surrogateGain {G Mbar : ℕ} (z_RT : ℂ) (z_RI : Fin (G * Mbar) → ℂ)
    (Z_II Z_I : Matrix (Fin (G * Mbar)) (Fin (G * Mbar)) ℂ)
    (z_IT : Fin (G * Mbar) → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    let a := iterCoeffA z_RT z_RI Z_II Z_I z_IT
    let eP := iterEP z_RI Z_II Z_I z_IT
    let θ := fun g i ↦ Complex.arg a - Complex.arg (eP g i)
    ‖a‖ ^ 2 ≤
        (‖a‖ + δ * ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
          ‖eP g i‖ * Real.sin (θ g i) ^ 2) ^ 2 ∧
      (‖a‖ + δ * ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
          ‖eP g i‖ * Real.sin (θ g i) ^ 2) ^ 2 ≤
        surrogateGain G Mbar z_RT z_RI Z_II Z_I z_IT δ := by
  intro a eP θ
  have hsum_nonneg :
      0 ≤ δ * ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
        ‖eP g i‖ * Real.sin (θ g i) ^ 2 :=
    mul_nonneg hδ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (norm_nonneg _) (sq_nonneg _))
  refine ⟨?_, ?_⟩
  · have hle : ‖a‖ ≤ ‖a‖ + δ * ∑ g : Fin G, ∑ i : Fin (Mbar * (Mbar + 1) / 2),
        ‖eP g i‖ * Real.sin (θ g i) ^ 2 := le_add_of_nonneg_right hsum_nonneg
    exact pow_le_pow_left₀ (norm_nonneg a) hle 2
  · rw [surrogateGain_eq_sq_add_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)

end TrigIdentityAndSteps

end Papers.arxiv_2310_02708
