module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2312_15775.IntervalReduction
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Resolvent, Self-Adjointness, and Compactness of Finite-Interval Nonlocal Operators

Formalization of Section 5 (`paper_DN_en_05.tex` lines 1098–1281) of `arXiv:2312.15775v1`:
* Theorem `thm5.3` (`(eq5a)`–`(k6)`, lines 1098–1233): self-adjointness of `unitNonlocalOp v₁ v₂ α`
  ($A(v_1, v_2, \alpha)$) in $L^2((0, 1); \mathbb{C})$, Hermitian symmetry and non-vanishing of
  $\Gamma(z)$ and $\gamma(z) = \det \Gamma(z)$ on $\mathbb{C} \setminus \mathbb{R}$ with
  $\gamma(i y) \to -4$ as $y \to +\infty$, explicit rank-two resolvent formula `(eq5a)`, compact
  resolvent, and empty non-discrete (essential) spectrum.
* Remark `k4` (`(k2)`–`(k3)`, lines 1234–1259): degenerate $3 \times 3$ kernel expansion in
  $(E_0, E_1, E_2)$ via `unitCMatrix`, column dependence, Hermitian symmetry $C^*(\bar{z}) = C(z)$,
  and kernel adjoint symmetry $\bar{g}_{\bar{z}}(y, x) = g_z(x, y)$.
* Remark (lines 1260–1281): single-potential specialization $v_1 = \frac{1}{2} v$,
  $v_2 = \frac{1}{2} e^{-i\alpha} v$ giving `unitSingleGreen` with matrix `unitSingleFMatrix` and
  non-vanishing determinant $\det F = \frac{1}{4}\gamma(z)$ for `unitSingleOp v α`.

## Main declarations

* `Papers.«arxiv-2312.15775».unitE0`, `Papers.«arxiv-2312.15775».unitE1`,
  `Papers.«arxiv-2312.15775».unitE2`, `Papers.«arxiv-2312.15775».unitEFun`,
  `Papers.«arxiv-2312.15775».unitE0Lp`, `Papers.«arxiv-2312.15775».unitE1Lp`,
  `Papers.«arxiv-2312.15775».unitE2Lp`, `Papers.«arxiv-2312.15775».unitCalELp`,
  `Papers.«arxiv-2312.15775».unitCalE`, `Papers.«arxiv-2312.15775».unitGammaMatrix`,
  `Papers.«arxiv-2312.15775».unitGammaDet`,
  `Papers.«arxiv-2312.15775».conjTranspose_unitGammaMatrix_star`,
  `Papers.«arxiv-2312.15775».star_unitGammaDet_star`,
  `Papers.«arxiv-2312.15775».tendsto_unitGammaDet_I_mul_atTop`.
* `Papers.«arxiv-2312.15775».isSelfAdjoint_unitNonlocalOp`,
  `Papers.«arxiv-2312.15775».isSelfAdjoint_unitSingleOp`,
  `Papers.«arxiv-2312.15775».unitGammaDet_ne_zero`,
  `Papers.«arxiv-2312.15775».unitNonlocalResolventCLM`,
  `Papers.«arxiv-2312.15775».subInv_unitNonlocalOp_eq`,
  `Papers.«arxiv-2312.15775».unitNonlocalGreen`,
  `Papers.«arxiv-2312.15775».subInv_unitNonlocalOp_apply_ae`,
  `Papers.«arxiv-2312.15775».isCompactOperator_subInv_unitNonlocalOp`,
  `Papers.«arxiv-2312.15775».nonDiscreteSpectrum_unitNonlocalOp_eq_empty`.
* `Papers.«arxiv-2312.15775».unitCMatrix`,
  `Papers.«arxiv-2312.15775».unitNonlocalGreen_eq_threeByThree`,
  `Papers.«arxiv-2312.15775».unitCMatrix_col_zero_eq`,
  `Papers.«arxiv-2312.15775».det_unitCMatrix_eq_zero`,
  `Papers.«arxiv-2312.15775».conjTranspose_unitCMatrix_star`,
  `Papers.«arxiv-2312.15775».star_unitNonlocalGreen_star`.
* `Papers.«arxiv-2312.15775».unitSingleE1Lp`, `Papers.«arxiv-2312.15775».unitSingleE2Lp`,
  `Papers.«arxiv-2312.15775».unitSingleE`, `Papers.«arxiv-2312.15775».unitSingleELp`,
  `Papers.«arxiv-2312.15775».unitSingleFMatrix`, `Papers.«arxiv-2312.15775».unitSingleFDet`,
  `Papers.«arxiv-2312.15775».conjTranspose_unitSingleFMatrix_star`,
  `Papers.«arxiv-2312.15775».unitSingleFDet_ne_zero`,
  `Papers.«arxiv-2312.15775».unitSingleGreen`, `Papers.«arxiv-2312.15775».unitSingleResolventCLM`,
  `Papers.«arxiv-2312.15775».unitNonlocalGreen_single_eq`,
  `Papers.«arxiv-2312.15775».subInv_unitSingleOp_eq`,
  `Papers.«arxiv-2312.15775».subInv_unitSingleOp_apply_ae`.

## Source correspondence

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 5,
  lines 1098–1281): Theorem `thm5.3` (`(eq5a)`–`(k6)`), Remark `k4` (`(k2)`–`(k3)`,
  `(1245)`–`(1258)`), and Remark `(1260)`–`(1281)`.
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology LinearPMap Matrix

private lemma exp_mul_exp_neg (a b : ℂ) : Complex.exp (a * b) * Complex.exp (-a * b) = 1 := by
  rw [← Complex.exp_add]; ring_nf; simp

private lemma star_cexp (w : ℂ) : star (Complex.exp w) = Complex.exp (star w) := by
  simpa only [Complex.star_def] using (Complex.exp_conj w).symm

private lemma star_cexp_I_mul (α : ℝ) : star (Complex.exp (I * α)) = Complex.exp (-I * α) := by
  rw [star_cexp]; simp [Complex.conj_I]

private lemma star_cexp_neg_I_mul (α : ℝ) : star (Complex.exp (-I * α)) = Complex.exp (I * α) := by
  rw [star_cexp]; simp [Complex.conj_I]

private lemma forall_ne_eigval {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    ∀ n : ℤ, z ≠ (unitAlphaEigval α n : ℂ) := fun n h ↦
  hz (by simpa only [Complex.ofReal_im] using congrArg Complex.im h)

private lemma beta_mul_one_sub {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    unitAlphaBeta z α * (1 - Complex.exp (I * α) * Complex.exp (I * z)) = I := by
  have hden := exp_neg_I_mul_sub_exp_I_mul_ne_zero_of_im_ne_zero hz α
  rw [unitAlphaBeta_def]
  refine mul_right_cancel₀ hden ?_
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hden]
  linear_combination -(I * Complex.exp (I * α)) * exp_mul_exp_neg I z

private lemma star_beta_star {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    star (unitAlphaBeta (star z) α) = unitAlphaBeta z α - I := by
  have hden := exp_neg_I_mul_sub_exp_I_mul_ne_zero_of_im_ne_zero hz α
  have hzs : (star z).im ≠ 0 := by simp [hz]
  have hden_s := exp_neg_I_mul_sub_exp_I_mul_ne_zero_of_im_ne_zero hzs α
  have hstep : unitAlphaBeta z α - I =
      I * Complex.exp (I * α) / (Complex.exp (-I * z) - Complex.exp (I * α)) := by
    refine mul_right_cancel₀ hden ?_
    rw [sub_mul, unitAlphaBeta_def, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]; ring
  have hden_c : Complex.exp (I * z) - Complex.exp (-I * (α : ℂ)) ≠ 0 := fun h0 ↦ hden_s <| by
    have hcs := congrArg star h0
    rw [star_sub, star_zero, star_cexp, star_cexp_neg_I_mul] at hcs
    simpa [Complex.conj_I] using hcs
  have hst : star (unitAlphaBeta (star z) α) =
      (-I * Complex.exp (I * z)) / (Complex.exp (I * z) - Complex.exp (-I * (α : ℂ))) := by
    rw [unitAlphaBeta_def, star_div₀, star_mul, star_sub, star_cexp, star_cexp_I_mul]
    simp only [Complex.star_def, Complex.conj_I, map_mul, map_neg, RingHomCompTriple.comp_apply,
      RingHom.id_apply, neg_neg, mul_comm (Complex.exp (I * z)) (-I)]
  rw [hst, hstep, div_eq_div_iff hden_c hden]
  linear_combination -I * exp_mul_exp_neg I z + I * exp_mul_exp_neg I α

private lemma star_beta_star_eq_mul {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    star (unitAlphaBeta (star z) α) =
      Complex.exp (I * α) * Complex.exp (I * z) * unitAlphaBeta z α := by
  rw [star_beta_star hz α]; linear_combination beta_mul_one_sub hz α

/-! ### Basis functions `E₀, E₁, E₂`, `ℰ₁, ℰ₂` and Krein matrix `Γ(z)` (`(eq4a)`, `(k6)`) -/

section BasisAndGamma

/-- Pointwise boundary kernel slice `E₀(x, z) = g_z(x, 1; α)` (`paper_DN_en_05.tex` `(eq4a)`). -/
def unitE0 (z : ℂ) (α : ℝ) (x : ℝ) : ℂ := unitAlphaGreen z α x 1

/-- Definitional unfolding of `unitE0`. -/
theorem unitE0_def (z : ℂ) (α : ℝ) (x : ℝ) : unitE0 z α x = unitAlphaGreen z α x 1 := by rfl

/-- Explicit exponential formula `E₀(x, z) = e^{-iz(x - 1)} β(z, α)` for `x ≤ 1`. -/
theorem unitE0_eq_of_le_one (z : ℂ) (α : ℝ) {x : ℝ} (hx : x ≤ 1) :
    unitE0 z α x = Complex.exp (-I * z * ((x : ℂ) - 1)) * unitAlphaBeta z α := by
  rw [unitE0_def, unitAlphaGreen_def]; simp [not_lt.2 hx]

/-- Pointwise potential-convolved slice `E₁(x, z) = ∫₀¹ g_z(x, y; α) v₁(y) dy` (`(eq4a)`). -/
def unitE1 (z : ℂ) (v₁ : L2Unit) (α : ℝ) (x : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..1, unitAlphaGreen z α x y * (v₁ : ℝ → ℂ) y

/-- Definitional unfolding of `unitE1`. -/
theorem unitE1_def (z : ℂ) (v₁ : L2Unit) (α : ℝ) (x : ℝ) :
    unitE1 z v₁ α x = ∫ y in (0 : ℝ)..1, unitAlphaGreen z α x y * (v₁ : ℝ → ℂ) y := by rfl

/-- Pointwise potential-convolved slice `E₂(x, z) = ∫₀¹ g_z(x, y; α) v₂(y) dy` (`(eq4a)`). -/
def unitE2 (z : ℂ) (v₂ : L2Unit) (α : ℝ) (x : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..1, unitAlphaGreen z α x y * (v₂ : ℝ → ℂ) y

/-- Definitional unfolding of `unitE2`. -/
theorem unitE2_def (z : ℂ) (v₂ : L2Unit) (α : ℝ) (x : ℝ) :
    unitE2 z v₂ α x = ∫ y in (0 : ℝ)..1, unitAlphaGreen z α x y * (v₂ : ℝ → ℂ) y := by rfl

/-- Indexed triple `(E₀, E₁, E₂)` for the `3 × 3` Green's kernel expansion (`(k2)`–`(k3)`). -/
def unitEFun : Fin 3 → ℂ → L2Unit → L2Unit → ℝ → ℝ → ℂ
  | 0, z, _, _, α => unitE0 z α
  | 1, z, v₁, _, α => unitE1 z v₁ α
  | 2, z, _, v₂, α => unitE2 z v₂ α

@[simp, grind =] theorem unitEFun_zero (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    unitEFun 0 z v₁ v₂ α = unitE0 z α := by rfl

@[simp, grind =] theorem unitEFun_one (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    unitEFun 1 z v₁ v₂ α = unitE1 z v₁ α := by rfl

@[simp, grind =] theorem unitEFun_two (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    unitEFun 2 z v₁ v₂ α = unitE2 z v₂ α := by rfl

private def unitE0Smooth (z : ℂ) (α : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (-I * z * ((x : ℂ) - 1)) * unitAlphaBeta z α

private lemma continuous_unitE0Smooth (z : ℂ) (α : ℝ) : Continuous (unitE0Smooth z α) := by
  unfold unitE0Smooth; fun_prop

private lemma memLp_unitE0Smooth (z : ℂ) (α : ℝ) : MemLp (unitE0Smooth z α) 2 unitMeasure :=
  unitMemLp_of_continuousOn (continuous_unitE0Smooth z α).continuousOn

/-- `L²((0, 1); ℂ)` vector `E₀(·, z) = g_z(·, 1; α)` (`paper_DN_en_05.tex` `(eq4a)`). -/
def unitE0Lp (z : ℂ) (α : ℝ) : L2Unit :=
  (memLp_unitE0Smooth z α).toLp (unitE0Smooth z α)

private lemma coeFn_unitE0Lp_smooth (z : ℂ) (α : ℝ) :
    (unitE0Lp z α : ℝ → ℂ) =ᵐ[unitMeasure] unitE0Smooth z α :=
  (memLp_unitE0Smooth z α).coeFn_toLp

/-- Almost-everywhere agreement of `unitE0Lp z α` with `unitE0 z α` on `(0, 1)`. -/
theorem coeFn_unitE0Lp (z : ℂ) (α : ℝ) :
    (unitE0Lp z α : ℝ → ℂ) =ᵐ[unitMeasure] unitE0 z α := by
  filter_upwards [coeFn_unitE0Lp_smooth z α, ae_restrict_mem measurableSet_Ioo] with x hx hIoo
  rw [hx, unitE0_eq_of_le_one z α hIoo.2.le]; rfl

/-- `L²((0, 1); ℂ)` vector `E₁(·, z) = (A_α - z I)⁻¹ v₁` (`paper_DN_en_05.tex` `(eq4a)`). -/
def unitE1Lp (z : ℂ) (v₁ : L2Unit) (α : ℝ) : L2Unit := unitAlphaResolventCLM z α v₁

/-- Definitional unfolding of `unitE1Lp`. -/
theorem unitE1Lp_def (z : ℂ) (v₁ : L2Unit) (α : ℝ) :
    unitE1Lp z v₁ α = unitAlphaResolventCLM z α v₁ := by rfl

/-- Almost-everywhere agreement of `unitE1Lp z v₁ α` with `unitE1 z v₁ α`. -/
theorem coeFn_unitE1Lp (z : ℂ) (v₁ : L2Unit) (α : ℝ) :
    (unitE1Lp z v₁ α : ℝ → ℂ) =ᵐ[unitMeasure] unitE1 z v₁ α := by
  rw [unitE1Lp_def]; exact coeFn_unitAlphaResolventCLM z α v₁

/-- `L²((0, 1); ℂ)` vector `E₂(·, z) = (A_α - z I)⁻¹ v₂` (`paper_DN_en_05.tex` `(eq4a)`). -/
def unitE2Lp (z : ℂ) (v₂ : L2Unit) (α : ℝ) : L2Unit := unitAlphaResolventCLM z α v₂

/-- Definitional unfolding of `unitE2Lp`. -/
theorem unitE2Lp_def (z : ℂ) (v₂ : L2Unit) (α : ℝ) :
    unitE2Lp z v₂ α = unitAlphaResolventCLM z α v₂ := by rfl

/-- Almost-everywhere agreement of `unitE2Lp z v₂ α` with `unitE2 z v₂ α`. -/
theorem coeFn_unitE2Lp (z : ℂ) (v₂ : L2Unit) (α : ℝ) :
    (unitE2Lp z v₂ α : ℝ → ℂ) =ᵐ[unitMeasure] unitE2 z v₂ α := by
  rw [unitE2Lp_def]; exact coeFn_unitAlphaResolventCLM z α v₂

/-- Rank-two `L²((0, 1); ℂ)` basis `(ℰ₁, ℰ₂)` (`(eq4a)`): `ℰ₁ = E₁ - 2i e^{iα} E₀`,
`ℰ₂ = E₂ + 2i E₀`. -/
def unitCalELp : Fin 2 → ℂ → L2Unit → L2Unit → ℝ → L2Unit
  | 0, z, v₁, _, α => unitE1Lp z v₁ α - (2 * I * Complex.exp (I * α)) • unitE0Lp z α
  | 1, z, _, v₂, α => unitE2Lp z v₂ α + (2 * I) • unitE0Lp z α

@[simp, grind =] theorem unitCalELp_zero (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    unitCalELp 0 z v₁ v₂ α =
      unitE1Lp z v₁ α - (2 * I * Complex.exp (I * α)) • unitE0Lp z α := by rfl

@[simp, grind =] theorem unitCalELp_one (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    unitCalELp 1 z v₁ v₂ α = unitE2Lp z v₂ α + (2 * I) • unitE0Lp z α := by rfl

/-- Pointwise rank-two basis `(ℰ₁(x, z), ℰ₂(x, z))` (`paper_DN_en_05.tex` `(eq4a)`). -/
def unitCalE : Fin 2 → ℂ → L2Unit → L2Unit → ℝ → ℝ → ℂ
  | 0, z, v₁, _, α => fun x ↦ unitE1 z v₁ α x - 2 * I * Complex.exp (I * α) * unitE0 z α x
  | 1, z, _, v₂, α => fun x ↦ unitE2 z v₂ α x + 2 * I * unitE0 z α x

@[simp, grind =] theorem unitCalE_zero (z : ℂ) (v₁ v₂ : L2Unit) (α x : ℝ) :
    unitCalE 0 z v₁ v₂ α x =
      unitE1 z v₁ α x - 2 * I * Complex.exp (I * α) * unitE0 z α x := by rfl

@[simp, grind =] theorem unitCalE_one (z : ℂ) (v₁ v₂ : L2Unit) (α x : ℝ) :
    unitCalE 1 z v₁ v₂ α x = unitE2 z v₂ α x + 2 * I * unitE0 z α x := by rfl

/-- Almost-everywhere bridge between `unitCalELp` and `unitCalE` on `(0, 1)`. -/
theorem coeFn_unitCalELp (j : Fin 2) (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    (unitCalELp j z v₁ v₂ α : ℝ → ℂ) =ᵐ[unitMeasure] unitCalE j z v₁ v₂ α := by
  fin_cases j
  · change (unitCalELp 0 z v₁ v₂ α : ℝ → ℂ) =ᵐ[unitMeasure] unitCalE 0 z v₁ v₂ α
    filter_upwards [Lp.coeFn_sub (unitE1Lp z v₁ α)
        ((2 * I * Complex.exp (I * α)) • unitE0Lp z α),
      Lp.coeFn_smul (2 * I * Complex.exp (I * α)) (unitE0Lp z α),
      coeFn_unitE1Lp z v₁ α, coeFn_unitE0Lp z α] with x h1 h2 h3 h4
    rw [unitCalELp_zero, h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, unitCalE_zero]
  · change (unitCalELp 1 z v₁ v₂ α : ℝ → ℂ) =ᵐ[unitMeasure] unitCalE 1 z v₁ v₂ α
    filter_upwards [Lp.coeFn_add (unitE2Lp z v₂ α) ((2 * I) • unitE0Lp z α),
      Lp.coeFn_smul (2 * I) (unitE0Lp z α), coeFn_unitE2Lp z v₂ α, coeFn_unitE0Lp z α]
      with x h1 h2 h3 h4
    rw [unitCalELp_one, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, unitCalE_one]

/-- The `2 × 2` Krein matrix `Γ(z) = ‖γ_{jk}(z)‖` from Theorem `thm5.3` (`(k6)`). -/
def unitGammaMatrix (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-2 * I * (1 + 2 * I * unitAlphaBeta z α - ⟪v₂, unitE0Lp z α⟫_ℂ +
        ⟪unitE0Lp (star z) α, v₂⟫_ℂ + (I / 2) * ⟪v₂, unitE2Lp z v₂ α⟫_ℂ),
      -2 * I * (2 * I * Complex.exp (I * z) * unitAlphaBeta z α + ⟪v₁, unitE0Lp z α⟫_ℂ +
        Complex.exp (-I * α) * ⟪unitE0Lp (star z) α, v₂⟫_ℂ -
        (I / 2) * ⟪v₁, unitE2Lp z v₂ α⟫_ℂ);
     2 * I * (-2 * I * Complex.exp (I * α) * unitAlphaBeta z α +
        Complex.exp (I * α) * ⟪v₂, unitE0Lp z α⟫_ℂ + ⟪unitE0Lp (star z) α, v₁⟫_ℂ +
        (I / 2) * ⟪v₂, unitE1Lp z v₁ α⟫_ℂ),
      2 * I * (1 - 2 * I * Complex.exp (I * α) * Complex.exp (I * z) * unitAlphaBeta z α -
        Complex.exp (I * α) * ⟪v₁, unitE0Lp z α⟫_ℂ +
        Complex.exp (-I * α) * ⟪unitE0Lp (star z) α, v₁⟫_ℂ -
        (I / 2) * ⟪v₁, unitE1Lp z v₁ α⟫_ℂ)]

/-- Definitional unfolding of `unitGammaMatrix`. -/
theorem unitGammaMatrix_def (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    unitGammaMatrix z v₁ v₂ α =
      !![-2 * I * (1 + 2 * I * unitAlphaBeta z α - ⟪v₂, unitE0Lp z α⟫_ℂ +
            ⟪unitE0Lp (star z) α, v₂⟫_ℂ + (I / 2) * ⟪v₂, unitE2Lp z v₂ α⟫_ℂ),
          -2 * I * (2 * I * Complex.exp (I * z) * unitAlphaBeta z α + ⟪v₁, unitE0Lp z α⟫_ℂ +
            Complex.exp (-I * α) * ⟪unitE0Lp (star z) α, v₂⟫_ℂ -
            (I / 2) * ⟪v₁, unitE2Lp z v₂ α⟫_ℂ);
         2 * I * (-2 * I * Complex.exp (I * α) * unitAlphaBeta z α +
            Complex.exp (I * α) * ⟪v₂, unitE0Lp z α⟫_ℂ + ⟪unitE0Lp (star z) α, v₁⟫_ℂ +
            (I / 2) * ⟪v₂, unitE1Lp z v₁ α⟫_ℂ),
          2 * I * (1 - 2 * I * Complex.exp (I * α) * Complex.exp (I * z) * unitAlphaBeta z α -
            Complex.exp (I * α) * ⟪v₁, unitE0Lp z α⟫_ℂ +
            Complex.exp (-I * α) * ⟪unitE0Lp (star z) α, v₁⟫_ℂ -
            (I / 2) * ⟪v₁, unitE1Lp z v₁ α⟫_ℂ)] := by rfl

/-- Krein determinant `γ(z) = det Γ(z)` from Theorem `thm5.3` (`(k6)`). -/
def unitGammaDet (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) : ℂ :=
  (unitGammaMatrix z v₁ v₂ α).det

/-- Definitional unfolding of `unitGammaDet`. -/
theorem unitGammaDet_def (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    unitGammaDet z v₁ v₂ α = (unitGammaMatrix z v₁ v₂ α).det := by rfl

private def unitSysMatrix (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (unitGammaMatrix z v₁ v₂ α).adjugate

private lemma unitSysMatrix_eq (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    unitSysMatrix z v₁ v₂ α =
      !![unitGammaMatrix z v₁ v₂ α 1 1, -unitGammaMatrix z v₁ v₂ α 0 1;
         -unitGammaMatrix z v₁ v₂ α 1 0, unitGammaMatrix z v₁ v₂ α 0 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unitSysMatrix, Matrix.adjugate_fin_two]

private lemma det_unitSysMatrix (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    (unitSysMatrix z v₁ v₂ α).det = unitGammaDet z v₁ v₂ α := by
  rw [unitSysMatrix_eq, unitGammaDet_def, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma inner_alphaRes_star {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (u w : L2Unit) :
    ⟪u, unitAlphaResolventCLM z α w⟫_ℂ = ⟪unitAlphaResolventCLM (star z) α u, w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left,
    adjoint_unitAlphaResolventCLM (forall_ne_eigval hz α)]

private lemma star_inner_alphaRes {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (u w : L2Unit) :
    star ⟪u, unitAlphaResolventCLM (star z) α w⟫_ℂ = ⟪w, unitAlphaResolventCLM z α u⟫_ℂ := by
  rw [inner_alphaRes_star (by simp [hz]) α u w, star_star, Complex.star_def, inner_conj_symm]

/-- **Theorem `thm5.3` (Hermitian symmetry)**: `Γ*(star z) = Γ(z)` for every nonreal `z`. -/
theorem conjTranspose_unitGammaMatrix_star {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Unit) (α : ℝ) :
    (unitGammaMatrix (star z) v₁ v₂ α).conjTranspose = unitGammaMatrix z v₁ v₂ α := by
  have hst := star_beta_star hz α
  have hstm := star_beta_star_eq_mul hz α
  have hexp_a := exp_mul_exp_neg I α
  have hexp_z := exp_mul_exp_neg I z
  have hst_ez : star (Complex.exp (I * star z)) = Complex.exp (-I * z) := by
    rw [star_cexp]; simp [Complex.conj_I]
  have hinner_st (u w : L2Unit) : star ⟪u, w⟫_ℂ = ⟪w, u⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm]
  have hprod : Complex.exp (-I * α) * Complex.exp (-I * z) * (unitAlphaBeta z α - I) =
      unitAlphaBeta z α := by
    calc Complex.exp (-I * α) * Complex.exp (-I * z) * (unitAlphaBeta z α - I)
        = Complex.exp (-I * α) * Complex.exp (-I * z) *
            (unitAlphaBeta z α - unitAlphaBeta z α *
              (1 - Complex.exp (I * α) * Complex.exp (I * z))) := by
            rw [beta_mul_one_sub hz α]
      _ = (Complex.exp (I * α) * Complex.exp (-I * α)) *
            (Complex.exp (I * z) * Complex.exp (-I * z)) * unitAlphaBeta z α := by ring
      _ = unitAlphaBeta z α := by rw [hexp_a, hexp_z, one_mul, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, unitGammaMatrix_def, Matrix.of_apply, Fin.zero_eta,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      unitE1Lp_def, unitE2Lp_def, star_mul, star_add, star_sub, star_neg, star_div₀, star_one,
      star_ofNat, star_star, star_cexp_I_mul, star_cexp_neg_I_mul, hst_ez,
      show star I = -I from Complex.conj_I, star_inner_alphaRes hz α, hinner_st]
  · rw [hst]; linear_combination 4 * I * Complex.I_mul_I
  · rw [hstm]
    have h01 : Complex.exp (I * α) * Complex.exp (I * z) * unitAlphaBeta z α *
        Complex.exp (-I * α) = Complex.exp (I * z) * unitAlphaBeta z α := by
      linear_combination (Complex.exp (I * z) * unitAlphaBeta z α) * hexp_a
    linear_combination -4 * I * I * h01
  · rw [hstm]
    have h10 : Complex.exp (I * α) * Complex.exp (I * z) * unitAlphaBeta z α *
        Complex.exp (-I * z) = Complex.exp (I * α) * unitAlphaBeta z α := by
      linear_combination (Complex.exp (I * α) * unitAlphaBeta z α) * hexp_z
    linear_combination -4 * I * I * h10
  · rw [hst]
    linear_combination -4 * I * I * hprod - 4 * I * I * beta_mul_one_sub hz α -
      4 * I * Complex.I_mul_I

/-- **Theorem `thm5.3` (determinant symmetry)**: `star (γ(star z)) = γ(z)` for nonreal `z`. -/
theorem star_unitGammaDet_star {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Unit) (α : ℝ) :
    star (unitGammaDet (star z) v₁ v₂ α) = unitGammaDet z v₁ v₂ α := by
  rw [unitGammaDet_def, unitGammaDet_def, ← Matrix.det_conjTranspose,
    conjTranspose_unitGammaMatrix_star hz]

end BasisAndGamma

/-! ### `H¹(0, 1)` structure of `unitE0Lp`, asymptotics `γ(i y) → -4`, and self-adjointness -/

section SelfAdjointnessAndResolvent

private lemma hasDerivAt_unitE0Smooth (z : ℂ) (α : ℝ) (t : ℝ) :
    HasDerivAt (unitE0Smooth z α) ((-I * z) * unitE0Smooth z α t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -I * z * ((s : ℂ) - 1)) (-I * z) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - 1) 1 t := by
      simpa only [Complex.ofReal_one] using ((hasDerivAt_id' t).ofReal_comp).sub_const (1 : ℂ)
    simpa only [mul_one] using h1.const_mul (-I * z)
  exact ((hlin.cexp).mul_const (unitAlphaBeta z α)).congr_deriv
    (by dsimp only [unitE0Smooth]; ring)

/-- `unitE0Lp z α` belongs to `H¹(0, 1)`. -/
theorem unitE0Lp_mem_h1UnitSubmodule (z : ℂ) (α : ℝ) : unitE0Lp z α ∈ h1UnitSubmodule :=
  isInH1Unit_of_hasDerivAt_off_countable (continuous_unitE0Smooth z α).continuousOn
    countable_empty (fun t _ ↦ hasDerivAt_unitE0Smooth z α t)
    (unitMemLp_of_continuousOn (continuous_const.mul (continuous_unitE0Smooth z α)).continuousOn)

private lemma unitTrace0_unitE0Lp (z : ℂ) (α : ℝ) :
    unitTrace0 ⟨unitE0Lp z α, unitE0Lp_mem_h1UnitSubmodule z α⟩ =
      Complex.exp (I * z) * unitAlphaBeta z α := by
  rw [unitTrace0_eq_of_continuousOn_ae_eq _ (continuous_unitE0Smooth z α).continuousOn
    (coeFn_unitE0Lp_smooth z α)]
  simp [unitE0Smooth]

private lemma unitTrace1_unitE0Lp (z : ℂ) (α : ℝ) :
    unitTrace1 ⟨unitE0Lp z α, unitE0Lp_mem_h1UnitSubmodule z α⟩ = unitAlphaBeta z α := by
  rw [unitTrace1_eq_of_continuousOn_ae_eq _ (continuous_unitE0Smooth z α).continuousOn
    (coeFn_unitE0Lp_smooth z α)]
  simp [unitE0Smooth]

private lemma unitWeakDeriv_unitE0Lp (z : ℂ) (α : ℝ) :
    unitWeakDeriv ⟨unitE0Lp z α, unitE0Lp_mem_h1UnitSubmodule z α⟩ = (-I * z) • unitE0Lp z α := by
  have hmem_d : MemLp (fun t : ℝ ↦ (-I * z) * unitE0Smooth z α t) 2 unitMeasure :=
    unitMemLp_of_continuousOn (continuous_const.mul (continuous_unitE0Smooth z α)).continuousOn
  have hw := unitWeakDeriv_of_hasDerivAt_off_countable (continuous_unitE0Smooth z α).continuousOn
    countable_empty (fun t _ ↦ hasDerivAt_unitE0Smooth z α t) hmem_d
  have hcast : (⟨unitE0Lp z α, unitE0Lp_mem_h1UnitSubmodule z α⟩ : h1UnitSubmodule) =
      ⟨(memLp_unitE0Smooth z α).toLp (unitE0Smooth z α),
        isInH1Unit_of_hasDerivAt_off_countable (continuous_unitE0Smooth z α).continuousOn
          countable_empty (fun t _ ↦ hasDerivAt_unitE0Smooth z α t) hmem_d⟩ :=
    Subtype.ext rfl
  rw [hcast, hw]
  refine Lp.ext ?_
  filter_upwards [hmem_d.coeFn_toLp, Lp.coeFn_smul (-I * z) (unitE0Lp z α),
    coeFn_unitE0Lp_smooth z α] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

private lemma inner_unitE0Lp_star_eq_integral {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (h : L2Unit) :
    ⟪unitE0Lp (star z) α, h⟫_ℂ =
      Complex.exp (I * α) * unitAlphaBeta z α *
        ∫ y in (0 : ℝ)..1, Complex.exp (I * z * y) * (h : ℝ → ℂ) y := by
  rw [← unitIntegral_mul_star_eq_inner]
  have hae : (fun y : ℝ ↦ (h : ℝ → ℂ) y * star ((unitE0Lp (star z) α : ℝ → ℂ) y)) =ᵐ[unitMeasure]
      fun y ↦ Complex.exp (I * α) * unitAlphaBeta z α *
        (Complex.exp (I * z * y) * (h : ℝ → ℂ) y) := by
    filter_upwards [coeFn_unitE0Lp_smooth (star z) α] with y hy
    rw [hy]; dsimp only [unitE0Smooth]
    have harg : star (-I * star z * ((y : ℂ) - 1)) = I * z * ((y : ℂ) - 1) := by
      simp [Complex.conj_I]
    have hexp : Complex.exp (I * z * ((y : ℂ) - 1)) * Complex.exp (I * z) =
        Complex.exp (I * z * y) := by rw [← Complex.exp_add]; congr 1; ring
    rw [star_mul, star_beta_star_eq_mul hz α, star_cexp, harg]
    linear_combination Complex.exp (I * α) * unitAlphaBeta z α * (h : ℝ → ℂ) y * hexp
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae hae, MeasureTheory.integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

private lemma unitTrace0_alphaRes {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (h : L2Unit)
    (hm : unitAlphaResolventCLM z α h ∈ h1UnitSubmodule) :
    unitTrace0 ⟨unitAlphaResolventCLM z α h, hm⟩ =
      Complex.exp (-I * α) * ⟪unitE0Lp (star z) α, h⟫_ℂ := by
  obtain ⟨ψ, hψ_eq, ht0, _, _⟩ := unitAlphaResolvent_trace_deriv z α h
  rw [show (⟨unitAlphaResolventCLM z α h, hm⟩ : h1UnitSubmodule) = ψ from Subtype.ext hψ_eq.symm,
    ht0, inner_unitE0Lp_star_eq_integral hz α h]
  linear_combination -(unitAlphaBeta z α *
    (∫ y in (0 : ℝ)..1, Complex.exp (I * z * y) * (h : ℝ → ℂ) y)) * exp_mul_exp_neg I α

private lemma unitTrace1_alphaRes {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (h : L2Unit)
    (hm : unitAlphaResolventCLM z α h ∈ h1UnitSubmodule) :
    unitTrace1 ⟨unitAlphaResolventCLM z α h, hm⟩ = ⟪unitE0Lp (star z) α, h⟫_ℂ := by
  obtain ⟨h1, hbc⟩ := mem_unitAlphaOp_domain_iff.1
    (unitAlphaResolventCLM_mem_domain (forall_ne_eigval hz α) h)
  rw [show (⟨unitAlphaResolventCLM z α h, hm⟩ : h1UnitSubmodule) = ⟨_, h1⟩ from rfl, hbc,
    unitTrace0_alphaRes hz α h h1]
  linear_combination ⟪unitE0Lp (star z) α, h⟫_ℂ * exp_mul_exp_neg I α

private lemma tendsto_beta_I_mul (α : ℝ) :
    Tendsto (fun y : ℝ ↦ unitAlphaBeta (I * y) α) atTop (𝓝 I) := by
  have h1 : Tendsto (fun y : ℝ ↦ Complex.exp (I * α) / Complex.exp (y : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrew : (fun y : ℝ ↦ ‖Complex.exp (I * α) / Complex.exp (y : ℂ)‖) =
        fun y : ℝ ↦ 1 / Real.exp y := by
      ext y; rw [norm_div, Complex.norm_exp, show (I * (α : ℂ)).re = 0 by simp, Real.exp_zero,
        Complex.norm_exp_ofReal]
    rw [hrew]; exact tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop
  have h2 : Tendsto (fun y : ℝ ↦ I / (1 - Complex.exp (I * α) / Complex.exp (y : ℂ))) atTop
      (𝓝 (I / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub h1) (by norm_num)
  rw [sub_zero, div_one] at h2
  refine h2.congr' (Filter.eventually_atTop.2 ⟨1, fun y _ ↦ ?_⟩)
  dsimp only
  rw [unitAlphaBeta_def, show -I * (I * (y : ℂ)) = (y : ℂ) by
    linear_combination -(y : ℂ) * Complex.I_mul_I]
  field_simp [Complex.exp_ne_zero (y : ℂ)]

private lemma tendsto_exp_beta_I_mul (α : ℝ) :
    Tendsto (fun y : ℝ ↦ Complex.exp (I * (I * (y : ℂ))) * unitAlphaBeta (I * y) α)
      atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun y : ℝ ↦ Complex.exp (I * (I * (y : ℂ)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrew : (fun y : ℝ ↦ ‖Complex.exp (I * (I * (y : ℂ)))‖) = fun y : ℝ ↦ Real.exp (-y) := by
      ext y; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
    rw [hrew]; exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simpa only [zero_mul] using hexp0.mul (tendsto_beta_I_mul α)

private lemma norm_sq_unitE0Lp_eq (z : ℂ) (α : ℝ) :
    ‖unitE0Lp z α‖ ^ 2 = ∫ x in (0 : ℝ)..1, ‖unitE0Smooth z α x‖ ^ 2 := by
  have hin : ((‖unitE0Lp z α‖ ^ 2 : ℝ) : ℂ) = ⟪unitE0Lp z α, unitE0Lp z α⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]; push_cast; rfl
  have hc : (∫ x in (0 : ℝ)..1, (((‖unitE0Smooth z α x‖ ^ 2 : ℝ) : ℂ))) =
      ((‖unitE0Lp z α‖ ^ 2 : ℝ) : ℂ) := by
    rw [hin, ← unitIntegral_mul_star_eq_inner, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitE0Lp_smooth z α] with x hx
    rw [hx, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  exact (Complex.ofReal_injective (by simpa only [intervalIntegral.integral_ofReal] using hc)).symm

private lemma tendsto_unitE0Lp_I_mul (α : ℝ) :
    Tendsto (fun y : ℝ ↦ unitE0Lp (I * y) α) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hle : ∀ᶠ y : ℝ in atTop,
      ‖unitE0Lp (I * y) α‖ ≤ ‖unitAlphaBeta (I * y) α‖ / Real.sqrt (2 * y) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    have h2y : 0 < 2 * y := by linarith
    have hint : ∫ x in (0 : ℝ)..1, Real.exp (2 * y * (x - 1)) =
        (1 - Real.exp (-(2 * y))) / (2 * y) := by
      have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ Real.exp (2 * y * (t - 1)) / (2 * y))
            (Real.exp (2 * y * (x - 1))) x :=
        fun x _ ↦ ((((hasDerivAt_id' x).sub_const 1).const_mul (2 * y)).exp.div_const
          (2 * y)).congr_deriv (by field_simp [h2y.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (2 * y * (t - 1))).intervalIntegrable 0 1)]
      simp only [sub_self, mul_zero, Real.exp_zero, zero_sub, mul_neg, mul_one, ← sub_div]
    have hsq : ‖unitE0Lp (I * y) α‖ ^ 2 ≤ ‖unitAlphaBeta (I * y) α‖ ^ 2 / (2 * y) := by
      rw [norm_sq_unitE0Lp_eq]
      have hval (x : ℝ) : ‖unitE0Smooth (I * y) α x‖ ^ 2 =
          ‖unitAlphaBeta (I * y) α‖ ^ 2 * Real.exp (2 * y * (x - 1)) := by
        dsimp only [unitE0Smooth]
        rw [norm_mul, mul_pow, Complex.norm_exp,
          show (-I * (I * (y : ℂ)) * ((x : ℂ) - 1)).re = y * (x - 1) by simp [Complex.mul_re],
          ← Real.exp_nat_mul]
        push_cast; rw [mul_comm (‖unitAlphaBeta (I * y) α‖ ^ 2)]; congr 2; ring
      simp_rw [hval, intervalIntegral.integral_const_mul, hint]
      have hdiv : (1 - Real.exp (-(2 * y))) / (2 * y) ≤ 1 / (2 * y) :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(2 * y))]) h2y.le
      calc ‖unitAlphaBeta (I * y) α‖ ^ 2 * ((1 - Real.exp (-(2 * y))) / (2 * y))
          ≤ ‖unitAlphaBeta (I * y) α‖ ^ 2 * (1 / (2 * y)) :=
            mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
        _ = ‖unitAlphaBeta (I * y) α‖ ^ 2 / (2 * y) := by ring
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at hs
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle ?_
  exact (tendsto_beta_I_mul α).norm.div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop two_pos))

private lemma tendsto_unitE0Lp_star_I_mul (α : ℝ) :
    Tendsto (fun y : ℝ ↦ unitE0Lp (star (I * y)) α) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hle : ∀ᶠ y : ℝ in atTop,
      ‖unitE0Lp (star (I * y)) α‖ ≤ (1 / (1 - Real.exp (-y))) / Real.sqrt (2 * y) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    have h2y : 0 < 2 * y := by linarith
    have h1e : 0 < 1 - Real.exp (-y) := by
      linarith [Real.exp_lt_one_iff.2 (show -y < 0 by linarith)]
    have hint : ∫ x in (0 : ℝ)..1, Real.exp (-(2 * y) * x) =
        (1 - Real.exp (-(2 * y))) / (2 * y) := by
      have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ -Real.exp (-(2 * y) * t) / (2 * y))
            (Real.exp (-(2 * y) * x)) x :=
        fun x _ ↦ ((((hasDerivAt_id' x).const_mul (-(2 * y))).exp).neg.div_const
          (2 * y)).congr_deriv (by field_simp [h2y.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(2 * y) * t)).intervalIntegrable 0 1)]
      simp only [mul_one, mul_zero, Real.exp_zero]; ring
    have hbn : ‖unitAlphaBeta (star (I * y)) α‖ * Real.exp y ≤ 1 / (1 - Real.exp (-y)) := by
      have h1 : ‖unitAlphaBeta (star (I * y)) α‖ ≤ Real.exp (-y) / (1 - Real.exp (-y)) := by
        rw [unitAlphaBeta_def, norm_div, norm_mul, Complex.norm_I, one_mul,
          show -I * star (I * (y : ℂ)) = ((-y : ℝ) : ℂ) by
            simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
            push_cast; linear_combination (y : ℂ) * Complex.I_mul_I,
          Complex.norm_exp_ofReal]
        refine div_le_div_of_nonneg_left (Real.exp_pos _).le h1e ?_
        have htri := norm_sub_norm_le (Complex.exp (I * (α : ℂ))) (Complex.exp ((-y : ℝ) : ℂ))
        rwa [norm_sub_rev, Complex.norm_exp, show (I * (α : ℂ)).re = 0 by simp, Real.exp_zero,
          Complex.norm_exp_ofReal] at htri
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
      rwa [div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    have hsq : ‖unitE0Lp (star (I * y)) α‖ ^ 2 ≤ (1 / (1 - Real.exp (-y))) ^ 2 / (2 * y) := by
      rw [norm_sq_unitE0Lp_eq]
      have hval (x : ℝ) : ‖unitE0Smooth (star (I * y)) α x‖ ^ 2 =
          (‖unitAlphaBeta (star (I * y)) α‖ * Real.exp y) ^ 2 * Real.exp (-(2 * y) * x) := by
        dsimp only [unitE0Smooth]
        rw [norm_mul, mul_pow, mul_pow, Complex.norm_exp,
          show (-I * star (I * (y : ℂ)) * ((x : ℂ) - 1)).re = -y * (x - 1) by
            simp [Complex.mul_re],
          ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_comm (Real.exp _)]
        push_cast; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simp_rw [hval, intervalIntegral.integral_const_mul, hint]
      have hdiv : (1 - Real.exp (-(2 * y))) / (2 * y) ≤ 1 / (2 * y) :=
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(2 * y))]) h2y.le
      have hnn : 0 ≤ (1 - Real.exp (-(2 * y))) / (2 * y) :=
        div_nonneg (by linarith [Real.exp_lt_one_iff.2 (show -(2 * y) < 0 by linarith)]) h2y.le
      calc (‖unitAlphaBeta (star (I * y)) α‖ * Real.exp y) ^ 2 *
            ((1 - Real.exp (-(2 * y))) / (2 * y))
          ≤ (1 / (1 - Real.exp (-y))) ^ 2 * (1 / (2 * y)) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hbn 2) hdiv hnn (sq_nonneg _)
        _ = (1 / (1 - Real.exp (-y))) ^ 2 / (2 * y) := by ring
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / _)] at hs
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle ?_
  exact (tendsto_const_nhds.div (tendsto_const_nhds.sub
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)) (by norm_num)).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop two_pos))

private lemma tendsto_alphaRes_I_mul (α : ℝ) (v : L2Unit) :
    Tendsto (fun y : ℝ ↦ unitAlphaResolventCLM (I * y) α v) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun y : ℝ ↦ ‖v‖ / y) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.2 ⟨1, fun y hy ↦ ?_⟩) (tendsto_const_nhds.div_atTop tendsto_id)
  have hy0 : (0 : ℝ) < y := by linarith
  have him : (I * (y : ℂ)).im ≠ 0 := by simp [hy0.ne']
  have hz_res := (isSelfAdjoint_unitAlphaOp α).mem_resolventSet_of_im_ne_zero him
  rw [← subInv_unitAlphaOp_eq (forall_ne_eigval him α)]
  have hle : ‖(unitAlphaOp α).subInv (I * y)‖ ≤ y⁻¹ := by
    rw [LinearPMap.norm_subInv hz_res]
    simpa [abs_of_pos hy0] using (isSelfAdjoint_unitAlphaOp α).norm_resolvent_le (z := I * y) him
  calc ‖(unitAlphaOp α).subInv (I * y) v‖ ≤ ‖(unitAlphaOp α).subInv (I * y)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
    _ ≤ y⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = ‖v‖ / y := by ring

/-- **Theorem `thm5.3` (asymptotic limit)**: `γ(i y) → -4` as `y → +∞`. -/
theorem tendsto_unitGammaDet_I_mul_atTop (v₁ v₂ : L2Unit) (α : ℝ) :
    Tendsto (fun y : ℝ ↦ unitGammaDet (I * y) v₁ v₂ α) atTop (𝓝 (-4)) := by
  have hb := tendsto_beta_I_mul α
  have heb := tendsto_exp_beta_I_mul α
  have hi0v (v : L2Unit) : Tendsto (fun y : ℝ ↦ ⟪v, unitE0Lp (I * y) α⟫_ℂ) atTop (𝓝 0) := by
    simpa only [inner_zero_right] using
      (tendsto_const_nhds.inner (tendsto_unitE0Lp_I_mul α) : Tendsto _ atTop (𝓝 ⟪v, 0⟫_ℂ))
  have hiv0 (v : L2Unit) :
      Tendsto (fun y : ℝ ↦ ⟪unitE0Lp (star (I * y)) α, v⟫_ℂ) atTop (𝓝 0) := by
    simpa only [inner_zero_left] using
      ((tendsto_unitE0Lp_star_I_mul α).inner tendsto_const_nhds : Tendsto _ atTop (𝓝 ⟪0, v⟫_ℂ))
  have hi1v (v : L2Unit) : Tendsto (fun y : ℝ ↦ ⟪v, unitE1Lp (I * y) v₁ α⟫_ℂ) atTop (𝓝 0) := by
    simpa only [inner_zero_right, unitE1Lp_def] using
      (tendsto_const_nhds.inner (tendsto_alphaRes_I_mul α v₁) : Tendsto _ atTop (𝓝 ⟪v, 0⟫_ℂ))
  have hi2v (v : L2Unit) : Tendsto (fun y : ℝ ↦ ⟪v, unitE2Lp (I * y) v₂ α⟫_ℂ) atTop (𝓝 0) := by
    simpa only [inner_zero_right, unitE2Lp_def] using
      (tendsto_const_nhds.inner (tendsto_alphaRes_I_mul α v₂) : Tendsto _ atTop (𝓝 ⟪v, 0⟫_ℂ))
  have hg00 : Tendsto (fun y : ℝ ↦ unitGammaMatrix (I * y) v₁ v₂ α 0 0) atTop (𝓝 (2 * I)) := by
    have h := tendsto_const_nhds (x := (-2 * I : ℂ)).mul
      ((((tendsto_const_nhds (x := (1 : ℂ)).add (tendsto_const_nhds (x := (2 * I : ℂ)).mul hb)).sub
        (hi0v v₂)).add (hiv0 v₂)).add (tendsto_const_nhds (x := (I / 2 : ℂ)).mul (hi2v v₂)))
    rw [show (-2 * I : ℂ) * (1 + 2 * I * I - 0 + 0 + I / 2 * 0) = 2 * I by
      linear_combination -4 * I * Complex.I_mul_I] at h
    exact h.congr fun y ↦ by rw [unitGammaMatrix_def]; rfl
  have hg01 : Tendsto (fun y : ℝ ↦ unitGammaMatrix (I * y) v₁ v₂ α 0 1) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := (-2 * I : ℂ)).mul
      ((((tendsto_const_nhds (x := (2 * I : ℂ)).mul heb).add (hi0v v₁)).add
        (tendsto_const_nhds (x := Complex.exp (-I * α)).mul (hiv0 v₂))).sub
        (tendsto_const_nhds (x := (I / 2 : ℂ)).mul (hi2v v₁)))
    rw [show (-2 * I : ℂ) * (2 * I * 0 + 0 + Complex.exp (-I * α) * 0 - I / 2 * 0) = 0 by ring]
      at h
    exact h.congr fun y ↦ by
      rw [unitGammaMatrix_def]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
  have hg10 : Tendsto (fun y : ℝ ↦ unitGammaMatrix (I * y) v₁ v₂ α 1 0) atTop
      (𝓝 (4 * I * Complex.exp (I * α))) := by
    have h := tendsto_const_nhds (x := (2 * I : ℂ)).mul
      ((((tendsto_const_nhds (x := (-2 * I * Complex.exp (I * α))).mul hb).add
        (tendsto_const_nhds (x := Complex.exp (I * α)).mul (hi0v v₂))).add (hiv0 v₁)).add
        (tendsto_const_nhds (x := (I / 2 : ℂ)).mul (hi1v v₂)))
    rw [show (2 * I : ℂ) * (-2 * I * Complex.exp (I * α) * I + Complex.exp (I * α) * 0 + 0 +
        I / 2 * 0) = 4 * I * Complex.exp (I * α) by
      linear_combination -4 * I * Complex.exp (I * α) * Complex.I_mul_I] at h
    exact h.congr fun y ↦ by rw [unitGammaMatrix_def]; rfl
  have hg11 : Tendsto (fun y : ℝ ↦ unitGammaMatrix (I * y) v₁ v₂ α 1 1) atTop (𝓝 (2 * I)) := by
    have h := tendsto_const_nhds (x := (2 * I : ℂ)).mul
      ((((tendsto_const_nhds (x := (1 : ℂ)).sub
          (tendsto_const_nhds (x := (2 * I * Complex.exp (I * α))).mul heb)).sub
        (tendsto_const_nhds (x := Complex.exp (I * α)).mul (hi0v v₁))).add
        (tendsto_const_nhds (x := Complex.exp (-I * α)).mul (hiv0 v₁))).sub
        (tendsto_const_nhds (x := (I / 2 : ℂ)).mul (hi1v v₁)))
    rw [show (2 * I : ℂ) * (1 - 2 * I * Complex.exp (I * α) * 0 - Complex.exp (I * α) * 0 +
        Complex.exp (-I * α) * 0 - I / 2 * 0) = 2 * I by ring] at h
    exact h.congr fun y ↦ by
      rw [unitGammaMatrix_def]
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hdet := (hg00.mul hg11).sub (hg01.mul hg10)
  rw [show (2 * I : ℂ) * (2 * I) - 0 * (4 * I * Complex.exp (I * α)) = -4 by
    linear_combination 4 * Complex.I_mul_I] at hdet
  exact hdet.congr fun y ↦ by rw [unitGammaDet_def, Matrix.det_fin_two]

private lemma unitAnsatz_eq_alphaRes (z : ℂ) (v₁ v₂ h : L2Unit) (α : ℝ) (c : Fin 2 → ℂ) :
    unitAlphaResolventCLM z α h - c 0 • unitCalELp 0 z v₁ v₂ α - c 1 • unitCalELp 1 z v₁ v₂ α =
      unitAlphaResolventCLM z α (h - c 0 • v₁ - c 1 • v₂) +
        (2 * I * (Complex.exp (I * α) * c 0 - c 1)) • unitE0Lp z α := by
  rw [unitCalELp_zero, unitCalELp_one, unitE1Lp_def, unitE2Lp_def, map_sub, map_sub, map_smul,
    map_smul]
  module

private lemma unitAnsatz_mem_h1 {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ h : L2Unit)
    (α : ℝ) (c : Fin 2 → ℂ) :
    unitAlphaResolventCLM z α h - c 0 • unitCalELp 0 z v₁ v₂ α -
      c 1 • unitCalELp 1 z v₁ v₂ α ∈ h1UnitSubmodule := by
  rw [unitAnsatz_eq_alphaRes]
  exact h1UnitSubmodule.add_mem
    ((mem_unitAlphaOp_domain_iff.1 (unitAlphaResolventCLM_mem_domain
      (forall_ne_eigval hz α) _)).1)
    (h1UnitSubmodule.smul_mem _ (unitE0Lp_mem_h1UnitSubmodule z α))

private lemma unitAnsatz_solves_of_sys {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ h : L2Unit) (α : ℝ)
    (c : Fin 2 → ℂ) (hsys : unitSysMatrix z v₁ v₂ α *ᵥ c =
      ![⟪unitCalELp 0 (star z) v₁ v₂ α, h⟫_ℂ, ⟪unitCalELp 1 (star z) v₁ v₂ α, h⟫_ℂ]) :
    let ψ := unitAlphaResolventCLM z α h - c 0 • unitCalELp 0 z v₁ v₂ α -
      c 1 • unitCalELp 1 z v₁ v₂ α
    let ψH : h1UnitSubmodule := ⟨ψ, unitAnsatz_mem_h1 hz v₁ v₂ h α c⟩
    unitPsi1 v₁ ψH = c 0 ∧
      unitPsi2 v₂ ψH = c 1 ∧
      ∃ hdom : ψ ∈ (unitNonlocalOp v₁ v₂ α).domain,
        unitNonlocalOp v₁ v₂ α ⟨ψ, hdom⟩ - z • ψ = h := by
  intro ψ ψH
  let w : L2Unit := h - c 0 • v₁ - c 1 • v₂
  let μ : ℂ := 2 * I * (Complex.exp (I * α) * c 0 - c 1)
  have hψ_rw : ψ = unitAlphaResolventCLM z α w + μ • unitE0Lp z α :=
    unitAnsatz_eq_alphaRes z v₁ v₂ h α c
  have hw_h1 : unitAlphaResolventCLM z α w ∈ h1UnitSubmodule :=
    (mem_unitAlphaOp_domain_iff.1 (unitAlphaResolventCLM_mem_domain (forall_ne_eigval hz α) w)).1
  have hψH_eq : ψH = ⟨unitAlphaResolventCLM z α w, hw_h1⟩ +
      μ • ⟨unitE0Lp z α, unitE0Lp_mem_h1UnitSubmodule z α⟩ := Subtype.ext hψ_rw
  have htr0 : unitTrace0 ψH = Complex.exp (-I * α) * ⟪unitE0Lp (star z) α, w⟫_ℂ +
      μ * (Complex.exp (I * z) * unitAlphaBeta z α) := by
    rw [hψH_eq, map_add, map_smul, smul_eq_mul, unitTrace0_alphaRes hz α w hw_h1,
      unitTrace0_unitE0Lp]
  have htr1 : unitTrace1 ψH = ⟪unitE0Lp (star z) α, w⟫_ℂ + μ * unitAlphaBeta z α := by
    rw [hψH_eq, map_add, map_smul, smul_eq_mul, unitTrace1_alphaRes hz α w hw_h1,
      unitTrace1_unitE0Lp]
  have hin_w : ⟪unitE0Lp (star z) α, w⟫_ℂ = ⟪unitE0Lp (star z) α, h⟫_ℂ -
      c 0 * ⟪unitE0Lp (star z) α, v₁⟫_ℂ - c 1 * ⟪unitE0Lp (star z) α, v₂⟫_ℂ := by
    dsimp only [w]; rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right]
  have hin_ψ (u : L2Unit) : ⟪u, ψ⟫_ℂ = ⟪unitAlphaResolventCLM (star z) α u, h⟫_ℂ -
      c 0 * ⟪u, unitAlphaResolventCLM z α v₁⟫_ℂ - c 1 * ⟪u, unitAlphaResolventCLM z α v₂⟫_ℂ +
      μ * ⟪u, unitE0Lp z α⟫_ℂ := by
    rw [hψ_rw, inner_add_right, inner_smul_right]; dsimp only [w]
    rw [map_sub, map_sub, map_smul, map_smul, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_alphaRes_star hz α u h]
  have hin_cal0 : ⟪unitCalELp 0 (star z) v₁ v₂ α, h⟫_ℂ =
      ⟪unitAlphaResolventCLM (star z) α v₁, h⟫_ℂ +
        2 * I * Complex.exp (-I * α) * ⟪unitE0Lp (star z) α, h⟫_ℂ := by
    rw [unitCalELp_zero, unitE1Lp_def, inner_sub_left, inner_smul_left, ← Complex.star_def,
      star_mul, star_mul, show star I = -I from Complex.conj_I, star_ofNat, star_cexp_I_mul]; ring
  have hin_cal1 : ⟪unitCalELp 1 (star z) v₁ v₂ α, h⟫_ℂ =
      ⟪unitAlphaResolventCLM (star z) α v₂, h⟫_ℂ - 2 * I * ⟪unitE0Lp (star z) α, h⟫_ℂ := by
    rw [unitCalELp_one, unitE2Lp_def, inner_add_left, inner_smul_left, ← Complex.star_def,
      star_mul, show star I = -I from Complex.conj_I, star_ofNat]; ring
  have hid0 : (2 * I) * (c 0 - unitPsi1 v₁ ψH) = 0 := by
    have hs0 := congrFun hsys 0
    rw [unitPsi1_def, show (ψH : L2Unit) = ψ from rfl, htr0, hin_w, hin_ψ v₁]
    rw [unitSysMatrix_eq, unitGammaMatrix_def] at hs0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, unitE1Lp_def, unitE2Lp_def, hin_cal0] at hs0
    dsimp only [μ]
    linear_combination hs0 +
      (2 * I * (Complex.exp (I * α) * c 0 - c 1) * ⟪v₁, unitE0Lp z α⟫_ℂ +
        ⟪unitAlphaResolventCLM (star z) α v₁, h⟫_ℂ) * Complex.I_mul_I
  have hid1 : (-2 * I) * (c 1 - unitPsi2 v₂ ψH) = 0 := by
    have hs1 := congrFun hsys 1
    rw [unitPsi2_def, show (ψH : L2Unit) = ψ from rfl, htr1, hin_w, hin_ψ v₂]
    rw [unitSysMatrix_eq, unitGammaMatrix_def] at hs1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, unitE1Lp_def, unitE2Lp_def, hin_cal1] at hs1
    dsimp only [μ]
    linear_combination hs1 +
      (2 * I * (Complex.exp (I * α) * c 0 - c 1) * ⟪v₂, unitE0Lp z α⟫_ℂ +
        ⟪unitAlphaResolventCLM (star z) α v₂, h⟫_ℂ) * Complex.I_mul_I
  have hc0 : unitPsi1 v₁ ψH = c 0 :=
    (sub_eq_zero.1 ((mul_eq_zero.1 hid0).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))).symm
  have hc1 : unitPsi2 v₂ ψH = c 1 :=
    (sub_eq_zero.1 ((mul_eq_zero.1 hid1).resolve_left (mul_ne_zero (by norm_num) I_ne_zero))).symm
  have hjump : unitTrace1 ψH - Complex.exp (I * α) * unitTrace0 ψH =
      2 * (c 1 - Complex.exp (I * α) * c 0) := by
    rw [htr1, htr0]; dsimp only [μ]
    linear_combination -⟪unitE0Lp (star z) α, w⟫_ℂ * exp_mul_exp_neg I α +
      2 * I * (Complex.exp (I * α) * c 0 - c 1) * beta_mul_one_sub hz α +
      2 * (Complex.exp (I * α) * c 0 - c 1) * Complex.I_mul_I
  have hdom : ψ ∈ (unitNonlocalOp v₁ v₂ α).domain :=
    mem_unitNonlocalOp_domain_iff.2 ⟨ψH.2,
      (unitNonlocal_boundary_iff_unitPsi v₁ v₂ α ψH).2 (by rw [hc0, hc1]; exact hjump)⟩
  refine ⟨hc0, hc1, hdom, ?_⟩
  have hu0 := unitAlphaOp_sub_smul_unitAlphaResolventCLM (forall_ne_eigval hz α) w
  rw [unitAlphaOp_apply _ hw_h1] at hu0
  have he0 : I • unitWeakDeriv ⟨unitE0Lp z α, unitE0Lp_mem_h1UnitSubmodule z α⟩ -
      z • unitE0Lp z α = 0 := by
    rw [unitWeakDeriv_unitE0Lp, smul_smul,
      show I * (-I * z) = z by linear_combination -z * Complex.I_mul_I, sub_self]
  have hderiv : I • unitWeakDeriv ψH - z • ψ = w := by
    rw [hψH_eq, hψ_rw, map_add, map_smul, smul_add, smul_add, smul_comm I μ, smul_comm z μ]
    linear_combination (norm := module) hu0 + μ • he0
  rw [unitNonlocalOp_apply ⟨ψ, hdom⟩ ψH.2, unitMaxOp_eq_unitPsi,
    show (⟨(⟨ψ, hdom⟩ : (unitNonlocalOp v₁ v₂ α).domain).1, ψH.2⟩ : h1UnitSubmodule) = ψH from rfl,
    hc0, hc1]
  linear_combination (norm := module) hderiv

/-- Bounded resolvent operator `R_z(v₁, v₂, α)` (`(eq5a)`), constructed as an explicit
rank-at-most-two perturbation of `unitAlphaResolventCLM z α`. -/
def unitNonlocalResolventCLM (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) : L2Unit →L[ℂ] L2Unit :=
  unitAlphaResolventCLM z α - (unitGammaDet z v₁ v₂ α)⁻¹ •
    ∑ j : Fin 2, ∑ k : Fin 2,
      unitGammaMatrix z v₁ v₂ α j k •
        (innerSL ℂ (unitCalELp k (star z) v₁ v₂ α)).smulRight (unitCalELp j z v₁ v₂ α)

/-- Definitional unfolding of `unitNonlocalResolventCLM`. -/
theorem unitNonlocalResolventCLM_def (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    unitNonlocalResolventCLM z v₁ v₂ α =
      unitAlphaResolventCLM z α - (unitGammaDet z v₁ v₂ α)⁻¹ •
        ∑ j : Fin 2, ∑ k : Fin 2,
          unitGammaMatrix z v₁ v₂ α j k •
            (innerSL ℂ (unitCalELp k (star z) v₁ v₂ α)).smulRight
              (unitCalELp j z v₁ v₂ α) := by rfl

private lemma unitNonlocalResolventCLM_solves {z : ℂ} (hz : z.im ≠ 0)
    (v₁ v₂ : L2Unit) (α : ℝ) (hdet : unitGammaDet z v₁ v₂ α ≠ 0) (h : L2Unit) :
    ∃ hdom : unitNonlocalResolventCLM z v₁ v₂ α h ∈ (unitNonlocalOp v₁ v₂ α).domain,
      unitNonlocalOp v₁ v₂ α ⟨unitNonlocalResolventCLM z v₁ v₂ α h, hdom⟩ -
        z • unitNonlocalResolventCLM z v₁ v₂ α h = h := by
  let b : Fin 2 → ℂ :=
    ![⟪unitCalELp 0 (star z) v₁ v₂ α, h⟫_ℂ, ⟪unitCalELp 1 (star z) v₁ v₂ α, h⟫_ℂ]
  let c : Fin 2 → ℂ := (unitGammaDet z v₁ v₂ α)⁻¹ • (unitGammaMatrix z v₁ v₂ α *ᵥ b)
  have hsys : unitSysMatrix z v₁ v₂ α *ᵥ c = b := by
    dsimp only [c]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, unitSysMatrix, Matrix.adjugate_mul,
      ← unitGammaDet_def, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      inv_mul_cancel₀ hdet, one_smul]
  obtain ⟨_, _, hdom, heq⟩ := unitAnsatz_solves_of_sys hz v₁ v₂ h α c hsys
  have hrw : unitNonlocalResolventCLM z v₁ v₂ α h =
      unitAlphaResolventCLM z α h - c 0 • unitCalELp 0 z v₁ v₂ α -
        c 1 • unitCalELp 1 z v₁ v₂ α := by
    rw [unitNonlocalResolventCLM_def]
    simp only [Fin.sum_univ_two, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    simp only [c, b, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    module
  refine ⟨hrw.symm ▸ hdom, ?_⟩
  rw [show (⟨unitNonlocalResolventCLM z v₁ v₂ α h, hrw.symm ▸ hdom⟩ :
    (unitNonlocalOp v₁ v₂ α).domain) = ⟨_, hdom⟩ from Subtype.ext hrw, hrw]
  exact heq

/-- **Theorem `thm5.3` (self-adjointness)**: for all `v₁, v₂ ∈ L²((0, 1); ℂ)` and `α ∈ ℝ`,
the finite-interval nonlocal momentum operator `unitNonlocalOp v₁ v₂ α` is self-adjoint. -/
theorem isSelfAdjoint_unitNonlocalOp (v₁ v₂ : L2Unit) (α : ℝ) :
    IsSelfAdjoint (unitNonlocalOp v₁ v₂ α) := by
  have hev : ∀ᶠ y : ℝ in atTop, unitGammaDet (I * y) v₁ v₂ α ≠ 0 :=
    (tendsto_unitGammaDet_I_mul_atTop v₁ v₂ α).eventually_ne (by norm_num)
  obtain ⟨y, hdet_pos, hy1⟩ := (hev.and (Filter.eventually_ge_atTop (1 : ℝ))).exists
  let z₀ : ℂ := I * y
  have hz₀ : z₀.im ≠ 0 := by
    have him : z₀.im = y := by simp [z₀]
    linarith
  have hdet_neg : unitGammaDet (star z₀) v₁ v₂ α ≠ 0 := fun h0 ↦ by
    have hs := star_unitGammaDet_star hz₀ v₁ v₂ α
    rw [h0, star_zero] at hs; exact hdet_pos hs.symm
  refine isSelfAdjoint_of_surjective_sub_smul (unitNonlocalOp v₁ v₂ α)
    (isFormalAdjoint_unitNonlocalOp v₁ v₂ α) (z := z₀) hz₀
    (fun h ↦ let ⟨hd, he⟩ := unitNonlocalResolventCLM_solves hz₀ v₁ v₂ α hdet_pos h; ⟨⟨_, hd⟩, he⟩)
    (fun h ↦ let ⟨hd, he⟩ := unitNonlocalResolventCLM_solves (by simp [hz₀]) v₁ v₂ α hdet_neg h
      ⟨⟨_, hd⟩, he⟩)

/-- Self-adjointness of the symmetrized single-potential operator `unitSingleOp v α`
(`Remark k5`). -/
theorem isSelfAdjoint_unitSingleOp (v : L2Unit) (α : ℝ) : IsSelfAdjoint (unitSingleOp v α) := by
  rw [unitSingleOp_def]; exact isSelfAdjoint_unitNonlocalOp _ _ α

/-- **Theorem `thm5.3` (non-vanishing determinant)**: `γ(z) = unitGammaDet z v₁ v₂ α ≠ 0`
for every nonreal `z` (`z.im ≠ 0`). -/
theorem unitGammaDet_ne_zero {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Unit) (α : ℝ) :
    unitGammaDet z v₁ v₂ α ≠ 0 := by
  rw [← det_unitSysMatrix]
  intro hdet0
  obtain ⟨c, hc_ne, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  have hsys0 : unitSysMatrix z v₁ v₂ α *ᵥ c =
      ![⟪unitCalELp 0 (star z) v₁ v₂ α, (0 : L2Unit)⟫_ℂ,
        ⟪unitCalELp 1 (star z) v₁ v₂ α, (0 : L2Unit)⟫_ℂ] := by
    rw [hmul0]; ext i; fin_cases i <;> simp
  obtain ⟨hc0, hc1, hdom, heq⟩ := unitAnsatz_solves_of_sys hz v₁ v₂ 0 α c hsys0
  have hz_res := (isSelfAdjoint_unitNonlocalOp v₁ v₂ α).mem_resolventSet_of_im_ne_zero hz
  have hψ0 : unitAlphaResolventCLM z α 0 - c 0 • unitCalELp 0 z v₁ v₂ α -
      c 1 • unitCalELp 1 z v₁ v₂ α = 0 := by
    have hsub := LinearPMap.subInv_apply_sub hz_res ⟨_, hdom⟩
    change (unitNonlocalOp v₁ v₂ α).subInv z (unitNonlocalOp v₁ v₂ α ⟨_, hdom⟩ - z • _) = _
      at hsub
    rw [heq, map_zero] at hsub; exact hsub.symm
  have hψH0 : (⟨_, unitAnsatz_mem_h1 hz v₁ v₂ 0 α c⟩ : h1UnitSubmodule) = 0 := Subtype.ext hψ0
  rw [hψH0, map_zero] at hc0 hc1
  exact hc_ne (funext fun i ↦ by fin_cases i <;> [exact hc0.symm; exact hc1.symm])

/-- **Theorem `thm5.3` (operator resolvent formula)**: for every nonreal `z`,
`(A(v₁, v₂, α) - z I)⁻¹ = unitNonlocalResolventCLM z v₁ v₂ α`. -/
theorem subInv_unitNonlocalOp_eq {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Unit) (α : ℝ) :
    (unitNonlocalOp v₁ v₂ α).subInv z = unitNonlocalResolventCLM z v₁ v₂ α := by
  have hz_res := (isSelfAdjoint_unitNonlocalOp v₁ v₂ α).mem_resolventSet_of_im_ne_zero hz
  have hdet := unitGammaDet_ne_zero hz v₁ v₂ α
  exact subInv_eq_of_rightInverse hz_res (unitNonlocalResolventCLM z v₁ v₂ α)
    (fun h ↦ (unitNonlocalResolventCLM_solves hz v₁ v₂ α hdet h).1)
    (fun h ↦ (unitNonlocalResolventCLM_solves hz v₁ v₂ α hdet h).2)

/-- Pointwise Green's kernel `g_z(x, y; v₁, v₂, α)` from Theorem `thm5.3` (`(eq5a)`). -/
def unitNonlocalGreen (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) (x y : ℝ) : ℂ :=
  unitAlphaGreen z α x y - (unitGammaDet z v₁ v₂ α)⁻¹ *
    ∑ j : Fin 2, ∑ k : Fin 2,
      unitCalE j z v₁ v₂ α x * unitGammaMatrix z v₁ v₂ α j k *
        star (unitCalE k (star z) v₁ v₂ α y)

/-- Definitional unfolding of `unitNonlocalGreen`. -/
theorem unitNonlocalGreen_def (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) (x y : ℝ) :
    unitNonlocalGreen z v₁ v₂ α x y =
      unitAlphaGreen z α x y - (unitGammaDet z v₁ v₂ α)⁻¹ *
        ∑ j : Fin 2, ∑ k : Fin 2,
          unitCalE j z v₁ v₂ α x * unitGammaMatrix z v₁ v₂ α j k *
            star (unitCalE k (star z) v₁ v₂ α y) := by rfl

/-- **Theorem `thm5.3` (integral resolvent formula `(eq5a)`)**: for every nonreal `z` and
`h ∈ L²((0, 1); ℂ)`, `((A(v₁, v₂, α) - z I)⁻¹ h)(x) = ∫₀¹ g_z(x, y; v₁, v₂, α) h(y) dy` a.e. -/
theorem subInv_unitNonlocalOp_apply_ae {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ h : L2Unit) (α : ℝ) :
    ((unitNonlocalOp v₁ v₂ α).subInv z h : ℝ → ℂ) =ᵐ[unitMeasure]
      fun x ↦ ∫ y in (0 : ℝ)..1, unitNonlocalGreen z v₁ v₂ α x y * (h : ℝ → ℂ) y := by
  have hfin : IsFiniteMeasure unitMeasure := ⟨by simp⟩
  rw [subInv_unitNonlocalOp_eq hz v₁ v₂ α, unitNonlocalResolventCLM_def]
  let P : L2Unit →L[ℂ] L2Unit := ∑ j : Fin 2, ∑ k : Fin 2,
    unitGammaMatrix z v₁ v₂ α j k •
      (innerSL ℂ (unitCalELp k (star z) v₁ v₂ α)).smulRight (unitCalELp j z v₁ v₂ α)
  let c0 : ℂ := unitGammaMatrix z v₁ v₂ α 0 0 * ⟪unitCalELp 0 (star z) v₁ v₂ α, h⟫_ℂ +
    unitGammaMatrix z v₁ v₂ α 0 1 * ⟪unitCalELp 1 (star z) v₁ v₂ α, h⟫_ℂ
  let c1 : ℂ := unitGammaMatrix z v₁ v₂ α 1 0 * ⟪unitCalELp 0 (star z) v₁ v₂ α, h⟫_ℂ +
    unitGammaMatrix z v₁ v₂ α 1 1 * ⟪unitCalELp 1 (star z) v₁ v₂ α, h⟫_ℂ
  have hP_eq : P h = c0 • unitCalELp 0 z v₁ v₂ α + c1 • unitCalELp 1 z v₁ v₂ α := by
    dsimp only [P, c0, c1]
    simp only [Fin.sum_univ_two, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    module
  have hae_pert : (P h : ℝ → ℂ) =ᵐ[unitMeasure] fun x ↦
      c0 * unitCalE 0 z v₁ v₂ α x + c1 * unitCalE 1 z v₁ v₂ α x := by
    rw [hP_eq]
    filter_upwards [Lp.coeFn_add (c0 • unitCalELp 0 z v₁ v₂ α) (c1 • unitCalELp 1 z v₁ v₂ α),
      Lp.coeFn_smul c0 (unitCalELp 0 z v₁ v₂ α), Lp.coeFn_smul c1 (unitCalELp 1 z v₁ v₂ α),
      coeFn_unitCalELp 0 z v₁ v₂ α, coeFn_unitCalELp 1 z v₁ v₂ α] with x ha hs0 hs1 he0 he1
    rw [ha, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      he0, he1]
  have hinner_k (k : Fin 2) :
      ∫ y in (0 : ℝ)..1, star (unitCalE k (star z) v₁ v₂ α y) * (h : ℝ → ℂ) y =
        ⟪unitCalELp k (star z) v₁ v₂ α, h⟫_ℂ := by
    rw [← unitIntegral_mul_star_eq_inner, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitCalELp k (star z) v₁ v₂ α] with y hy; rw [hy, mul_comm]
  have hint_k (k : Fin 2) : IntervalIntegrable
      (fun y : ℝ ↦ star (unitCalE k (star z) v₁ v₂ α y) * (h : ℝ → ℂ) y) volume 0 1 := by
    have hm : MemLp (unitCalE k (star z) v₁ v₂ α) 2 unitMeasure :=
      (Lp.memLp (unitCalELp k (star z) v₁ v₂ α)).ae_eq (coeFn_unitCalELp k (star z) v₁ v₂ α)
    have hms : MemLp (fun y ↦ star (unitCalE k (star z) v₁ v₂ α y)) 2 unitMeasure := by
      have haes : AEStronglyMeasurable (fun y ↦ star (unitCalE k (star z) v₁ v₂ α y))
          unitMeasure :=
        Complex.conjCLE.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable
      exact (memLp_two_iff_integrable_sq_norm haes).2 <| by
        simpa only [norm_star] using
          (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (hms.integrable_mul (Lp.memLp h))
  have hgreen_int (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : IntervalIntegrable
      (fun y : ℝ ↦ unitAlphaGreen z α x y * (h : ℝ → ℂ) y) volume 0 1 := by
    have hmem_g : MemLp (fun y : ℝ ↦ unitAlphaGreen z α x y) 2 unitMeasure := by
      have hm : Measurable (fun y : ℝ ↦ unitAlphaGreen z α x y) := by
        simp_rw [unitAlphaGreen_def]
        exact (by fun_prop : Measurable fun y : ℝ ↦
            Complex.exp (-I * z * ((x : ℂ) - y))).mul
          ((measurable_const.mul (Measurable.ite (measurableSet_Iio (a := x))
            measurable_const measurable_const)).add measurable_const)
      refine MemLp.of_bound hm.aestronglyMeasurable
        (Real.exp |z.im| * (1 + ‖unitAlphaBeta z α‖)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [unitAlphaGreen_def, norm_mul]
      have habs : |x - y| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hre : (-I * z * ((x : ℂ) - y)).re = z.im * (x - y) := by
        rw [← Complex.ofReal_sub]; simp [Complex.mul_re]
      refine mul_le_mul ?_ ((norm_add_le _ _).trans (add_le_add (by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; split_ifs <;> simp) le_rfl))
        (norm_nonneg _) (Real.exp_pos _).le
      rw [Complex.norm_exp, hre]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) habs)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (hmem_g.integrable_mul (Lp.memLp h))
  change ((unitAlphaResolventCLM z α h - (unitGammaDet z v₁ v₂ α)⁻¹ • P h : L2Unit) : ℝ → ℂ) =ᵐ[_]
    _
  filter_upwards [
    Lp.coeFn_sub (unitAlphaResolventCLM z α h) ((unitGammaDet z v₁ v₂ α)⁻¹ • P h),
    Lp.coeFn_smul (unitGammaDet z v₁ v₂ α)⁻¹ (P h),
    coeFn_unitAlphaResolventCLM z α h, hae_pert, ae_restrict_mem measurableSet_Ioo]
    with x hsub hsm hα hp hIoo
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hα, hp]
  let f0 (y : ℝ) : ℂ := star (unitCalE 0 (star z) v₁ v₂ α y) * (h : ℝ → ℂ) y
  let f1 (y : ℝ) : ℂ := star (unitCalE 1 (star z) v₁ v₂ α y) * (h : ℝ → ℂ) y
  let a0 : ℂ := (unitGammaDet z v₁ v₂ α)⁻¹ * (unitCalE 0 z v₁ v₂ α x *
    unitGammaMatrix z v₁ v₂ α 0 0 + unitCalE 1 z v₁ v₂ α x * unitGammaMatrix z v₁ v₂ α 1 0)
  let a1 : ℂ := (unitGammaDet z v₁ v₂ α)⁻¹ * (unitCalE 0 z v₁ v₂ α x *
    unitGammaMatrix z v₁ v₂ α 0 1 + unitCalE 1 z v₁ v₂ α x * unitGammaMatrix z v₁ v₂ α 1 1)
  have hpert : ∫ y in (0 : ℝ)..1, (a0 * f0 y + a1 * f1 y) =
      (unitGammaDet z v₁ v₂ α)⁻¹ *
        (c0 * unitCalE 0 z v₁ v₂ α x + c1 * unitCalE 1 z v₁ v₂ α x) := by
    rw [intervalIntegral.integral_add ((hint_k 0).const_mul a0) ((hint_k 1).const_mul a1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hinner_k 0, hinner_k 1]
    dsimp only [a0, a1, c0, c1]; ring
  rw [← hpert, ← intervalIntegral.integral_sub (hgreen_int x hIoo)
    (((hint_k 0).const_mul a0).add ((hint_k 1).const_mul a1))]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [unitNonlocalGreen_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only [a0, a1, f0, f1]; ring

/-- For every nonreal `z`, `(A(v₁, v₂, α) - z I)⁻¹` is a compact operator on `L²((0, 1); ℂ)`. -/
theorem isCompactOperator_subInv_unitNonlocalOp {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Unit)
    (α : ℝ) : IsCompactOperator ((unitNonlocalOp v₁ v₂ α).subInv z) := by
  rw [subInv_unitNonlocalOp_eq hz v₁ v₂ α, unitNonlocalResolventCLM_def]
  refine (isCompactOperator_unitAlphaResolventCLM z α).sub ?_
  let T : L2Unit →L[ℂ] L2Unit := (unitGammaDet z v₁ v₂ α)⁻¹ •
    ∑ j : Fin 2, ∑ k : Fin 2,
      unitGammaMatrix z v₁ v₂ α j k •
        (innerSL ℂ (unitCalELp k (star z) v₁ v₂ α)).smulRight (unitCalELp j z v₁ v₂ α)
  have hfin : (T : L2Unit →ₗ[ℂ] L2Unit).HasFiniteRange := by
    classical
    let F : Finset L2Unit := {unitCalELp 0 z v₁ v₂ α, unitCalELp 1 z v₁ v₂ α}
    let S : Submodule ℂ L2Unit := Submodule.span ℂ (F : Set L2Unit)
    have _ : Module.Finite ℂ S := FiniteDimensional.span_of_finite ℂ F.finite_toSet
    have hle : LinearMap.range (T : L2Unit →ₗ[ℂ] L2Unit) ≤ S := by
      rintro _ ⟨h, rfl⟩
      change T h ∈ S
      dsimp only [T]
      simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      refine S.smul_mem _ (S.sum_mem fun j _ ↦ S.sum_mem fun k _ ↦ S.smul_mem _ (S.smul_mem _ ?_))
      exact Submodule.subset_span (by fin_cases j <;> simp [F])
    have _ : Module.Finite ℂ (LinearMap.range (T : L2Unit →ₗ[ℂ] L2Unit)) :=
      Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact LinearMap.hasFiniteRange_iff_range.2
      ((Submodule.fg_iff_finiteDimensional _).2 ‹Module.Finite ℂ _›)
  exact hfin.isCompactOperator

/-- The non-discrete (essential) spectrum of `unitNonlocalOp v₁ v₂ α` is empty (purely discrete
spectrum). -/
theorem nonDiscreteSpectrum_unitNonlocalOp_eq_empty (v₁ v₂ : L2Unit) (α : ℝ) :
    (unitNonlocalOp v₁ v₂ α).nonDiscreteSpectrum = ∅ := by
  have hI : RCLike.im (I : ℂ) ≠ 0 := by simp
  have hA := isSelfAdjoint_unitNonlocalOp v₁ v₂ α
  have hA0 := isSelfAdjoint_unitAlphaOp α
  have hdiff : IsCompactOperator ((unitNonlocalOp v₁ v₂ α).subInv I - (unitAlphaOp α).subInv I) :=
    (isCompactOperator_subInv_unitNonlocalOp (by simp) v₁ v₂ α).sub
      (isCompactOperator_subInv_unitAlphaOp α I)
  rw [hA.nonDiscreteSpectrum_eq_of_isCompactOperator_subInv_sub hA0
      (hA.mem_resolventSet_of_im_ne_zero hI) (hA0.mem_resolventSet_of_im_ne_zero hI) hdiff,
    nonDiscreteSpectrum_unitAlphaOp_eq_empty α]

end SelfAdjointnessAndResolvent

/-! ### Remark `k4`: degenerate `3 × 3` expansion in `(E₀, E₁, E₂)` (`(k2)`–`(k3)`) -/

section RemarkK4

/-- The `3 × 3` coefficient matrix `C(z) = ‖c_{jk}(z)‖_{j,k=0}^2` from Remark `k4`
(`paper_DN_en_05.tex` lines 1245–1248). -/
def unitCMatrix (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let G := unitGammaMatrix z v₁ v₂ α
  !![4 * G 0 0 - 4 * Complex.exp (I * α) * G 0 1 -
        4 * Complex.exp (-I * α) * G 1 0 + 4 * G 1 1,
      -2 * I * Complex.exp (I * α) * G 0 0 + 2 * I * G 1 0,
      -2 * I * Complex.exp (I * α) * G 0 1 + 2 * I * G 1 1;
     2 * I * Complex.exp (-I * α) * G 0 0 - 2 * I * G 0 1, G 0 0, G 0 1;
     2 * I * Complex.exp (-I * α) * G 1 0 - 2 * I * G 1 1, G 1 0, G 1 1]

/-- Definitional unfolding of `unitCMatrix`. -/
theorem unitCMatrix_def (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    unitCMatrix z v₁ v₂ α =
      let G := unitGammaMatrix z v₁ v₂ α
      !![4 * G 0 0 - 4 * Complex.exp (I * α) * G 0 1 -
            4 * Complex.exp (-I * α) * G 1 0 + 4 * G 1 1,
          -2 * I * Complex.exp (I * α) * G 0 0 + 2 * I * G 1 0,
          -2 * I * Complex.exp (I * α) * G 0 1 + 2 * I * G 1 1;
         2 * I * Complex.exp (-I * α) * G 0 0 - 2 * I * G 0 1, G 0 0, G 0 1;
         2 * I * Complex.exp (-I * α) * G 1 0 - 2 * I * G 1 1, G 1 0, G 1 1] := by rfl

/-- **Remark `k4` (`(k2)`)**: expansion of `unitNonlocalGreen` as a `3 × 3` quadratic form in
`(E₀, E₁, E₂)` with coefficient matrix `unitCMatrix`. -/
theorem unitNonlocalGreen_eq_threeByThree (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) (x y : ℝ) :
    unitNonlocalGreen z v₁ v₂ α x y =
      unitAlphaGreen z α x y - (unitGammaDet z v₁ v₂ α)⁻¹ *
        ∑ j : Fin 3, ∑ k : Fin 3,
          unitEFun j z v₁ v₂ α x * unitCMatrix z v₁ v₂ α j k *
            star (unitEFun k (star z) v₁ v₂ α y) := by
  rw [unitNonlocalGreen_def]; congr 2
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, unitCalE_zero, unitCalE_one, unitEFun_zero,
    unitEFun_one, unitEFun_two, unitCMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_add,
    star_sub, star_mul, star_ofNat, show star I = -I from Complex.conj_I, star_cexp_I_mul]
  have hI1 : I * I * (Complex.exp (I * α) * Complex.exp (-I * α)) = -1 := by
    rw [Complex.I_mul_I, exp_mul_exp_neg I α]; ring
  linear_combination
    -4 * unitE0 z α x * unitGammaMatrix z v₁ v₂ α 0 0 * star (unitE0 (star z) α y) * hI1 +
    4 * unitE0 z α x * unitGammaMatrix z v₁ v₂ α 0 1 * star (unitE0 (star z) α y) *
      Complex.exp (I * α) * Complex.I_mul_I +
    4 * unitE0 z α x * unitGammaMatrix z v₁ v₂ α 1 0 * star (unitE0 (star z) α y) *
      Complex.exp (-I * α) * Complex.I_mul_I -
    4 * unitE0 z α x * unitGammaMatrix z v₁ v₂ α 1 1 * star (unitE0 (star z) α y) *
      Complex.I_mul_I

/-- **Remark `k4` (line 1251)**: the first column of `unitCMatrix` equals
`2i e^{-iα} col₁ - 2i col₂`. -/
theorem unitCMatrix_col_zero_eq (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) (j : Fin 3) :
    unitCMatrix z v₁ v₂ α j 0 =
      2 * I * Complex.exp (-I * α) * unitCMatrix z v₁ v₂ α j 1 -
        2 * I * unitCMatrix z v₁ v₂ α j 2 := by
  have hI1 : I * I * (Complex.exp (I * α) * Complex.exp (-I * α)) = -1 := by
    rw [Complex.I_mul_I, exp_mul_exp_neg I α]; ring
  have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  fin_cases j
  · simp only [unitCMatrix_def, Matrix.of_apply, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination 4 * unitGammaMatrix z v₁ v₂ α 0 0 * hI1 -
      4 * Complex.exp (I * α) * unitGammaMatrix z v₁ v₂ α 0 1 * Complex.I_mul_I -
      4 * Complex.exp (-I * α) * unitGammaMatrix z v₁ v₂ α 1 0 * Complex.I_mul_I +
      4 * unitGammaMatrix z v₁ v₂ α 1 1 * Complex.I_mul_I
  · simp only [unitCMatrix_def, Matrix.of_apply, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · simp only [unitCMatrix_def, Matrix.of_apply, h2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- **Remark `k4` (degeneracy)**: `det (unitCMatrix z v₁ v₂ α) = 0`. -/
theorem det_unitCMatrix_eq_zero (z : ℂ) (v₁ v₂ : L2Unit) (α : ℝ) :
    (unitCMatrix z v₁ v₂ α).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.1
    ⟨![1, -2 * I * Complex.exp (-I * α), 2 * I], fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
  ext j
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
  rw [unitCMatrix_col_zero_eq z v₁ v₂ α j]; ring

/-- **Remark `k4` (Hermitian symmetry)**: `C*(star z) = C(z)` for every nonreal `z`. -/
theorem conjTranspose_unitCMatrix_star {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Unit) (α : ℝ) :
    (unitCMatrix (star z) v₁ v₂ α).conjTranspose = unitCMatrix z v₁ v₂ α := by
  have hG (a b : Fin 2) :
      star (unitGammaMatrix (star z) v₁ v₂ α a b) = unitGammaMatrix z v₁ v₂ α b a := by
    simpa only [Matrix.conjTranspose_apply] using
      congrFun (congrFun (conjTranspose_unitGammaMatrix_star hz v₁ v₂ α) b) a
  have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, unitCMatrix_def, Matrix.of_apply, Fin.zero_eta,
      Fin.mk_one, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, star_add, star_sub, star_mul, star_neg, star_ofNat,
      show star I = -I from Complex.conj_I, star_cexp_I_mul, star_cexp_neg_I_mul, hG] <;>
    ring

/-- **Remark `k4` (kernel adjoint symmetry `(1257)`)**:
`star (g_{star z}(y, x; v₁, v₂, α)) = g_z(x, y; v₁, v₂, α)` for nonreal `z` and `x ≠ y`. -/
theorem star_unitNonlocalGreen_star {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Unit) (α : ℝ)
    {x y : ℝ} (hxy : x ≠ y) :
    star (unitNonlocalGreen (star z) v₁ v₂ α y x) = unitNonlocalGreen z v₁ v₂ α x y := by
  have hG (a b : Fin 2) :
      star (unitGammaMatrix (star z) v₁ v₂ α a b) = unitGammaMatrix z v₁ v₂ α b a := by
    simpa only [Matrix.conjTranspose_apply] using
      congrFun (congrFun (conjTranspose_unitGammaMatrix_star hz v₁ v₂ α) b) a
  have hden_s := exp_neg_I_mul_sub_exp_I_mul_ne_zero_of_im_ne_zero (by simp [hz] : (star z).im ≠ 0)
    α
  have hα : star (unitAlphaGreen (star z) α y x) = unitAlphaGreen z α x y := by
    simpa only [star_star] using star_unitAlphaGreen_swap hden_s hxy
  rw [unitNonlocalGreen_def, unitNonlocalGreen_def, star_sub, star_mul, star_inv₀,
    star_unitGammaDet_star hz v₁ v₂ α, hα]
  congr 1; rw [mul_comm]; congr 1
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul, star_mul, star_star, star_star, hG j k]; ring

end RemarkK4

/-! ### Remark (lines 1260–1281): single-potential resolvent kernel `g_z(x, y; v, α)` -/

section SinglePotentialResolvent

/-- First single-potential basis vector `e₁(·, z) = g_z(·, 1; α)` (line 1270). -/
def unitSingleE1Lp (z : ℂ) (α : ℝ) : L2Unit := unitE0Lp z α

/-- Definitional unfolding of `unitSingleE1Lp`. -/
theorem unitSingleE1Lp_def (z : ℂ) (α : ℝ) : unitSingleE1Lp z α = unitE0Lp z α := by rfl

/-- Second single-potential basis vector `e₂(·, z) = (A_α - z I)⁻¹ v` (line 1270). -/
def unitSingleE2Lp (z : ℂ) (v : L2Unit) (α : ℝ) : L2Unit := unitAlphaResolventCLM z α v

/-- Definitional unfolding of `unitSingleE2Lp`. -/
theorem unitSingleE2Lp_def (z : ℂ) (v : L2Unit) (α : ℝ) :
    unitSingleE2Lp z v α = unitAlphaResolventCLM z α v := by rfl

/-- Pointwise single-potential basis `(e₁(x, z), e₂(x, z))` (`paper_DN_en_05.tex` line 1270). -/
def unitSingleE : Fin 2 → ℂ → L2Unit → ℝ → ℝ → ℂ
  | 0, z, _, α => unitE0 z α
  | 1, z, v, α => unitE1 z v α

@[simp, grind =] theorem unitSingleE_zero (z : ℂ) (v : L2Unit) (α : ℝ) :
    unitSingleE 0 z v α = unitE0 z α := by rfl

@[simp, grind =] theorem unitSingleE_one (z : ℂ) (v : L2Unit) (α : ℝ) :
    unitSingleE 1 z v α = unitE1 z v α := by rfl

/-- `L²((0, 1); ℂ)` indexed pair `(e₁, e₂)` for `unitSingleOp v α`. -/
def unitSingleELp : Fin 2 → ℂ → L2Unit → ℝ → L2Unit
  | 0, z, _, α => unitSingleE1Lp z α
  | 1, z, v, α => unitSingleE2Lp z v α

@[simp, grind =] theorem unitSingleELp_zero (z : ℂ) (v : L2Unit) (α : ℝ) :
    unitSingleELp 0 z v α = unitSingleE1Lp z α := by rfl

@[simp, grind =] theorem unitSingleELp_one (z : ℂ) (v : L2Unit) (α : ℝ) :
    unitSingleELp 1 z v α = unitSingleE2Lp z v α := by rfl

/-- The `2 × 2` matrix `F(z) = ‖f_{jk}(z)‖` from Remark lines 1274–1277. -/
def unitSingleFMatrix (z : ℂ) (v : L2Unit) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟪v, unitSingleE2Lp z v α⟫_ℂ,
      -(Complex.exp (I * α) + ⟪unitSingleE1Lp (star z) α, v⟫_ℂ);
     -(Complex.exp (-I * α) + ⟪v, unitSingleE1Lp z α⟫_ℂ),
      (I / 2) * (Complex.exp (-I * z) + Complex.exp (I * α)) /
        (Complex.exp (-I * z) - Complex.exp (I * α))]

/-- Definitional unfolding of `unitSingleFMatrix`. -/
theorem unitSingleFMatrix_def (z : ℂ) (v : L2Unit) (α : ℝ) :
    unitSingleFMatrix z v α =
      !![⟪v, unitSingleE2Lp z v α⟫_ℂ,
          -(Complex.exp (I * α) + ⟪unitSingleE1Lp (star z) α, v⟫_ℂ);
         -(Complex.exp (-I * α) + ⟪v, unitSingleE1Lp z α⟫_ℂ),
          (I / 2) * (Complex.exp (-I * z) + Complex.exp (I * α)) /
            (Complex.exp (-I * z) - Complex.exp (I * α))] := by rfl

/-- Determinant `det F(z)` from Remark line 1278. -/
def unitSingleFDet (z : ℂ) (v : L2Unit) (α : ℝ) : ℂ := (unitSingleFMatrix z v α).det

/-- Definitional unfolding of `unitSingleFDet`. -/
theorem unitSingleFDet_def (z : ℂ) (v : L2Unit) (α : ℝ) :
    unitSingleFDet z v α = (unitSingleFMatrix z v α).det := by rfl

private lemma unitSingleF_entry11_eq {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    (I / 2) * (Complex.exp (-I * z) + Complex.exp (I * α)) /
        (Complex.exp (-I * z) - Complex.exp (I * α)) =
      unitAlphaBeta z α - I / 2 := by
  have hden := exp_neg_I_mul_sub_exp_I_mul_ne_zero_of_im_ne_zero hz α
  refine mul_right_cancel₀ hden ?_
  rw [unitAlphaBeta_def, sub_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]; ring

/-- Hermitian symmetry `F*(star z) = F(z)` for every nonreal `z`. -/
theorem conjTranspose_unitSingleFMatrix_star {z : ℂ} (hz : z.im ≠ 0) (v : L2Unit) (α : ℝ) :
    (unitSingleFMatrix (star z) v α).conjTranspose = unitSingleFMatrix z v α := by
  have hinner_st (u w : L2Unit) : star ⟪u, w⟫_ℂ = ⟪w, u⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.conjTranspose_apply, unitSingleFMatrix_def, Matrix.of_apply, Fin.zero_eta,
      Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      unitSingleE1Lp_def, unitSingleE2Lp_def, star_neg, star_add, star_star, star_cexp_I_mul,
      star_cexp_neg_I_mul, star_inner_alphaRes hz α, hinner_st]
  rw [unitSingleF_entry11_eq (by simp [hz]) α, unitSingleF_entry11_eq hz α, star_sub,
    star_beta_star hz α, star_div₀, show star I = -I from Complex.conj_I, star_ofNat]; ring

private lemma unitGammaMatrix_single_transfer {z : ℂ} (hz : z.im ≠ 0) (v : L2Unit) (α : ℝ) :
    let v₁ : L2Unit := (1 / 2 : ℂ) • v
    let v₂ : L2Unit := ((1 / 2 : ℂ) * Complex.exp (-I * α)) • v
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      !![-2 * I * Complex.exp (I * α), (1 / 2 : ℂ); 2 * I, (1 / 2 : ℂ) * Complex.exp (-I * α)]
    let Mc : Matrix (Fin 2) (Fin 2) ℂ :=
      !![2 * I * Complex.exp (-I * α), (1 / 2 : ℂ); -2 * I, (1 / 2 : ℂ) * Complex.exp (I * α)]
    M.transpose * unitGammaMatrix z v₁ v₂ α * Mc = (4 : ℂ) • unitSingleFMatrix z v α ∧
      unitGammaDet z v₁ v₂ α = 4 * unitSingleFDet z v α := by
  intro v₁ v₂ M Mc
  have h1 : Complex.exp (I * α) * Complex.exp (-I * α) = 1 := exp_mul_exp_neg I α
  have h2 : Complex.exp (I * α) * Complex.exp (I * z) * unitAlphaBeta z α =
      unitAlphaBeta z α - I := by linear_combination -beta_mul_one_sub hz α
  have h3 : Complex.exp (I * z) * unitAlphaBeta z α =
      Complex.exp (-I * α) * (unitAlphaBeta z α - I) := by
    linear_combination Complex.exp (-I * α) * h2 -
      (Complex.exp (I * z) * unitAlphaBeta z α) * h1
  have hv₁_in (u : L2Unit) : ⟪v₁, u⟫_ℂ = (1 / 2 : ℂ) * ⟪v, u⟫_ℂ := by
    dsimp only [v₁]; rw [inner_smul_left]; simp [map_ofNat]
  have hv₂_in (u : L2Unit) : ⟪v₂, u⟫_ℂ = (1 / 2 : ℂ) * Complex.exp (I * α) * ⟪v, u⟫_ℂ := by
    dsimp only [v₂]
    rw [inner_smul_left, ← Complex.star_def, star_mul, star_div₀, star_one, star_ofNat,
      star_cexp_neg_I_mul]; ring
  have h_in_v₁ (u : L2Unit) : ⟪u, v₁⟫_ℂ = (1 / 2 : ℂ) * ⟪u, v⟫_ℂ := by
    dsimp only [v₁]; rw [inner_smul_right]
  have h_in_v₂ (u : L2Unit) : ⟪u, v₂⟫_ℂ = (1 / 2 : ℂ) * Complex.exp (-I * α) * ⟪u, v⟫_ℂ := by
    dsimp only [v₂]; rw [inner_smul_right]
  have hE1 : unitE1Lp z v₁ α = (1 / 2 : ℂ) • unitSingleE2Lp z v α := by
    rw [unitE1Lp_def, unitSingleE2Lp_def]; dsimp only [v₁]; rw [map_smul]
  have hE2 : unitE2Lp z v₂ α = ((1 / 2 : ℂ) * Complex.exp (-I * α)) • unitSingleE2Lp z v α := by
    rw [unitE2Lp_def, unitSingleE2Lp_def]; dsimp only [v₂]; rw [map_smul]
  have hea : Complex.exp (I * α) ≠ 0 := Complex.exp_ne_zero _
  have hema : Complex.exp (-I * α) = (Complex.exp (I * α))⁻¹ := eq_inv_of_mul_eq_one_right h1
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : (I : ℂ) ^ 4 = 1 := by rw [pow_succ, hI3]; linear_combination -Complex.I_mul_I
  have hmat :
      M.transpose * unitGammaMatrix z v₁ v₂ α * Mc = (4 : ℂ) • unitSingleFMatrix z v α := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [M, Mc, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, unitGammaMatrix_def, unitSingleFMatrix_def, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, unitSingleE1Lp_def, unitSingleF_entry11_eq hz α, hE1, hE2,
        inner_smul_right, hv₁_in, hv₂_in, h_in_v₁, h_in_v₂,
        show 2 * I * Complex.exp (I * z) * unitAlphaBeta z α =
          2 * I * (Complex.exp (-I * α) * (unitAlphaBeta z α - I)) by rw [← h3]; ring,
        show 2 * I * Complex.exp (I * α) * Complex.exp (I * z) * unitAlphaBeta z α =
          2 * I * (unitAlphaBeta z α - I) by rw [← h2]; ring,
        hema] <;>
      field_simp [hea] <;> ring_nf <;> simp only [Complex.I_sq, hI3, hI4] <;> ring
  refine ⟨hmat, ?_⟩
  have hdetM : M.det = -2 * I := by
    simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination -I * h1
  have hdetMc : Mc.det = 2 * I := by
    simp only [Mc, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination I * h1
  have hdet_eq := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetM, hdetMc, Matrix.det_smul,
    Fintype.card_fin, ← unitGammaDet_def, ← unitSingleFDet_def] at hdet_eq
  rw [show (-2 * I : ℂ) * unitGammaDet z v₁ v₂ α * (2 * I) = 4 * unitGammaDet z v₁ v₂ α by
    linear_combination -4 * unitGammaDet z v₁ v₂ α * Complex.I_mul_I] at hdet_eq
  linear_combination (1 / 4 : ℂ) * hdet_eq

/-- For every nonreal `z`, `det F(z) = unitSingleFDet z v α ≠ 0`. -/
theorem unitSingleFDet_ne_zero {z : ℂ} (hz : z.im ≠ 0) (v : L2Unit) (α : ℝ) :
    unitSingleFDet z v α ≠ 0 := by
  have hdet := (unitGammaMatrix_single_transfer hz v α).2
  have hne := unitGammaDet_ne_zero hz ((1 / 2 : ℂ) • v)
    (((1 / 2 : ℂ) * Complex.exp (-I * α)) • v) α
  exact fun h0 ↦ hne (by rw [h0, mul_zero] at hdet; exact hdet)

/-- Pointwise single-potential Green's kernel `g_z(x, y; v, α)` (`paper_DN_en_05.tex` line 1268).
-/
def unitSingleGreen (z : ℂ) (v : L2Unit) (α : ℝ) (x y : ℝ) : ℂ :=
  unitAlphaGreen z α x y - (unitSingleFDet z v α)⁻¹ *
    ∑ j : Fin 2, ∑ k : Fin 2,
      unitSingleE j z v α x * unitSingleFMatrix z v α j k *
        star (unitSingleE k (star z) v α y)

/-- Definitional unfolding of `unitSingleGreen`. -/
theorem unitSingleGreen_def (z : ℂ) (v : L2Unit) (α : ℝ) (x y : ℝ) :
    unitSingleGreen z v α x y =
      unitAlphaGreen z α x y - (unitSingleFDet z v α)⁻¹ *
        ∑ j : Fin 2, ∑ k : Fin 2,
          unitSingleE j z v α x * unitSingleFMatrix z v α j k *
            star (unitSingleE k (star z) v α y) := by rfl

/-- Bounded single-potential resolvent operator `R_z(v, α)` (lines 1264–1278). -/
def unitSingleResolventCLM (z : ℂ) (v : L2Unit) (α : ℝ) : L2Unit →L[ℂ] L2Unit :=
  unitAlphaResolventCLM z α - (unitSingleFDet z v α)⁻¹ •
    ∑ j : Fin 2, ∑ k : Fin 2,
      unitSingleFMatrix z v α j k •
        (innerSL ℂ (unitSingleELp k (star z) v α)).smulRight (unitSingleELp j z v α)

/-- Definitional unfolding of `unitSingleResolventCLM`. -/
theorem unitSingleResolventCLM_def (z : ℂ) (v : L2Unit) (α : ℝ) :
    unitSingleResolventCLM z v α =
      unitAlphaResolventCLM z α - (unitSingleFDet z v α)⁻¹ •
        ∑ j : Fin 2, ∑ k : Fin 2,
          unitSingleFMatrix z v α j k •
            (innerSL ℂ (unitSingleELp k (star z) v α)).smulRight (unitSingleELp j z v α) := by rfl

/-- **Remark (lines 1260–1281, kernel equality)**: specializing `unitNonlocalGreen` to
`v₁ = (1/2) v`, `v₂ = (1/2) e^{-iα} v` yields `unitSingleGreen z v α`. -/
theorem unitNonlocalGreen_single_eq {z : ℂ} (hz : z.im ≠ 0) (v : L2Unit) (α : ℝ) (x y : ℝ) :
    unitNonlocalGreen z ((1 / 2 : ℂ) • v) (((1 / 2 : ℂ) * Complex.exp (-I * α)) • v) α x y =
      unitSingleGreen z v α x y := by
  let v₁ : L2Unit := (1 / 2 : ℂ) • v
  let v₂ : L2Unit := ((1 / 2 : ℂ) * Complex.exp (-I * α)) • v
  obtain ⟨hmat, hdet⟩ := unitGammaMatrix_single_transfer hz v α
  have hE1_ae (w : ℂ) (t : ℝ) : unitE1 w v₁ α t = (1 / 2 : ℂ) * unitE1 w v α t := by
    rw [unitE1_def, unitE1_def, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) v] with s hs
    dsimp only [v₁]; rw [hs, Pi.smul_apply, smul_eq_mul]; ring
  have hE2_ae (w : ℂ) (t : ℝ) :
      unitE2 w v₂ α t = ((1 / 2 : ℂ) * Complex.exp (-I * α)) * unitE1 w v α t := by
    rw [unitE2_def, unitE1_def, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul ((1 / 2 : ℂ) * Complex.exp (-I * α)) v] with s hs
    dsimp only [v₂]; rw [hs, Pi.smul_apply, smul_eq_mul]; ring
  have hsum : ∑ j : Fin 2, ∑ k : Fin 2,
        unitCalE j z v₁ v₂ α x * unitGammaMatrix z v₁ v₂ α j k *
          star (unitCalE k (star z) v₁ v₂ α y) =
      4 * ∑ a : Fin 2, ∑ c : Fin 2,
        unitSingleE a z v α x * unitSingleFMatrix z v α a c *
          star (unitSingleE c (star z) v α y) := by
    have hent (a c : Fin 2) := congrFun (congrFun hmat a) c
    have h00 := hent 0 0; have h01 := hent 0 1; have h10 := hent 1 0; have h11 := hent 1 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h00 h01 h10 h11
    simp only [Fin.sum_univ_two, unitCalE_zero, unitCalE_one, unitSingleE_zero, unitSingleE_one,
      hE1_ae, hE2_ae, star_add, star_sub, star_mul, star_div₀, star_one, star_ofNat,
      show star I = -I from Complex.conj_I, star_cexp_I_mul, star_cexp_neg_I_mul]
    linear_combination
      unitE0 z α x * star (unitE0 (star z) α y) * h00 +
      unitE0 z α x * star (unitE1 (star z) v α y) * h01 +
      unitE1 z v α x * star (unitE0 (star z) α y) * h10 +
      unitE1 z v α x * star (unitE1 (star z) v α y) * h11
  rw [unitNonlocalGreen_def, unitSingleGreen_def, hsum, hdet]
  field_simp [show (4 : ℂ) ≠ 0 by norm_num]

/-- **Remark (lines 1260–1281, operator resolvent)**: for every nonreal `z`,
`(A(v, α) - z I)⁻¹ = unitSingleResolventCLM z v α`. -/
theorem subInv_unitSingleOp_eq {z : ℂ} (hz : z.im ≠ 0) (v : L2Unit) (α : ℝ) :
    (unitSingleOp v α).subInv z = unitSingleResolventCLM z v α := by
  let v₁ : L2Unit := (1 / 2 : ℂ) • v
  let v₂ : L2Unit := ((1 / 2 : ℂ) * Complex.exp (-I * α)) • v
  obtain ⟨hmat, hdet⟩ := unitGammaMatrix_single_transfer hz v α
  rw [unitSingleOp_def, subInv_unitNonlocalOp_eq hz v₁ v₂ α, unitNonlocalResolventCLM_def,
    unitSingleResolventCLM_def]
  ext1 h
  simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  congr 1
  have hE1 (w : ℂ) : unitE1Lp w v₁ α = (1 / 2 : ℂ) • unitSingleE2Lp w v α := by
    rw [unitE1Lp_def, unitSingleE2Lp_def]; dsimp only [v₁]; rw [map_smul]
  have hE2 (w : ℂ) :
      unitE2Lp w v₂ α = ((1 / 2 : ℂ) * Complex.exp (-I * α)) • unitSingleE2Lp w v α := by
    rw [unitE2Lp_def, unitSingleE2Lp_def]; dsimp only [v₂]; rw [map_smul]
  have hent (a c : Fin 2) := congrFun (congrFun hmat a) c
  have h00 := hent 0 0; have h01 := hent 0 1; have h10 := hent 1 0; have h11 := hent 1 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h00 h01 h10 h11
  have hsum : ∑ j : Fin 2, ∑ k : Fin 2,
        unitGammaMatrix z v₁ v₂ α j k •
          ⟪unitCalELp k (star z) v₁ v₂ α, h⟫_ℂ • unitCalELp j z v₁ v₂ α =
      (4 : ℂ) • ∑ a : Fin 2, ∑ c : Fin 2,
        unitSingleFMatrix z v α a c •
          ⟪unitSingleELp c (star z) v α, h⟫_ℂ • unitSingleELp a z v α := by
    have hrhs : (4 : ℂ) • ∑ a : Fin 2, ∑ c : Fin 2,
          unitSingleFMatrix z v α a c •
            ⟪unitSingleELp c (star z) v α, h⟫_ℂ • unitSingleELp a z v α =
        ((4 * unitSingleFMatrix z v α 0 0) * ⟪unitE0Lp (star z) α, h⟫_ℂ +
          (4 * unitSingleFMatrix z v α 0 1) * ⟪unitSingleE2Lp (star z) v α, h⟫_ℂ) •
            unitE0Lp z α +
        ((4 * unitSingleFMatrix z v α 1 0) * ⟪unitE0Lp (star z) α, h⟫_ℂ +
          (4 * unitSingleFMatrix z v α 1 1) * ⟪unitSingleE2Lp (star z) v α, h⟫_ℂ) •
            unitSingleE2Lp z v α := by
      simp only [Fin.sum_univ_two, unitSingleELp_zero, unitSingleELp_one, unitSingleE1Lp_def]
      module
    rw [hrhs, ← h00, ← h01, ← h10, ← h11]
    simp only [Fin.sum_univ_two, unitCalELp_zero, unitCalELp_one, hE1, hE2, inner_add_left,
      inner_sub_left, inner_smul_left, ← Complex.star_def, star_mul, star_div₀, star_one,
      star_ofNat, show star I = -I from Complex.conj_I, star_cexp_I_mul, star_cexp_neg_I_mul]
    module
  rw [hsum, hdet, smul_smul]
  congr 1; field_simp [show (4 : ℂ) ≠ 0 by norm_num]

/-- **Remark (lines 1264–1278, integral resolvent formula)**: for every nonreal `z` and
`h ∈ L²((0, 1); ℂ)`, `((A(v, α) - z I)⁻¹ h)(x) = ∫₀¹ g_z(x, y; v, α) h(y) dy` a.e. -/
theorem subInv_unitSingleOp_apply_ae {z : ℂ} (hz : z.im ≠ 0) (v h : L2Unit) (α : ℝ) :
    ((unitSingleOp v α).subInv z h : ℝ → ℂ) =ᵐ[unitMeasure]
      fun x ↦ ∫ y in (0 : ℝ)..1, unitSingleGreen z v α x y * (h : ℝ → ℂ) y := by
  rw [unitSingleOp_def]
  filter_upwards [subInv_unitNonlocalOp_apply_ae hz ((1 / 2 : ℂ) • v)
    (((1 / 2 : ℂ) * Complex.exp (-I * α)) • v) h α] with x hx
  rw [hx]
  exact intervalIntegral.integral_congr fun y _ ↦ by rw [unitNonlocalGreen_single_eq hz v α x y]

end SinglePotentialResolvent

end

end Papers.arxiv_2312_15775
