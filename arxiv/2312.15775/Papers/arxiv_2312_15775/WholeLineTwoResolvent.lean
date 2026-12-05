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

public import Papers.arxiv_2312_15775.PointMomentumEquiv
public import Papers.arxiv_2312_15775.WholeLineNonlocal

import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Resolvent of the Whole-Line Momentum Operator with Two Nonlocal Potentials

Formalization of the end of Section 3 (`paper_DN_en_05.tex` lines 681–823) of `arXiv:2312.15775v1`:
* Theorem `thm3.5` (`(3.30d)`–`(3.32d)`, lines 689–796): self-adjointness of `nonlocalMomentum`
  ($A(v_1, v_2, \alpha)$) for all $v_1, v_2 \in L^2(\mathbb{R}; \mathbb{C})$ and
  $\alpha \in \mathbb{R}$, non-vanishing and Hermitian symmetry of the $2 \times 2$ Krein matrix
  $\Gamma(z)$ (`twoPotGammaMatrix`) and determinant $\gamma(z)$ (`twoPotGammaDet`) on
  $\mathbb{C} \setminus \mathbb{R}$ with asymptotic $\gamma(z) \to -4$ as
  $|\mathrm{Im}\, z| \to \infty$, and explicit resolvent operator `twoPotResolventCLM` and
  integral kernel `twoPotGreen` in the rank-two basis $\mathcal{E}_1, \mathcal{E}_2$.
* Remark (`(801)`–`(821)`, lines 798–822) and Erratum E4: expansion of `twoPotGreen` in
  $E_0, E_1, E_2$ via the repaired $3 \times 3$ matrix `twoPotCMatrix`, column relation `(815)`
  (`det = 0`), Hermitian symmetry $C^*(\bar{z}) = C(z)$, and counterexample
  `printedTwoPotCMatrix_counterexample` refuting the literal printed table `(809)`–`(812)`.

## Main declarations

* `Papers.«arxiv-2312.15775».twoPotE0`, `Papers.«arxiv-2312.15775».twoPotE1`,
  `Papers.«arxiv-2312.15775».twoPotE2`, `Papers.«arxiv-2312.15775».twoPotEFun`,
  `Papers.«arxiv-2312.15775».twoPotE0Lp`, `Papers.«arxiv-2312.15775».twoPotE1Lp`,
  `Papers.«arxiv-2312.15775».twoPotE2Lp`, `Papers.«arxiv-2312.15775».twoPotCalELp`,
  `Papers.«arxiv-2312.15775».twoPotCalE`.
* `Papers.«arxiv-2312.15775».twoPotGammaMatrix`, `Papers.«arxiv-2312.15775».twoPotGammaDet`,
  `Papers.«arxiv-2312.15775».conjTranspose_twoPotGammaMatrix_star`,
  `Papers.«arxiv-2312.15775».star_twoPotGammaDet_star`,
  `Papers.«arxiv-2312.15775».tendsto_twoPotGammaDet_abs_im_atTop`,
  `Papers.«arxiv-2312.15775».tendsto_twoPotGammaDet_I_mul_atTop`,
  `Papers.«arxiv-2312.15775».tendsto_twoPotGammaDet_neg_I_mul_atTop`.
* `Papers.«arxiv-2312.15775».isSelfAdjoint_nonlocalMomentum`,
  `Papers.«arxiv-2312.15775».isSelfAdjoint_singleMomentum_of_nonlocal`,
  `Papers.«arxiv-2312.15775».twoPotGammaDet_ne_zero`,
  `Papers.«arxiv-2312.15775».twoPotResolventCLM`,
  `Papers.«arxiv-2312.15775».nonlocalMomentum_subInv_eq`,
  `Papers.«arxiv-2312.15775».twoPotGreen`,
  `Papers.«arxiv-2312.15775».nonlocalMomentum_subInv_apply_ae`,
  `Papers.«arxiv-2312.15775».star_twoPotGreen_star`.
* `Papers.«arxiv-2312.15775».twoPotCMatrix`,
  `Papers.«arxiv-2312.15775».twoPotGreen_eq_threeByThree`,
  `Papers.«arxiv-2312.15775».twoPotCMatrix_col_zero_eq`,
  `Papers.«arxiv-2312.15775».det_twoPotCMatrix_eq_zero`,
  `Papers.«arxiv-2312.15775».conjTranspose_twoPotCMatrix_star`,
  `Papers.«arxiv-2312.15775».printedTwoPotCMatrix`,
  `Papers.«arxiv-2312.15775».printedTwoPotCMatrix_counterexample`.

## Source correspondence

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 3,
  lines 681–823): Theorem `thm3.5` (`(3.30d)`–`(3.32d)`) and Remark (`(801)`–`(821)`).

## Formalization notes

* **Erratum E4 (Remark, `paper_DN_en_05.tex`, lines 809–812)**: Substituting
  $\mathcal{E}_1 = E_1 + 2i E_0$ and $\mathcal{E}_2 = E_2 - 2i e^{-i\alpha} E_0$ into `(3.31d)`
  gives $c_{11} = \gamma_{11}$, $c_{12} = \gamma_{12}$, $c_{21} = \gamma_{21}$,
  $c_{22} = \gamma_{22}$, $c_{01} = 2i(\gamma_{11} - e^{-i\alpha}\gamma_{21})$,
  $c_{02} = 2i(\gamma_{12} - e^{-i\alpha}\gamma_{22})$,
  $c_{10} = -2i(\gamma_{11} - e^{i\alpha}\gamma_{12})$,
  $c_{20} = -2i(\gamma_{21} - e^{i\alpha}\gamma_{22})$, and
  $c_{00} = 4(\gamma_{11} - e^{i\alpha}\gamma_{12} - e^{-i\alpha}\gamma_{21} + \gamma_{22})$
  (`twoPotCMatrix`). The literal table `(809)`–`(812)` (`printedTwoPotCMatrix`) fails `(801)` for
  $v_1 = v_2 = 0$, $\alpha = 0$, $z = i$ at $(x, y) = (-1, 1)$
  (`printedTwoPotCMatrix_counterexample`).
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Topology LinearPMap Matrix

private lemma star_I_eq : star (I : ℂ) = -I := Complex.conj_I

private lemma I_pow_three : (I : ℂ) ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring

private lemma star_inner_eq (u w : L2Real) : star ⟪u, w⟫_ℂ = ⟪w, u⟫_ℂ := by
  rw [Complex.star_def, inner_conj_symm]

private lemma star_cexp_I_mul (α : ℝ) :
    star (Complex.exp (I * α)) = Complex.exp (-I * α) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma star_cexp_neg_I_mul (α : ℝ) :
    star (Complex.exp (-I * α)) = Complex.exp (I * α) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]

private def imSign (z : ℂ) : ℂ := if 0 < z.im then 1 else if z.im < 0 then -1 else 0
private def imThetaPos (z : ℂ) : ℂ := if 0 < z.im then 1 else 0
private def imThetaNeg (z : ℂ) : ℂ := if z.im < 0 then 1 else 0

private lemma star_imSign_star (z : ℂ) : star (imSign (star z)) = -imSign z := by
  unfold imSign
  rcases lt_trichotomy z.im 0 with hlt | heq | hgt
  · simp [hlt, not_lt.2 hlt.le]
  · simp [heq]
  · simp [hgt, not_lt.2 hgt.le]

private lemma star_imThetaPos_star (z : ℂ) : star (imThetaPos (star z)) = imThetaNeg z := by
  unfold imThetaPos imThetaNeg; simp

private lemma star_imThetaNeg_star (z : ℂ) : star (imThetaNeg (star z)) = imThetaPos z := by
  unfold imThetaPos imThetaNeg; simp

/-! ### Basis functions and Krein matrix `Γ(z)` (`(3.32d)`, lines 705–722) -/

section TwoPotentialBasisAndGamma

/-- Pointwise boundary kernel slice `E₀(x, z) = G_z(x, -0; α) = pointE1 z α x` (`(3.32d)`). -/
def twoPotE0 (z : ℂ) (α : ℝ) (x : ℝ) : ℂ := pointE1 z α x

/-- Definitional unfolding of `twoPotE0`. -/
theorem twoPotE0_def (z : ℂ) (α : ℝ) (x : ℝ) : twoPotE0 z α x = pointE1 z α x := by rfl

/-- Pointwise potential slice `E₁(x, z) = ∫ G_z(x, y; α) v₁(y) dy` (`(3.32d)`). -/
def twoPotE1 (z : ℂ) (v₁ : L2Real) (α : ℝ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, pointGreen z α x y * (v₁ : ℝ → ℂ) y

/-- Definitional unfolding of `twoPotE1`. -/
theorem twoPotE1_def (z : ℂ) (v₁ : L2Real) (α : ℝ) (x : ℝ) :
    twoPotE1 z v₁ α x = ∫ y : ℝ, pointGreen z α x y * (v₁ : ℝ → ℂ) y := by rfl

/-- Pointwise potential slice `E₂(x, z) = ∫ G_z(x, y; α) v₂(y) dy` (`(3.32d)`). -/
def twoPotE2 (z : ℂ) (v₂ : L2Real) (α : ℝ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, pointGreen z α x y * (v₂ : ℝ → ℂ) y

/-- Definitional unfolding of `twoPotE2`. -/
theorem twoPotE2_def (z : ℂ) (v₂ : L2Real) (α : ℝ) (x : ℝ) :
    twoPotE2 z v₂ α x = ∫ y : ℝ, pointGreen z α x y * (v₂ : ℝ → ℂ) y := by rfl

/-- Indexed triple `(E₀, E₁, E₂)` of pointwise functions for `(801)`–`(805)`. -/
def twoPotEFun : Fin 3 → ℂ → L2Real → L2Real → ℝ → ℝ → ℂ
  | 0, z, _, _, α => twoPotE0 z α
  | 1, z, v₁, _, α => twoPotE1 z v₁ α
  | 2, z, _, v₂, α => twoPotE2 z v₂ α

@[simp, grind =] theorem twoPotEFun_zero (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotEFun 0 z v₁ v₂ α = twoPotE0 z α := by rfl

@[simp, grind =] theorem twoPotEFun_one (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotEFun 1 z v₁ v₂ α = twoPotE1 z v₁ α := by rfl

@[simp, grind =] theorem twoPotEFun_two (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotEFun 2 z v₁ v₂ α = twoPotE2 z v₂ α := by rfl

/-- `L²(ℝ; ℂ)` vector `E₀(·, z) = pointW z α • freeGreenLp z` (`(3.32d)`). -/
def twoPotE0Lp (z : ℂ) (α : ℝ) : L2Real := pointW z α • freeGreenLp z

/-- Definitional unfolding of `twoPotE0Lp`. -/
theorem twoPotE0Lp_def (z : ℂ) (α : ℝ) : twoPotE0Lp z α = pointW z α • freeGreenLp z := by rfl

/-- `twoPotE0Lp z α` agrees with `(pointE1_memLp z α).toLp (pointE1 z α)`. -/
theorem twoPotE0Lp_eq_toLp (z : ℂ) (α : ℝ) :
    twoPotE0Lp z α = (pointE1_memLp z α).toLp (pointE1 z α) :=
  Lp.ext <| by
    filter_upwards [Lp.coeFn_smul (pointW z α) (freeGreenLp z), coeFn_freeGreenLp z,
      (pointE1_memLp z α).coeFn_toLp] with x h1 h2 h3
    rw [twoPotE0Lp_def, h1, Pi.smul_apply, smul_eq_mul, h2, h3, pointE1_def]; ring

/-- Almost-everywhere agreement of `twoPotE0Lp z α` with `twoPotE0 z α`. -/
theorem coeFn_twoPotE0Lp (z : ℂ) (α : ℝ) :
    (twoPotE0Lp z α : ℝ → ℂ) =ᵐ[volume] twoPotE0 z α := by
  filter_upwards [Lp.coeFn_smul (pointW z α) (freeGreenLp z), coeFn_freeGreenLp z] with x h1 h2
  rw [twoPotE0Lp_def, h1, Pi.smul_apply, smul_eq_mul, h2, twoPotE0_def, pointE1_def]; ring

/-- `L²(ℝ; ℂ)` vector `E₁(·, z) = (D_α - z I)⁻¹ v₁` (`(3.32d)`). -/
def twoPotE1Lp (z : ℂ) (v₁ : L2Real) (α : ℝ) : L2Real := pointResolventCLM z α v₁

/-- Definitional unfolding of `twoPotE1Lp`. -/
theorem twoPotE1Lp_def (z : ℂ) (v₁ : L2Real) (α : ℝ) :
    twoPotE1Lp z v₁ α = pointResolventCLM z α v₁ := by rfl

/-- Almost-everywhere agreement of `twoPotE1Lp z v₁ α` with `twoPotE1 z v₁ α`. -/
theorem coeFn_twoPotE1Lp (z : ℂ) (v₁ : L2Real) (α : ℝ) :
    (twoPotE1Lp z v₁ α : ℝ → ℂ) =ᵐ[volume] twoPotE1 z v₁ α := by
  rw [twoPotE1Lp_def]; exact pointResolventCLM_apply_ae z α v₁

/-- `L²(ℝ; ℂ)` vector `E₂(·, z) = (D_α - z I)⁻¹ v₂` (`(3.32d)`). -/
def twoPotE2Lp (z : ℂ) (v₂ : L2Real) (α : ℝ) : L2Real := pointResolventCLM z α v₂

/-- Definitional unfolding of `twoPotE2Lp`. -/
theorem twoPotE2Lp_def (z : ℂ) (v₂ : L2Real) (α : ℝ) :
    twoPotE2Lp z v₂ α = pointResolventCLM z α v₂ := by rfl

/-- Almost-everywhere agreement of `twoPotE2Lp z v₂ α` with `twoPotE2 z v₂ α`. -/
theorem coeFn_twoPotE2Lp (z : ℂ) (v₂ : L2Real) (α : ℝ) :
    (twoPotE2Lp z v₂ α : ℝ → ℂ) =ᵐ[volume] twoPotE2 z v₂ α := by
  rw [twoPotE2Lp_def]; exact pointResolventCLM_apply_ae z α v₂

/-- Rank-two `L²(ℝ; ℂ)` basis `(ℰ₁, ℰ₂)` (`(3.32d)`): `ℰ₁ = E₁ + 2i E₀` and
`ℰ₂ = E₂ - 2i e^{-iα} E₀`. -/
def twoPotCalELp : Fin 2 → ℂ → L2Real → L2Real → ℝ → L2Real
  | 0, z, v₁, _, α => twoPotE1Lp z v₁ α + (2 * I) • twoPotE0Lp z α
  | 1, z, _, v₂, α => twoPotE2Lp z v₂ α - (2 * I * Complex.exp (-I * α)) • twoPotE0Lp z α

@[simp, grind =] theorem twoPotCalELp_zero (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotCalELp 0 z v₁ v₂ α = twoPotE1Lp z v₁ α + (2 * I) • twoPotE0Lp z α := by rfl

@[simp, grind =] theorem twoPotCalELp_one (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotCalELp 1 z v₁ v₂ α =
      twoPotE2Lp z v₂ α - (2 * I * Complex.exp (-I * α)) • twoPotE0Lp z α := by rfl

/-- Pointwise rank-two basis `(ℰ₁(x, z), ℰ₂(x, z))` (`(3.32d)`). -/
def twoPotCalE : Fin 2 → ℂ → L2Real → L2Real → ℝ → ℝ → ℂ
  | 0, z, v₁, _, α => fun x ↦ twoPotE1 z v₁ α x + 2 * I * twoPotE0 z α x
  | 1, z, _, v₂, α => fun x ↦
      twoPotE2 z v₂ α x - 2 * I * Complex.exp (-I * α) * twoPotE0 z α x

@[simp, grind =] theorem twoPotCalE_zero (z : ℂ) (v₁ v₂ : L2Real) (α x : ℝ) :
    twoPotCalE 0 z v₁ v₂ α x = twoPotE1 z v₁ α x + 2 * I * twoPotE0 z α x := by rfl

@[simp, grind =] theorem twoPotCalE_one (z : ℂ) (v₁ v₂ : L2Real) (α x : ℝ) :
    twoPotCalE 1 z v₁ v₂ α x =
      twoPotE2 z v₂ α x - 2 * I * Complex.exp (-I * α) * twoPotE0 z α x := by rfl

/-- Almost-everywhere bridge between `twoPotCalELp` and `twoPotCalE`. -/
theorem coeFn_twoPotCalELp (z : ℂ) (j : Fin 2) (v₁ v₂ : L2Real) (α : ℝ) :
    (twoPotCalELp j z v₁ v₂ α : ℝ → ℂ) =ᵐ[volume] twoPotCalE j z v₁ v₂ α := by
  fin_cases j
  · filter_upwards [Lp.coeFn_add (twoPotE1Lp z v₁ α) ((2 * I) • twoPotE0Lp z α),
      coeFn_twoPotE1Lp z v₁ α, Lp.coeFn_smul (2 * I) (twoPotE0Lp z α),
      coeFn_twoPotE0Lp z α] with x hadd h1 hsmul h0
    change (twoPotE1Lp z v₁ α + (2 * I) • twoPotE0Lp z α : L2Real) x =
      twoPotE1 z v₁ α x + 2 * I * twoPotE0 z α x
    rw [hadd, Pi.add_apply, h1, hsmul, Pi.smul_apply, smul_eq_mul, h0]
  · let c : ℂ := 2 * I * Complex.exp (-I * α)
    filter_upwards [Lp.coeFn_sub (twoPotE2Lp z v₂ α) (c • twoPotE0Lp z α),
      coeFn_twoPotE2Lp z v₂ α, Lp.coeFn_smul c (twoPotE0Lp z α),
      coeFn_twoPotE0Lp z α] with x hsub h2 hsmul h0
    change (twoPotE2Lp z v₂ α - c • twoPotE0Lp z α : L2Real) x =
      twoPotE2 z v₂ α x - c * twoPotE0 z α x
    rw [hsub, Pi.sub_apply, h2, hsmul, Pi.smul_apply, smul_eq_mul, h0]

/-- The `2 × 2` Krein matrix `Γ(z) = ‖γ_{jk}(z)‖` of Theorem `thm3.5` (lines 715–718). -/
def twoPotGammaMatrix (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2 * I * ((if 0 < z.im then 1 else if z.im < 0 then -1 else 0) +
        Complex.exp (I * α) * ⟪twoPotE0Lp (star z) α, v₂⟫_ℂ -
        Complex.exp (-I * α) * ⟪v₂, twoPotE0Lp z α⟫_ℂ - (I / 2) * ⟪v₂, twoPotE2Lp z v₂ α⟫_ℂ),
     2 * I * (2 * Complex.exp (-I * α) * (if 0 < z.im then 1 else 0) +
        ⟪twoPotE0Lp (star z) α, v₂⟫_ℂ + Complex.exp (-I * α) * ⟪v₁, twoPotE0Lp z α⟫_ℂ +
        (I / 2) * ⟪v₁, twoPotE2Lp z v₂ α⟫_ℂ);
     -2 * I * (2 * Complex.exp (I * α) * (if z.im < 0 then 1 else 0) +
        Complex.exp (I * α) * ⟪twoPotE0Lp (star z) α, v₁⟫_ℂ + ⟪v₂, twoPotE0Lp z α⟫_ℂ -
        (I / 2) * ⟪v₂, twoPotE1Lp z v₁ α⟫_ℂ),
     -2 * I * (-(if 0 < z.im then 1 else if z.im < 0 then -1 else 0) +
        ⟪twoPotE0Lp (star z) α, v₁⟫_ℂ - ⟪v₁, twoPotE0Lp z α⟫_ℂ +
        (I / 2) * ⟪v₁, twoPotE1Lp z v₁ α⟫_ℂ)]

/-- Definitional unfolding of `twoPotGammaMatrix`. -/
theorem twoPotGammaMatrix_def (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotGammaMatrix z v₁ v₂ α =
      !![2 * I * ((if 0 < z.im then 1 else if z.im < 0 then -1 else 0) +
            Complex.exp (I * α) * ⟪twoPotE0Lp (star z) α, v₂⟫_ℂ -
            Complex.exp (-I * α) * ⟪v₂, twoPotE0Lp z α⟫_ℂ - (I / 2) * ⟪v₂, twoPotE2Lp z v₂ α⟫_ℂ),
         2 * I * (2 * Complex.exp (-I * α) * (if 0 < z.im then 1 else 0) +
            ⟪twoPotE0Lp (star z) α, v₂⟫_ℂ + Complex.exp (-I * α) * ⟪v₁, twoPotE0Lp z α⟫_ℂ +
            (I / 2) * ⟪v₁, twoPotE2Lp z v₂ α⟫_ℂ);
         -2 * I * (2 * Complex.exp (I * α) * (if z.im < 0 then 1 else 0) +
            Complex.exp (I * α) * ⟪twoPotE0Lp (star z) α, v₁⟫_ℂ + ⟪v₂, twoPotE0Lp z α⟫_ℂ -
            (I / 2) * ⟪v₂, twoPotE1Lp z v₁ α⟫_ℂ),
         -2 * I * (-(if 0 < z.im then 1 else if z.im < 0 then -1 else 0) +
            ⟪twoPotE0Lp (star z) α, v₁⟫_ℂ - ⟪v₁, twoPotE0Lp z α⟫_ℂ +
            (I / 2) * ⟪v₁, twoPotE1Lp z v₁ α⟫_ℂ)] := by rfl

/-- Determinant `γ(z) = det Γ(z)` (`paper_DN_en_05.tex` line 714). -/
def twoPotGammaDet (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) : ℂ := (twoPotGammaMatrix z v₁ v₂ α).det

/-- Definitional unfolding of `twoPotGammaDet`. -/
theorem twoPotGammaDet_def (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotGammaDet z v₁ v₂ α = (twoPotGammaMatrix z v₁ v₂ α).det := by rfl

/-- Explicit `2 × 2` expansion `γ(z) = γ₀₀ γ₁₁ - γ₀₁ γ₁₀`. -/
theorem twoPotGammaDet_eq (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotGammaDet z v₁ v₂ α =
      twoPotGammaMatrix z v₁ v₂ α 0 0 * twoPotGammaMatrix z v₁ v₂ α 1 1 -
        twoPotGammaMatrix z v₁ v₂ α 0 1 * twoPotGammaMatrix z v₁ v₂ α 1 0 := by
  rw [twoPotGammaDet_def, Matrix.det_fin_two]

private lemma inner_pointResolventCLM_star {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (u w : L2Real) :
    ⟪pointResolventCLM (star z) α u, w⟫_ℂ = ⟪u, pointResolventCLM z α w⟫_ℂ := by
  have hstar : (star z).im ≠ 0 := by simp [hz]
  rw [← pointMomentum_subInv_eq hz α, ← pointMomentum_subInv_eq hstar α,
    ← LinearPMap.adjoint_subInv (isSelfAdjoint_pointMomentum α) z,
    ContinuousLinearMap.adjoint_inner_left]

/-- Hermitian conjugate symmetry `Γ*(z̄) = Γ(z)` for nonreal `z` (Theorem `thm3.5`, line 721). -/
theorem conjTranspose_twoPotGammaMatrix_star {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Real) (α : ℝ) :
    (twoPotGammaMatrix (star z) v₁ v₂ α).conjTranspose = twoPotGammaMatrix z v₁ v₂ α := by
  have hs_fold (w : ℂ) :
      (if 0 < w.im then (1 : ℂ) else if w.im < 0 then -1 else 0) = imSign w := rfl
  have hp_fold (w : ℂ) : (if 0 < w.im then (1 : ℂ) else 0) = imThetaPos w := rfl
  have hn_fold (w : ℂ) : (if w.im < 0 then (1 : ℂ) else 0) = imThetaNeg w := rfl
  have hs0 := star_imSign_star z
  have htp := star_imThetaPos_star z
  have htn := star_imThetaNeg_star z
  have he1 := star_cexp_I_mul α
  have he2 := star_cexp_neg_I_mul α
  have hr22 : star ⟪v₂, twoPotE2Lp (star z) v₂ α⟫_ℂ = ⟪v₂, twoPotE2Lp z v₂ α⟫_ℂ := by
    rw [star_inner_eq, twoPotE2Lp_def, inner_pointResolventCLM_star hz, ← twoPotE2Lp_def]
  have hr11 : star ⟪v₁, twoPotE1Lp (star z) v₁ α⟫_ℂ = ⟪v₁, twoPotE1Lp z v₁ α⟫_ℂ := by
    rw [star_inner_eq, twoPotE1Lp_def, inner_pointResolventCLM_star hz, ← twoPotE1Lp_def]
  have hr21 : star ⟪v₂, twoPotE1Lp (star z) v₁ α⟫_ℂ = ⟪v₁, twoPotE2Lp z v₂ α⟫_ℂ := by
    rw [star_inner_eq, twoPotE1Lp_def, inner_pointResolventCLM_star hz, ← twoPotE2Lp_def]
  have hr12 : star ⟪v₁, twoPotE2Lp (star z) v₂ α⟫_ℂ = ⟪v₂, twoPotE1Lp z v₁ α⟫_ℂ := by
    rw [star_inner_eq, twoPotE2Lp_def, inner_pointResolventCLM_star hz, ← twoPotE1Lp_def]
  ext i j; fin_cases i <;> fin_cases j
  · change star (twoPotGammaMatrix (star z) v₁ v₂ α 0 0) = twoPotGammaMatrix z v₁ v₂ α 0 0
    dsimp only [twoPotGammaMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hs_fold (star z), hs_fold z, star_star]
    simp only [star_mul, star_sub, star_add, star_div₀, star_ofNat, hs0, he1, he2, star_I_eq,
      hr22, star_inner_eq]; ring
  · change star (twoPotGammaMatrix (star z) v₁ v₂ α 1 0) = twoPotGammaMatrix z v₁ v₂ α 0 1
    dsimp only [twoPotGammaMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hn_fold (star z), hp_fold z, star_star]
    simp only [star_mul, star_sub, star_add, star_neg, star_div₀, star_ofNat, htn, he1, star_I_eq,
      hr21, star_inner_eq]; ring
  · change star (twoPotGammaMatrix (star z) v₁ v₂ α 0 1) = twoPotGammaMatrix z v₁ v₂ α 1 0
    dsimp only [twoPotGammaMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hp_fold (star z), hn_fold z, star_star]
    simp only [star_mul, star_add, star_div₀, star_ofNat, htp, he2, star_I_eq, hr12,
      star_inner_eq]; ring
  · change star (twoPotGammaMatrix (star z) v₁ v₂ α 1 1) = twoPotGammaMatrix z v₁ v₂ α 1 1
    dsimp only [twoPotGammaMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hs_fold (star z), hs_fold z, star_star]
    simp only [star_mul, star_sub, star_add, star_neg, star_div₀, star_ofNat, hs0, star_I_eq,
      hr11, star_inner_eq]; ring

/-- Conjugate symmetry `conj(γ(z̄)) = γ(z)` for nonreal `z` (Theorem `thm3.5`, line 722). -/
theorem star_twoPotGammaDet_star {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Real) (α : ℝ) :
    star (twoPotGammaDet (star z) v₁ v₂ α) = twoPotGammaDet z v₁ v₂ α := by
  rw [twoPotGammaDet_def, ← Matrix.det_conjTranspose, conjTranspose_twoPotGammaMatrix_star hz,
    ← twoPotGammaDet_def]

end TwoPotentialBasisAndGamma

/-! ### Asymptotics of `γ(z)`, self-adjointness of `A(v₁, v₂, α)`, and Theorem 3.5 -/

section AsymptoticsAndSelfAdjointness

private lemma norm_pointW_eq_one {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) : ‖pointW z α‖ = 1 := by
  rcases hz.lt_or_gt with hneg | hpos
  · rw [pointW_apply_neg hneg, Complex.norm_exp]; simp
  · rw [pointW_apply_pos hpos, norm_one]

private lemma norm_twoPotE0Lp_eq {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    ‖twoPotE0Lp z α‖ = 1 / Real.sqrt (2 * |z.im|) := by
  rw [twoPotE0Lp_def, norm_smul, norm_pointW_eq_one hz α, one_mul, norm_freeGreen_eq hz]

private lemma norm_pointResolventCLM_le {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    ‖pointResolventCLM z α‖ ≤ |z.im|⁻¹ := by
  have hz_res := (isSelfAdjoint_pointMomentum α).mem_resolventSet_of_im_ne_zero hz
  rw [← pointMomentum_subInv_eq hz α, LinearPMap.norm_subInv hz_res]
  exact (isSelfAdjoint_pointMomentum α).norm_resolvent_le hz

private lemma tendsto_inv_sqrt_two_mul_atTop :
    Tendsto (fun t : ℝ ↦ 1 / Real.sqrt (2 * t)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop two_pos tendsto_id))).congr
    fun t ↦ by simp [one_div]

private lemma tendsto_mul_zero_of_norm_le {l : Filter ℂ} {f g : ℂ → ℂ} {M : ℝ}
    (hf : ∀ᶠ z in l, ‖f z‖ ≤ M) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun z ↦ f z * g z) l (𝓝 0) := by
  have hmaj : Tendsto (fun z ↦ M * ‖g z‖) l (𝓝 0) := by simpa using hg.norm.const_mul M
  exact squeeze_zero_norm' (hf.mono fun z hz ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)) hmaj

/-- **Asymptotic `γ(z) → -4` as `|Im z| → ∞`** (`paper_DN_en_05.tex` line 781). -/
theorem tendsto_twoPotGammaDet_abs_im_atTop (v₁ v₂ : L2Real) (α : ℝ) :
    Tendsto (fun z : ℂ ↦ twoPotGammaDet z v₁ v₂ α)
      (Filter.comap (fun z : ℂ ↦ |z.im|) atTop) (𝓝 (-4)) := by
  let F : Filter ℂ := Filter.comap (fun z : ℂ ↦ |z.im|) atTop
  have hev_ne : ∀ᶠ z : ℂ in F, z.im ≠ 0 := by
    rw [Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht z hzt
    exact abs_pos.1 (hzt ▸ lt_of_lt_of_le one_pos ht)
  have he0R (u : L2Real) : Tendsto (fun z : ℂ ↦ ⟪u, twoPotE0Lp z α⟫_ℂ) F (𝓝 0) := by
    have hmaj : Tendsto (fun t : ℝ ↦ ‖u‖ * (1 / Real.sqrt (2 * t))) atTop (𝓝 0) := by
      simpa using tendsto_inv_sqrt_two_mul_atTop.const_mul ‖u‖
    exact squeeze_zero_norm' (hev_ne.mono fun z hz ↦
      (norm_inner_le_norm _ _).trans_eq (by rw [norm_twoPotE0Lp_eq hz α]; rfl))
      (hmaj.comp tendsto_comap)
  have he0L (u : L2Real) : Tendsto (fun z : ℂ ↦ ⟪twoPotE0Lp (star z) α, u⟫_ℂ) F (𝓝 0) := by
    have hmaj : Tendsto (fun t : ℝ ↦ ‖u‖ * (1 / Real.sqrt (2 * t))) atTop (𝓝 0) := by
      simpa using tendsto_inv_sqrt_two_mul_atTop.const_mul ‖u‖
    refine squeeze_zero_norm' (hev_ne.mono fun z hz ↦ ?_) (hmaj.comp tendsto_comap)
    have hzs : (star z).im ≠ 0 := by simp [hz]
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [norm_twoPotE0Lp_eq hzs α, mul_comm]; simp
  have hres (u w : L2Real) : Tendsto (fun z : ℂ ↦ ⟪u, pointResolventCLM z α w⟫_ℂ) F (𝓝 0) := by
    have hmaj : Tendsto (fun t : ℝ ↦ ‖u‖ * ‖w‖ * t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (‖u‖ * ‖w‖)
    refine squeeze_zero_norm' (hev_ne.mono fun z hz ↦ ?_) (hmaj.comp tendsto_comap)
    calc ‖⟪u, pointResolventCLM z α w⟫_ℂ‖
        ≤ ‖u‖ * (‖pointResolventCLM z α‖ * ‖w‖) :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ ‖u‖ * (|z.im|⁻¹ * ‖w‖) := by gcongr; exact norm_pointResolventCLM_le hz α
      _ = ‖u‖ * ‖w‖ * |z.im|⁻¹ := by ring
  let r00 : ℂ → ℂ := fun z ↦ 2 * I * (Complex.exp (I * α) * ⟪twoPotE0Lp (star z) α, v₂⟫_ℂ -
      Complex.exp (-I * α) * ⟪v₂, twoPotE0Lp z α⟫_ℂ - (I / 2) * ⟪v₂, twoPotE2Lp z v₂ α⟫_ℂ)
  let r01 : ℂ → ℂ := fun z ↦ 2 * I * (⟪twoPotE0Lp (star z) α, v₂⟫_ℂ +
      Complex.exp (-I * α) * ⟪v₁, twoPotE0Lp z α⟫_ℂ + (I / 2) * ⟪v₁, twoPotE2Lp z v₂ α⟫_ℂ)
  let r10 : ℂ → ℂ := fun z ↦ -2 * I * (Complex.exp (I * α) * ⟪twoPotE0Lp (star z) α, v₁⟫_ℂ +
      ⟪v₂, twoPotE0Lp z α⟫_ℂ - (I / 2) * ⟪v₂, twoPotE1Lp z v₁ α⟫_ℂ)
  let r11 : ℂ → ℂ := fun z ↦ -2 * I * (⟪twoPotE0Lp (star z) α, v₁⟫_ℂ -
      ⟪v₁, twoPotE0Lp z α⟫_ℂ + (I / 2) * ⟪v₁, twoPotE1Lp z v₁ α⟫_ℂ)
  have hr00 : Tendsto r00 F (𝓝 0) := by
    simpa [r00, twoPotE2Lp_def] using
      ((((he0L v₂).const_mul _).sub ((he0R v₂).const_mul _)).sub
        ((hres v₂ v₂).const_mul _)).const_mul (2 * I)
  have hr01 : Tendsto r01 F (𝓝 0) := by
    simpa [r01, twoPotE2Lp_def] using
      (((he0L v₂).add ((he0R v₁).const_mul _)).add
        ((hres v₁ v₂).const_mul _)).const_mul (2 * I)
  have hr10 : Tendsto r10 F (𝓝 0) := by
    simpa [r10, twoPotE1Lp_def] using
      ((((he0L v₁).const_mul _).add (he0R v₂)).sub
        ((hres v₂ v₁).const_mul _)).const_mul (-2 * I)
  have hr11 : Tendsto r11 F (𝓝 0) := by
    simpa [r11, twoPotE1Lp_def] using
      (((he0L v₁).sub (he0R v₁)).add ((hres v₁ v₁).const_mul _)).const_mul (-2 * I)
  let s : ℂ → ℂ := fun z ↦ if 0 < z.im then 1 else -1
  let θp : ℂ → ℂ := fun z ↦ if 0 < z.im then 1 else 0
  let θm : ℂ → ℂ := fun z ↦ if z.im < 0 then 1 else 0
  have hs_bdd : ∀ᶠ z in F, ‖2 * I * s z‖ ≤ 2 := .of_forall fun z ↦ by
    by_cases h : 0 < z.im <;> simp [s, h]
  have hθp_bdd : ∀ᶠ z in F, ‖4 * I * Complex.exp (-I * α) * θp z‖ ≤ 4 := .of_forall fun z ↦ by
    by_cases h : 0 < z.im <;> simp [θp, h, Complex.norm_exp]
  have hθm_bdd : ∀ᶠ z in F, ‖4 * I * Complex.exp (I * α) * θm z‖ ≤ 4 := .of_forall fun z ↦ by
    by_cases h : z.im < 0 <;> simp [θm, h, Complex.norm_exp]
  have hrem : Tendsto (fun z ↦ -4 + ((2 * I * s z) * r00 z + (2 * I * s z) * r11 z +
      r00 z * r11 z - (4 * I * Complex.exp (-I * α) * θp z) * r10 z +
      (4 * I * Complex.exp (I * α) * θm z) * r01 z - r01 z * r10 z)) F (𝓝 (-4)) := by
    have h0 := ((((tendsto_mul_zero_of_norm_le hs_bdd hr00).add
      (tendsto_mul_zero_of_norm_le hs_bdd hr11)).add (by simpa using hr00.mul hr11)).sub
      (tendsto_mul_zero_of_norm_le hθp_bdd hr10)).add
      (tendsto_mul_zero_of_norm_le hθm_bdd hr01) |>.sub (by simpa using hr01.mul hr10)
    simpa using tendsto_const_nhds.add h0
  refine hrem.congr' (hev_ne.mono fun z hz ↦ ?_)
  have hs_eq : (if 0 < z.im then (1 : ℂ) else if z.im < 0 then -1 else 0) = s z := by
    rcases hz.lt_or_gt with hneg | hpos <;> simp [s, *, not_lt.2 (le_of_lt _)]
  have hss : (s z) ^ 2 = 1 := by by_cases h : 0 < z.im <;> simp [s, h]
  have hθ0 : θp z * θm z = 0 := by
    rcases hz.lt_or_gt with hneg | hpos <;> simp [θp, θm, *, not_lt.2 (le_of_lt _)]
  dsimp only
  rw [twoPotGammaDet_eq]
  simp only [twoPotGammaMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hs_eq]
  dsimp only [r00, r01, r10, r11, θp, θm]
  linear_combination
    -4 * s z ^ 2 * Complex.I_mul_I + 4 * hss -
      16 * (I * I) * Complex.exp (-I * α) * Complex.exp (I * α) * hθ0

/-- Asymptotic `γ(i y) → -4` along `y → +∞`. -/
theorem tendsto_twoPotGammaDet_I_mul_atTop (v₁ v₂ : L2Real) (α : ℝ) :
    Tendsto (fun y : ℝ ↦ twoPotGammaDet (I * y) v₁ v₂ α) atTop (𝓝 (-4)) := by
  refine (tendsto_twoPotGammaDet_abs_im_atTop v₁ v₂ α).comp (Filter.tendsto_comap_iff.2 ?_)
  refine tendsto_id.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
  simp [abs_of_nonneg hy]

/-- Asymptotic `γ(-i y) → -4` along `y → +∞`. -/
theorem tendsto_twoPotGammaDet_neg_I_mul_atTop (v₁ v₂ : L2Real) (α : ℝ) :
    Tendsto (fun y : ℝ ↦ twoPotGammaDet (-I * y) v₁ v₂ α) atTop (𝓝 (-4)) := by
  refine (tendsto_twoPotGammaDet_abs_im_atTop v₁ v₂ α).comp (Filter.tendsto_comap_iff.2 ?_)
  refine tendsto_id.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
  simp [abs_of_nonneg hy]

/-- System matrix `A_sys(z) = !![γ₁₁, -γ₀₁; -γ₁₀, γ₀₀]` from `(3.34)` (lines 760–778). -/
def twoPotSysMatrix (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![twoPotGammaMatrix z v₁ v₂ α 1 1, -twoPotGammaMatrix z v₁ v₂ α 0 1;
     -twoPotGammaMatrix z v₁ v₂ α 1 0, twoPotGammaMatrix z v₁ v₂ α 0 0]

/-- Definitional unfolding of `twoPotSysMatrix`. -/
theorem twoPotSysMatrix_def (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotSysMatrix z v₁ v₂ α =
      !![twoPotGammaMatrix z v₁ v₂ α 1 1, -twoPotGammaMatrix z v₁ v₂ α 0 1;
         -twoPotGammaMatrix z v₁ v₂ α 1 0, twoPotGammaMatrix z v₁ v₂ α 0 0] := by rfl

private lemma det_twoPotSysMatrix (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    (twoPotSysMatrix z v₁ v₂ α).det = twoPotGammaDet z v₁ v₂ α := by
  rw [twoPotSysMatrix_def, Matrix.det_fin_two, twoPotGammaDet_eq]
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma twoPotSysMatrix_mul_gamma (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotSysMatrix z v₁ v₂ α * twoPotGammaMatrix z v₁ v₂ α =
      twoPotGammaDet z v₁ v₂ α • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [twoPotSysMatrix_def, twoPotGammaDet_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma pointResolventCLM_mem_h1Split {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (g : L2Real) :
    pointResolventCLM z α g ∈ h1SplitSubmodule :=
  ((mem_pointMomentum_domain_iff α).1 (pointResolventCLM_mem_domain hz α g)).1

private lemma twoPotE0Lp_mem_h1Split {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    twoPotE0Lp z α ∈ h1SplitSubmodule := by
  rw [twoPotE0Lp_def]; exact h1SplitSubmodule.smul_mem _ (freeGreenLp_mem_h1Split hz)

private lemma splitWeakDeriv_twoPotE0Lp_sub {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    I • splitWeakDeriv ⟨twoPotE0Lp z α, twoPotE0Lp_mem_h1Split hz α⟩ -
      z • twoPotE0Lp z α = 0 := by
  rw [show (⟨twoPotE0Lp z α, twoPotE0Lp_mem_h1Split hz α⟩ : h1SplitSubmodule) =
      pointW z α • ⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩ from Subtype.ext rfl,
    map_smul, splitWeakDeriv_freeGreenLp hz, twoPotE0Lp_def, smul_comm I (pointW z α),
    smul_smul I (-I * z), smul_smul (pointW z α), smul_smul z (pointW z α)]
  have hzI : pointW z α * (I * (-I * z)) = z * pointW z α := by
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hzI, sub_self]

private lemma splitTraceMinus_twoPotE0Lp {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    splitTraceMinus ⟨twoPotE0Lp z α, twoPotE0Lp_mem_h1Split hz α⟩ =
      if 0 < z.im then I else 0 := by
  rw [show (⟨twoPotE0Lp z α, twoPotE0Lp_mem_h1Split hz α⟩ : h1SplitSubmodule) =
      pointW z α • ⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩ from Subtype.ext rfl,
    map_smul, smul_eq_mul, freeGreenLp_traceMinus hz]
  rcases hz.lt_or_gt with hneg | hpos <;> simp [*, not_lt.2 (le_of_lt _)]

private lemma splitTracePlus_twoPotE0Lp {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) :
    splitTracePlus ⟨twoPotE0Lp z α, twoPotE0Lp_mem_h1Split hz α⟩ =
      if z.im < 0 then -I * Complex.exp (I * α) else 0 := by
  rw [show (⟨twoPotE0Lp z α, twoPotE0Lp_mem_h1Split hz α⟩ : h1SplitSubmodule) =
      pointW z α • ⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩ from Subtype.ext rfl,
    map_smul, smul_eq_mul, freeGreenLp_tracePlus hz]
  rcases hz.lt_or_gt with hneg | hpos <;> simp [*, not_lt.2 (le_of_lt _), mul_comm]

private lemma splitTraceMinus_pointResolventCLM {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (g : L2Real) :
    splitTraceMinus ⟨pointResolventCLM z α g, pointResolventCLM_mem_h1Split hz α g⟩ =
      ⟪twoPotE0Lp (star z) α, g⟫_ℂ := by
  have hzs : (star z).im ≠ 0 := by simp [hz]
  let uH : h1SplitSubmodule := ⟨pointResolventCLM z α g, pointResolventCLM_mem_h1Split hz α g⟩
  let φH : h1SplitSubmodule := ⟨twoPotE0Lp (star z) α, twoPotE0Lp_mem_h1Split hzs α⟩
  have hbc : splitTracePlus uH = Complex.exp (I * α) * splitTraceMinus uH :=
    ((mem_pointMomentum_domain_iff α).1 (pointResolventCLM_mem_domain hz α g)).2
  have hu_eq : I • splitWeakDeriv uH - z • (uH : L2Real) = g := by
    have hsub := pointMomentum_apply_pointResolventCLM_sub hz α g
    rwa [pointMomentum_apply] at hsub
  have hφ_eq : I • splitWeakDeriv φH = (star z) • (φH : L2Real) :=
    sub_eq_zero.1 (splitWeakDeriv_twoPotE0Lp_sub hzs α)
  have hgr := greenFormulaSplit uH φH
  have hL : ⟪(φH : L2Real), I • splitWeakDeriv uH⟫_ℂ -
      ⟪I • splitWeakDeriv φH, (uH : L2Real)⟫_ℂ = ⟪twoPotE0Lp (star z) α, g⟫_ℂ := by
    rw [hφ_eq, inner_smul_left, ← Complex.star_def, star_star, ← inner_smul_right,
      ← inner_sub_right, hu_eq]
  have hjump : splitTraceMinus φH - Complex.exp (-I * α) * splitTracePlus φH = I := by
    rw [show φH = ⟨(pointE1_memLp (star z) α).toLp (pointE1 (star z) α),
      pointE1_mem_h1Split hzs α⟩ from Subtype.ext (twoPotE0Lp_eq_toLp (star z) α)]
    exact pointE1_jump hzs α
  have hstar_j := congrArg star hjump
  rw [star_sub, star_mul, star_cexp_neg_I_mul, mul_comm (star (splitTracePlus φH)),
    star_I_eq] at hstar_j
  have hR : I * (splitTraceMinus uH * star (splitTraceMinus φH) -
      splitTracePlus uH * star (splitTracePlus φH)) = splitTraceMinus uH := by
    rw [hbc]
    calc I * (splitTraceMinus uH * star (splitTraceMinus φH) -
            Complex.exp (I * α) * splitTraceMinus uH * star (splitTracePlus φH))
        = splitTraceMinus uH * (I * (star (splitTraceMinus φH) -
            Complex.exp (I * α) * star (splitTracePlus φH))) := by ring
      _ = splitTraceMinus uH * (I * (-I)) := by rw [hstar_j]
      _ = splitTraceMinus uH := by ring_nf; simp [Complex.I_sq]
  rw [hL, hR] at hgr; exact hgr.symm

private lemma splitTracePlus_pointResolventCLM {z : ℂ} (hz : z.im ≠ 0) (α : ℝ) (g : L2Real) :
    splitTracePlus ⟨pointResolventCLM z α g, pointResolventCLM_mem_h1Split hz α g⟩ =
      Complex.exp (I * α) * ⟪twoPotE0Lp (star z) α, g⟫_ℂ := by
  rw [((mem_pointMomentum_domain_iff α).1 (pointResolventCLM_mem_domain hz α g)).2,
    splitTraceMinus_pointResolventCLM hz α g]

private lemma twoPotAnsatz_eq_pointResolvent (z : ℂ) (v₁ v₂ h : L2Real) (α : ℝ)
    (c : Fin 2 → ℂ) :
    pointResolventCLM z α h - c 0 • twoPotCalELp 0 z v₁ v₂ α -
        c 1 • twoPotCalELp 1 z v₁ v₂ α =
      pointResolventCLM z α (h - c 0 • v₁ - c 1 • v₂) +
        (-2 * I * (c 0 - Complex.exp (-I * α) * c 1)) • twoPotE0Lp z α := by
  rw [twoPotCalELp_zero, twoPotCalELp_one, twoPotE1Lp_def, twoPotE2Lp_def, map_sub, map_sub,
    map_smul, map_smul]; module

private lemma twoPotAnsatz_mem_h1Split {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ h : L2Real) (α : ℝ)
    (c : Fin 2 → ℂ) :
    pointResolventCLM z α h - c 0 • twoPotCalELp 0 z v₁ v₂ α -
      c 1 • twoPotCalELp 1 z v₁ v₂ α ∈ h1SplitSubmodule := by
  rw [twoPotAnsatz_eq_pointResolvent]
  exact h1SplitSubmodule.add_mem (pointResolventCLM_mem_h1Split hz α _)
    (h1SplitSubmodule.smul_mem _ (twoPotE0Lp_mem_h1Split hz α))

private lemma twoPotAnsatz_identities {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ h : L2Real) (α : ℝ)
    (c : Fin 2 → ℂ) :
    let ψ := pointResolventCLM z α h - c 0 • twoPotCalELp 0 z v₁ v₂ α -
      c 1 • twoPotCalELp 1 z v₁ v₂ α
    let ψH : h1SplitSubmodule := ⟨ψ, twoPotAnsatz_mem_h1Split hz v₁ v₂ h α c⟩
    (-2 * I) * (c 0 - realPsiMinus v₁ ψH) =
        (twoPotSysMatrix z v₁ v₂ α *ᵥ c) 0 - ⟪twoPotCalELp 0 (star z) v₁ v₂ α, h⟫_ℂ ∧
      (2 * I) * (c 1 - realPsiPlus v₂ ψH) =
        (twoPotSysMatrix z v₁ v₂ α *ᵥ c) 1 - ⟪twoPotCalELp 1 (star z) v₁ v₂ α, h⟫_ℂ ∧
      splitTracePlus ψH - Complex.exp (I * α) * splitTraceMinus ψH =
        2 * (c 1 - Complex.exp (I * α) * c 0) ∧
      I • splitWeakDeriv ψH - z • ψ = h - c 0 • v₁ - c 1 • v₂ := by
  intro ψ ψH
  let w : L2Real := h - c 0 • v₁ - c 1 • v₂
  let μ : ℂ := -2 * I * (c 0 - Complex.exp (-I * α) * c 1)
  have hψ_rw : ψ = pointResolventCLM z α w + μ • twoPotE0Lp z α :=
    twoPotAnsatz_eq_pointResolvent z v₁ v₂ h α c
  have hψH_eq : ψH = ⟨pointResolventCLM z α w, pointResolventCLM_mem_h1Split hz α w⟩ +
      μ • ⟨twoPotE0Lp z α, twoPotE0Lp_mem_h1Split hz α⟩ := Subtype.ext hψ_rw
  have htrM : splitTraceMinus ψH = ⟪twoPotE0Lp (star z) α, w⟫_ℂ +
      μ * (if 0 < z.im then I else 0) := by
    rw [hψH_eq, map_add, map_smul, smul_eq_mul, splitTraceMinus_pointResolventCLM hz α w,
      splitTraceMinus_twoPotE0Lp hz α]
  have htrP : splitTracePlus ψH = Complex.exp (I * α) * ⟪twoPotE0Lp (star z) α, w⟫_ℂ +
      μ * (if z.im < 0 then -I * Complex.exp (I * α) else 0) := by
    rw [hψH_eq, map_add, map_smul, smul_eq_mul, splitTracePlus_pointResolventCLM hz α w,
      splitTracePlus_twoPotE0Lp hz α]
  have hin_w : ⟪twoPotE0Lp (star z) α, w⟫_ℂ = ⟪twoPotE0Lp (star z) α, h⟫_ℂ -
      c 0 * ⟪twoPotE0Lp (star z) α, v₁⟫_ℂ - c 1 * ⟪twoPotE0Lp (star z) α, v₂⟫_ℂ := by
    dsimp only [w]; rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right]
  have hin_ψ (u : L2Real) : ⟪u, ψ⟫_ℂ =
      ⟪pointResolventCLM (star z) α u, h⟫_ℂ - c 0 * ⟪u, pointResolventCLM z α v₁⟫_ℂ -
        c 1 * ⟪u, pointResolventCLM z α v₂⟫_ℂ + μ * ⟪u, twoPotE0Lp z α⟫_ℂ := by
    rw [hψ_rw, inner_add_right, inner_smul_right]; dsimp only [w]
    rw [map_sub, map_sub, map_smul, map_smul, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_pointResolventCLM_star hz]
  have hin_cal0 : ⟪twoPotCalELp 0 (star z) v₁ v₂ α, h⟫_ℂ =
      ⟪pointResolventCLM (star z) α v₁, h⟫_ℂ - 2 * I * ⟪twoPotE0Lp (star z) α, h⟫_ℂ := by
    rw [twoPotCalELp_zero, twoPotE1Lp_def, inner_add_left, inner_smul_left, ← Complex.star_def,
      star_mul, star_I_eq, star_ofNat]; ring
  have hin_cal1 : ⟪twoPotCalELp 1 (star z) v₁ v₂ α, h⟫_ℂ =
      ⟪pointResolventCLM (star z) α v₂, h⟫_ℂ +
        2 * I * Complex.exp (I * α) * ⟪twoPotE0Lp (star z) α, h⟫_ℂ := by
    rw [twoPotCalELp_one, twoPotE2Lp_def, inner_sub_left, inner_smul_left, ← Complex.star_def,
      star_mul, star_mul, star_I_eq, star_ofNat, star_cexp_neg_I_mul]; ring
  have he_ne : Complex.exp (I * (α : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [realPsiMinus_def, show (ψH : L2Real) = ψ from rfl, htrM, hin_w, hin_ψ v₁, hin_cal0,
      twoPotSysMatrix_def]
    simp only [twoPotGammaMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, twoPotE1Lp_def, twoPotE2Lp_def]
    dsimp only [μ]
    rcases hz.lt_or_gt with hneg | hpos
    · simp only [hneg, not_lt.2 hneg.le, ↓reduceIte]; ring_nf
      simp only [Complex.I_sq, I_pow_three]; ring
    · simp only [hpos, ↓reduceIte]; ring_nf; simp only [Complex.I_sq, I_pow_three]; ring
  · rw [realPsiPlus_def, show (ψH : L2Real) = ψ from rfl, htrP, hin_w, hin_ψ v₂, hin_cal1,
      twoPotSysMatrix_def]
    simp only [twoPotGammaMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, twoPotE1Lp_def, twoPotE2Lp_def]
    dsimp only [μ]
    rcases hz.lt_or_gt with hneg | hpos
    · simp only [hneg, not_lt.2 hneg.le, ↓reduceIte, neg_mul, Complex.exp_neg]
      field_simp [he_ne]; ring_nf; simp only [Complex.I_sq, I_pow_three]; ring
    · simp only [hpos, not_lt.2 hpos.le, ↓reduceIte, neg_mul, Complex.exp_neg]
      field_simp [he_ne]; ring_nf; simp only [Complex.I_sq, I_pow_three]; ring
  · rw [htrP, htrM]; dsimp only [μ]
    rcases hz.lt_or_gt with hneg | hpos
    · simp only [hneg, not_lt.2 hneg.le, ↓reduceIte, neg_mul, Complex.exp_neg]
      field_simp [he_ne]; ring_nf; simp only [Complex.I_sq]; ring
    · simp only [hpos, not_lt.2 hpos.le, ↓reduceIte, neg_mul, Complex.exp_neg]
      field_simp [he_ne]; ring_nf; simp only [Complex.I_sq]; ring
  · have hu0 := pointMomentum_apply_pointResolventCLM_sub hz α w
    rw [pointMomentum_apply] at hu0
    have he0 := splitWeakDeriv_twoPotE0Lp_sub hz α
    rw [hψH_eq, hψ_rw, map_add, map_smul, smul_add, smul_add, smul_comm I μ, smul_comm z μ]
    linear_combination (norm := module) hu0 + μ • he0

private lemma twoPotAnsatz_solves_of_sys {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ h : L2Real) (α : ℝ)
    (c : Fin 2 → ℂ) (hsys : twoPotSysMatrix z v₁ v₂ α *ᵥ c =
      ![⟪twoPotCalELp 0 (star z) v₁ v₂ α, h⟫_ℂ, ⟪twoPotCalELp 1 (star z) v₁ v₂ α, h⟫_ℂ]) :
    let ψ := pointResolventCLM z α h - c 0 • twoPotCalELp 0 z v₁ v₂ α -
      c 1 • twoPotCalELp 1 z v₁ v₂ α
    let ψH : h1SplitSubmodule := ⟨ψ, twoPotAnsatz_mem_h1Split hz v₁ v₂ h α c⟩
    realPsiMinus v₁ ψH = c 0 ∧ realPsiPlus v₂ ψH = c 1 ∧
      ∃ hdom : ψ ∈ (nonlocalMomentum v₁ v₂ α).domain,
        nonlocalMomentum v₁ v₂ α ⟨ψ, hdom⟩ - z • ψ = h := by
  intro ψ ψH
  obtain ⟨hid0, hid1, hjump, hderiv⟩ := twoPotAnsatz_identities hz v₁ v₂ h α c
  have hsys0 : (twoPotSysMatrix z v₁ v₂ α *ᵥ c) 0 = ⟪twoPotCalELp 0 (star z) v₁ v₂ α, h⟫_ℂ := by
    rw [hsys]; rfl
  have hsys1 : (twoPotSysMatrix z v₁ v₂ α *ᵥ c) 1 = ⟪twoPotCalELp 1 (star z) v₁ v₂ α, h⟫_ℂ := by
    rw [hsys]; rfl
  rw [hsys0, sub_self] at hid0; rw [hsys1, sub_self] at hid1
  have hm2I_ne : (-2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have h2I_ne : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hc0 : realPsiMinus v₁ ψH = c 0 :=
    (sub_eq_zero.1 ((mul_eq_zero.1 hid0).resolve_left hm2I_ne)).symm
  have hc1 : realPsiPlus v₂ ψH = c 1 :=
    (sub_eq_zero.1 ((mul_eq_zero.1 hid1).resolve_left h2I_ne)).symm
  have hdom : ψ ∈ (nonlocalMomentum v₁ v₂ α).domain := by
    refine mem_nonlocalMomentum_domain_iff.2 ⟨ψH.2, ?_⟩
    have hm_def := realPsiMinus_def v₁ ψH; have hp_def := realPsiPlus_def v₂ ψH
    rw [hc0] at hm_def; rw [hc1] at hp_def
    dsimp only [ψH, ψ] at hm_def hp_def hjump ⊢
    linear_combination -hjump - 2 * hp_def + 2 * Complex.exp (I * α) * hm_def
  refine ⟨hc0, hc1, hdom, ?_⟩
  rw [nonlocalMomentum_apply ⟨ψ, hdom⟩ ψH.2, nonlocalMaxMomentum_def,
    ← realPsiMinus_def, ← realPsiPlus_def, hc0, hc1]
  linear_combination (norm := module) hderiv

/-- Bounded resolvent operator `R_z(v₁, v₂, α)` (`(3.30d)`–`(3.31d)`). -/
def twoPotResolventCLM (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) : L2Real →L[ℂ] L2Real :=
  pointResolventCLM z α - (twoPotGammaDet z v₁ v₂ α)⁻¹ •
    ∑ j : Fin 2, ∑ k : Fin 2,
      twoPotGammaMatrix z v₁ v₂ α j k •
        (innerSL ℂ (twoPotCalELp k (star z) v₁ v₂ α)).smulRight (twoPotCalELp j z v₁ v₂ α)

/-- Definitional unfolding of `twoPotResolventCLM`. -/
theorem twoPotResolventCLM_def (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotResolventCLM z v₁ v₂ α =
      pointResolventCLM z α - (twoPotGammaDet z v₁ v₂ α)⁻¹ •
        ∑ j : Fin 2, ∑ k : Fin 2,
          twoPotGammaMatrix z v₁ v₂ α j k •
            (innerSL ℂ (twoPotCalELp k (star z) v₁ v₂ α)).smulRight
              (twoPotCalELp j z v₁ v₂ α) := by rfl

private lemma twoPotResolventCLM_eq_ansatz (z : ℂ) (v₁ v₂ h : L2Real) (α : ℝ) :
    let b : Fin 2 → ℂ :=
      ![⟪twoPotCalELp 0 (star z) v₁ v₂ α, h⟫_ℂ, ⟪twoPotCalELp 1 (star z) v₁ v₂ α, h⟫_ℂ]
    let c : Fin 2 → ℂ := (twoPotGammaDet z v₁ v₂ α)⁻¹ • (twoPotGammaMatrix z v₁ v₂ α *ᵥ b)
    twoPotResolventCLM z v₁ v₂ α h =
      pointResolventCLM z α h - c 0 • twoPotCalELp 0 z v₁ v₂ α -
        c 1 • twoPotCalELp 1 z v₁ v₂ α := by
  intro b c; rw [twoPotResolventCLM_def]
  simp only [Fin.sum_univ_two]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  dsimp only [c, b, Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [smul_eq_mul]; module

private lemma twoPotResolventCLM_solves_of_det_ne_zero {z : ℂ} (hz : z.im ≠ 0)
    (v₁ v₂ : L2Real) (α : ℝ) (hdet : twoPotGammaDet z v₁ v₂ α ≠ 0) (h : L2Real) :
    ∃ hdom : twoPotResolventCLM z v₁ v₂ α h ∈ (nonlocalMomentum v₁ v₂ α).domain,
      nonlocalMomentum v₁ v₂ α ⟨twoPotResolventCLM z v₁ v₂ α h, hdom⟩ -
        z • twoPotResolventCLM z v₁ v₂ α h = h := by
  let b : Fin 2 → ℂ :=
    ![⟪twoPotCalELp 0 (star z) v₁ v₂ α, h⟫_ℂ, ⟪twoPotCalELp 1 (star z) v₁ v₂ α, h⟫_ℂ]
  let c : Fin 2 → ℂ := (twoPotGammaDet z v₁ v₂ α)⁻¹ • (twoPotGammaMatrix z v₁ v₂ α *ᵥ b)
  have hsys : twoPotSysMatrix z v₁ v₂ α *ᵥ c = b := by
    dsimp only [c]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, twoPotSysMatrix_mul_gamma, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  obtain ⟨_, _, hdom, heq⟩ := twoPotAnsatz_solves_of_sys hz v₁ v₂ h α c hsys
  have hrw := twoPotResolventCLM_eq_ansatz z v₁ v₂ h α
  have hdom' : twoPotResolventCLM z v₁ v₂ α h ∈ (nonlocalMomentum v₁ v₂ α).domain := by
    rw [hrw]; exact hdom
  refine ⟨hdom', ?_⟩
  rw [show (⟨twoPotResolventCLM z v₁ v₂ α h, hdom'⟩ :
      (nonlocalMomentum v₁ v₂ α).domain) = ⟨_, hdom⟩ from Subtype.ext hrw, hrw]
  exact heq

/-- **Theorem `thm3.5` (self-adjointness)**: for all `v₁, v₂ ∈ L²(ℝ; ℂ)` and `α ∈ ℝ`,
`nonlocalMomentum v₁ v₂ α` is self-adjoint in `L²(ℝ; ℂ)`. -/
theorem isSelfAdjoint_nonlocalMomentum (v₁ v₂ : L2Real) (α : ℝ) :
    IsSelfAdjoint (nonlocalMomentum v₁ v₂ α) := by
  have hev :=
    (tendsto_twoPotGammaDet_I_mul_atTop v₁ v₂ α).eventually_ne (by norm_num : (-4 : ℂ) ≠ 0)
  obtain ⟨y, hdet_pos, hy1⟩ := (hev.and (Filter.eventually_ge_atTop (1 : ℝ))).exists
  let z₀ : ℂ := I * y
  have hz₀ : z₀.im ≠ 0 := by
    have him : z₀.im = y := by simp [z₀]
    linarith
  have hzs₀ : (star z₀).im ≠ 0 := by simp [hz₀]
  have hdet_neg : twoPotGammaDet (star z₀) v₁ v₂ α ≠ 0 := fun h0 ↦ hdet_pos <| by
    have hs := star_twoPotGammaDet_star hz₀ v₁ v₂ α; rw [h0, star_zero] at hs; exact hs.symm
  refine isSelfAdjoint_of_surjective_sub_smul (nonlocalMomentum v₁ v₂ α)
    (isFormalAdjoint_nonlocalMomentum v₁ v₂ α) (z := z₀) hz₀
    (fun h ↦ let ⟨hd, heq⟩ := twoPotResolventCLM_solves_of_det_ne_zero hz₀ v₁ v₂ α hdet_pos h
      ⟨⟨_, hd⟩, heq⟩)
    (fun h ↦ let ⟨hd, heq⟩ := twoPotResolventCLM_solves_of_det_ne_zero hzs₀ v₁ v₂ α hdet_neg h
      ⟨⟨_, hd⟩, heq⟩)

/-- Self-adjointness of `singleMomentum v α` deduced from `isSelfAdjoint_nonlocalMomentum`. -/
theorem isSelfAdjoint_singleMomentum_of_nonlocal (v : L2Real) (α : ℝ) :
    IsSelfAdjoint (singleMomentum v α) := by
  rw [singleMomentum_def]; exact isSelfAdjoint_nonlocalMomentum _ _ α

/-- **Theorem `thm3.5` (non-vanishing determinant)**: `twoPotGammaDet z v₁ v₂ α ≠ 0` for nonreal
`z` (`z.im ≠ 0`). -/
theorem twoPotGammaDet_ne_zero {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotGammaDet z v₁ v₂ α ≠ 0 := by
  rw [← det_twoPotSysMatrix]
  intro hdet0
  obtain ⟨c, hc_ne, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  have hsys0 : twoPotSysMatrix z v₁ v₂ α *ᵥ c =
      ![⟪twoPotCalELp 0 (star z) v₁ v₂ α, (0 : L2Real)⟫_ℂ,
        ⟪twoPotCalELp 1 (star z) v₁ v₂ α, (0 : L2Real)⟫_ℂ] := by
    rw [hmul0]; ext i; fin_cases i <;> simp
  obtain ⟨hc0, hc1, hdom, heq⟩ := twoPotAnsatz_solves_of_sys hz v₁ v₂ 0 α c hsys0
  let ψ : L2Real := pointResolventCLM z α 0 - c 0 • twoPotCalELp 0 z v₁ v₂ α -
    c 1 • twoPotCalELp 1 z v₁ v₂ α
  have hz_res := (isSelfAdjoint_nonlocalMomentum v₁ v₂ α).mem_resolventSet_of_im_ne_zero hz
  have hψ0 : ψ = 0 := by
    have hsub := LinearPMap.subInv_apply_sub hz_res ⟨ψ, hdom⟩
    change (nonlocalMomentum v₁ v₂ α).subInv z
      (nonlocalMomentum v₁ v₂ α ⟨ψ, hdom⟩ - z • ψ) = ψ at hsub
    rw [heq, map_zero] at hsub; exact hsub.symm
  have hψH0 : (⟨ψ, twoPotAnsatz_mem_h1Split hz v₁ v₂ 0 α c⟩ : h1SplitSubmodule) = 0 :=
    Subtype.ext hψ0
  change realPsiMinus v₁ ⟨ψ, twoPotAnsatz_mem_h1Split hz v₁ v₂ 0 α c⟩ = c 0 at hc0
  change realPsiPlus v₂ ⟨ψ, twoPotAnsatz_mem_h1Split hz v₁ v₂ 0 α c⟩ = c 1 at hc1
  rw [hψH0, map_zero] at hc0 hc1
  exact hc_ne (funext fun i ↦ by fin_cases i <;> simp [← hc0, ← hc1])

/-- For nonreal `z`, `twoPotResolventCLM z v₁ v₂ α` maps `L²(ℝ; ℂ)` into
`(nonlocalMomentum v₁ v₂ α).domain`. -/
theorem twoPotResolventCLM_mem_domain {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Real) (α : ℝ)
    (h : L2Real) :
    twoPotResolventCLM z v₁ v₂ α h ∈ (nonlocalMomentum v₁ v₂ α).domain :=
  (twoPotResolventCLM_solves_of_det_ne_zero hz v₁ v₂ α
    (twoPotGammaDet_ne_zero hz v₁ v₂ α) h).1

/-- Right-inverse identity `(A(v₁, v₂, α) - z I) (twoPotResolventCLM z v₁ v₂ α h) = h`. -/
theorem nonlocalMomentum_apply_twoPotResolventCLM_sub {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Real)
    (α : ℝ) (h : L2Real) :
    nonlocalMomentum v₁ v₂ α
        ⟨twoPotResolventCLM z v₁ v₂ α h, twoPotResolventCLM_mem_domain hz v₁ v₂ α h⟩ -
      z • twoPotResolventCLM z v₁ v₂ α h = h :=
  (twoPotResolventCLM_solves_of_det_ne_zero hz v₁ v₂ α
    (twoPotGammaDet_ne_zero hz v₁ v₂ α) h).2

/-- **Theorem `thm3.5` (operator resolvent formula)**: for nonreal `z`,
`(nonlocalMomentum v₁ v₂ α).subInv z = twoPotResolventCLM z v₁ v₂ α`. -/
theorem nonlocalMomentum_subInv_eq {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Real) (α : ℝ) :
    (nonlocalMomentum v₁ v₂ α).subInv z = twoPotResolventCLM z v₁ v₂ α :=
  subInv_eq_of_rightInverse
    ((isSelfAdjoint_nonlocalMomentum v₁ v₂ α).mem_resolventSet_of_im_ne_zero hz)
    (twoPotResolventCLM z v₁ v₂ α)
    (twoPotResolventCLM_mem_domain hz v₁ v₂ α)
    (nonlocalMomentum_apply_twoPotResolventCLM_sub hz v₁ v₂ α)

end AsymptoticsAndSelfAdjointness

/-! ### Green's kernel `(3.30d)`–`(3.31d)`, `3 × 3` expansion `(801)`–`(821)`, and Erratum E4 -/

section GreenKernelAndThreeByThreeExpansion

/-- Green's function `G_z(x, y; v₁, v₂, α)` of `nonlocalMomentum v₁ v₂ α` (`(3.31d)`, line 702). -/
def twoPotGreen (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) (x y : ℝ) : ℂ :=
  pointGreen z α x y - (twoPotGammaDet z v₁ v₂ α)⁻¹ *
    ∑ j : Fin 2, ∑ k : Fin 2,
      twoPotCalE j z v₁ v₂ α x * twoPotGammaMatrix z v₁ v₂ α j k *
        star (twoPotCalE k (star z) v₁ v₂ α y)

/-- Definitional unfolding of `twoPotGreen`. -/
theorem twoPotGreen_def (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) (x y : ℝ) :
    twoPotGreen z v₁ v₂ α x y =
      pointGreen z α x y - (twoPotGammaDet z v₁ v₂ α)⁻¹ *
        ∑ j : Fin 2, ∑ k : Fin 2,
          twoPotCalE j z v₁ v₂ α x * twoPotGammaMatrix z v₁ v₂ α j k *
            star (twoPotCalE k (star z) v₁ v₂ α y) := by rfl

private lemma integrable_pointGreen_mul (z : ℂ) (α : ℝ) (h : L2Real) (x : ℝ) :
    Integrable (fun y : ℝ ↦ pointGreen z α x y * (h : ℝ → ℂ) y) volume := by
  have hint_star := ((memLp_freeGreen (star z)).star).integrable_mul (Lp.memLp h)
  have hsum := (integrable_freeGreen_sub_mul z h x).add
    ((hint_star.const_mul (freeGreen z x * pointBeta z α)).congr (.of_forall fun y ↦ by
      dsimp only [Pi.mul_apply, Pi.star_apply]))
  exact hsum.congr (.of_forall fun y ↦ by dsimp only [Pi.add_apply]; rw [pointGreen_def]; ring)

private lemma memLp_twoPotCalE (z : ℂ) (j : Fin 2) (v₁ v₂ : L2Real) (α : ℝ) :
    MemLp (twoPotCalE j z v₁ v₂ α) 2 volume :=
  (Lp.memLp (twoPotCalELp j z v₁ v₂ α)).ae_eq (coeFn_twoPotCalELp z j v₁ v₂ α)

private lemma inner_twoPotCalELp_eq_integral (z : ℂ) (k : Fin 2)
    (v₁ v₂ h : L2Real) (α : ℝ) :
    ⟪twoPotCalELp k (star z) v₁ v₂ α, h⟫_ℂ =
      ∫ y : ℝ, star (twoPotCalE k (star z) v₁ v₂ α y) * (h : ℝ → ℂ) y := by
  rw [← integral_mul_star_eq_inner]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [coeFn_twoPotCalELp (star z) k v₁ v₂ α] with y hy; rw [hy, mul_comm]

/-- Almost-everywhere integral representation of `twoPotResolventCLM z v₁ v₂ α` with kernel
`twoPotGreen z v₁ v₂ α` (`(3.30d)`–`(3.31d)`). -/
theorem twoPotResolventCLM_apply_ae (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ)
    (h : L2Real) :
    ((twoPotResolventCLM z v₁ v₂ α h : L2Real) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : ℝ, twoPotGreen z v₁ v₂ α x y * (h : ℝ → ℂ) y := by
  let b : Fin 2 → ℂ :=
    ![⟪twoPotCalELp 0 (star z) v₁ v₂ α, h⟫_ℂ, ⟪twoPotCalELp 1 (star z) v₁ v₂ α, h⟫_ℂ]
  let c : Fin 2 → ℂ := (twoPotGammaDet z v₁ v₂ α)⁻¹ • (twoPotGammaMatrix z v₁ v₂ α *ᵥ b)
  let u₀ := pointResolventCLM z α h
  let w₀ := c 0 • twoPotCalELp 0 z v₁ v₂ α
  let w₁ := c 1 • twoPotCalELp 1 z v₁ v₂ α
  have hans : twoPotResolventCLM z v₁ v₂ α h = u₀ - w₀ - w₁ :=
    twoPotResolventCLM_eq_ansatz z v₁ v₂ h α
  let g : Fin 2 → ℝ → ℂ := fun k y ↦ star (twoPotCalE k (star z) v₁ v₂ α y) * (h : ℝ → ℂ) y
  have hg_int (k : Fin 2) : Integrable (g k) volume :=
    (((memLp_twoPotCalE (star z) k v₁ v₂ α).star).integrable_mul (Lp.memLp h)).congr
      (.of_forall fun _ ↦ rfl)
  have hb0 : b 0 = ∫ y : ℝ, g 0 y := inner_twoPotCalELp_eq_integral z 0 v₁ v₂ h α
  have hb1 : b 1 = ∫ y : ℝ, g 1 y := inner_twoPotCalELp_eq_integral z 1 v₁ v₂ h α
  filter_upwards [Lp.coeFn_sub (u₀ - w₀) w₁, Lp.coeFn_sub u₀ w₀, pointResolventCLM_apply_ae z α h,
    Lp.coeFn_smul (c 0) (twoPotCalELp 0 z v₁ v₂ α),
    Lp.coeFn_smul (c 1) (twoPotCalELp 1 z v₁ v₂ α),
    coeFn_twoPotCalELp z 0 v₁ v₂ α, coeFn_twoPotCalELp z 1 v₁ v₂ α] with
    x hsub1 hsub0 hpt hsm0 hsm1 hc0 hc1
  rw [hans, hsub1, Pi.sub_apply, hsub0, Pi.sub_apply, hpt]
  dsimp only [w₀, w₁] at hsm0 hsm1 ⊢
  rw [hsm0, Pi.smul_apply, smul_eq_mul, hc0, hsm1, Pi.smul_apply, smul_eq_mul, hc1, sub_sub]
  let a₀ : ℂ := (twoPotGammaDet z v₁ v₂ α)⁻¹ *
    (twoPotCalE 0 z v₁ v₂ α x * twoPotGammaMatrix z v₁ v₂ α 0 0 +
      twoPotCalE 1 z v₁ v₂ α x * twoPotGammaMatrix z v₁ v₂ α 1 0)
  let a₁ : ℂ := (twoPotGammaDet z v₁ v₂ α)⁻¹ *
    (twoPotCalE 0 z v₁ v₂ α x * twoPotGammaMatrix z v₁ v₂ α 0 1 +
      twoPotCalE 1 z v₁ v₂ α x * twoPotGammaMatrix z v₁ v₂ α 1 1)
  have hlin : c 0 * twoPotCalE 0 z v₁ v₂ α x + c 1 * twoPotCalE 1 z v₁ v₂ α x =
      a₀ * b 0 + a₁ * b 1 := by
    dsimp only [c, a₀, a₁, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; ring
  have hg01 : Integrable (fun y : ℝ ↦ a₀ * g 0 y + a₁ * g 1 y) volume :=
    ((hg_int 0).const_mul a₀).add ((hg_int 1).const_mul a₁)
  rw [hlin, hb0, hb1, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← integral_add ((hg_int 0).const_mul a₀) ((hg_int 1).const_mul a₁),
    ← integral_sub (integrable_pointGreen_mul z α h x) hg01]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [g, a₀, a₁]; rw [twoPotGreen_def]; simp only [Fin.sum_univ_two]; ring

/-- **Theorem `thm3.5` (`(3.30d)` integral representation)**: for nonreal `z` and `h ∈ L²(ℝ; ℂ)`,
`((nonlocalMomentum v₁ v₂ α).subInv z h)(x) = ∫ twoPotGreen z v₁ v₂ α x y * h(y) dy` a.e. -/
theorem nonlocalMomentum_subInv_apply_ae {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Real) (α : ℝ)
    (h : L2Real) :
    (((nonlocalMomentum v₁ v₂ α).subInv z h : L2Real) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : ℝ, twoPotGreen z v₁ v₂ α x y * (h : ℝ → ℂ) y := by
  rw [nonlocalMomentum_subInv_eq hz v₁ v₂ α]; exact twoPotResolventCLM_apply_ae z v₁ v₂ α h

private lemma star_pointGreen_star (z : ℂ) (α x y : ℝ) :
    star (pointGreen (star z) α y x) = pointGreen z α x y := by
  rw [pointGreen_def, pointGreen_def, star_add, star_mul, star_mul, star_star, star_star,
    star_freeGreen_conj z (y - x), star_pointBeta_conj z α]
  simp only [neg_sub]; ring

/-- Hermitian kernel symmetry `conj(G_{z̄}(y, x; v₁, v₂, α)) = G_z(x, y; v₁, v₂, α)` (line 820). -/
theorem star_twoPotGreen_star {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Real) (α x y : ℝ) :
    star (twoPotGreen (star z) v₁ v₂ α y x) = twoPotGreen z v₁ v₂ α x y := by
  have hΓ := conjTranspose_twoPotGammaMatrix_star hz v₁ v₂ α
  have h00 : star (twoPotGammaMatrix (star z) v₁ v₂ α 0 0) = twoPotGammaMatrix z v₁ v₂ α 0 0 :=
    congrArg (fun M ↦ M 0 0) hΓ
  have h01 : star (twoPotGammaMatrix (star z) v₁ v₂ α 0 1) = twoPotGammaMatrix z v₁ v₂ α 1 0 :=
    congrArg (fun M ↦ M 1 0) hΓ
  have h10 : star (twoPotGammaMatrix (star z) v₁ v₂ α 1 0) = twoPotGammaMatrix z v₁ v₂ α 0 1 :=
    congrArg (fun M ↦ M 0 1) hΓ
  have h11 : star (twoPotGammaMatrix (star z) v₁ v₂ α 1 1) = twoPotGammaMatrix z v₁ v₂ α 1 1 :=
    congrArg (fun M ↦ M 1 1) hΓ
  rw [twoPotGreen_def, twoPotGreen_def, star_sub, star_pointGreen_star, star_mul, star_inv₀,
    star_twoPotGammaDet_star hz, mul_comm _ (twoPotGammaDet z v₁ v₂ α)⁻¹]
  congr 1; congr 1
  simp only [Fin.sum_univ_two, star_add, star_mul, star_star, h00, h01, h10, h11]; ring

/-- Repaired `3 × 3` coefficient matrix `C(z) = ‖c_{jk}(z)‖_{j,k=0}^2` for the `(E₀, E₁, E₂)`
expansion of `twoPotGreen` (`paper_DN_en_05.tex` Remark `(801)`–`(818)`, see Erratum E4). -/
def twoPotCMatrix (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let Γ := twoPotGammaMatrix z v₁ v₂ α
  !![4 * Γ 0 0 - 4 * Complex.exp (I * α) * Γ 0 1 -
        4 * Complex.exp (-I * α) * Γ 1 0 + 4 * Γ 1 1,
     2 * I * Γ 0 0 - 2 * I * Complex.exp (-I * α) * Γ 1 0,
     2 * I * Γ 0 1 - 2 * I * Complex.exp (-I * α) * Γ 1 1;
     -2 * I * Γ 0 0 + 2 * I * Complex.exp (I * α) * Γ 0 1, Γ 0 0, Γ 0 1;
     -2 * I * Γ 1 0 + 2 * I * Complex.exp (I * α) * Γ 1 1, Γ 1 0, Γ 1 1]

/-- Definitional unfolding of `twoPotCMatrix`. -/
theorem twoPotCMatrix_def (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    twoPotCMatrix z v₁ v₂ α =
      let Γ := twoPotGammaMatrix z v₁ v₂ α
      !![4 * Γ 0 0 - 4 * Complex.exp (I * α) * Γ 0 1 -
            4 * Complex.exp (-I * α) * Γ 1 0 + 4 * Γ 1 1,
         2 * I * Γ 0 0 - 2 * I * Complex.exp (-I * α) * Γ 1 0,
         2 * I * Γ 0 1 - 2 * I * Complex.exp (-I * α) * Γ 1 1;
         -2 * I * Γ 0 0 + 2 * I * Complex.exp (I * α) * Γ 0 1, Γ 0 0, Γ 0 1;
         -2 * I * Γ 1 0 + 2 * I * Complex.exp (I * α) * Γ 1 1, Γ 1 0, Γ 1 1] := by rfl

/-- **Remark `(801)` (`3 × 3` Green's kernel expansion in `E₀, E₁, E₂`)**: substituting
`ℰ₁ = E₁ + 2i E₀` and `ℰ₂ = E₂ - 2i e^{-iα} E₀` into `(3.31d)` expresses `twoPotGreen` via
`twoPotCMatrix`. -/
theorem twoPotGreen_eq_threeByThree (z : ℂ) (v₁ v₂ : L2Real) (α x y : ℝ) :
    twoPotGreen z v₁ v₂ α x y =
      pointGreen z α x y - (twoPotGammaDet z v₁ v₂ α)⁻¹ *
        ∑ j : Fin 3, ∑ k : Fin 3,
          twoPotEFun j z v₁ v₂ α x * twoPotCMatrix z v₁ v₂ α j k *
            star (twoPotEFun k (star z) v₁ v₂ α y) := by
  have he_ne : Complex.exp (I * (α : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [twoPotGreen_def]; congr 1; congr 1; rw [twoPotCMatrix_def]
  generalize twoPotGammaMatrix z v₁ v₂ α = Γ
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, twoPotCalE_zero, twoPotCalE_one,
    twoPotEFun_zero, twoPotEFun_one, twoPotEFun_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    star_add, star_sub, star_mul, star_I_eq, star_ofNat, star_cexp_neg_I_mul]
  simp only [neg_mul, Complex.exp_neg]; field_simp [he_ne]; ring_nf; simp only [Complex.I_sq]; ring

/-- **Column degeneracy `(815)`**: column `0` of `twoPotCMatrix` equals
`(-2i) • col 1 + (2i e^{iα}) • col 2`. -/
theorem twoPotCMatrix_col_zero_eq (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    (twoPotCMatrix z v₁ v₂ α).col 0 =
      (-2 * I) • (twoPotCMatrix z v₁ v₂ α).col 1 +
        (2 * I * Complex.exp (I * α)) • (twoPotCMatrix z v₁ v₂ α).col 2 := by
  have he_ne : Complex.exp (I * (α : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  let Γ := twoPotGammaMatrix z v₁ v₂ α
  ext ⟨i, hi⟩; rcases i with _ | _ | _ | i
  · change 4 * Γ 0 0 - 4 * Complex.exp (I * α) * Γ 0 1 -
        4 * Complex.exp (-I * α) * Γ 1 0 + 4 * Γ 1 1 =
      (-2 * I) * (2 * I * Γ 0 0 - 2 * I * Complex.exp (-I * α) * Γ 1 0) +
        (2 * I * Complex.exp (I * α)) * (2 * I * Γ 0 1 - 2 * I * Complex.exp (-I * α) * Γ 1 1)
    generalize Γ 0 0 = g00; generalize Γ 0 1 = g01; generalize Γ 1 0 = g10; generalize Γ 1 1 = g11
    simp only [neg_mul, Complex.exp_neg]; field_simp [he_ne]; ring_nf
    simp only [Complex.I_sq]; ring
  · change -2 * I * Γ 0 0 + 2 * I * Complex.exp (I * α) * Γ 0 1 =
      (-2 * I) * Γ 0 0 + (2 * I * Complex.exp (I * α)) * Γ 0 1; ring
  · change -2 * I * Γ 1 0 + 2 * I * Complex.exp (I * α) * Γ 1 1 =
      (-2 * I) * Γ 1 0 + (2 * I * Complex.exp (I * α)) * Γ 1 1; ring
  · omega

/-- `twoPotCMatrix z v₁ v₂ α` has determinant zero (`paper_DN_en_05.tex` line 814). -/
theorem det_twoPotCMatrix_eq_zero (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) :
    (twoPotCMatrix z v₁ v₂ α).det = 0 := by
  have hcol := twoPotCMatrix_col_zero_eq z v₁ v₂ α
  have h0 := congrFun hcol 0; have h1 := congrFun hcol 1; have h2 := congrFun hcol 2
  simp only [Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  rw [Matrix.det_fin_three, h0, h1, h2]; ring

/-- Hermitian conjugate symmetry `C*(z̄) = C(z)` for nonreal `z` (line 818). -/
theorem conjTranspose_twoPotCMatrix_star {z : ℂ} (hz : z.im ≠ 0) (v₁ v₂ : L2Real) (α : ℝ) :
    (twoPotCMatrix (star z) v₁ v₂ α).conjTranspose = twoPotCMatrix z v₁ v₂ α := by
  have hΓ := conjTranspose_twoPotGammaMatrix_star hz v₁ v₂ α
  have h00 : star (twoPotGammaMatrix (star z) v₁ v₂ α 0 0) = twoPotGammaMatrix z v₁ v₂ α 0 0 :=
    congrArg (fun M ↦ M 0 0) hΓ
  have h01 : star (twoPotGammaMatrix (star z) v₁ v₂ α 0 1) = twoPotGammaMatrix z v₁ v₂ α 1 0 :=
    congrArg (fun M ↦ M 1 0) hΓ
  have h10 : star (twoPotGammaMatrix (star z) v₁ v₂ α 1 0) = twoPotGammaMatrix z v₁ v₂ α 0 1 :=
    congrArg (fun M ↦ M 0 1) hΓ
  have h11 : star (twoPotGammaMatrix (star z) v₁ v₂ α 1 1) = twoPotGammaMatrix z v₁ v₂ α 1 1 :=
    congrArg (fun M ↦ M 1 1) hΓ
  have he1 := star_cexp_I_mul α; have he2 := star_cexp_neg_I_mul α
  let Γs := twoPotGammaMatrix (star z) v₁ v₂ α
  let Γ := twoPotGammaMatrix z v₁ v₂ α
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rcases i with _ | _ | _ | i <;> try omega
  all_goals rcases j with _ | _ | _ | j <;> try omega
  · change star (4 * Γs 0 0 - 4 * Complex.exp (I * α) * Γs 0 1 -
        4 * Complex.exp (-I * α) * Γs 1 0 + 4 * Γs 1 1) =
      4 * Γ 0 0 - 4 * Complex.exp (I * α) * Γ 0 1 -
        4 * Complex.exp (-I * α) * Γ 1 0 + 4 * Γ 1 1
    simp only [Γs, Γ, star_add, star_sub, star_mul, star_ofNat, he1, he2, h00, h01, h10, h11]; ring
  · change star (-2 * I * Γs 0 0 + 2 * I * Complex.exp (I * α) * Γs 0 1) =
      2 * I * Γ 0 0 - 2 * I * Complex.exp (-I * α) * Γ 1 0
    simp only [Γs, Γ, star_add, star_mul, star_neg, star_I_eq, star_ofNat, he1, h00, h01]; ring
  · change star (-2 * I * Γs 1 0 + 2 * I * Complex.exp (I * α) * Γs 1 1) =
      2 * I * Γ 0 1 - 2 * I * Complex.exp (-I * α) * Γ 1 1
    simp only [Γs, Γ, star_add, star_mul, star_neg, star_I_eq, star_ofNat, he1, h10, h11]; ring
  · change star (2 * I * Γs 0 0 - 2 * I * Complex.exp (-I * α) * Γs 1 0) =
      -2 * I * Γ 0 0 + 2 * I * Complex.exp (I * α) * Γ 0 1
    simp only [Γs, Γ, star_sub, star_mul, star_I_eq, star_ofNat, he2, h00, h10]; ring
  · exact h00
  · exact h10
  · change star (2 * I * Γs 0 1 - 2 * I * Complex.exp (-I * α) * Γs 1 1) =
      -2 * I * Γ 1 0 + 2 * I * Complex.exp (I * α) * Γ 1 1
    simp only [Γs, Γ, star_sub, star_mul, star_I_eq, star_ofNat, he2, h01, h11]; ring
  · exact h01
  · exact h11

/-- Literal `3 × 3` matrix printed in `paper_DN_en_05.tex` lines 809–812 (Erratum E4). -/
def printedTwoPotCMatrix (z : ℂ) (v₁ v₂ : L2Real) (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let Γ := twoPotGammaMatrix z v₁ v₂ α
  !![-2 * I * Γ 1 1 + 2 * I * Complex.exp (I * α) * Γ 0 1 +
        2 * I * Γ 0 0 - 2 * I * Complex.exp (-I * α) * Γ 1 0,
     Γ 1 1 + Complex.exp (-I * α) * Γ 1 0,
     Γ 0 1 + Complex.exp (-I * α) * Γ 0 0;
     -Γ 1 1 + Complex.exp (I * α) * Γ 0 1, -(I / 2) * Γ 1 1, -(I / 2) * Γ 0 1;
     -Complex.exp (I * α) * Γ 0 0 + Γ 1 0, (I / 2) * Γ 1 0, (I / 2) * Γ 0 0]

/-- **Erratum E4 counterexample** (`paper_DN_en_05.tex` lines 809–812): at `v₁ = 0`, `v₂ = 0`,
`α = 0`, `z = I`, and `(x, y) = (-1, 1)`, `printedTwoPotCMatrix` fails `(801)`. -/
theorem printedTwoPotCMatrix_counterexample :
    (I : ℂ).im ≠ 0 ∧
      twoPotGreen I 0 0 0 (-1) 1 ≠
        pointGreen I 0 (-1) 1 - (twoPotGammaDet I 0 0 0)⁻¹ *
          ∑ j : Fin 3, ∑ k : Fin 3,
            twoPotEFun j I 0 0 0 (-1) * printedTwoPotCMatrix I 0 0 0 j k *
              star (twoPotEFun k (star I) 0 0 0 1) := by
  refine ⟨by simp, ?_⟩
  have hE1_zero (w : ℂ) (t : ℝ) : twoPotE1 w 0 0 t = 0 := by
    rw [twoPotE1_def]
    have hae : (fun s : ℝ ↦ pointGreen w 0 t s * ((0 : L2Real) : ℝ → ℂ) s) =ᵐ[volume] 0 := by
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with s hs; rw [hs]; simp
    rw [MeasureTheory.integral_congr_ae hae]; simp
  have hE2_zero (w : ℂ) (t : ℝ) : twoPotE2 w 0 0 t = 0 := hE1_zero w t
  have hΓ : twoPotGammaMatrix I 0 0 0 = !![2 * I, 4 * I; 0, 2 * I] := by
    ext i j; fin_cases i <;> fin_cases j
    · change twoPotGammaMatrix I 0 0 0 0 0 = 2 * I
      dsimp only [twoPotGammaMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [Complex.I_im, zero_lt_one, ↓reduceIte, inner_zero_right, inner_zero_left]
      ring
    · change twoPotGammaMatrix I 0 0 0 0 1 = 4 * I
      dsimp only [twoPotGammaMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [Complex.I_im, zero_lt_one, ↓reduceIte, inner_zero_right, inner_zero_left,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
    · change twoPotGammaMatrix I 0 0 0 1 0 = 0
      dsimp only [twoPotGammaMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [Complex.I_im, show ¬ (1 : ℝ) < 0 by norm_num, ↓reduceIte, inner_zero_right,
        inner_zero_left]
      ring
    · change twoPotGammaMatrix I 0 0 0 1 1 = 2 * I
      dsimp only [twoPotGammaMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [Complex.I_im, zero_lt_one, ↓reduceIte, inner_zero_right, inner_zero_left]
      ring
  have hdet : twoPotGammaDet I 0 0 0 = -4 := by
    rw [twoPotGammaDet_def, hΓ, Matrix.det_fin_two]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf; simp [Complex.I_sq]
  have hc00 : printedTwoPotCMatrix I 0 0 0 0 0 = -8 := by
    unfold printedTwoPotCMatrix; rw [hΓ]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Complex.ofReal_zero, mul_zero, mul_zero, Complex.exp_zero]
    ring_nf; simp [Complex.I_sq]
  have hG_true : twoPotGreen I 0 0 0 (-1) 1 = pointGreen I 0 (-1) 1 := by
    rw [twoPotGreen_eq_threeByThree]
    have hC00 : twoPotCMatrix I 0 0 0 0 0 = 0 := by
      rw [twoPotCMatrix_def, hΓ]
      dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Complex.ofReal_zero, mul_zero, mul_zero, Complex.exp_zero]; ring
    simp [Fin.sum_univ_three, hE1_zero, hE2_zero, hC00]
  have he0_left : twoPotE0 I 0 (-1) ≠ 0 := by
    rw [twoPotE0_def, pointE1_def, pointW_apply_pos (by simp : (0 : ℝ) < I.im), mul_one,
      freeGreen_apply_pos (by simp : (0 : ℝ) < I.im)]
    simp only [show (-1 : ℝ) < 0 by norm_num, ↓reduceIte]
    exact mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)
  have he0_right : star (twoPotE0 (star I) 0 1) ≠ 0 := by
    rw [star_ne_zero, star_I_eq, twoPotE0_def, pointE1_def,
      pointW_apply_neg (by simp : (-I : ℂ).im < 0),
      freeGreen_apply_neg (by simp : (-I : ℂ).im < 0)]
    simp only [show (0 : ℝ) < 1 by norm_num, ↓reduceIte, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
    exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) (Complex.exp_ne_zero _)
  intro hbad
  rw [hG_true] at hbad
  have hsum : (∑ j : Fin 3, ∑ k : Fin 3,
      twoPotEFun j I 0 0 0 (-1) * printedTwoPotCMatrix I 0 0 0 j k *
        star (twoPotEFun k (star I) 0 0 0 1)) =
      twoPotE0 I 0 (-1) * (-8) * star (twoPotE0 (star I) 0 1) := by
    simp [Fin.sum_univ_three, hE1_zero, hE2_zero, hc00]
  rw [hsum, hdet] at hbad
  have hinv8 : (-4 : ℂ)⁻¹ * (-8 : ℂ) = 2 := by norm_num
  have hprod : (2 : ℂ) * twoPotE0 I 0 (-1) * star (twoPotE0 (star I) 0 1) = 0 := by
    linear_combination hbad + twoPotE0 I 0 (-1) * star (twoPotE0 (star I) 0 1) * hinv8
  exact mul_ne_zero (mul_ne_zero two_ne_zero he0_left) he0_right hprod

end GreenKernelAndThreeByThreeExpansion

end

end Papers.arxiv_2312_15775
