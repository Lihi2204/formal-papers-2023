module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00918.HaldaneModel
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Multiplication
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Haldane Bloch Projector and Rapid Kernel Decay

This module identifies the zero-energy Fermi projection $P_0(H_+)$ of the bulk Haldane
Hamiltonian $H_+$ with the Fourier-conjugate multiplication operator by the $2 \times 2$ Bloch
projection matrix $\hat{P}_s(\xi)$ and proves rapid decay of its real-space translation-invariant
kernel $K_s(\mathbf{n})$ under standard Lean axioms.

## Main declarations

- `blochProjMatrix`, `blochProjEntry`, `blochProjOp`, `spectralProj_haldaneHPos`: Bloch
  projection symbol and identification $P_0(H_+) = \mathcal{F}^* \hat{P}_s \mathcal{F}$.
- `torusUnitBox`, `blochKernelMatrix`, `blochKernel`, `opBlock_spectralProj_haldaneHPos`:
  real-space translation-invariant block kernel of $P_0(H_+)$.
- `norm_blochKernel_le_pow`, `norm_blochKernel_le`: rapid polynomial decay of $K_s(\mathbf{n})$.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`, Section 5,
`\label{thm:3}` bulk conductance verification).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter MeasureTheory Set Topology ContinuousLinearMap UnitAddTorus
open TauCeti.UnitAddTorus (smoothFunctions mem_smoothFunctions)
open scoped ComplexConjugate ENNReal InnerProductSpace lp Matrix

private abbrev T2 := UnitAddTorus (Fin 2)
private abbrev Z2 := ℤ × ℤ
private abbrev R2 := Fin 2 → ℝ
private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev mCLM := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
private abbrev sfn := smoothFunctions (Fin 2)
private abbrev T2C := C(UnitAddTorus (Fin 2), ℂ)
private abbrev LL2 := LatticeL2 2 →L[ℂ] LatticeL2 2
private abbrev bFun := EuclideanSpace.basisFun (Fin 2) ℂ
private abbrev ptT2 (x : R2) : T2 := fun k ↦ (x k : UnitAddCircle)

/-! ### 1. Bloch Projection Matrix, Torus Multiplication, and `spectralProj (haldaneHPos s) 0` -/

/-- The Bloch projection matrix $\hat{P}_s(\xi) =
\frac{1}{2}\big(I - \lambda_s(\xi)^{-1} \hat{H}_+(\xi)\big)$ on $\mathbb{C}^2$. -/
def blochProjMatrix (s : ℝ) (ξ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - ((haldaneLambda s ξ : ℂ)⁻¹) • haldaneSymbolMatrix s 1 ξ)

theorem blochProjMatrix_def (s : ℝ) (ξ : Fin 2 → ℝ) : blochProjMatrix s ξ =
    (1 / 2 : ℂ) • (1 - ((haldaneLambda s ξ : ℂ)⁻¹) • haldaneSymbolMatrix s 1 ξ) := by rfl

/-- The fundamental square $Q = (-1/2, 1/2]^2 \subseteq \mathbb{R}^2$ for the unit torus. -/
def torusUnitBox : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)

theorem torusUnitBox_def :
    torusUnitBox = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by rfl

theorem haldaneOmega_comp_add_int (x : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    haldaneOmega ((2 * Real.pi) • (x + fun i ↦ (m i : ℝ))) =
      haldaneOmega ((2 * Real.pi) • x) := by
  have hexp (i : Fin 2) :
      Complex.exp (Complex.I * (((2 * Real.pi) • (x + fun j ↦ (m j : ℝ))) i : ℂ)) =
        Complex.exp (Complex.I * (((2 * Real.pi) • x) i : ℂ)) := by
    rw [show Complex.I * (((2 * Real.pi) • (x + fun j ↦ (m j : ℝ))) i : ℂ) = Complex.I *
        (((2 * Real.pi) • x) i : ℂ) + (m i : ℂ) * (2 * Real.pi * Complex.I) by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [haldaneOmega_def, hexp 0, hexp 1]

theorem haldaneEta_comp_add_int (x : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    haldaneEta ((2 * Real.pi) • (x + fun i ↦ (m i : ℝ))) = haldaneEta ((2 * Real.pi) • x) := by
  simp only [haldaneEta_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [show 2 * Real.pi * (x 0 + m 0) = 2 * Real.pi * x 0 + (m 0 : ℤ) * (2 * Real.pi) by ring,
    show 2 * Real.pi * (x 1 + m 1) = 2 * Real.pi * x 1 + (m 1 : ℤ) * (2 * Real.pi) by ring,
    show 2 * Real.pi * x 1 + (m 1 : ℤ) * (2 * Real.pi) - (2 * Real.pi * x 0 +
      (m 0 : ℤ) * (2 * Real.pi)) = (2 * Real.pi * x 1 - 2 * Real.pi * x 0) +
      ((m 1 - m 0 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem haldaneLambda_comp_add_int (s : ℝ) (x : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    haldaneLambda s ((2 * Real.pi) • (x + fun i ↦ (m i : ℝ))) =
      haldaneLambda s ((2 * Real.pi) • x) := by
  simp only [haldaneLambda_def, haldaneOmega_comp_add_int, haldaneEta_comp_add_int]

theorem blochProjMatrix_comp_add_int (s : ℝ) (x : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    blochProjMatrix s ((2 * Real.pi) • (x + fun i ↦ (m i : ℝ))) =
      blochProjMatrix s ((2 * Real.pi) • x) := by
  simp only [blochProjMatrix_def, haldaneLambda_comp_add_int, haldaneSymbolMatrix_def,
    haldaneOmega_comp_add_int, haldaneEta_comp_add_int]

theorem haldaneLambda_pos_of_mem {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (ξ : Fin 2 → ℝ) :
    0 < haldaneLambda s ξ :=
  let ⟨_, h0, hbd⟩ := exists_pos_haldaneLambda_ge; lt_of_lt_of_le (mul_pos h0 hs.1) (hbd s hs ξ)

theorem contDiff_haldaneOmega_comp :
    ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ haldaneOmega ((2 * Real.pi) • x)) := by
  simp only [funext haldaneOmega_def, Pi.smul_apply, smul_eq_mul]
  have h (j : Fin 2) : ContDiff ℝ ⊤
      (fun x : R2 ↦ Complex.exp (Complex.I * ((2 * Real.pi * x j : ℝ) : ℂ))) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 ↦ ℝ) j).contDiff)).const_smul Complex.I).cexp
  exact (contDiff_const.add (h 0)).add (h 1)

theorem contDiff_haldaneEta_comp :
    ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ haldaneEta ((2 * Real.pi) • x)) := by
  simp only [funext haldaneEta_def, Pi.smul_apply, smul_eq_mul]; fun_prop

theorem contDiff_haldaneLambda_comp_of_mem {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ haldaneLambda s ((2 * Real.pi) • x)) := by
  simp only [funext (haldaneLambda_def s)]
  have hpos (x : R2) : (2 * s * haldaneEta ((2 * Real.pi) • x)) ^ 2 +
      ‖haldaneOmega ((2 * Real.pi) • x)‖ ^ 2 ≠ 0 := by
    have hlam := haldaneLambda_pos_of_mem hs ((2 * Real.pi) • x)
    rw [haldaneLambda_def] at hlam; exact (Real.sqrt_pos.1 hlam).ne'
  have hns : ContDiff ℝ ⊤ (fun x : R2 ↦ ‖haldaneOmega ((2 * Real.pi) • x)‖ ^ 2) := by
    simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq]
    exact ((Complex.reCLM.contDiff.comp contDiff_haldaneOmega_comp).pow 2).add
      ((Complex.imCLM.contDiff.comp contDiff_haldaneOmega_comp).pow 2)
  exact (((contDiff_const.mul contDiff_haldaneEta_comp).pow 2).add hns).sqrt hpos

private lemma contDiff_haldaneSymbolMatrix_entry (s : ℝ) (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun x : R2 ↦ haldaneSymbolMatrix s 1 ((2 * Real.pi) • x) i j) := by
  have hη : ContDiff ℝ ⊤ (fun x ↦ ((2 * s * haldaneEta ((2 * Real.pi) • x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := 2 * s)).mul contDiff_haldaneEta_comp)
  fin_cases i <;> fin_cases j <;> simp only [haldaneSymbolMatrix_def, Matrix.of_apply]
  · simpa [neg_mul] using hη.neg
  · exact Complex.conjCLE.contDiff.comp contDiff_haldaneOmega_comp
  · exact contDiff_haldaneOmega_comp
  · simpa using hη

theorem contDiff_blochProjMatrix_entry {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ blochProjMatrix s ((2 * Real.pi) • x) i j) := by
  have hinv : ContDiff ℝ ⊤ (fun x : R2 ↦ (haldaneLambda s ((2 * Real.pi) • x) : ℂ)⁻¹) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_haldaneLambda_comp_of_mem hs)).inv fun x ↦
      Complex.ofReal_ne_zero.2 (haldaneLambda_pos_of_mem hs ((2 * Real.pi) • x)).ne'
  rw [show (fun x : R2 ↦ blochProjMatrix s ((2 * Real.pi) • x) i j) = fun x ↦ (1 / 2 : ℂ) *
      ((1 : M2) i j - (haldaneLambda s ((2 * Real.pi) • x) : ℂ)⁻¹ *
        haldaneSymbolMatrix s 1 ((2 * Real.pi) • x) i j) from
    funext fun x ↦ by simp [blochProjMatrix_def]]
  exact contDiff_const.mul
    (contDiff_const.sub (hinv.mul (contDiff_haldaneSymbolMatrix_entry s i j)))

private def torusMulEntry (f : T2C) : TorusL2 →L[ℂ] TorusL2 :=
  MeasureTheory.Lp.multiplicationOperator (BoundedContinuousFunction.toLpTop
    (volume : Measure T2) ℂ (BoundedContinuousFunction.mkOfCompact f))

private lemma torusMulEntry_ae (f : T2C) (φ : TorusL2) :
    ((torusMulEntry f φ : TorusL2) : T2 → ℂ) =ᵐ[volume] fun t ↦ f t * φ t := by
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae _ φ,
    BoundedContinuousFunction.coeFn_toLpTop (μ := (volume : Measure T2)) (𝕜 := ℂ)
      (BoundedContinuousFunction.mkOfCompact f)] with t ht1 ht2
  rw [torusMulEntry, ht1, smul_eq_mul, ht2, BoundedContinuousFunction.mkOfCompact_apply]

private def torusMatrixOp (A : Matrix (Fin 2) (Fin 2) T2C) : FourierSpace →L[ℂ] FourierSpace :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ TorusL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ ∑ j : Fin 2,
      (torusMulEntry (A i j)).comp (PiLp.proj (p := 2) (fun _ : Fin 2 ↦ TorusL2) j))

private lemma torusMatrixOp_ae (A : Matrix (Fin 2) (Fin 2) T2C) (w : FourierSpace) (i : Fin 2) :
    ((torusMatrixOp A w i : TorusL2) : T2 → ℂ) =ᵐ[volume]
      fun t ↦ ∑ j : Fin 2, A i j t * ((w j : TorusL2) : T2 → ℂ) t := by
  rw [show torusMatrixOp A w i = torusMulEntry (A i 0) (w 0) + torusMulEntry (A i 1) (w 1) by
    simp [torusMatrixOp, Fin.sum_univ_two]]
  filter_upwards [Lp.coeFn_add (torusMulEntry (A i 0) (w 0)) (torusMulEntry (A i 1) (w 1)),
    torusMulEntry_ae (A i 0) (w 0), torusMulEntry_ae (A i 1) (w 1)] with t hadd ht0 ht1
  rw [hadd, Pi.add_apply, ht0, ht1, Fin.sum_univ_two]

private lemma torusMatrixOp_eq_of_ae (B : FourierSpace →L[ℂ] FourierSpace)
    (A : Matrix (Fin 2) (Fin 2) T2C) (h : ∀ (w : FourierSpace) (i : Fin 2),
      ((B w i : TorusL2) : T2 → ℂ) =ᵐ[volume]
        fun t ↦ ∑ j : Fin 2, A i j t * ((w j : TorusL2) : T2 → ℂ) t) :
    torusMatrixOp A = B :=
  ext fun w ↦ PiLp.ext fun i ↦ Lp.ext ((torusMatrixOp_ae A w i).trans (h w i).symm)

private lemma torusMatrixOp_one : torusMatrixOp (1 : Matrix (Fin 2) (Fin 2) T2C) = 1 :=
  torusMatrixOp_eq_of_ae 1 1 fun _ i ↦ .of_forall fun _ ↦ by
    fin_cases i <;> simp [Matrix.one_apply]

private lemma torusMatrixOp_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) T2C) :
    torusMatrixOp (c • A) = c • torusMatrixOp A :=
  torusMatrixOp_eq_of_ae _ _ fun w i ↦ by
    filter_upwards [Lp.coeFn_smul c (torusMatrixOp A w i), torusMatrixOp_ae A w i] with t hs ha
    simp [hs, ha, Fin.sum_univ_two]; ring

private lemma torusMatrixOp_sub (A B : Matrix (Fin 2) (Fin 2) T2C) :
    torusMatrixOp (A - B) = torusMatrixOp A - torusMatrixOp B :=
  torusMatrixOp_eq_of_ae _ _ fun w i ↦ by
    filter_upwards [Lp.coeFn_sub (torusMatrixOp A w i) (torusMatrixOp B w i),
      torusMatrixOp_ae A w i, torusMatrixOp_ae B w i] with t hs ha hb
    change ((torusMatrixOp A w i - torusMatrixOp B w i : TorusL2) : _) t = _
    rw [hs, Pi.sub_apply, ha, hb]; simp [Fin.sum_univ_two]; ring

private lemma torusMatrixOp_mul (A B : Matrix (Fin 2) (Fin 2) T2C) :
    torusMatrixOp (A * B) = torusMatrixOp A * torusMatrixOp B :=
  torusMatrixOp_eq_of_ae _ _ fun w i ↦ by
    filter_upwards [torusMatrixOp_ae A (torusMatrixOp B w) i,
      torusMatrixOp_ae B w 0, torusMatrixOp_ae B w 1] with t hA hb0 hb1
    rw [ContinuousLinearMap.mul_def, comp_apply, hA, Fin.sum_univ_two, Fin.sum_univ_two, hb0, hb1]
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma adjoint_torusMatrixOp (A : Matrix (Fin 2) (Fin 2) T2C) :
    adjoint (torusMatrixOp A) = torusMatrixOp (star A) := by
  refine ((eq_adjoint_iff _ _).2 fun w₁ w₂ ↦ ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def, ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _),
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [torusMatrixOp_ae (star A) w₁ 0, torusMatrixOp_ae (star A) w₁ 1,
    torusMatrixOp_ae A w₂ 0, torusMatrixOp_ae A w₂ 1] with t hL0 hL1 hR0 hR1
  simp only [RCLike.inner_apply, hL0, hL1, hR0, hR1, Matrix.star_apply, ContinuousMap.star_apply,
    Complex.star_def, Fin.sum_univ_two, map_add, map_mul, starRingEnd_self_apply]; ring

private def continuousMapOfPeriodic {X : Type*} [TopologicalSpace X] (G : R2 → X)
    (hG : Continuous G) (hp : ∀ (m : Fin 2 → ℤ) (x : R2), G (x + fun i ↦ (m i : ℝ)) = G x) :
    C(T2, X) :=
  ⟨(TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hG hp).choose,
    (TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hG hp).choose_spec.1⟩

private lemma continuousMapOfPeriodic_coe {X : Type*} [TopologicalSpace X] (G : R2 → X)
    {hG : Continuous G} {hp : ∀ (m : Fin 2 → ℤ) (x : R2), G (x + fun i ↦ (m i : ℝ)) = G x}
    (x : R2) : continuousMapOfPeriodic G hG hp (ptT2 x) = G x :=
  (TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hG hp).choose_spec.2 x

/-- The $(i, j)$ entry of the Bloch projector $\hat{P}_s(2\pi \cdot)$ descended to a continuous
function on the two-torus $\mathbb{T}^2$ (vanishing outside $s \in (0, 1]$). -/
def blochProjEntry (s : ℝ) (i j : Fin 2) : C(UnitAddTorus (Fin 2), ℂ) :=
  if hs : s ∈ Set.Ioc 0 1 then
    continuousMapOfPeriodic (fun x : R2 ↦ blochProjMatrix s ((2 * Real.pi) • x) i j)
      (contDiff_blochProjMatrix_entry hs i j).continuous
      (fun m x ↦ congrArg (fun M : M2 ↦ M i j) (blochProjMatrix_comp_add_int s x m))
  else 0

theorem blochProjEntry_apply_coe {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (i j : Fin 2)
    (x : Fin 2 → ℝ) :
    blochProjEntry s i j (fun k ↦ (x k : UnitAddCircle)) =
      blochProjMatrix s ((2 * Real.pi) • x) i j := by
  rw [blochProjEntry, dite_eq_left hs]; exact continuousMapOfPeriodic_coe _ x

theorem blochProjEntry_mem_smoothFunctions {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (i j : Fin 2) :
    (blochProjEntry s i j : UnitAddTorus (Fin 2) → ℂ) ∈ smoothFunctions (Fin 2) := by
  rw [mem_smoothFunctions, show (fun x : R2 ↦ blochProjEntry s i j (ptT2 x)) =
      fun x ↦ blochProjMatrix s ((2 * Real.pi) • x) i j from
    funext fun x ↦ blochProjEntry_apply_coe hs i j x]
  exact (contDiff_blochProjMatrix_entry hs i j).of_le le_top

private def blochProjMatTorus (s : ℝ) : Matrix (Fin 2) (Fin 2) T2C :=
  Matrix.of fun i j ↦ blochProjEntry s i j

/-- Pointwise multiplication operator on `FourierSpace` by the $2 \times 2$ Bloch projection
matrix $\hat{P}_s(2\pi \mathbf{t})$. -/
def blochProjOp (s : ℝ) : FourierSpace →L[ℂ] FourierSpace := torusMatrixOp (blochProjMatTorus s)

theorem blochProjOp_ae {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (w : FourierSpace) (i : Fin 2) :
    ((blochProjOp s w i : TorusL2) : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume]
      fun t ↦ ∑ j : Fin 2, blochProjMatrix s ((2 * Real.pi) •
        fun k ↦ (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t k) : ℝ)) i j *
          ((w j : TorusL2) : UnitAddTorus (Fin 2) → ℂ) t := by
  filter_upwards [torusMatrixOp_ae (blochProjMatTorus s) w i] with t ht
  rw [blochProjOp] at *; rw [ht]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoe : ptT2 (fun k ↦ (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t k) : ℝ)) = t :=
    funext fun _ ↦ AddCircle.coe_equivIoc
  change blochProjEntry s i j t * ((w j : TorusL2) : T2 → ℂ) t = _
  nth_rw 1 [← hcoe]; rw [blochProjEntry_apply_coe hs i j]

private def haldaneSymbolMatTorus (s : ℝ) : Matrix (Fin 2) (Fin 2) T2C :=
  Matrix.of fun i j ↦ continuousMapOfPeriodic
    (fun x : R2 ↦ haldaneSymbolMatrix s 1 ((2 * Real.pi) • x) i j)
    (contDiff_haldaneSymbolMatrix_entry s i j).continuous
    (fun m x ↦ congrArg (fun M : M2 ↦ M i j) <| by
      simp only [haldaneSymbolMatrix_def, haldaneOmega_comp_add_int, haldaneEta_comp_add_int])

private lemma haldaneSymbolMatTorus_coe (s : ℝ) (x : R2) (i j : Fin 2) :
    haldaneSymbolMatTorus s i j (ptT2 x) = haldaneSymbolMatrix s 1 ((2 * Real.pi) • x) i j := by
  simp only [haldaneSymbolMatTorus, Matrix.of_apply]; exact continuousMapOfPeriodic_coe _ x

private lemma haldaneFourierSymbolOp_eq_torusMatrixOp (s : ℝ) :
    haldaneFourierSymbolOp s 1 = torusMatrixOp (haldaneSymbolMatTorus s) := by
  refine (torusMatrixOp_eq_of_ae (haldaneFourierSymbolOp s 1) _ fun w i ↦ ?_).symm
  filter_upwards [haldaneFourierSymbolOp_ae s 1 w i] with t ht
  rw [ht]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe t
  exact (congrFun (congrFun (haldaneTorusSymbol_apply_coe s 1 x) i) j).trans
    (haldaneSymbolMatTorus_coe s x i j).symm

private lemma haldaneLambda_le_seven {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (ξ : R2) :
    haldaneLambda s ξ ≤ 7 := by
  have hη : |haldaneEta ξ| ≤ 3 := by
    rw [haldaneEta_def]
    exact ((abs_add_le _ _).trans (add_le_add (abs_sub_le _ 0 _) (Real.abs_sin_le_one _))).trans
      (by simp only [sub_zero, zero_sub, abs_neg]; linarith [Real.abs_sin_le_one (ξ 0),
        Real.abs_sin_le_one (ξ 1)])
  have hω : ‖haldaneOmega ξ‖ ≤ 3 := by
    have he (j : Fin 2) : ‖Complex.exp (Complex.I * (ξ j : ℂ))‖ = 1 :=
      mul_comm Complex.I _ ▸ Complex.norm_exp_ofReal_mul_I (ξ j)
    rw [haldaneOmega_def]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (he 1).le)).trans_eq
      (by rw [norm_one, he 0]; norm_num)
  have h1 : |2 * s * haldaneEta ξ| ≤ 6 := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hs.1]
    linarith [mul_le_mul hs.2 hη (abs_nonneg _) zero_le_one]
  rw [haldaneLambda_def]
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by
    nlinarith [sq_abs (2 * s * haldaneEta ξ), abs_nonneg (2 * s * haldaneEta ξ),
      norm_nonneg (haldaneOmega ξ), h1, hω]⟩

private def evalTorus (t : T2) (A : Matrix (Fin 2) (Fin 2) T2C) : M2 := A.map fun f ↦ f t

private lemma torusMat_ext {A B : Matrix (Fin 2) (Fin 2) T2C}
    (h : ∀ x : R2, evalTorus (ptT2 x) A = evalTorus (ptT2 x) B) : A = B :=
  Matrix.ext fun i j ↦ ContinuousMap.ext fun t ↦ by
    obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe t; exact congrFun (congrFun (h x) i) j

private lemma evalTorus_one (t : T2) : evalTorus t (1 : Matrix (Fin 2) (Fin 2) T2C) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [evalTorus]

private lemma evalTorus_smul (t : T2) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) T2C) :
    evalTorus t (c • A) = c • evalTorus t A := by ext i j; simp [evalTorus]

private lemma evalTorus_sub (t : T2) (A B : Matrix (Fin 2) (Fin 2) T2C) :
    evalTorus t (A - B) = evalTorus t A - evalTorus t B := by ext i j; simp [evalTorus]

private lemma evalTorus_star (t : T2) (A : Matrix (Fin 2) (Fin 2) T2C) :
    evalTorus t (star A) = star (evalTorus t A) := rfl

private lemma evalTorus_mul (t : T2) (A B : Matrix (Fin 2) (Fin 2) T2C) :
    evalTorus t (A * B) = evalTorus t A * evalTorus t B := by
  ext i j; simp [evalTorus, Matrix.mul_apply, Fin.sum_univ_two]

private def mkDiagTorus (f : R2 → ℂ) (hf : Continuous f)
    (hp : ∀ (m : Fin 2 → ℤ) (x : R2), f (x + fun i ↦ (m i : ℝ)) = f x) :
    Matrix (Fin 2) (Fin 2) T2C :=
  Matrix.diagonal fun _ : Fin 2 ↦ continuousMapOfPeriodic f hf hp

private lemma evalTorus_diag (f : R2 → ℂ) (hf : Continuous f)
    (hp : ∀ (m : Fin 2 → ℤ) (x : R2), f (x + fun i ↦ (m i : ℝ)) = f x) (x : R2) :
    evalTorus (ptT2 x) (mkDiagTorus f hf hp) = f x • (1 : M2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [evalTorus, mkDiagTorus, continuousMapOfPeriodic_coe f x]

private lemma spectralProj_zero_eq_of_inv_comm {H Y : LL2} (hH : IsSelfAdjoint H)
    (hH_notMem : (0 : ℝ) ∉ spectrum ℝ H) {c : ℝ} (_ : 0 < c) (hY_ge : (c : ℂ) • (1 : LL2) ≤ Y)
    (hYH : Y * H = H * Y) (hYY_HH : (Y * Y) * (H * H) = 1) :
    spectralProj H 0 = (1 / 2 : ℂ) • (1 - H * Y) := by
  have hXc : ContinuousOn (fun r : ℝ ↦ |r|⁻¹) (spectrum ℝ H) :=
    continuousOn_id.abs.inv₀ fun r hr h0 ↦ hH_notMem (abs_eq_zero.1 h0 ▸ hr)
  let X := cfc (fun r : ℝ ↦ |r|⁻¹) H
  have hXY_unit : IsUnit (X + Y) := by
    rw [← spectrum.zero_notMem_iff ℝ]; intro hmem
    have hle : algebraMap ℝ LL2 c ≤ X + Y := by
      rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact hY_ge.trans (le_add_of_nonneg_left (cfc_nonneg fun _ _ ↦ inv_nonneg.2 (abs_nonneg _)))
    linarith [spectrum_nonneg_of_nonneg (sub_nonneg.2 hle) (show -c ∈ spectrum ℝ
      ((X + Y) - algebraMap ℝ _ c) by
        simpa [spectrum.mem_iff, map_neg, IsUnit.neg_iff, sub_eq_add_neg] using hmem)]
  have hXY : X * Y = Y * X := (Commute.cfc_real hYH.symm (fun r : ℝ ↦ |r|⁻¹)).eq
  have hXX_HH : (X * X) * (H * H) = 1 := by
    have hH2 : H * H = cfc (fun r : ℝ ↦ r * r) H := by
      nth_rw 1 [← cfc_id' ℝ H hH]; nth_rw 2 [← cfc_id' ℝ H hH]
      exact (cfc_mul id id H continuousOn_id continuousOn_id).symm
    rw [(cfc_mul _ _ H hXc hXc).symm, hH2,
      ← cfc_mul (fun r : ℝ ↦ |r|⁻¹ * |r|⁻¹) (fun r : ℝ ↦ r * r) H
        (hXc.mul hXc) (continuousOn_id.mul continuousOn_id)]
    refine (cfc_congr fun r hr ↦ ?_).trans (cfc_const_one ℝ H)
    have hr0 : r ≠ 0 := fun h ↦ hH_notMem (h ▸ hr)
    rw [← sq, ← sq, inv_pow, sq_abs]; field_simp [hr0]
  have hXX_eq_YY : X * X = Y * Y := by
    have hHH_YY : (H * H) * (Y * Y) = (Y * Y) * (H * H) :=
      (((show Commute Y H from hYH).mul_left hYH).mul_right
        ((show Commute Y H from hYH).mul_left hYH)).symm.eq
    calc X * X = (X * X) * ((H * H) * (Y * Y)) := by rw [hHH_YY, hYY_HH, mul_one]
      _ = Y * Y := by rw [← mul_assoc, hXX_HH, one_mul]
  have hXY_eq : X = Y := by
    obtain ⟨u, hu⟩ := hXY_unit
    have h0 := congrArg (· * (↑u⁻¹ : LL2)) (show (X - Y) * (X + Y) = 0 by
      rw [mul_add, sub_mul, sub_mul, hXX_eq_YY, hXY]; abel)
    rwa [← hu, mul_assoc, Units.mul_inv, mul_one, zero_mul, sub_eq_zero] at h0
  have hfn : Set.EqOn ((Set.Iio (0 : ℝ)).indicator (1 : ℝ → ℝ))
      (fun r : ℝ ↦ (1 / 2 : ℝ) • (1 - r * |r|⁻¹)) (spectrum ℝ H) := fun r hr ↦ by
    have hr0 : r ≠ 0 := fun h ↦ hH_notMem (h ▸ hr)
    rcases lt_or_gt_of_ne hr0 with hlt | hpos <;>
      [simp [hlt, abs_of_neg hlt]; simp [not_lt.2 hpos.le, abs_of_pos hpos]] <;>
      field_simp [hr0] <;> ring
  have hmul_id : cfc (fun r : ℝ ↦ r * |r|⁻¹) H = H * X := by
    simpa [cfc_id' ℝ H hH] using cfc_mul id (fun r : ℝ ↦ |r|⁻¹) H continuousOn_id hXc
  rw [spectralProj_def, cfc_congr hfn, cfc_smul (1 / 2 : ℝ) (fun r : ℝ ↦ 1 - r * |r|⁻¹) H
      (continuousOn_const.sub (continuousOn_id.mul hXc)),
    cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun r : ℝ ↦ r * |r|⁻¹) H
      continuousOn_const (continuousOn_id.mul hXc),
    cfc_const_one ℝ H, hmul_id, hXY_eq, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  push_cast; rfl

private def lamInvMatTorus {s : ℝ} (hs : s ∈ Set.Ioc 0 1) : Matrix (Fin 2) (Fin 2) T2C :=
  mkDiagTorus (fun x : R2 ↦ (haldaneLambda s ((2 * Real.pi) • x) : ℂ)⁻¹)
    ((Complex.continuous_ofReal.comp (contDiff_haldaneLambda_comp_of_mem hs).continuous).inv₀
      fun x ↦ Complex.ofReal_ne_zero.2 (haldaneLambda_pos_of_mem hs _).ne')
    (fun m x ↦ by rw [haldaneLambda_comp_add_int])

private lemma evalTorus_lamInvMatTorus {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (x : R2) :
    evalTorus (ptT2 x) (lamInvMatTorus hs) =
      (haldaneLambda s ((2 * Real.pi) • x) : ℂ)⁻¹ • (1 : M2) := evalTorus_diag _ _ _ x

private def sqrtLamInvMatTorus {s : ℝ} (hs : s ∈ Set.Ioc 0 1) : Matrix (Fin 2) (Fin 2) T2C :=
  mkDiagTorus (fun x : R2 ↦ (Real.sqrt ((haldaneLambda s ((2 * Real.pi) • x))⁻¹ - 1 / 7) : ℂ))
    (Complex.continuous_ofReal.comp
      ((((contDiff_haldaneLambda_comp_of_mem hs).continuous.inv₀
        fun x ↦ (haldaneLambda_pos_of_mem hs _).ne').sub continuous_const).sqrt))
    (fun m x ↦ by rw [haldaneLambda_comp_add_int])

private lemma evalTorus_sqrtLamInvMatTorus {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (x : R2) :
    evalTorus (ptT2 x) (sqrtLamInvMatTorus hs) =
      (Real.sqrt ((haldaneLambda s ((2 * Real.pi) • x))⁻¹ - 1 / 7) : ℂ) • (1 : M2) :=
  evalTorus_diag _ _ _ x

/-- Identification $P_0(H_+) = \mathcal{F}^* \hat{P}_s \mathcal{F}$ of the zero-energy Fermi
projection of `haldaneHPos s` with multiplication by `blochProjMatrix s (2π t)` on
`FourierSpace`. -/
theorem spectralProj_haldaneHPos {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    spectralProj (haldaneHPos s) 0 =
      haldaneFourierEquiv.symm.conjStarAlgEquiv (blochProjOp s) := by
  have hS (x : R2) : evalTorus (ptT2 x) (haldaneSymbolMatTorus s) =
      haldaneSymbolMatrix s 1 ((2 * Real.pi) • x) :=
    Matrix.ext fun i j ↦ haldaneSymbolMatTorus_coe s x i j
  let Λinv := torusMatrixOp (lamInvMatTorus hs)
  let Y := haldaneFourierEquiv.symm.conjStarAlgEquiv Λinv
  have hY_ge : ((1 / 7 : ℝ) : ℂ) • (1 : LL2) ≤ Y := by
    have hB : star (sqrtLamInvMatTorus hs) * sqrtLamInvMatTorus hs =
        lamInvMatTorus hs - ((1 / 7 : ℝ) : ℂ) • 1 := torusMat_ext fun x ↦ by
      have hge : (1 / 7 : ℝ) ≤ (haldaneLambda s ((2 * Real.pi) • x))⁻¹ :=
        one_div (7 : ℝ) ▸ inv_anti₀ (haldaneLambda_pos_of_mem hs _) (haldaneLambda_le_seven hs _)
      rw [evalTorus_mul, evalTorus_sub, evalTorus_smul, evalTorus_one, evalTorus_star,
        evalTorus_sqrtLamInvMatTorus hs x, evalTorus_lamInvMatTorus hs x, star_smul, star_one,
        Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, mul_one, ← sub_smul]
      congr 1; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.2 hge)]; push_cast; rfl
    have hpos : 0 ≤ haldaneFourierEquiv.symm.conjStarAlgEquiv
        (star (torusMatrixOp (sqrtLamInvMatTorus hs)) * torusMatrixOp (sqrtLamInvMatTorus hs)) :=
      map_nonneg _ (star_mul_self_nonneg _)
    rw [star_eq_adjoint, adjoint_torusMatrixOp, ← torusMatrixOp_mul, hB, torusMatrixOp_sub,
      torusMatrixOp_smul, torusMatrixOp_one, map_sub, map_smul, map_one] at hpos
    exact sub_nonneg.1 hpos
  let Φ := haldaneFourierEquiv.conjStarAlgEquiv
  have hL : Φ Y = Λinv := by ext1 w; simp [Φ, Y, LinearIsometryEquiv.conjStarAlgEquiv_apply]
  have hH_op : Φ (haldaneHPos s) = torusMatrixOp (haldaneSymbolMatTorus s) := by
    rw [haldaneFourierEquiv_conj_haldaneHPos s, haldaneFourierSymbolOp_eq_torusMatrixOp]
  have hYH : Y * haldaneHPos s = haldaneHPos s * Y := EquivLike.injective Φ <| by
    rw [map_mul Φ, map_mul Φ, hL, hH_op, ← torusMatrixOp_mul, ← torusMatrixOp_mul]
    exact congrArg torusMatrixOp <| torusMat_ext fun x ↦ by
      rw [evalTorus_mul, evalTorus_mul, evalTorus_lamInvMatTorus hs x, hS x,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
  have hYY_HH : (Y * Y) * (haldaneHPos s * haldaneHPos s) = 1 := EquivLike.injective Φ <| by
    rw [map_mul Φ, map_mul Φ, map_mul Φ, map_one Φ, hL, hH_op, ← torusMatrixOp_mul,
      ← torusMatrixOp_mul, ← torusMatrixOp_mul, ← torusMatrixOp_one]
    refine congrArg torusMatrixOp <| torusMat_ext fun x ↦ ?_
    have hne : (haldaneLambda s ((2 * Real.pi) • x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (haldaneLambda_pos_of_mem hs _).ne'
    rw [evalTorus_mul, evalTorus_mul, evalTorus_mul, evalTorus_one, evalTorus_lamInvMatTorus hs x,
      hS x, haldaneSymbolMatrix_mul_self s (Or.inl rfl), smul_mul_smul_comm, smul_mul_smul_comm,
      one_mul, mul_one, show ((haldaneLambda s ((2 * Real.pi) • x) : ℂ)⁻¹ *
        (haldaneLambda s ((2 * Real.pi) • x) : ℂ)⁻¹) *
        (haldaneLambda s ((2 * Real.pi) • x) : ℂ) ^ 2 = 1 by field_simp [hne], one_smul]
  rw [spectralProj_zero_eq_of_inv_comm (isSelfAdjoint_haldaneHPos s)
    (notMem_spectrum_zero_haldaneHPos hs) (by norm_num) hY_ge hYH hYY_HH]
  refine EquivLike.injective Φ ?_
  have hQ : Φ (haldaneFourierEquiv.symm.conjStarAlgEquiv (blochProjOp s)) = blochProjOp s := by
    ext1 w; simp [Φ, LinearIsometryEquiv.conjStarAlgEquiv_apply]
  rw [map_smul Φ, map_sub Φ, map_one Φ, map_mul Φ, hL, hQ, hH_op, blochProjOp,
    ← torusMatrixOp_mul, ← torusMatrixOp_one, ← torusMatrixOp_sub, ← torusMatrixOp_smul]
  refine congrArg torusMatrixOp <| torusMat_ext fun x ↦ ?_
  rw [evalTorus_smul, evalTorus_sub, evalTorus_one, evalTorus_mul, hS x,
    evalTorus_lamInvMatTorus hs x, Algebra.mul_smul_comm, mul_one]
  ext i j
  simp only [evalTorus, Matrix.map_apply, blochProjMatTorus, Matrix.of_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  rw [blochProjEntry_apply_coe hs, blochProjMatrix_def]; simp [Matrix.one_apply]

/-! ### 2. Real-Space Translation-Invariant Block Kernel and Rapid Decay -/

/-- The $(i, j)$ matrix Fourier coefficient
$K_s(\mathbf{n}) = \int_{[-1/2, 1/2]^2} e^{2\pi i \mathbf{n} \cdot \mathbf{t}}
\hat{P}_s(2\pi \mathbf{t}) \, d\mathbf{t}$ of the Bloch projector $\hat{P}_s$. -/
def blochKernelMatrix (s : ℝ) (n : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ ∫ t in torusUnitBox,
    Complex.exp (2 * Real.pi * Complex.I * ((n.1 : ℂ) * t 0 + (n.2 : ℂ) * t 1)) *
      blochProjMatrix s ((2 * Real.pi) • t) i j

theorem blochKernelMatrix_def (s : ℝ) (n : ℤ × ℤ) : blochKernelMatrix s n = Matrix.of fun i j ↦
    ∫ t in torusUnitBox, Complex.exp (2 * Real.pi * Complex.I * ((n.1 : ℂ) * t 0 +
      (n.2 : ℂ) * t 1)) * blochProjMatrix s ((2 * Real.pi) • t) i j := by rfl

/-- Real-space fiber kernel operator $K_s(\mathbf{n}) : \mathbb{C}^2 \to \mathbb{C}^2$ induced by
`blochKernelMatrix s n`. -/
def blochKernel (s : ℝ) (n : ℤ × ℤ) : FiberSpace 2 →L[ℂ] FiberSpace 2 :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (blochKernelMatrix s n)

theorem blochKernel_def (s : ℝ) (n : ℤ × ℤ) :
    blochKernel s n =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (blochKernelMatrix s n) := by rfl

theorem blochKernelMatrix_eq_mFourierCoeff {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (n : ℤ × ℤ)
    (i j : Fin 2) :
    blochKernelMatrix s n i j = mFourierCoeff (blochProjEntry s i j) ![-n.1, -n.2] := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ ↦ (-1 / 2 : ℝ)), blochKernelMatrix_def]
  have hbox : {x : R2 | ∀ k : Fin 2, x k ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} = torusUnitBox := by
    ext x; simp [torusUnitBox_def, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  rw [hbox, Matrix.of_apply]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun t _ ↦ ?_
  have hneg : -![-n.1, -n.2] = ![n.1, n.2] := by ext k; fin_cases k <;> simp
  rw [hneg, smul_eq_mul, TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_two,
    blochProjEntry_apply_coe hs i j t]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma mFourierLpVol_ae (n : Z2) :
    ((mFourierLpVol ![-n.1, -n.2] : TorusL2) : T2 → ℂ) =ᵐ[volume]
      UnitAddTorus.mFourier ![-n.1, -n.2] := by
  let k : Fin 2 → ℤ := ![-n.1, -n.2]
  let g := ContinuousMap.toLp 2 (volume : Measure T2) ℂ (UnitAddTorus.mFourier k)
  let s : FourierSpace := PiLp.single 2 0 g
  have hcg (m : Fin 2 → ℤ) : mFourierCoeff (g : T2 → ℂ) m = if m = k then 1 else 0 := by
    rw [← Pi.single_apply k (1 : ℂ) m, ← TauCeti.UnitAddTorus.mFourierCoeff_mFourier k m]
    simp_rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae <| (ContinuousMap.coeFn_toLp volume _).mono fun _ h ↦ by dsimp; rw [h]
  have hu : haldaneFourierEquiv.symm s = latticeBasis 2 (n, 0) :=
    lp.ext <| funext fun m ↦ PiLp.ext fun j ↦ by
      have hcf := mFourierCoeff_haldaneFourierEquiv (haldaneFourierEquiv.symm s) j ![-m.1, -m.2]
      rw [haldaneFourierEquiv.apply_symm_apply, show (-![-m.1, -m.2] 0, -![-m.1, -m.2] 1) = m from
        Prod.ext (neg_neg _) (neg_neg _)] at hcf
      rw [← hcf, latticeBasis_apply]; fin_cases j
      · have hk : ![-m.1, -m.2] = k ↔ m = n := by
          simp only [k, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Prod.ext_iff]
          exact ⟨fun ⟨a, b⟩ ↦ ⟨by omega, by omega⟩, fun ⟨a, b⟩ ↦ ⟨by omega, by omega⟩⟩
        change mFourierCoeff (g : T2 → ℂ) ![-m.1, -m.2] = _
        rw [hcg, if_congr hk rfl rfl]; split_ifs <;> simp_all
      · have hm0 : mFourierCoeff ((s 1 : TorusL2) : T2 → ℂ) ![-m.1, -m.2] = 0 := by
          rw [show (s 1 : TorusL2) = 0 by simp [s],
            TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
          exact (integral_congr_ae <| (Lp.coeFn_zero ℂ 2 volume).mono fun _ _ ↦ by simp).trans
            (integral_zero _ _)
        change mFourierCoeff ((s 1 : TorusL2) : T2 → ℂ) ![-m.1, -m.2] = _
        rw [hm0]; by_cases hmn : m = n <;> simp [hmn]
  have h1 := congrArg (fun v ↦ haldaneFourierEquiv v 0) hu
  rw [haldaneFourierEquiv.apply_symm_apply, haldaneFourierEquiv_latticeBasis,
    PiLp.single_eq_same, PiLp.single_eq_same] at h1
  exact h1 ▸ ContinuousMap.coeFn_toLp volume (UnitAddTorus.mFourier k)

/-- The real-space block kernel of $P_0(H_+)$ is translation-invariant and equals
`blochKernel s (x - y)`. -/
theorem opBlock_spectralProj_haldaneHPos {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (x y : ℤ × ℤ) :
    opBlock (spectralProj (haldaneHPos s) 0) x y = blochKernel s (x - y) := by
  let P := spectralProj (haldaneHPos s) 0
  have hinner (i j : Fin 2) :
      ⟪bFun i, opBlock P x y (bFun j)⟫_ℂ = ⟪bFun i, blochKernel s (x - y) (bFun j)⟫_ℂ := by
    have hlhs : ⟪bFun i, opBlock P x y (bFun j)⟫_ℂ =
        ⟪latticeBasis 2 (x, i), P (latticeBasis 2 (y, j))⟫_ℂ := by
      rw [latticeBasis_apply, latticeBasis_apply, lp.inner_eq_tsum, tsum_eq_single x fun z hz ↦
        by rw [lp.single_apply_ne (E := fun _ : Z2 ↦ FiberSpace 2) 2 x _ hz, inner_zero_left]]
      simp [opBlock_apply]
    have hrhs : ⟪bFun i, blochKernel s (x - y) (bFun j)⟫_ℂ = blochKernelMatrix s (x - y) i j := by
      rw [blochKernel_def, EuclideanSpace.basisFun_inner, show bFun j =
          WithLp.toLp 2 (Pi.single j (1 : ℂ)) from by ext k; simp [
            EuclideanSpace.basisFun_apply, Pi.single_apply],
        Matrix.toEuclideanCLM_toLp, WithLp.ofLp_toLp, Matrix.mulVec_single]
      simp [Matrix.col_apply]
    rw [hlhs, hrhs, ← haldaneFourierEquiv.inner_map_map]; dsimp only [P]
    rw [spectralProj_haldaneHPos hs, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      haldaneFourierEquiv.apply_symm_apply, LinearIsometryEquiv.symm_symm,
      haldaneFourierEquiv_latticeBasis x i, haldaneFourierEquiv_latticeBasis y j,
      PiLp.inner_apply, Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp),
      PiLp.single_eq_same, MeasureTheory.L2.inner_def]
    have hproj_ae : ((blochProjOp s (PiLp.single 2 j (mFourierLpVol ![-y.1, -y.2])) i :
        TorusL2) : T2 → ℂ) =ᵐ[volume] fun t ↦
          blochProjEntry s i j t * UnitAddTorus.mFourier ![-y.1, -y.2] t := by
      rw [blochProjOp]
      filter_upwards [torusMatrixOp_ae (blochProjMatTorus s)
        (PiLp.single 2 j (mFourierLpVol ![-y.1, -y.2])) i, mFourierLpVol_ae y] with t ht hy
      rw [ht, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
      simp only [PiLp.single_eq_same, blochProjMatTorus, Matrix.of_apply, hy]
    have hint_eq : (∫ t : T2, ⟪(mFourierLpVol ![-x.1, -x.2] : T2 → ℂ) t,
        ((blochProjOp s (PiLp.single 2 j (mFourierLpVol ![-y.1, -y.2])) i :
          TorusL2) : T2 → ℂ) t⟫_ℂ) = ∫ t : T2,
          UnitAddTorus.mFourier (-(![-(x - y).1, -(x - y).2])) t • blochProjEntry s i j t := by
      refine integral_congr_ae ?_
      filter_upwards [mFourierLpVol_ae x, hproj_ae] with t hx hproj
      rw [RCLike.inner_apply, hx, hproj, ← UnitAddTorus.mFourier_neg, mul_assoc,
        ← UnitAddTorus.mFourier_add, show ![-y.1, -y.2] + -![-x.1, -x.2] =
          -(![-(x - y).1, -(x - y).2]) by ext k; fin_cases k <;> simp [sub_eq_add_neg] <;> ring,
        smul_eq_mul, mul_comm]
    rw [hint_eq, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      ← blochKernelMatrix_eq_mFourierCoeff hs (x - y) i j]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [show v = ∑ j : Fin 2, v j • bFun j from by ext k; fin_cases k <;> simp [
    EuclideanSpace.basisFun_apply], map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, map_smul]; congr 1; ext i
  rw [← EuclideanSpace.basisFun_inner (Fin 2) ℂ (opBlock P x y _) i,
    ← EuclideanSpace.basisFun_inner (Fin 2) ℂ (blochKernel s (x - y) _) i]
  exact hinner i j

private lemma norm_toEuclideanCLM_le_sum (M : M2) :
    ‖mCLM M‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ := by
  let C : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine opNorm_le_bound _ hC0 fun v ↦ ?_
  have hrow (i : Fin 2) : ‖mCLM M v i‖ ≤ (∑ j : Fin 2, ‖M i j‖) * ‖v‖ := by
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 := PiLp.norm_apply_le v 0; have h1 := PiLp.norm_apply_le v 1
    exact (norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul]; nlinarith [norm_nonneg (M i 0), norm_nonneg (M i 1)])
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _)),
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, mul_pow]
  have hr0 := pow_le_pow_left₀ (norm_nonneg _) (hrow 0) 2
  have hr1 := pow_le_pow_left₀ (norm_nonneg _) (hrow 1) 2
  have hsq : (∑ j : Fin 2, ‖M 0 j‖) ^ 2 + (∑ j : Fin 2, ‖M 1 j‖) ^ 2 ≤ C ^ 2 := by
    dsimp [C]; simp only [Fin.sum_univ_two] at *
    nlinarith [norm_nonneg (M 0 0), norm_nonneg (M 0 1), norm_nonneg (M 1 0), norm_nonneg (M 1 1)]
  nlinarith [sq_nonneg ‖v‖]

private def zWeight (m : ℤ) : ℝ := 1 + |(m : ℝ)|

private lemma zWeight_ge_one (m : ℤ) : 1 ≤ zWeight m := by
  rw [zWeight]; linarith [abs_nonneg (m : ℝ)]

private lemma zWeight_pos (m : ℤ) : 0 < zWeight m := lt_of_lt_of_le zero_lt_one (zWeight_ge_one m)
private lemma zWeight_nonneg (m : ℤ) : 0 ≤ zWeight m := (zWeight_pos m).le

/-- Rapid decay $\|K_s(\mathbf{n})\| \le C / ((1 + |n_1|)^k (1 + |n_2|)^k)$ of the Bloch
projector real-space kernel for any $k \in \mathbb{N}$ and $s \in (0, 1]$. -/
theorem norm_blochKernel_le_pow {s : ℝ} (hs : s ∈ Set.Ioc 0 1) (k : ℕ) :
    ∃ C ≥ 0, ∀ n : ℤ × ℤ,
      ‖blochKernel s n‖ ≤ C / ((1 + |(n.1 : ℝ)|) ^ k * (1 + |(n.2 : ℝ)|) ^ k) := by
  have hentry (i j : Fin 2) : ∃ Cij ≥ 0, ∀ n : Z2,
      (zWeight n.1 ^ k * zWeight n.2 ^ k) * ‖blochKernelMatrix s n i j‖ ≤ Cij := by
    have hsm := blochProjEntry_mem_smoothFunctions hs i j
    obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound hsm (2 * k)
    refine ⟨2 ^ (2 * k + 1) * M, mul_nonneg (by positivity) hM.nonneg, fun n ↦ ?_⟩
    let m : Fin 2 → ℤ := ![-n.1, -n.2]
    have hz (l : Fin 2) : 1 + |(m l : ℝ)| ≤ 1 + ‖m‖ := by
      linarith [show |(m l : ℝ)| = ‖m l‖ from rfl, norm_le_pi_norm m l]
    have hz0 : zWeight n.1 ≤ 1 + ‖m‖ := by rw [zWeight]; simpa [m, abs_neg] using hz 0
    have hz1 : zWeight n.2 ≤ 1 + ‖m‖ := by rw [zWeight]; simpa [m, abs_neg] using hz 1
    have hpow : zWeight n.1 ^ k * zWeight n.2 ^ k ≤ (1 + ‖m‖) ^ (2 * k) :=
      (mul_le_mul (pow_le_pow_left₀ (zWeight_nonneg _) hz0 k)
        (pow_le_pow_left₀ (zWeight_nonneg _) hz1 k) (pow_nonneg (zWeight_nonneg _) _)
        (by positivity)).trans_eq (by rw [← pow_add, ← two_mul])
    rw [blochKernelMatrix_eq_mFourierCoeff hs n i j]
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
      (TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
        ((mem_smoothFunctions.1 hsm).of_le (WithTop.coe_le_coe.2 le_top)) hM m)
  choose C hC0 hC using hentry
  refine ⟨∑ i : Fin 2, ∑ j : Fin 2, C i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC0 i j, fun n ↦ ?_⟩
  have hpos : 0 < zWeight n.1 ^ k * zWeight n.2 ^ k :=
    mul_pos (pow_pos (zWeight_pos _) k) (pow_pos (zWeight_pos _) k)
  change ‖blochKernel s n‖ ≤ _ / (zWeight n.1 ^ k * zWeight n.2 ^ k)
  rw [le_div_iff₀ hpos]
  calc ‖blochKernel s n‖ * (zWeight n.1 ^ k * zWeight n.2 ^ k)
      ≤ (∑ i, ∑ j, ‖blochKernelMatrix s n i j‖) * (zWeight n.1 ^ k * zWeight n.2 ^ k) :=
        mul_le_mul_of_nonneg_right (norm_toEuclideanCLM_le_sum _) hpos.le
    _ = ∑ i, ∑ j, (zWeight n.1 ^ k * zWeight n.2 ^ k) * ‖blochKernelMatrix s n i j‖ := by
        simp_rw [Finset.sum_mul, mul_comm]
    _ ≤ ∑ i, ∑ j, C i j := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hC i j n

/-- Rapid decay $\|K_s(\mathbf{n})\| \le C / ((1 + |n_1|^3)(1 + |n_2|^3))$ of the Bloch projector
real-space kernel for $s \in (0, 1]$. -/
theorem norm_blochKernel_le {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    ∃ C ≥ 0, ∀ n : ℤ × ℤ,
      ‖blochKernel s n‖ ≤ C / ((1 + |(n.1 : ℝ)| ^ 3) * (1 + |(n.2 : ℝ)| ^ 3)) := by
  obtain ⟨C, hC0, hC⟩ := norm_blochKernel_le_pow hs 3
  refine ⟨C, hC0, fun n ↦ (hC n).trans (div_le_div_of_nonneg_left hC0 (by positivity) ?_)⟩
  have hle (k : ℤ) : 1 + |(k : ℝ)| ^ 3 ≤ (1 + |(k : ℝ)|) ^ 3 := by
    nlinarith [sq_nonneg |(k : ℝ)|, abs_nonneg (k : ℝ)]
  exact mul_le_mul (hle n.1) (hle n.2) (by positivity) (by positivity)

end Papers.arxiv_2311_00918
