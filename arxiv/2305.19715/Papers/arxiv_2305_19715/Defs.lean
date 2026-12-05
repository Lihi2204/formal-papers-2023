module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Infinite order
   differential operators associated with superoscillations in the half-plane barrier",
   arXiv:2305.19715 (v1), https://arxiv.org/abs/2305.19715v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FockSpace.ExponentialType
public import PaperLib.Analysis.FockSpace.MultiPartialDeriv
public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Papers.arxiv_2305_19715.Geometry
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Core Spaces, Green's Functions, and Infinite-Order Differential Operators

This module defines the analytic and operator-theoretic objects of `arXiv:2305.19715v1`:
the space $\mathcal{A}_1(\mathbb{C}^2)$ of entire functions of exponential type at most $1$ and
its convergence topology, superoscillatory sequences and supershift, the auxiliary function
$\Lambda$, the Dirichlet and Neumann Green's functions $G_{D,N}$ and reduced kernels
$\widetilde{G}_{D,N}$, the regularized wave function $\Psi_{D,N}$, and the infinite-order
differential operator $U_{D,N}(t, \mathbf{x})$.

## Main declarations

* `Papers.arxiv_2305_19715.ofRealVec`, `Papers.arxiv_2305_19715.cBilin`,
  `Papers.arxiv_2305_19715.cPolarPoint`: real-to-complex isometric embedding $\mathbb{R}^2
  \hookrightarrow \mathbb{C}^2$, complex bilinear pairing $\mathbf{k}\mathbf{z}$, and rotated
  polar rays $z(\cos\theta, \sin\theta)$.
* `Papers.arxiv_2305_19715.IsExpTypeA1`, `Papers.arxiv_2305_19715.A1Tendsto`: the space
  $\mathcal{A}_1(\mathbb{C}^2)$ and its sequential convergence.
* `Papers.arxiv_2305_19715.IsSuperoscillating`, `Papers.arxiv_2305_19715.AdmitsSupershift`:
  two-dimensional superoscillations and general supershift on topological spaces.
* `Papers.arxiv_2305_19715.BoundaryCond`, `Papers.arxiv_2305_19715.lambdaFun`,
  `Papers.arxiv_2305_19715.greenFunRad`, `Papers.arxiv_2305_19715.greenFun`,
  `Papers.arxiv_2305_19715.greenFunRed`, `Papers.arxiv_2305_19715.psiRegInt`,
  `Papers.arxiv_2305_19715.psiWave`: Green's functions and regularized Schrödinger wave function.
* `Papers.arxiv_2305_19715.partialDeriv2D`, `Papers.arxiv_2305_19715.diffCoeffWith`,
  `Papers.arxiv_2305_19715.diffCoeff`, `Papers.arxiv_2305_19715.diffOp`: partial
  derivatives, expansion coefficients $c_{n_1, n_2}$, and operator $U_{D,N}(t, \mathbf{x})$.

## Source correspondence

* `main.tex` (`arXiv:2305.19715v1`, Section 1, L104–165;
  Section 2, L187–241; Section 3, L281–305; Section 4, L448–462): core definitions.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2305_19715

/-! ### Complex Vectors, Bilinear Pairing, and Polar Rays -/

/-- Canonical real-linear isometric embedding of `EuclideanSpace ℝ (Fin 2)` into
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def ofRealVec : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun x := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![(x 0 : ℂ), (x 1 : ℂ)]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]

/-- Definitional unfolding of `ofRealVec`. -/
theorem ofRealVec_def (x : EuclideanSpace ℝ (Fin 2)) :
    ofRealVec x = (EuclideanSpace.equiv (Fin 2) ℂ).symm ![(x 0 : ℂ), (x 1 : ℂ)] := by
  rw [ofRealVec]; rfl

theorem ofRealVec_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : ofRealVec x 0 = (x 0 : ℂ) := by
  rw [ofRealVec_def]; rfl

theorem ofRealVec_apply_one (x : EuclideanSpace ℝ (Fin 2)) : ofRealVec x 1 = (x 1 : ℂ) := by
  rw [ofRealVec_def]; rfl

@[simp]
theorem ofRealVec_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ofRealVec x i = (x i : ℂ) := by
  fin_cases i
  · exact ofRealVec_apply_zero x
  · exact ofRealVec_apply_one x

theorem norm_ofRealVec (x : EuclideanSpace ℝ (Fin 2)) : ‖ofRealVec x‖ = ‖x‖ :=
  ofRealVec.norm_map x

@[fun_prop]
theorem continuous_ofRealVec : Continuous (ofRealVec : EuclideanSpace ℝ (Fin 2) → _) :=
  ofRealVec.continuous

@[fun_prop]
theorem measurable_ofRealVec : Measurable (ofRealVec : EuclideanSpace ℝ (Fin 2) → _) :=
  continuous_ofRealVec.measurable

/-- `ofRealVec` is a closed topological embedding $\mathbb{R}^2 \hookrightarrow \mathbb{C}^2$. -/
theorem isClosedEmbedding_ofRealVec :
    Topology.IsClosedEmbedding (ofRealVec : EuclideanSpace ℝ (Fin 2) → _) := by
  refine ⟨ofRealVec.isometry.isEmbedding, ?_⟩
  have hrange : range (ofRealVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) =
      {z | (z 0).im = 0 ∧ (z 1).im = 0} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      simp
    · rintro ⟨h0, h1⟩
      refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![(z 0).re, (z 1).re], ?_⟩
      ext i
      fin_cases i
      · apply Complex.ext <;> simp [h0]
      · apply Complex.ext <;> simp [h1]
  rw [hrange]
  exact (isClosed_eq (Complex.continuous_im.comp
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous) continuous_const).inter
    (isClosed_eq (Complex.continuous_im.comp
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous) continuous_const)

/-- The bilinear dot product $\mathbf{w}\mathbf{z} = w_1 z_1 + w_2 z_2$ on
`EuclideanSpace ℂ (Fin 2)` (without conjugation). -/
def cBilin (w z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  w 0 * z 0 + w 1 * z 1

/-- Definitional unfolding of `cBilin`. -/
theorem cBilin_def (w z : EuclideanSpace ℂ (Fin 2)) :
    cBilin w z = w 0 * z 0 + w 1 * z 1 := by
  rw [cBilin]

theorem cBilin_apply (w z : EuclideanSpace ℂ (Fin 2)) :
    cBilin w z = w 0 * z 0 + w 1 * z 1 :=
  cBilin_def w z

theorem cBilin_comm (w z : EuclideanSpace ℂ (Fin 2)) : cBilin w z = cBilin z w := by
  simp only [cBilin_def]; ring

@[simp]
theorem cBilin_zero_left (z : EuclideanSpace ℂ (Fin 2)) : cBilin 0 z = 0 := by
  simp [cBilin_def]

@[simp]
theorem cBilin_zero_right (w : EuclideanSpace ℂ (Fin 2)) : cBilin w 0 = 0 := by
  simp [cBilin_def]

theorem cBilin_add_right (w z₁ z₂ : EuclideanSpace ℂ (Fin 2)) :
    cBilin w (z₁ + z₂) = cBilin w z₁ + cBilin w z₂ := by
  simp only [cBilin_def, PiLp.add_apply]; ring

theorem cBilin_smul_right (c : ℂ) (w z : EuclideanSpace ℂ (Fin 2)) :
    cBilin w (c • z) = c * cBilin w z := by
  simp only [cBilin_def, PiLp.smul_apply, smul_eq_mul]; ring

@[fun_prop]
theorem continuous_cBilin : Continuous (fun p : EuclideanSpace ℂ (Fin 2) ×
    EuclideanSpace ℂ (Fin 2) ↦ cBilin p.1 p.2) := by
  simp_rw [cBilin_def]
  exact ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous.comp continuous_fst |>.mul
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous.comp continuous_snd)).add
    ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous.comp continuous_fst |>.mul
      ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous.comp continuous_snd))

/-- `z ↦ cBilin w z` is entire on `EuclideanSpace ℂ (Fin 2)`. -/
theorem differentiable_cBilin_right (w : EuclideanSpace ℂ (Fin 2)) :
    Differentiable ℂ (fun z ↦ cBilin w z) := by
  simp_rw [cBilin_def]
  exact ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable.const_mul (w 0)).add
    ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable.const_mul (w 1))

/-- `w ↦ cBilin w z` is entire on `EuclideanSpace ℂ (Fin 2)`. -/
theorem differentiable_cBilin_left (z : EuclideanSpace ℂ (Fin 2)) :
    Differentiable ℂ (fun w ↦ cBilin w z) := by
  simpa only [cBilin_comm] using differentiable_cBilin_right z

/-- Cauchy–Schwarz bound `‖cBilin w z‖ ≤ ‖w‖ * ‖z‖`. -/
theorem norm_cBilin_le (w z : EuclideanSpace ℂ (Fin 2)) :
    ‖cBilin w z‖ ≤ ‖w‖ * ‖z‖ := by
  have htri : ‖cBilin w z‖ ≤ ‖w 0‖ * ‖z 0‖ + ‖w 1‖ * ‖z 1‖ := by
    rw [cBilin_def]
    exact (norm_add_le _ _).trans (by simp only [norm_mul, le_rfl])
  have hsq : (‖w 0‖ * ‖z 0‖ + ‖w 1‖ * ‖z 1‖) ^ 2 ≤ (‖w‖ * ‖z‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [sq_nonneg (‖w 0‖ * ‖z 1‖ - ‖w 1‖ * ‖z 0‖)]
  nlinarith [norm_nonneg (cBilin w z), norm_nonneg w, norm_nonneg z,
    mul_nonneg (norm_nonneg w) (norm_nonneg z),
    sq_le_sq.mp hsq]

/-- Complexified polar point $z (\cos\theta, \sin\theta) \in \mathbb{C}^2$. -/
noncomputable def cPolarPoint (z : ℂ) (θ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm ![z * (Real.cos θ : ℂ), z * (Real.sin θ : ℂ)]

/-- Definitional unfolding of `cPolarPoint`. -/
theorem cPolarPoint_def (z : ℂ) (θ : ℝ) :
    cPolarPoint z θ =
      (EuclideanSpace.equiv (Fin 2) ℂ).symm ![z * (Real.cos θ : ℂ), z * (Real.sin θ : ℂ)] := by
  rw [cPolarPoint]

@[simp]
theorem cPolarPoint_apply_zero (z : ℂ) (θ : ℝ) : cPolarPoint z θ 0 = z * (Real.cos θ : ℂ) := by
  rw [cPolarPoint]; rfl

@[simp]
theorem cPolarPoint_apply_one (z : ℂ) (θ : ℝ) : cPolarPoint z θ 1 = z * (Real.sin θ : ℂ) := by
  rw [cPolarPoint]; rfl

@[simp]
theorem cPolarPoint_ofReal (r θ : ℝ) :
    cPolarPoint (r : ℂ) θ = ofRealVec (polarPoint r θ) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem norm_cPolarPoint (z : ℂ) (θ : ℝ) : ‖cPolarPoint z θ‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [cPolarPoint_apply_zero, cPolarPoint_apply_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  calc (‖z‖ * |Real.cos θ|) ^ 2 + (‖z‖ * |Real.sin θ|) ^ 2
      = ‖z‖ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          simp only [mul_pow, sq_abs]; ring
    _ = ‖z‖ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

@[fun_prop]
theorem continuous_cPolarPoint : Continuous (fun p : ℂ × ℝ ↦ cPolarPoint p.1 p.2) := by
  simp_rw [cPolarPoint_def]
  refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst.mul
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd))
  · exact continuous_fst.mul
      (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd))

/-- `z ↦ cPolarPoint z θ` is complex-differentiable on `ℂ` for every angle `θ`. -/
theorem differentiable_cPolarPoint_left (θ : ℝ) :
    Differentiable ℂ (fun z ↦ cPolarPoint z θ) := by
  have hfun : (fun z ↦ cPolarPoint z θ) = fun z ↦ z • cPolarPoint 1 θ := by
    ext z i
    fin_cases i <;> simp [PiLp.smul_apply]
  rw [hfun]
  exact differentiable_id.smul_const (cPolarPoint 1 θ)

/-! ### The Space $\mathcal{A}_1(\mathbb{C}^2)$ and Convergence -/

/-- Membership in $\mathcal{A}_1(\mathbb{C}^2)$: $F : \mathbb{C}^2 \to \mathbb{C}$ is entire and
satisfies $|F(\mathbf{z})| \le A e^{B |\mathbf{z}|}$ for some $A, B \ge 0$. -/
def IsExpTypeA1 (F : EuclideanSpace ℂ (Fin 2) → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∃ A ≥ 0, ∃ B ≥ 0, ∀ z, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)

/-- Definitional unfolding of `IsExpTypeA1`. -/
theorem isExpTypeA1_def (F : EuclideanSpace ℂ (Fin 2) → ℂ) :
    IsExpTypeA1 F ↔
      Differentiable ℂ F ∧ ∃ A ≥ 0, ∃ B ≥ 0, ∀ z, ‖F z‖ ≤ A * Real.exp (B * ‖z‖) := by
  rw [IsExpTypeA1]

theorem IsExpTypeA1.differentiable {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) :
    Differentiable ℂ F :=
  (isExpTypeA1_def F).mp hF |>.1

theorem IsExpTypeA1.continuous {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) :
    Continuous F :=
  hF.differentiable.continuous

/-- Any `F ∈ IsExpTypeA1` admits constants `A ≥ 0` and `B > 0` with `‖F z‖ ≤ A * exp (B * ‖z‖)`. -/
theorem IsExpTypeA1.exists_pos_bound {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) :
    ∃ A ≥ 0, ∃ B > 0, ∀ z, ‖F z‖ ≤ A * Real.exp (B * ‖z‖) := by
  obtain ⟨_, A, hA, B, hB, hbound⟩ := (isExpTypeA1_def F).mp hF
  refine ⟨A, hA, B + 1, by linarith, fun z ↦ ?_⟩
  refine (hbound z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
  nlinarith [norm_nonneg z]

theorem isExpTypeA1_zero : IsExpTypeA1 0 := by
  rw [isExpTypeA1_def]
  exact ⟨differentiable_const 0, 0, le_rfl, 0, le_rfl, fun z ↦ by simp⟩

theorem isExpTypeA1_neg {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) :
    IsExpTypeA1 (-F) := by
  obtain ⟨hd, A, hA, B, hB, hbound⟩ := (isExpTypeA1_def F).mp hF
  rw [isExpTypeA1_def]
  exact ⟨hd.neg, A, hA, B, hB, fun z ↦ by simpa using hbound z⟩

theorem isExpTypeA1_add {F G : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hF : IsExpTypeA1 F) (hG : IsExpTypeA1 G) : IsExpTypeA1 (F + G) := by
  obtain ⟨hdF, AF, hAF, BF, hBF, hbF⟩ := (isExpTypeA1_def F).mp hF
  obtain ⟨hdG, AG, hAG, BG, hBG, hbG⟩ := (isExpTypeA1_def G).mp hG
  rw [isExpTypeA1_def]
  refine ⟨hdF.add hdG, AF + AG, add_nonneg hAF hAG, max BF BG, le_max_of_le_left hBF, fun z ↦ ?_⟩
  have h1 := hbF z
  have h2 := hbG z
  have he1 : Real.exp (BF * ‖z‖) ≤ Real.exp (max BF BG * ‖z‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  have he2 : Real.exp (BG * ‖z‖) ≤ Real.exp (max BF BG * ‖z‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z))
  calc ‖(F + G) z‖ ≤ ‖F z‖ + ‖G z‖ := norm_add_le _ _
    _ ≤ AF * Real.exp (BF * ‖z‖) + AG * Real.exp (BG * ‖z‖) := add_le_add h1 h2
    _ ≤ AF * Real.exp (max BF BG * ‖z‖) + AG * Real.exp (max BF BG * ‖z‖) :=
        add_le_add (mul_le_mul_of_nonneg_left he1 hAF) (mul_le_mul_of_nonneg_left he2 hAG)
    _ = (AF + AG) * Real.exp (max BF BG * ‖z‖) := by ring

theorem isExpTypeA1_sub {F G : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hF : IsExpTypeA1 F) (hG : IsExpTypeA1 G) : IsExpTypeA1 (F - G) := by
  rw [sub_eq_add_neg]
  exact isExpTypeA1_add hF (isExpTypeA1_neg hG)

theorem isExpTypeA1_smul (c : ℂ) {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) :
    IsExpTypeA1 (c • F) := by
  obtain ⟨hd, A, hA, B, hB, hbound⟩ := (isExpTypeA1_def F).mp hF
  rw [isExpTypeA1_def]
  refine ⟨hd.const_smul c, ‖c‖ * A, mul_nonneg (norm_nonneg c) hA, B, hB, fun z ↦ ?_⟩
  calc ‖(c • F) z‖ = ‖c‖ * ‖F z‖ := norm_smul c (F z)
    _ ≤ ‖c‖ * (A * Real.exp (B * ‖z‖)) := mul_le_mul_of_nonneg_left (hbound z) (norm_nonneg c)
    _ = (‖c‖ * A) * Real.exp (B * ‖z‖) := by ring

/-- Every plane wave `z ↦ Complex.exp (Complex.I * cBilin k z)` belongs to
$\mathcal{A}_1(\mathbb{C}^2)$. -/
theorem isExpTypeA1_exp_cBilin (k : EuclideanSpace ℂ (Fin 2)) :
    IsExpTypeA1 (fun z ↦ Complex.exp (Complex.I * cBilin k z)) := by
  rw [isExpTypeA1_def]
  refine ⟨((differentiable_cBilin_right k).const_mul Complex.I).cexp, 1, zero_le_one,
    ‖k‖, norm_nonneg k, fun z ↦ ?_⟩
  rw [one_mul, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  calc (Complex.I * cBilin k z).re
      ≤ ‖Complex.I * cBilin k z‖ := Complex.re_le_norm _
    _ = ‖cBilin k z‖ := by simp
    _ ≤ ‖k‖ * ‖z‖ := norm_cBilin_le k z

/-- Every monomial `z ↦ z 0 ^ n₁ * z 1 ^ n₂` belongs to $\mathcal{A}_1(\mathbb{C}^2)$. -/
theorem isExpTypeA1_monomial (n₁ n₂ : ℕ) :
    IsExpTypeA1 (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0 ^ n₁ * z 1 ^ n₂) := by
  rw [isExpTypeA1_def]
  have hd : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0 ^ n₁ * z 1 ^ n₂) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable.pow n₁).mul
      ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable.pow n₂)
  refine ⟨hd, ((n₁ + n₂).factorial : ℝ), Nat.cast_nonneg _, 1, zero_le_one, fun z ↦ ?_⟩
  have h0 : ‖z 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
  have h1 : ‖z 1‖ ≤ ‖z‖ := PiLp.norm_apply_le z 1
  have hpow : ‖z‖ ^ (n₁ + n₂) ≤ ((n₁ + n₂).factorial : ℝ) * Real.exp (1 * ‖z‖) := by
    rw [one_mul]
    have hle := Real.pow_div_factorial_le_exp ‖z‖ (norm_nonneg z) (n₁ + n₂)
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < ((n₁ + n₂).factorial : ℝ))).mp hle |>.trans_eq
      (mul_comm _ _)
  calc ‖z 0 ^ n₁ * z 1 ^ n₂‖
      = ‖z 0‖ ^ n₁ * ‖z 1‖ ^ n₂ := by simp
    _ ≤ ‖z‖ ^ n₁ * ‖z‖ ^ n₂ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 _)
        (pow_le_pow_left₀ (norm_nonneg _) h1 _) (by positivity) (by positivity)
    _ = ‖z‖ ^ (n₁ + n₂) := (pow_add ‖z‖ n₁ n₂).symm
    _ ≤ ((n₁ + n₂).factorial : ℝ) * Real.exp (1 * ‖z‖) := hpow

/-- Equivalence between `IsExpTypeA1` and `Complex.IsExponentialType` on coordinate functions
`(Fin 2 → ℂ) → ℂ`. -/
theorem isExpTypeA1_iff_isExponentialType (F : EuclideanSpace ℂ (Fin 2) → ℂ) :
    IsExpTypeA1 F ↔
      Complex.IsExponentialType
        (fun z : Fin 2 → ℂ ↦ F ((EuclideanSpace.equiv (Fin 2) ℂ).symm z)) := by
  let e : (Fin 2 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm
  let eInv : EuclideanSpace ℂ (Fin 2) →L[ℂ] (Fin 2 → ℂ) := EuclideanSpace.equiv (Fin 2) ℂ
  have hnorm_le (z : Fin 2 → ℂ) : ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm z‖ ≤ ∑ j, ‖z j‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (EuclideanSpace.equiv (Fin 2) ℂ).symm z 0 = z 0 := rfl
    have h1 : (EuclideanSpace.equiv (Fin 2) ℂ).symm z 1 = z 1 := rfl
    rw [h0, h1]
    nlinarith [norm_nonneg (z 0), norm_nonneg (z 1),
      sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖, mul_nonneg (norm_nonneg (z 0)) (norm_nonneg (z 1))]
  have hsum_le (z : Fin 2 → ℂ) :
      (∑ j, ‖z j‖) ≤ 2 * ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm z‖ := by
    rw [Fin.sum_univ_two]
    have h0 : ‖z 0‖ ≤ ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm z‖ :=
      PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin 2) ℂ).symm z) 0
    have h1 : ‖z 1‖ ≤ ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm z‖ :=
      PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin 2) ℂ).symm z) 1
    linarith
  rw [isExpTypeA1_def, Complex.isExponentialType_def]
  constructor
  · rintro ⟨hd, A, hA, B, hB, hb⟩
    refine ⟨?_, max A 1, by positivity, max B 1, by positivity, fun z ↦ ?_⟩
    · convert hd.comp e.differentiable; rfl
    · refine (hb _).trans ?_
      refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le (by positivity)
      calc B * ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm z‖
          ≤ max B 1 * ‖(EuclideanSpace.equiv (Fin 2) ℂ).symm z‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ max B 1 * ∑ j, ‖z j‖ := mul_le_mul_of_nonneg_left (hnorm_le z) (by positivity)
  · rintro ⟨hd, C, hC, a, ha, hb⟩
    have hdF : Differentiable ℂ F := by
      have hcomp : F = (fun z : Fin 2 → ℂ ↦ F ((EuclideanSpace.equiv (Fin 2) ℂ).symm z)) ∘
          eInv := by
        ext z
        exact congr_arg F ((EuclideanSpace.equiv (Fin 2) ℂ).symm_apply_apply z).symm
      rw [hcomp]
      convert hd.comp eInv.differentiable
    refine ⟨hdF, C, hC.le, 2 * a, by positivity, fun z ↦ ?_⟩
    have hz := hb (EuclideanSpace.equiv (Fin 2) ℂ z)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hz
    refine hz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
    have hsum := hsum_le (EuclideanSpace.equiv (Fin 2) ℂ z)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hsum
    calc a * ∑ j, ‖z j‖ ≤ a * (2 * ‖z‖) := mul_le_mul_of_nonneg_left hsum ha.le
      _ = 2 * a * ‖z‖ := by ring

/-- Convergence in $\mathcal{A}_1(\mathbb{C}^2)$: $F_n, F_0 \in \mathcal{A}_1(\mathbb{C}^2)$ and
there exists $B \ge 0$ with $\lim_{n\to\infty} \sup_{\mathbf{z} \in \mathbb{C}^2}
|F_n(\mathbf{z}) - F_0(\mathbf{z})| e^{-B |\mathbf{z}|} = 0$, formalized via the
`ℝ≥0∞` supremum so unbounded differences cannot collapse to `0`. -/
def A1Tendsto (F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ)
    (F₀ : EuclideanSpace ℂ (Fin 2) → ℂ) : Prop :=
  (∀ n, IsExpTypeA1 (F n)) ∧ IsExpTypeA1 F₀ ∧
    ∃ B : ℝ, 0 ≤ B ∧
      Tendsto (fun n ↦ ⨆ z : EuclideanSpace ℂ (Fin 2),
        ENNReal.ofReal (‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖))) atTop (𝓝 0)

/-- Definitional unfolding of `A1Tendsto`. -/
theorem a1Tendsto_def (F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ)
    (F₀ : EuclideanSpace ℂ (Fin 2) → ℂ) :
    A1Tendsto F F₀ ↔
      (∀ n, IsExpTypeA1 (F n)) ∧ IsExpTypeA1 F₀ ∧
        ∃ B : ℝ, 0 ≤ B ∧
          Tendsto (fun n ↦ ⨆ z : EuclideanSpace ℂ (Fin 2),
            ENNReal.ofReal (‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖))) atTop (𝓝 0) := by
  rw [A1Tendsto]

/-- Equivalence between `A1Tendsto` and uniform weighted exponential decay on $\mathbb{C}^2$. -/
theorem a1Tendsto_iff_uniform (F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ)
    (F₀ : EuclideanSpace ℂ (Fin 2) → ℂ) :
    A1Tendsto F F₀ ↔
      (∀ n, IsExpTypeA1 (F n)) ∧ IsExpTypeA1 F₀ ∧
        ∃ B ≥ 0, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ z,
          ‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖) ≤ ε := by
  rw [a1Tendsto_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun B ↦
    and_congr_right fun _ ↦ ?_
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε))
    refine ⟨N, fun n hn z ↦ ?_⟩
    have hle : ENNReal.ofReal (‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖)) ≤ ENNReal.ofReal ε :=
      (le_iSup (fun w ↦ ENNReal.ofReal (‖F n w - F₀ w‖ * Real.exp (-B * ‖w‖))) z).trans
        (hN n hn)
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp hle
  · intro h δ hδ
    by_cases htop : δ = ⊤
    · subst htop; exact Eventually.of_forall fun _ ↦ le_top
    · have hpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
      obtain ⟨N, hN⟩ := h δ.toReal hpos
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ iSup_le fun z ↦ ?_⟩
      simpa only [ENNReal.ofReal_toReal htop] using ENNReal.ofReal_le_ofReal (hN n hn z)

/-- Equivalence between `A1Tendsto` and explicit eventual boundedness plus `sSup` convergence in
`ℝ`. -/
theorem a1Tendsto_iff_bddAbove_sSup (F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ)
    (F₀ : EuclideanSpace ℂ (Fin 2) → ℂ) :
    A1Tendsto F F₀ ↔
      (∀ n, IsExpTypeA1 (F n)) ∧ IsExpTypeA1 F₀ ∧
        ∃ B ≥ 0,
          (∀ᶠ n in atTop, BddAbove (Set.range fun z ↦ ‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖))) ∧
          Tendsto (fun n ↦ ⨆ z, ‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖)) atTop (𝓝 0) := by
  rw [a1Tendsto_iff_uniform]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun B ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    obtain ⟨N₁, hN₁⟩ := h 1 zero_lt_one
    refine ⟨eventually_atTop.mpr ⟨N₁, fun n hn ↦ ⟨1, ?_⟩⟩, ?_⟩
    · rintro _ ⟨z, rfl⟩; exact hN₁ n hn z
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hsup_nn : 0 ≤ ⨆ z, ‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖) :=
        Real.iSup_nonneg fun z ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
      have hsup_le : (⨆ z, ‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖)) ≤ ε / 2 :=
        ciSup_le fun z ↦ hN n hn z
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
      linarith
  · rintro ⟨hbdd, htend⟩ ε hε
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hbdd
    obtain ⟨N₂, hN₂⟩ := htend ε hε
    refine ⟨max N₁ N₂, fun n hn z ↦ ?_⟩
    have h1 := le_ciSup (hN₁ n (le_trans (le_max_left _ _) hn)) z
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero] at h2
    exact h1.trans (le_of_lt (lt_of_abs_lt h2))

/-- Sequence form of `A1Tendsto`: there exist `B > 0` and eventually non-negative `A n → 0` such
that eventually `‖F n z - F₀ z‖ ≤ A n * Real.exp (B * ‖z‖)` for all `z`. -/
theorem a1Tendsto_iff_exists_seq_bound (F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ)
    (F₀ : EuclideanSpace ℂ (Fin 2) → ℂ) :
    A1Tendsto F F₀ ↔
      (∀ n, IsExpTypeA1 (F n)) ∧ IsExpTypeA1 F₀ ∧
        ∃ B > 0, ∃ A : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧ Tendsto A atTop (𝓝 0) ∧
          ∀ᶠ n in atTop, ∀ z, ‖F n z - F₀ z‖ ≤ A n * Real.exp (B * ‖z‖) := by
  constructor
  · intro h
    rw [a1Tendsto_iff_bddAbove_sSup] at h
    obtain ⟨hFn, hF₀, B, hB, hbdd, htend⟩ := h
    refine ⟨hFn, hF₀, B + 1, by linarith,
      fun n ↦ max 0 (⨆ z, ‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖)), fun n ↦ le_max_left _ _, ?_, ?_⟩
    · simpa [max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max htend
    · filter_upwards [hbdd] with n hn z
      have hle := le_ciSup hn z
      have hle' : ‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖) ≤
          max 0 (⨆ w, ‖F n w - F₀ w‖ * Real.exp (-B * ‖w‖)) := hle.trans (le_max_right _ _)
      have he : ‖F n z - F₀ z‖ ≤
          max 0 (⨆ w, ‖F n w - F₀ w‖ * Real.exp (-B * ‖w‖)) * Real.exp (B * ‖z‖) := by
        calc ‖F n z - F₀ z‖ = (‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖)) * Real.exp (B * ‖z‖) := by
              rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_right hle' (Real.exp_pos _).le
      refine he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_max_left _ _))
      nlinarith [norm_nonneg z]
  · rintro ⟨hFn, hF₀, B, hB, A, hAnn, hAtend, hbound⟩
    rw [a1Tendsto_iff_uniform]
    refine ⟨hFn, hF₀, B, hB.le, fun ε hε ↦ ?_⟩
    rw [Metric.tendsto_atTop] at hAtend
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hbound
    obtain ⟨N₂, hN₂⟩ := hAtend ε hε
    refine ⟨max N₁ N₂, fun n hn z ↦ ?_⟩
    have hb := hN₁ n (le_trans (le_max_left _ _) hn) z
    have hA : A n < ε := by
      have := hN₂ n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hAnn n)] at this
      exact this
    calc ‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖)
        ≤ (A n * Real.exp (B * ‖z‖)) * Real.exp (-B * ‖z‖) :=
          mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = A n := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ ε := hA.le

/-- Convergence in $\mathcal{A}_1(\mathbb{C}^2)$ implies uniform convergence on compact subsets
of $\mathbb{C}^2$. -/
theorem A1Tendsto.tendstoUniformlyOn_compact {F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ}
    {F₀ : EuclideanSpace ℂ (Fin 2) → ℂ} (h : A1Tendsto F F₀)
    {K : Set (EuclideanSpace ℂ (Fin 2))} (hK : IsCompact K) :
    TendstoUniformlyOn F F₀ atTop K := by
  rw [a1Tendsto_iff_uniform] at h
  obtain ⟨_, _, B, hB, hunif⟩ := h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hMpos : 0 < Real.exp (B * max R 0) := Real.exp_pos _
  obtain ⟨N, hN⟩ := hunif (ε / (2 * Real.exp (B * max R 0))) (by positivity)
  refine eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
  have hzR : ‖z‖ ≤ max R 0 := (hR z hz).trans (le_max_left _ _)
  have h1 := hN n hn z
  have h2 : ‖F n z - F₀ z‖ ≤ (ε / (2 * Real.exp (B * max R 0))) * Real.exp (B * ‖z‖) := by
    calc ‖F n z - F₀ z‖
        = (‖F n z - F₀ z‖ * Real.exp (-B * ‖z‖)) * Real.exp (B * ‖z‖) := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h3 : Real.exp (B * ‖z‖) ≤ Real.exp (B * max R 0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzR hB)
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖F n z - F₀ z‖
      ≤ (ε / (2 * Real.exp (B * max R 0))) * Real.exp (B * max R 0) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = ε / 2 := by field_simp [hMpos.ne']
    _ < ε := half_lt_self hε

/-! ### Superoscillations and Supershift -/

/-- A sequence $F_n : \mathbb{C}^2 \to \mathbb{C}$ is superoscillating if
$F_n(\mathbf{z}) = \int_{|\mathbf{k}| \le k_0} e^{i \mathbf{k}\mathbf{z}} \, d\mu_n(\mathbf{k})$
for complex Borel measures $\mu_n$ and $F_n(\mathbf{z}) \to e^{i \mathbf{a}\mathbf{z}}$ in
$\mathcal{A}_1(\mathbb{C}^2)$ for some $\mathbf{a} \in \mathbb{R}^2$ with $|\mathbf{a}| > k_0$. -/
def IsSuperoscillating (F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ) : Prop :=
  ∃ (k₀ : ℝ) (_ : 0 < k₀)
    (μ : ℕ → ComplexMeasure (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2)),
    k₀ < ‖a‖ ∧
    (∀ n z, F n z =
      ∫ᵛ k in Metric.closedBall 0 k₀,
        Complex.exp (Complex.I * cBilin (ofRealVec k) z)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ n]) ∧
    A1Tendsto F (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec a) z))

/-- Definitional unfolding of `IsSuperoscillating`. -/
theorem isSuperoscillating_def (F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ) :
    IsSuperoscillating F ↔
      ∃ (k₀ : ℝ) (_ : 0 < k₀)
        (μ : ℕ → ComplexMeasure (EuclideanSpace ℝ (Fin 2)))
        (a : EuclideanSpace ℝ (Fin 2)),
        k₀ < ‖a‖ ∧
        (∀ n z, F n z =
          ∫ᵛ k in Metric.closedBall 0 k₀,
            Complex.exp (Complex.I * cBilin (ofRealVec k) z)
            ∂[ContinuousLinearMap.mul ℝ ℂ; μ n]) ∧
        A1Tendsto F (fun z ↦ Complex.exp (Complex.I * cBilin (ofRealVec a) z)) := by
  rw [IsSuperoscillating]

/-- A sequence $\Phi_n : X \to \mathbb{C}$ admits a supershift with respect to a family
$\varphi_{\mathbf{k}} : X \to \mathbb{C}$ ($\mathbf{k} \in \mathbb{C}^2$) continuous in
$\mathbf{k}$ if
$\Phi_n(s) = \int_{|\mathbf{k}| \le k_0} \varphi_{\mathbf{k}}(s)\, d\mu_n(\mathbf{k})$
converges to $\varphi_{\mathbf{a}}(s)$ uniformly on compact subsets of $X$ for some
$\mathbf{a} \in \mathbb{C}^2$ with $|\mathbf{a}| > k_0$. -/
def AdmitsSupershift {X : Type*} [TopologicalSpace X]
    (φ : EuclideanSpace ℂ (Fin 2) → X → ℂ) (Φ : ℕ → X → ℂ) : Prop :=
  (∀ s : X, Continuous (fun k ↦ φ k s)) ∧
  ∃ (k₀ : ℝ) (_ : 0 < k₀)
    (μ : ℕ → ComplexMeasure (EuclideanSpace ℂ (Fin 2)))
    (a : EuclideanSpace ℂ (Fin 2)),
    k₀ < ‖a‖ ∧
    (∀ n s, Φ n s =
      ∫ᵛ k in Metric.closedBall 0 k₀, φ k s ∂[ContinuousLinearMap.mul ℝ ℂ; μ n]) ∧
    ∀ K : Set X, IsCompact K →
      TendstoUniformlyOn Φ (fun s ↦ φ a s) atTop K

/-- Definitional unfolding of `AdmitsSupershift`. -/
theorem admitsSupershift_def {X : Type*} [TopologicalSpace X]
    (φ : EuclideanSpace ℂ (Fin 2) → X → ℂ) (Φ : ℕ → X → ℂ) :
    AdmitsSupershift φ Φ ↔
      (∀ s : X, Continuous (fun k ↦ φ k s)) ∧
      ∃ (k₀ : ℝ) (_ : 0 < k₀)
        (μ : ℕ → ComplexMeasure (EuclideanSpace ℂ (Fin 2)))
        (a : EuclideanSpace ℂ (Fin 2)),
        k₀ < ‖a‖ ∧
        (∀ n s, Φ n s =
          ∫ᵛ k in Metric.closedBall 0 k₀, φ k s ∂[ContinuousLinearMap.mul ℝ ℂ; μ n]) ∧
        ∀ K : Set X, IsCompact K →
          TendstoUniformlyOn Φ (fun s ↦ φ a s) atTop K := by
  rw [AdmitsSupershift]

/-! ### Auxiliary Function $\Lambda$, Green's Functions, and Wave Function $\Psi_{D,N}$ -/

/-- The auxiliary function $\Lambda(z) = \frac{2}{\sqrt{\pi}} \int_0^\infty e^{-s^2 - 2 z s}\, ds$
appearing in the half-plane barrier Green's function. -/
noncomputable def lambdaFun (z : ℂ) : ℂ :=
  (2 / Real.sqrt Real.pi : ℂ) * ∫ s in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) ^ 2 + 2 * z * s))

/-- Definitional unfolding of `lambdaFun`. -/
theorem lambdaFun_def (z : ℂ) :
    lambdaFun z =
      (2 / Real.sqrt Real.pi : ℂ) *
        ∫ s in Ioi (0 : ℝ), Complex.exp (-((s : ℂ) ^ 2 + 2 * z * s)) := by
  rw [lambdaFun]

/-- Boundary condition on the half-plane barrier $\Gamma$: homogeneous Dirichlet or Neumann. -/
inductive BoundaryCond : Type
  | dirichlet
  | neumann
  deriving DecidableEq, Repr

/-- Sign multiplier in the Green's function reflection term (`-1` Dirichlet, `+1` Neumann). -/
def BoundaryCond.sign : BoundaryCond → ℂ
  | .dirichlet => -1
  | .neumann => 1

@[simp]
theorem BoundaryCond.sign_dirichlet : BoundaryCond.dirichlet.sign = -1 := by
  rw [BoundaryCond.sign]

@[simp]
theorem BoundaryCond.sign_neumann : BoundaryCond.neumann.sign = 1 := by
  rw [BoundaryCond.sign]

/-- Complexified radial Green's function $G_{D,N}(t, \mathbf{x}, z(\cos\theta, \sin\theta))$ for
$z \in \mathbb{C}_{\Re > 0}$ (using the principal complex square root). -/
noncomputable def greenFunRad (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℂ) (θ : ℝ)
    (bc : BoundaryCond) : ℂ :=
  let r : ℝ := polarRadius x
  let φ : ℝ := polarAngle x
  let w : ℂ := ((r : ℂ) * z) ^ ((1 : ℂ) / 2) / (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2)
  Complex.exp (-((r : ℂ) + z) ^ 2 / (4 * Complex.I * (t : ℂ))) /
      (8 * Complex.I * (Real.pi : ℂ) * (t : ℂ)) *
    (lambdaFun (w * (Real.cos ((φ - θ) / 2) : ℂ)) +
      bc.sign * lambdaFun (-(w * (Real.sin ((φ + θ) / 2) : ℂ))))

/-- Definitional unfolding of `greenFunRad`. -/
theorem greenFunRad_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℂ) (θ : ℝ)
    (bc : BoundaryCond) :
    greenFunRad t x z θ bc =
      let r : ℝ := polarRadius x
      let φ : ℝ := polarAngle x
      let w : ℂ := ((r : ℂ) * z) ^ ((1 : ℂ) / 2) / (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2)
      Complex.exp (-((r : ℂ) + z) ^ 2 / (4 * Complex.I * (t : ℂ))) /
          (8 * Complex.I * (Real.pi : ℂ) * (t : ℂ)) *
        (lambdaFun (w * (Real.cos ((φ - θ) / 2) : ℂ)) +
          bc.sign * lambdaFun (-(w * (Real.sin ((φ + θ) / 2) : ℂ)))) := by
  rw [greenFunRad]

/-- The Dirichlet/Neumann Green's function $G_{D,N}(t, \mathbf{x}, \mathbf{y})$ on $\Omega$. -/
noncomputable def greenFun (bc : BoundaryCond) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  greenFunRad t x (polarRadius y : ℂ) (polarAngle y) bc

/-- Definitional unfolding of `greenFun`. -/
theorem greenFun_def (bc : BoundaryCond) (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    greenFun bc t x y = greenFunRad t x (polarRadius y : ℂ) (polarAngle y) bc := by
  rw [greenFun]

@[simp]
theorem greenFun_polarPoint (bc : BoundaryCond) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioo (-Real.pi / 2) (3 * Real.pi / 2)) :
    greenFun bc t x (polarPoint ρ θ) = greenFunRad t x (ρ : ℂ) θ bc := by
  rw [greenFun_def, polarRadius_polarPoint hρ.le θ, polarAngle_polarPoint hρ hθ]

/-- The reduced Green's function $\widetilde{G}_{D,N}(t, \mathbf{x}, z(\cos\theta, \sin\theta))$
satisfying $G_{D,N} = e^{-z^2 / (4 i t)} \widetilde{G}_{D,N}$. -/
noncomputable def greenFunRed (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℂ) (θ : ℝ)
    (bc : BoundaryCond) : ℂ :=
  let r : ℝ := polarRadius x
  let φ : ℝ := polarAngle x
  let w : ℂ := ((r : ℂ) * z) ^ ((1 : ℂ) / 2) / (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2)
  Complex.exp (-((r : ℂ) ^ 2 + 2 * (r : ℂ) * z) / (4 * Complex.I * (t : ℂ))) /
      (8 * Complex.I * (Real.pi : ℂ) * (t : ℂ)) *
    (lambdaFun (w * (Real.cos ((φ - θ) / 2) : ℂ)) +
      bc.sign * lambdaFun (-(w * (Real.sin ((φ + θ) / 2) : ℂ))))

/-- Definitional unfolding of `greenFunRed`. -/
theorem greenFunRed_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℂ) (θ : ℝ)
    (bc : BoundaryCond) :
    greenFunRed t x z θ bc =
      let r : ℝ := polarRadius x
      let φ : ℝ := polarAngle x
      let w : ℂ := ((r : ℂ) * z) ^ ((1 : ℂ) / 2) / (Complex.I * (t : ℂ)) ^ ((1 : ℂ) / 2)
      Complex.exp (-((r : ℂ) ^ 2 + 2 * (r : ℂ) * z) / (4 * Complex.I * (t : ℂ))) /
          (8 * Complex.I * (Real.pi : ℂ) * (t : ℂ)) *
        (lambdaFun (w * (Real.cos ((φ - θ) / 2) : ℂ)) +
          bc.sign * lambdaFun (-(w * (Real.sin ((φ + θ) / 2) : ℂ)))) := by
  rw [greenFunRed]

/-- Factorization $G_{D,N}(t, \mathbf{x}, z(\cos\theta, \sin\theta))
= e^{-z^2 / (4 i t)} \widetilde{G}_{D,N}(t, \mathbf{x}, z(\cos\theta, \sin\theta))$. -/
theorem greenFunRad_eq_exp_mul_greenFunRed {t : ℝ} (ht : t ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℂ) (θ : ℝ) (bc : BoundaryCond) :
    greenFunRad t x z θ bc =
      Complex.exp (-(z ^ 2) / (4 * Complex.I * (t : ℂ))) * greenFunRed t x z θ bc := by
  rw [greenFunRad_def, greenFunRed_def]
  dsimp only
  have hden : (4 * Complex.I * (t : ℂ)) ≠ 0 := by
    simp [Complex.I_ne_zero, ht]
  have hexp :
      -((polarRadius x : ℂ) + z) ^ 2 / (4 * Complex.I * (t : ℂ)) =
        -(z ^ 2) / (4 * Complex.I * (t : ℂ)) +
          -((polarRadius x : ℂ) ^ 2 + 2 * (polarRadius x : ℂ) * z) / (4 * Complex.I * (t : ℂ)) := by
    field_simp [hden]; ring
  rw [hexp, Complex.exp_add]
  ring

/-- The regularized integral
$\int_\Omega e^{-\varepsilon |\mathbf{y}|^2} G_{D,N}(t, \mathbf{x}, \mathbf{y}) F(\mathbf{y})
\, d\mathbf{y}$. -/
noncomputable def psiRegInt (bc : BoundaryCond) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℂ (Fin 2) → ℂ) (ε : ℝ) : ℂ :=
  ∫ y in halfPlaneOmega,
    ((Real.exp (-ε * ‖y‖ ^ 2) : ℝ) : ℂ) * greenFun bc t x y * F (ofRealVec y)

/-- Definitional unfolding of `psiRegInt`. -/
theorem psiRegInt_def (bc : BoundaryCond) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℂ (Fin 2) → ℂ) (ε : ℝ) :
    psiRegInt bc t x F ε =
      ∫ y in halfPlaneOmega,
        ((Real.exp (-ε * ‖y‖ ^ 2) : ℝ) : ℂ) * greenFun bc t x y * F (ofRealVec y) := by
  rw [psiRegInt]

/-- The Schrödinger wave function $\Psi_{D,N}(t, \mathbf{x}; F)$ defined as the limit as
$\varepsilon \to 0^+$ of `psiRegInt bc t x F ε` (convergent whenever $t > 0$, $\mathbf{x} \in
\Omega$, and $F \in \mathcal{A}_1(\mathbb{C}^2)$). -/
noncomputable def psiWave (bc : BoundaryCond) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℂ (Fin 2) → ℂ) : ℂ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (psiRegInt bc t x F)

/-- Definitional unfolding of `psiWave`. -/
theorem psiWave_def (bc : BoundaryCond) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℂ (Fin 2) → ℂ) :
    psiWave bc t x F = Filter.limUnder (𝓝[>] (0 : ℝ)) (psiRegInt bc t x F) := by
  rw [psiWave]

theorem psiWave_eq_of_tendsto {bc : BoundaryCond} {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} {L : ℂ}
    (h : Tendsto (psiRegInt bc t x F) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    psiWave bc t x F = L := by
  rw [psiWave_def]
  exact h.limUnder_eq

/-! ### Partial Derivatives and Infinite-Order Differential Operator $U_{D,N}(t, \mathbf{x})$ -/

/-- View a function on `EuclideanSpace ℂ (Fin 2)` as a function on `Fin 2 → ℂ`. -/
noncomputable def toCoordFun (F : EuclideanSpace ℂ (Fin 2) → ℂ) (z : Fin 2 → ℂ) : ℂ :=
  F ((EuclideanSpace.equiv (Fin 2) ℂ).symm z)

/-- Definitional unfolding of `toCoordFun`. -/
theorem toCoordFun_def (F : EuclideanSpace ℂ (Fin 2) → ℂ) :
    toCoordFun F = fun z ↦ F ((EuclideanSpace.equiv (Fin 2) ℂ).symm z) := by
  funext z; rw [toCoordFun]

@[simp]
theorem toCoordFun_apply (F : EuclideanSpace ℂ (Fin 2) → ℂ) (z : Fin 2 → ℂ) :
    toCoordFun F z = F ((EuclideanSpace.equiv (Fin 2) ℂ).symm z) := by
  rw [toCoordFun]

/-- The mixed complex partial derivative $\partial_{z_1}^{n_1} \partial_{z_2}^{n_2} F(\mathbf{z})$
on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def partialDeriv2D (n₁ n₂ : ℕ) (F : EuclideanSpace ℂ (Fin 2) → ℂ)
    (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  Complex.multiPartialDeriv ![n₁, n₂] (toCoordFun F) (EuclideanSpace.equiv (Fin 2) ℂ z)

/-- Definitional unfolding of `partialDeriv2D`. -/
theorem partialDeriv2D_def (n₁ n₂ : ℕ) (F : EuclideanSpace ℂ (Fin 2) → ℂ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    partialDeriv2D n₁ n₂ F z =
      Complex.multiPartialDeriv ![n₁, n₂] (toCoordFun F) (EuclideanSpace.equiv (Fin 2) ℂ z) := by
  rw [partialDeriv2D]

private lemma differentiable_toCoordFun {F : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hF : Differentiable ℂ F) : Differentiable ℂ (toCoordFun F) := by
  let e : (Fin 2 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm
  rw [toCoordFun_def]
  convert hF.comp e.differentiable
  rfl

theorem partialDeriv2D_add (n₁ n₂ : ℕ) {F G : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (z : EuclideanSpace ℂ (Fin 2)) :
    partialDeriv2D n₁ n₂ (F + G) z = partialDeriv2D n₁ n₂ F z + partialDeriv2D n₁ n₂ G z := by
  have hdF : Differentiable ℂ (toCoordFun F) := differentiable_toCoordFun hF
  have hdG : Differentiable ℂ (toCoordFun G) := differentiable_toCoordFun hG
  have hfun : toCoordFun (F + G) = toCoordFun F + toCoordFun G := by ext; simp
  simp only [partialDeriv2D_def, hfun,
    Complex.multiPartialDeriv_add ![n₁, n₂] hdF hdG, Pi.add_apply]

theorem partialDeriv2D_sub (n₁ n₂ : ℕ) {F G : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (z : EuclideanSpace ℂ (Fin 2)) :
    partialDeriv2D n₁ n₂ (F - G) z = partialDeriv2D n₁ n₂ F z - partialDeriv2D n₁ n₂ G z := by
  have hdF : Differentiable ℂ (toCoordFun F) := differentiable_toCoordFun hF
  have hdG : Differentiable ℂ (toCoordFun G) := differentiable_toCoordFun hG
  have hfun : toCoordFun (F - G) = toCoordFun F - toCoordFun G := by ext; simp
  simp only [partialDeriv2D_def, hfun,
    Complex.multiPartialDeriv_sub ![n₁, n₂] hdF hdG, Pi.sub_apply]

theorem partialDeriv2D_smul (n₁ n₂ : ℕ) (c : ℂ) (F : EuclideanSpace ℂ (Fin 2) → ℂ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    partialDeriv2D n₁ n₂ (c • F) z = c * partialDeriv2D n₁ n₂ F z := by
  have hfun : toCoordFun (c • F) = c • toCoordFun F := by ext; simp
  simp only [partialDeriv2D_def, hfun, Complex.multiPartialDeriv_const_smul, Pi.smul_apply,
    smul_eq_mul]

/-- Mixed partial derivative of a complex plane wave `z ↦ exp (I * cBilin k z)`. -/
@[simp]
theorem partialDeriv2D_exp_cBilin (n₁ n₂ : ℕ) (k z : EuclideanSpace ℂ (Fin 2)) :
    partialDeriv2D n₁ n₂ (fun w ↦ Complex.exp (Complex.I * cBilin k w)) z =
      (Complex.I * k 0) ^ n₁ * (Complex.I * k 1) ^ n₂ *
        Complex.exp (Complex.I * cBilin k z) := by
  let g : Fin 2 → ℂ → ℂ := fun j s ↦ Complex.exp (Complex.I * k j * s)
  have hg : ∀ j, Differentiable ℂ (g j) := fun j ↦
    (differentiable_id.const_mul (Complex.I * k j)).cexp
  have hcoord : toCoordFun (fun w ↦ Complex.exp (Complex.I * cBilin k w)) =
      fun w : Fin 2 → ℂ ↦ ∏ j, g j (w j) := by
    ext w
    simp [g, Fin.prod_univ_two, ← Complex.exp_add, cBilin_def]
    ring_nf
  have hit (j : Fin 2) (m : ℕ) (s : ℂ) :
      iteratedDeriv m (g j) s = (Complex.I * k j) ^ m * g j s := by
    induction m generalizing s with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ']
      have hfun : deriv (g j) = fun u ↦ (Complex.I * k j) * g j u := by
        ext u
        have hd := ((hasDerivAt_id u).const_mul (Complex.I * k j)).cexp.deriv
        simp [g, mul_comm]
      have hcont : ContDiff ℂ (m : ℕ∞) (g j) :=
        (contDiff_const.mul contDiff_id).cexp
      rw [hfun, iteratedDeriv_const_mul _ hcont.contDiffAt, ih, pow_succ']
      ring
  rw [partialDeriv2D_def, hcoord, Complex.multiPartialDeriv_prod ![n₁, n₂] hg]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hit]
  have hz0 : EuclideanSpace.equiv (Fin 2) ℂ z 0 = z 0 := rfl
  have hz1 : EuclideanSpace.equiv (Fin 2) ℂ z 1 = z 1 := rfl
  simp only [g, hz0, hz1]
  have hexp : Complex.exp (Complex.I * k 0 * z 0) * Complex.exp (Complex.I * k 1 * z 1) =
      Complex.exp (Complex.I * cBilin k z) := by
    rw [← Complex.exp_add, cBilin_def]; ring_nf
  calc ((Complex.I * k 0) ^ n₁ * Complex.exp (Complex.I * k 0 * z 0)) *
        ((Complex.I * k 1) ^ n₂ * Complex.exp (Complex.I * k 1 * z 1))
      = (Complex.I * k 0) ^ n₁ * (Complex.I * k 1) ^ n₂ *
          (Complex.exp (Complex.I * k 0 * z 0) * Complex.exp (Complex.I * k 1 * z 1)) := by ring
    _ = _ := by rw [hexp]

/-- The expansion coefficient $c_{n_1, n_2}(t, \mathbf{x})$ defined with contour angle
$\alpha \in (0, \pi/2)$. -/
noncomputable def diffCoeffWith (bc : BoundaryCond) (α t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (n₁ n₂ : ℕ) : ℂ :=
  Complex.exp (((n₁ + n₂ + 2 : ℕ) : ℂ) * Complex.I * (α : ℂ)) /
      ((n₁.factorial : ℂ) * (n₂.factorial : ℂ)) *
    ∫ ρ in Ioi (0 : ℝ), ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
      greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc *
        (Real.cos θ : ℂ) ^ n₁ * (Real.sin θ : ℂ) ^ n₂ *
        ((ρ : ℂ) ^ (n₁ + n₂ + 1))

/-- Definitional unfolding of `diffCoeffWith`. -/
theorem diffCoeffWith_def (bc : BoundaryCond) (α t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (n₁ n₂ : ℕ) :
    diffCoeffWith bc α t x n₁ n₂ =
      Complex.exp (((n₁ + n₂ + 2 : ℕ) : ℂ) * Complex.I * (α : ℂ)) /
          ((n₁.factorial : ℂ) * (n₂.factorial : ℂ)) *
        ∫ ρ in Ioi (0 : ℝ), ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
          greenFunRad t x ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) θ bc *
            (Real.cos θ : ℂ) ^ n₁ * (Real.sin θ : ℂ) ^ n₂ *
            ((ρ : ℂ) ^ (n₁ + n₂ + 1)) := by
  rw [diffCoeffWith]

/-- The canonical expansion coefficient $c_{n_1, n_2}(t, \mathbf{x})$ (taken at $\alpha = \pi/4$,
later proved independent of $\alpha \in (0, \pi/2)$). -/
noncomputable def diffCoeff (bc : BoundaryCond) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (n₁ n₂ : ℕ) : ℂ :=
  diffCoeffWith bc (Real.pi / 4) t x n₁ n₂

/-- Definitional unfolding of `diffCoeff`. -/
theorem diffCoeff_def (bc : BoundaryCond) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (n₁ n₂ : ℕ) :
    diffCoeff bc t x n₁ n₂ = diffCoeffWith bc (Real.pi / 4) t x n₁ n₂ := by
  rw [diffCoeff]

/-- The infinite-order differential operator
$(U_{D,N}(t, \mathbf{x}) F)(\mathbf{z}) = \sum_{n_1, n_2 = 0}^\infty c_{n_1, n_2}(t, \mathbf{x})
\partial_{z_1}^{n_1} \partial_{z_2}^{n_2} F(\mathbf{z})$. -/
noncomputable def diffOp (bc : BoundaryCond) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℂ (Fin 2) → ℂ)
    (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ∑' p : ℕ × ℕ, diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 F z

/-- Definitional unfolding of `diffOp`. -/
theorem diffOp_def (bc : BoundaryCond) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (F : EuclideanSpace ℂ (Fin 2) → ℂ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    diffOp bc t x F z =
      ∑' p : ℕ × ℕ, diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 F z := by
  rw [diffOp]

end Papers.arxiv_2305_19715
