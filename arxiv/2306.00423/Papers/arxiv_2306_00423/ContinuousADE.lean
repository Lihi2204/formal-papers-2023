module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Muir, Kenneth Duru, Matthew Hole,
   Stuart Hudson, "A provably stable numerical method for the anisotropic diffusion equation in
   confined magnetic fields", arXiv:2306.00423 (v4), https://arxiv.org/abs/2306.00423. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00423.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous 3D Anisotropic Diffusion Equation and Energy Well-Posedness

Formalization of the 3D continuous anisotropic diffusion model from `arXiv:2306.00423v4`
(`main.tex` §2 `lines 169–250`, Theorem 2.1 `theo:well-posedness` `lines 222–227`) under standard
Lean axioms.

## Main definitions

- `grad3D`, `div3D`: 3D Euclidean gradient and divergence operators on $\mathbb{R}^3$.

## Main results

- `diffTensor3D_transpose`, `diffTensor3D_isHermitian`, `diffTensor3D_posDef`,
  `diffTensor3D_posSemidef`: symmetry and positive (semi)definiteness of $\mathbf{K}$.
- `diffTensor3D_mulVec_eq_splitting`, `diffTensor3D_mulVec_eq_fullGrad_splitting`: algebraic
  field-aligned splittings of $\mathbf{K}g$ (`main.tex:182–190`).
- `div3D_diffTensor3D_mulVec_grad3D`, `div3D_diffTensor3D_mulVec_grad3D_const`: spatially varying
  and constant $\mathbf{B}$ divergence identities for $\nabla \cdot (\mathbf{K}\nabla u)$.
- `contL2NormSq3D_nonneg`: nonnegativity of the 3D $L^2(\Omega)$ squared norm.
- `theo_well_posedness`, `exists_wellPosedness_solution`: 3D $L^2(\Omega)$ energy estimate
  (Theorem 2.1) and non-vacuity eigenmode witness.

## References

- `main.tex` (§2 `lines 169–250`, Theorem 2.1 `theo:well-posedness`
  `lines 222–227`).
-/

public section

namespace Papers.arxiv_2306_00423

open MeasureTheory Set
open scoped Matrix Topology Interval

/-! ### 3D Field-Aligned Gradient Splitting and Diffusion Tensor -/

section FieldAligned3D

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_self_eq_zero_iff {n : ℕ} {v : Fin n → ℝ} : v ⬝ᵥ v = 0 ↔ v = 0 :=
  ⟨fun h ↦ funext fun i ↦ mul_self_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_self_nonneg (v j)).mp (by simpa [dotProduct] using h) i (Finset.mem_univ i),
    by rintro rfl; simp⟩

private lemma dotProduct_gradParallel {B : Fin 3 → ℝ} (hB : B ≠ 0) (g : Fin 3 → ℝ) :
    B ⬝ᵥ gradParallel B g = B ⬝ᵥ g := by
  rw [gradParallel_def, dotProduct_smul, smul_eq_mul,
    div_mul_cancel₀ _ (mt dotProduct_self_eq_zero_iff.mp hB)]

private lemma dotProduct_gradPerp {B : Fin 3 → ℝ} (hB : B ≠ 0) (g : Fin 3 → ℝ) :
    B ⬝ᵥ gradPerp B g = 0 := by
  rw [gradPerp_def, dotProduct_sub, dotProduct_gradParallel hB, sub_self]

/-- Symmetry $\mathbf{K}^T = \mathbf{K}$ of the 3D field-aligned diffusion tensor. -/
theorem diffTensor3D_transpose (κPerp κPara : ℝ) (B : Fin 3 → ℝ) :
    (diffTensor3D κPerp κPara B)ᵀ = diffTensor3D κPerp κPara B := by
  ext i j; simp [diffTensor3D_apply, eq_comm, mul_comm]

/-- Hermitian symmetry of the 3D field-aligned diffusion tensor over $\mathbb{R}$. -/
theorem diffTensor3D_isHermitian (κPerp κPara : ℝ) (B : Fin 3 → ℝ) :
    (diffTensor3D κPerp κPara B).IsHermitian := by
  simpa [Matrix.IsHermitian] using diffTensor3D_transpose κPerp κPara B

/-- Gradient splitting identity $\nabla_\parallel g + \nabla_\perp g = g$. -/
theorem gradParallel_add_gradPerp (B g : Fin 3 → ℝ) :
    gradParallel B g + gradPerp B g = g := by rw [gradPerp_def, add_sub_cancel]

/-- Idempotence $\nabla_\parallel(\nabla_\parallel g) = \nabla_\parallel g$. -/
theorem gradParallel_idem {B : Fin 3 → ℝ} (hB : B ≠ 0) (g : Fin 3 → ℝ) :
    gradParallel B (gradParallel B g) = gradParallel B g := by
  rw [gradParallel_def, dotProduct_gradParallel hB, ← gradParallel_def]

/-- Orthogonality $\nabla_\parallel(\nabla_\perp g) = 0$. -/
theorem gradParallel_gradPerp {B : Fin 3 → ℝ} (hB : B ≠ 0) (g : Fin 3 → ℝ) :
    gradParallel B (gradPerp B g) = 0 := by
  rw [gradParallel_def, dotProduct_gradPerp hB, zero_div, zero_smul]

/-- Idempotence $\nabla_\perp(\nabla_\perp g) = \nabla_\perp g$. -/
theorem gradPerp_idem {B : Fin 3 → ℝ} (hB : B ≠ 0) (g : Fin 3 → ℝ) :
    gradPerp B (gradPerp B g) = gradPerp B g := by
  rw [gradPerp_def, gradParallel_gradPerp hB, sub_zero]

/-- Orthogonality $\nabla_\perp(\nabla_\parallel g) = 0$. -/
theorem gradPerp_gradParallel {B : Fin 3 → ℝ} (hB : B ≠ 0) (g : Fin 3 → ℝ) :
    gradPerp B (gradParallel B g) = 0 := by rw [gradPerp_def, gradParallel_idem hB, sub_self]

/-- Dot-product orthogonality $\nabla_\parallel g \cdot \nabla_\perp h = 0$. -/
theorem gradParallel_dotProduct_gradPerp {B : Fin 3 → ℝ} (hB : B ≠ 0) (g h : Fin 3 → ℝ) :
    gradParallel B g ⬝ᵥ gradPerp B h = 0 := by
  rw [gradParallel_def, smul_dotProduct, dotProduct_gradPerp hB, smul_zero]

/-- Action $\mathbf{K} g = \kappa_\perp \nabla_\perp g + \kappa_\parallel \nabla_\parallel g$. -/
theorem diffTensor3D_mulVec_eq_splitting (κPerp κPara : ℝ) {B : Fin 3 → ℝ} (hB : B ≠ 0)
    (g : Fin 3 → ℝ) :
    diffTensor3D κPerp κPara B *ᵥ g = κPerp • gradPerp B g + κPara • gradParallel B g := by
  have hBB : B ⬝ᵥ B ≠ 0 := mt dotProduct_self_eq_zero_iff.mp hB
  have hvv : Matrix.vecMulVec B B *ᵥ g = (B ⬝ᵥ g) • B := funext fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]; ring
  rw [diffTensor3D_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hvv, smul_smul, gradPerp_def, gradParallel_def]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hBB]; ring

/-- Quadratic form $v^T \mathbf{K} v = \kappa_\perp \|\nabla_\perp v\|^2 +
\kappa_\parallel \|\nabla_\parallel v\|^2$. -/
theorem dotProduct_diffTensor3D_mulVec (κPerp κPara : ℝ) {B : Fin 3 → ℝ} (hB : B ≠ 0)
    (v : Fin 3 → ℝ) :
    v ⬝ᵥ (diffTensor3D κPerp κPara B *ᵥ v) =
      κPerp * (gradPerp B v ⬝ᵥ gradPerp B v) +
        κPara * (gradParallel B v ⬝ᵥ gradParallel B v) := by
  have hp := congrArg (· ⬝ᵥ gradPerp B v) (gradParallel_add_gradPerp B v).symm
  have hl := congrArg (· ⬝ᵥ gradParallel B v) (gradParallel_add_gradPerp B v).symm
  simp only [add_dotProduct, gradParallel_dotProduct_gradPerp hB, zero_add,
    dotProduct_comm (gradPerp B v), add_zero] at hp hl
  rw [diffTensor3D_mulVec_eq_splitting κPerp κPara hB v, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, hp, hl]

/-- Positive definiteness of $\mathbf{K}$ for $\kappa_\perp, \kappa_\parallel > 0$,
$\mathbf{B} \neq 0$. -/
theorem diffTensor3D_posDef {κPerp κPara : ℝ} (hPerp : 0 < κPerp) (hPara : 0 < κPara)
    {B : Fin 3 → ℝ} (hB : B ≠ 0) : (diffTensor3D κPerp κPara B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (diffTensor3D_isHermitian κPerp κPara B)
    fun v hv ↦ ?_
  rw [star_trivial, dotProduct_diffTensor3D_mulVec κPerp κPara hB v]
  have hv_sq := congrArg (fun w ↦ w ⬝ᵥ w) (gradParallel_add_gradPerp B v)
  simp only [add_dotProduct, dotProduct_add, gradParallel_dotProduct_gradPerp hB v v,
    dotProduct_comm (gradPerp B v)] at hv_sq
  have hm := mul_pos (lt_min hPerp hPara) (lt_of_le_of_ne (dotProduct_self_nonneg v)
    (Ne.symm (mt dotProduct_self_eq_zero_iff.mp hv)))
  nlinarith [min_le_left κPerp κPara, min_le_right κPerp κPara,
    dotProduct_self_nonneg (gradPerp B v), dotProduct_self_nonneg (gradParallel B v)]

/-- Positive semidefiniteness of $\mathbf{K}$ for $\kappa_\perp, \kappa_\parallel \ge 0$. -/
theorem diffTensor3D_posSemidef {κPerp κPara : ℝ} (hPerp : 0 ≤ κPerp) (hPara : 0 ≤ κPara)
    (B : Fin 3 → ℝ) : (diffTensor3D κPerp κPara B).PosSemidef := by
  by_cases hB : B = 0
  · subst hB; exact (show diffTensor3D κPerp κPara 0 = κPerp • (1 : Matrix (Fin 3) (Fin 3) ℝ) by
      ext i j; simp [diffTensor3D_apply, Matrix.one_apply]) ▸ Matrix.PosSemidef.one.smul hPerp
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (diffTensor3D_isHermitian κPerp κPara B)
      fun v ↦ ?_
    rw [star_trivial, dotProduct_diffTensor3D_mulVec κPerp κPara hB v]
    exact add_nonneg (mul_nonneg hPerp (dotProduct_self_nonneg _))
      (mul_nonneg hPara (dotProduct_self_nonneg _))

/-- Full-gradient field-aligned splitting (`main.tex:190`):
$\mathbf{K} g = \kappa_\perp g + (\kappa_\parallel - \kappa_\perp)\nabla_\parallel g$. -/
theorem diffTensor3D_mulVec_eq_fullGrad_splitting (κPerp κPara : ℝ) {B : Fin 3 → ℝ}
    (hB : B ≠ 0) (g : Fin 3 → ℝ) :
    diffTensor3D κPerp κPara B *ᵥ g = κPerp • g + (κPara - κPerp) • gradParallel B g := by
  rw [diffTensor3D_mulVec_eq_splitting κPerp κPara hB g, gradPerp_def, smul_sub, sub_smul]; abel

/-- 3D Euclidean gradient $\nabla u(x)$ on $\mathbb{R}^3$. -/
noncomputable def grad3D (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ fderiv ℝ u x (Pi.single i (1 : ℝ))

/-- 3D Euclidean divergence $\nabla \cdot F(x) = \sum_{i=0}^2 \partial_{x_i} F_i(x)$. -/
noncomputable def div3D (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y ↦ F y i) x (Pi.single i (1 : ℝ))

theorem grad3D_def (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    grad3D u x = fun i ↦ fderiv ℝ u x (Pi.single i (1 : ℝ)) := by rfl

@[grind =]
theorem grad3D_apply (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    grad3D u x i = fderiv ℝ u x (Pi.single i (1 : ℝ)) := by rfl

theorem div3D_def (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    div3D F x = ∑ i : Fin 3, fderiv ℝ (fun y ↦ F y i) x (Pi.single i (1 : ℝ)) := by rfl

private lemma div3D_congr_nhds {F G : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hFG : F =ᶠ[𝓝 x] G) : div3D F x = div3D G x := by
  simp only [div3D_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hfg : (fun y ↦ F y i) =ᶠ[𝓝 x] (fun y ↦ G y i) := hFG.mono fun y hy ↦ congrFun hy i
    rw [hfg.fderiv_eq]

private lemma div3D_add {F G : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    {F' G' : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ} (hF : ∀ i, HasFDerivAt (fun y ↦ F y i) (F' i) x)
    (hG : ∀ i, HasFDerivAt (fun y ↦ G y i) (G' i) x) :
    div3D (fun y ↦ F y + G y) x = div3D F x + div3D G x := by
  simp only [div3D_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [((hF i).fun_add (hG i)).fderiv, (hF i).fderiv, (hG i).fderiv, add_apply]

private lemma div3D_const_smul (c : ℝ) {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    {F' : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ} (hF : ∀ i, HasFDerivAt (fun y ↦ F y i) (F' i) x) :
    div3D (fun y ↦ c • F y) x = c * div3D F x := by
  simp only [div3D_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [((hF i).const_mul c).fderiv, (hF i).fderiv, smul_apply, smul_eq_mul]

/-- Smooth ADE divergence splittings (`main.tex:182–190`) for spatially varying nonzero
$\mathbf{B}$: $\nabla \cdot (\mathbf{K} \nabla u) = \kappa_\perp \nabla \cdot (\nabla_\perp u) +
\kappa_\parallel \nabla \cdot (\nabla_\parallel u) = \kappa_\perp \nabla \cdot (\nabla u) +
(\kappa_\parallel - \kappa_\perp) \nabla \cdot (\nabla_\parallel u)$. -/
theorem div3D_diffTensor3D_mulVec_grad3D (κPerp κPara : ℝ)
    {B : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {u : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hB_diff : DifferentiableAt ℝ B x) (hB : B x ≠ 0) (hu : ContDiffAt ℝ 2 u x) :
    div3D (fun y ↦ diffTensor3D κPerp κPara (B y) *ᵥ grad3D u y) x =
      κPerp * div3D (fun y ↦ gradPerp (B y) (grad3D u y)) x +
        κPara * div3D (fun y ↦ gradParallel (B y) (grad3D u y)) x ∧
      div3D (fun y ↦ diffTensor3D κPerp κPara (B y) *ᵥ grad3D u y) x =
        κPerp * div3D (grad3D u) x +
          (κPara - κPerp) * div3D (fun y ↦ gradParallel (B y) (grad3D u y)) x := by
  have hB_nhds : ∀ᶠ y in 𝓝 x, B y ≠ 0 := hB_diff.continuousAt.eventually_ne hB
  have hdf := (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let L : Fin 3 → ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))
  have hc : ∀ j, DifferentiableAt ℝ (fun y ↦ grad3D u y j) x :=
    fun j ↦ (L j).differentiableAt.comp x hdf
  have hBc : ∀ j, DifferentiableAt ℝ (fun y ↦ B y j) x :=
    fun j ↦ differentiableAt_pi.mp hB_diff j
  have hdot : DifferentiableAt ℝ (fun y ↦ B y ⬝ᵥ grad3D u y) x := by
    simp only [dotProduct]; exact DifferentiableAt.fun_sum fun j _ ↦ (hBc j).mul (hc j)
  have hBB : DifferentiableAt ℝ (fun y ↦ B y ⬝ᵥ B y) x := by
    simp only [dotProduct]; exact DifferentiableAt.fun_sum fun j _ ↦ (hBc j).mul (hBc j)
  have hBB_ne : B x ⬝ᵥ B x ≠ 0 := mt dotProduct_self_eq_zero_iff.mp hB
  have hpara : ∀ i, DifferentiableAt ℝ (fun y ↦ gradParallel (B y) (grad3D u y) i) x :=
    fun i ↦ by
      simp_rw [gradParallel_apply, div_eq_mul_inv]
      exact (hdot.mul (hBB.inv hBB_ne)).mul (hBc i)
  have hperp : ∀ i, DifferentiableAt ℝ (fun y ↦ gradPerp (B y) (grad3D u y) i) x :=
    fun i ↦ by simpa only [gradPerp_apply] using (hc i).fun_sub (hpara i)
  have heq1 : (fun y ↦ diffTensor3D κPerp κPara (B y) *ᵥ grad3D u y) =ᶠ[𝓝 x]
      fun y ↦ κPerp • gradPerp (B y) (grad3D u y) + κPara • gradParallel (B y) (grad3D u y) :=
    hB_nhds.mono fun y hy ↦ diffTensor3D_mulVec_eq_splitting κPerp κPara hy (grad3D u y)
  have heq2 : (fun y ↦ diffTensor3D κPerp κPara (B y) *ᵥ grad3D u y) =ᶠ[𝓝 x]
      fun y ↦ κPerp • grad3D u y + (κPara - κPerp) • gradParallel (B y) (grad3D u y) :=
    hB_nhds.mono fun y hy ↦ diffTensor3D_mulVec_eq_fullGrad_splitting κPerp κPara hy (grad3D u y)
  refine ⟨?_, ?_⟩
  · rw [div3D_congr_nhds heq1,
      div3D_add (fun i ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using
          ((hperp i).const_mul κPerp).hasFDerivAt)
        (fun i ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using
          ((hpara i).const_mul κPara).hasFDerivAt),
      div3D_const_smul κPerp (fun i ↦ (hperp i).hasFDerivAt),
      div3D_const_smul κPara (fun i ↦ (hpara i).hasFDerivAt)]
  · rw [div3D_congr_nhds heq2,
      div3D_add (fun i ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using
          ((hc i).const_mul κPerp).hasFDerivAt)
        (fun i ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using
          ((hpara i).const_mul (κPara - κPerp)).hasFDerivAt),
      div3D_const_smul κPerp (fun i ↦ (hc i).hasFDerivAt),
      div3D_const_smul (κPara - κPerp) (fun i ↦ (hpara i).hasFDerivAt)]

/-- Constant-$\mathbf{B}$ specialization of `div3D_diffTensor3D_mulVec_grad3D`. -/
theorem div3D_diffTensor3D_mulVec_grad3D_const (κPerp κPara : ℝ) {B : Fin 3 → ℝ} (hB : B ≠ 0)
    {u : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    div3D (fun y ↦ diffTensor3D κPerp κPara B *ᵥ grad3D u y) x =
      κPerp * div3D (fun y ↦ gradPerp B (grad3D u y)) x +
        κPara * div3D (fun y ↦ gradParallel B (grad3D u y)) x ∧
      div3D (fun y ↦ diffTensor3D κPerp κPara B *ᵥ grad3D u y) x =
        κPerp * div3D (grad3D u) x +
          (κPara - κPerp) * div3D (fun y ↦ gradParallel B (grad3D u y)) x :=
  div3D_diffTensor3D_mulVec_grad3D κPerp κPara (differentiableAt_const B) hB hu

end FieldAligned3D

section IntegralHelpers

private lemma continuousOn_intervalIntegral_of_compact
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {K : Set X} (hK : IsCompact K)
    {a b : ℝ} {F : X → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (K ×ˢ uIcc a b)) :
    ContinuousOn (fun x ↦ ∫ y in a..b, F x y) K := fun x₀ hx₀ ↦ by
  rcases ((hK.prod isCompact_uIcc).image_of_continuousOn hF.norm).bddAbove with ⟨M, hM⟩
  exact intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ M)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ ((hF.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩).mono
      uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ Filter.Eventually.of_forall
      fun y hy ↦ hM ⟨(x, y), ⟨hx, uIoc_subset_uIcc hy⟩, rfl⟩) intervalIntegrable_const
    (Filter.Eventually.of_forall fun _ hy ↦ hF.comp (continuous_id.prodMk
      continuous_const).continuousOn (fun _ hx ↦ ⟨hx, uIoc_subset_uIcc hy⟩) x₀ hx₀)

private lemma intervalIntegral_swap_of_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap
    ((hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (uIoc_subset_uIcc.trans (uIcc_of_le hab).subset)
        (uIoc_subset_uIcc.trans (uIcc_of_le hcd).subset)))

private lemma integral_mul_deriv_eq_of_bc {a b : ℝ} (hab : a ≤ b) {u u' q q' : ℝ → ℝ}
    (hu'c : ContinuousOn u' (Icc a b)) (hq'c : ContinuousOn q' (Icc a b))
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x) (hq : ∀ x ∈ Icc a b, HasDerivAt q (q' x) x)
    (hbc : u b * q b - u a * q a = 0) :
    ∫ x in a..b, u x * q' x = - ∫ x in a..b, u' x * q x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun _ hx ↦ hu _ (uIcc_of_le hab ▸ hx)) (fun _ hx ↦ hq _ (uIcc_of_le hab ▸ hx))
    (ContinuousOn.intervalIntegrable (uIcc_of_le hab ▸ hu'c))
    (ContinuousOn.intervalIntegrable (uIcc_of_le hab ▸ hq'c)), hbc, zero_sub]

private lemma hasDerivAt_integral_of_compact_dom {a b c d t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Ioo c d)
    {F F' : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hF' : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Icc c d ×ˢ Icc a b))
    (M : ℝ) (hM : ∀ x ∈ Icc a b, ∀ t ∈ Icc c d, ‖F' t x‖ ≤ M)
    (hderiv : ∀ x ∈ Icc a b, ∀ t ∈ Ioo c d, HasDerivAt (fun s ↦ F s x) (F' t x) t) :
    HasDerivAt (fun s ↦ ∫ x in a..b, F s x) (∫ x in a..b, F' t₀ x) t₀ := by
  have hsub : Ι a b ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_of_le hab).subset
  have hslice : ∀ t ∈ Icc c d, ContinuousOn (F t) (Icc a b) := fun _ ht ↦
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (x₀ := t₀) (s := Ioo c d) (bound := fun _ ↦ M) (Ioo_mem_nhds ht₀.1 ht₀.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun _ ht ↦
      ((hslice _ (Ioo_subset_Icc_self ht)).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (ContinuousOn.intervalIntegrable (uIcc_of_le hab ▸ hslice t₀ (Ioo_subset_Icc_self ht₀)))
    (((hF'.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦
      ⟨Ioo_subset_Icc_self ht₀, hx⟩).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun _ hx _ ht ↦ hM _ (hsub hx) _ (Ioo_subset_Icc_self ht))
    intervalIntegrable_const (Filter.Eventually.of_forall fun _ hx _ ht ↦
      hderiv _ (hsub hx) _ ht)).2

end IntegralHelpers

/-! ### Continuous 3D Energy Estimate (`theo:well-posedness`, §2) -/

section WellPosedness3D

/-- Nonnegativity of `contL2NormSq3D xL xR yL yR zL zR u` whenever `xL ≤ xR`, `yL ≤ yR`,
and `zL ≤ zR`. -/
theorem contL2NormSq3D_nonneg {xL xR yL yR zL zR : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR) (hz : zL ≤ zR)
    (u : ℝ → ℝ → ℝ → ℝ) : 0 ≤ contL2NormSq3D xL xR yL yR zL zR u := by
  rw [contL2NormSq3D_def, contL2Inner3D_def]
  exact intervalIntegral.integral_nonneg hx fun _ _ ↦ intervalIntegral.integral_nonneg hy
    fun _ _ ↦ intervalIntegral.integral_nonneg hz fun _ _ ↦ mul_self_nonneg _

private lemma contL2Inner3D_symm (xL xR yL yR zL zR : ℝ) (u v : ℝ → ℝ → ℝ → ℝ) :
    contL2Inner3D xL xR yL yR zL zR u v = contL2Inner3D xL xR yL yR zL zR v u := by
  simp only [contL2Inner3D_def]
  exact intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

private lemma contL2Inner3D_add_right {xL xR yL yR zL zR : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR) (hz : zL ≤ zR) {u v w : ℝ → ℝ → ℝ → ℝ}
    (hu : ContinuousOn (fun p ↦ u p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hv : ContinuousOn (fun p ↦ v p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hw : ContinuousOn (fun p ↦ w p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR)) :
    contL2Inner3D xL xR yL yR zL zR u (fun x y z ↦ v x y z + w x y z) =
      contL2Inner3D xL xR yL yR zL zR u v + contL2Inner3D xL xR yL yR zL zR u w := by
  simp only [contL2Inner3D_def]
  have hiz : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ g : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun p ↦ g p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR) →
      IntervalIntegrable (fun z ↦ u x y z * g x y z) volume zL zR := fun x hxI y hyI g hg ↦
    ContinuousOn.intervalIntegrable (uIcc_of_le hz ▸ (hu.mul hg).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      fun _ hzI ↦ ⟨hxI, hyI, hzI⟩)
  have hiyc : ∀ x ∈ Icc xL xR, ∀ g : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun p ↦ g p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR) →
      ContinuousOn (fun y ↦ ∫ z in zL..zR, u x y z * g x y z) (Icc yL yR) := fun x hxI g hg ↦
    continuousOn_intervalIntegral_of_compact isCompact_Icc (uIcc_of_le hz ▸ (hu.mul hg).comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
      fun _ hp ↦ ⟨hxI, hp.1, hp.2⟩)
  have hixc : ∀ g : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun p ↦ g p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR) →
      IntervalIntegrable (fun x ↦ ∫ y in yL..yR, ∫ z in zL..zR, u x y z * g x y z) volume xL xR :=
    fun g hg ↦ ContinuousOn.intervalIntegrable (uIcc_of_le hx ▸
      continuousOn_intervalIntegral_of_compact isCompact_Icc (uIcc_of_le hy ▸
        continuousOn_intervalIntegral_of_compact (isCompact_Icc.prod isCompact_Icc)
          (uIcc_of_le hz ▸ (hu.mul hg).comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
            fun _ hp ↦ ⟨hp.1.1, hp.1.2, hp.2⟩)))
  have h_z : ∀ x ∈ uIcc xL xR, ∀ y ∈ uIcc yL yR,
      (∫ z in zL..zR, u x y z * (v x y z + w x y z)) =
        (∫ z in zL..zR, u x y z * v x y z) + (∫ z in zL..zR, u x y z * w x y z) :=
    fun x hx_m y hy_m ↦ by
      simp_rw [mul_add]
      exact intervalIntegral.integral_add
        (hiz x (uIcc_of_le hx ▸ hx_m) y (uIcc_of_le hy ▸ hy_m) v hv)
        (hiz x (uIcc_of_le hx ▸ hx_m) y (uIcc_of_le hy ▸ hy_m) w hw)
  have h_y : ∀ x ∈ uIcc xL xR,
      (∫ y in yL..yR, ∫ z in zL..zR, u x y z * (v x y z + w x y z)) =
        (∫ y in yL..yR, ∫ z in zL..zR, u x y z * v x y z) +
          (∫ y in yL..yR, ∫ z in zL..zR, u x y z * w x y z) := fun x hx_m ↦ by
    rw [intervalIntegral.integral_congr (h_z x hx_m)]
    exact intervalIntegral.integral_add
      (ContinuousOn.intervalIntegrable (uIcc_of_le hy ▸ hiyc x (uIcc_of_le hx ▸ hx_m) v hv))
      (ContinuousOn.intervalIntegrable (uIcc_of_le hy ▸ hiyc x (uIcc_of_le hx ▸ hx_m) w hw))
  rw [intervalIntegral.integral_congr h_y]
  exact intervalIntegral.integral_add (hixc v hv) (hixc w hw)

private lemma intervalIntegral3D_swap_xy_z {xL xR yL yR zL zR : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR) (hz : zL ≤ zR) {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p ↦ F p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR)) :
    ∫ x in xL..xR, ∫ y in yL..yR, ∫ z in zL..zR, F x y z =
      ∫ y in yL..yR, ∫ z in zL..zR, ∫ x in xL..xR, F x y z := by
  have hG : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z in zL..zR, F p.1 p.2 z) (Icc xL xR ×ˢ Icc yL yR) :=
    continuousOn_intervalIntegral_of_compact (isCompact_Icc.prod isCompact_Icc)
      (uIcc_of_le hz ▸ hF.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
        fun _ hp ↦ ⟨hp.1.1, hp.1.2, hp.2⟩)
  rw [intervalIntegral_swap_of_continuousOn hx hy (F := fun x y ↦ ∫ z in zL..zR, F x y z) hG]
  refine intervalIntegral.integral_congr fun y hy_m ↦ ?_
  have hyI : y ∈ Icc yL yR := (uIcc_of_le hy).subset hy_m
  exact intervalIntegral_swap_of_continuousOn hx hz (F := fun x z ↦ F x y z)
    (hF.comp (continuous_fst.prodMk
      ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ y).prodMk continuous_snd)).continuousOn
      fun _ hp ↦ ⟨hp.1, hyI, hp.2⟩)

private lemma continuousOn_diffTensor3D_mulVec_comp {xL xR yL yR zL zR κPerp κPara : ℝ}
    {B : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ux uy uz : ℝ → ℝ → ℝ → ℝ}
    (hB_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ B ![p.1, p.2.1, p.2.2])
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hB_ne : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, B ![x, y, z] ≠ 0)
    (hcux : ContinuousOn (fun p ↦ ux p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hcuy : ContinuousOn (fun p ↦ uy p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hcuz : ContinuousOn (fun p ↦ uz p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (i : Fin 3) :
    ContinuousOn (fun p ↦ (diffTensor3D κPerp κPara (B ![p.1, p.2.1, p.2.2]) *ᵥ
        ![ux p.1 p.2.1 p.2.2, uy p.1 p.2.1 p.2.2, uz p.1 p.2.1 p.2.2]) i)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR) := by
  let S := Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR
  have hb : ∀ k : Fin 3, ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ B ![p.1, p.2.1, p.2.2] k) S :=
    fun k ↦ (continuous_apply k).continuousOn.comp hB_cont (Set.mapsTo_univ _ _)
  have hbb : ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ B ![p.1, p.2.1, p.2.2] ⬝ᵥ B ![p.1, p.2.1, p.2.2]) S := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact (((hb 0).mul (hb 0)).add ((hb 1).mul (hb 1))).add ((hb 2).mul (hb 2))
  have hK : ∀ j : Fin 3, ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
      diffTensor3D κPerp κPara (B ![p.1, p.2.1, p.2.2]) i j) S := fun j ↦ by
    simp_rw [diffTensor3D_apply]
    exact continuousOn_const.add ((continuousOn_const.div hbb fun p hp ↦
      mt dotProduct_self_eq_zero_iff.mp (hB_ne p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2)).mul
      ((hb i).mul (hb j)))
  have hg : ∀ j : Fin 3, ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
      (![ux p.1 p.2.1 p.2.2, uy p.1 p.2.1 p.2.2, uz p.1 p.2.1 p.2.2] : Fin 3 → ℝ) j) S := fun j ↦ by
    fin_cases j
    · exact hcux
    · exact hcuy
    · exact hcuz
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  exact (((hK 0).mul (hg 0)).add ((hK 1).mul (hg 1))).add ((hK 2).mul (hg 2))

private lemma contL2Inner3D_ibp_x {xL xR yL yR zL zR : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR) (hz : zL ≤ zR) {u ux q0 flux0_x : ℝ → ℝ → ℝ → ℝ}
    (hcu : ContinuousOn (fun p ↦ u p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hcux : ContinuousOn (fun p ↦ ux p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hcq0 : ContinuousOn (fun p ↦ q0 p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hcf0 : ContinuousOn (fun p ↦ flux0_x p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hux : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR,
      HasDerivAt (fun s ↦ u s y z) (ux x y z) x)
    (hq0 : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR,
      HasDerivAt (fun s ↦ q0 s y z) (flux0_x x y z) x)
    (hbc_x : ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, u xR y z * q0 xR y z - u xL y z * q0 xL y z = 0) :
    contL2Inner3D xL xR yL yR zL zR u flux0_x = -contL2Inner3D xL xR yL yR zL zR ux q0 := by
  rw [contL2Inner3D_def,
    intervalIntegral3D_swap_xy_z hx hy hz (F := fun x y z ↦ u x y z * flux0_x x y z)
      (hcu.mul hcf0),
    contL2Inner3D_def,
    intervalIntegral3D_swap_xy_z hx hy hz (F := fun x y z ↦ ux x y z * q0 x y z)
      (hcux.mul hcq0),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y hy_m ↦ ?_
  have hyI : y ∈ Icc yL yR := (uIcc_of_le hy).subset hy_m
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun z hz_m ↦ ?_
  have hzI : z ∈ Icc zL zR := (uIcc_of_le hz).subset hz_m
  have hmap : ContinuousOn (fun s : ℝ ↦ (s, y, z)) (Icc xL xR) :=
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (y, z))).continuousOn
  exact integral_mul_deriv_eq_of_bc hx
    (hcux.comp hmap fun _ hxI ↦ ⟨hxI, hyI, hzI⟩)
    (hcf0.comp hmap fun _ hxI ↦ ⟨hxI, hyI, hzI⟩)
    (fun _ hxI ↦ hux _ hxI _ hyI _ hzI)
    (fun _ hxI ↦ hq0 _ hxI _ hyI _ hzI)
    (hbc_x _ hyI _ hzI)

private lemma contL2Inner3D_ibp_y {xL xR yL yR zL zR : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR) (hz : zL ≤ zR) {u uy q1 flux1_y : ℝ → ℝ → ℝ → ℝ}
    (hcu : ContinuousOn (fun p ↦ u p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hcuy : ContinuousOn (fun p ↦ uy p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hcq1 : ContinuousOn (fun p ↦ q1 p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hcf1 : ContinuousOn (fun p ↦ flux1_y p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (huy : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR,
      HasDerivAt (fun s ↦ u x s z) (uy x y z) y)
    (hq1 : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR,
      HasDerivAt (fun s ↦ q1 x s z) (flux1_y x y z) y)
    (hbc_y : ∀ x ∈ Icc xL xR, ∀ z ∈ Icc zL zR, u x yR z * q1 x yR z - u x yL z * q1 x yL z = 0) :
    contL2Inner3D xL xR yL yR zL zR u flux1_y = -contL2Inner3D xL xR yL yR zL zR uy q1 := by
  rw [contL2Inner3D_def, contL2Inner3D_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx_m ↦ ?_
  have hxI : x ∈ Icc xL xR := (uIcc_of_le hx).subset hx_m
  have h2d : ContinuousOn (fun q : ℝ × ℝ ↦ (x, q.1, q.2)) (Icc yL yR ×ˢ Icc zL zR) :=
    ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ x).prodMk
      (continuous_fst.prodMk continuous_snd)).continuousOn
  rw [intervalIntegral_swap_of_continuousOn hy hz (F := fun y z ↦ u x y z * flux1_y x y z)
      ((hcu.mul hcf1).comp h2d fun _ hp ↦ ⟨hxI, hp.1, hp.2⟩),
    intervalIntegral_swap_of_continuousOn hy hz (F := fun y z ↦ uy x y z * q1 x y z)
      ((hcuy.mul hcq1).comp h2d fun _ hp ↦ ⟨hxI, hp.1, hp.2⟩),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun z hz_m ↦ ?_
  have hzI : z ∈ Icc zL zR := (uIcc_of_le hz).subset hz_m
  have hmap : ContinuousOn (fun s : ℝ ↦ (x, s, z)) (Icc yL yR) :=
    ((continuous_const : Continuous fun _ : ℝ ↦ x).prodMk
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ z))).continuousOn
  exact integral_mul_deriv_eq_of_bc hy
    (hcuy.comp hmap fun _ hyI ↦ ⟨hxI, hyI, hzI⟩)
    (hcf1.comp hmap fun _ hyI ↦ ⟨hxI, hyI, hzI⟩)
    (fun _ hyI ↦ huy _ hxI _ hyI _ hzI)
    (fun _ hyI ↦ hq1 _ hxI _ hyI _ hzI)
    (hbc_y _ hxI _ hzI)

private lemma contL2Inner3D_ibp_z {xL xR yL yR zL zR : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR) (hz : zL ≤ zR) {u uz q2 flux2_z : ℝ → ℝ → ℝ → ℝ}
    (hcuz : ContinuousOn (fun p ↦ uz p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hcf2 : ContinuousOn (fun p ↦ flux2_z p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (huz : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR,
      HasDerivAt (fun s ↦ u x y s) (uz x y z) z)
    (hq2 : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR,
      HasDerivAt (fun s ↦ q2 x y s) (flux2_z x y z) z)
    (hbc_z : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, u x y zR * q2 x y zR - u x y zL * q2 x y zL = 0) :
    contL2Inner3D xL xR yL yR zL zR u flux2_z = -contL2Inner3D xL xR yL yR zL zR uz q2 := by
  rw [contL2Inner3D_def, contL2Inner3D_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx_m ↦ ?_
  have hxI : x ∈ Icc xL xR := (uIcc_of_le hx).subset hx_m
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y hy_m ↦ ?_
  have hyI : y ∈ Icc yL yR := (uIcc_of_le hy).subset hy_m
  have hmap : ContinuousOn (fun s : ℝ ↦ (x, y, s)) (Icc zL zR) :=
    ((continuous_const : Continuous fun _ : ℝ ↦ x).prodMk
      ((continuous_const : Continuous fun _ : ℝ ↦ y).prodMk continuous_id)).continuousOn
  exact integral_mul_deriv_eq_of_bc hz
    (hcuz.comp hmap fun _ hzI ↦ ⟨hxI, hyI, hzI⟩)
    (hcf2.comp hmap fun _ hzI ↦ ⟨hxI, hyI, hzI⟩)
    (fun _ hzI ↦ huz _ hxI _ hyI _ hzI)
    (fun _ hzI ↦ hq2 _ hxI _ hyI _ hzI)
    (hbc_z _ hxI _ hyI)

private lemma hasDerivAt_contL2NormSq3D {xL xR yL yR zL zR a b t₀ : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR) (hz : zL ≤ zR) (ht₀ : t₀ ∈ Ioo a b)
    {u ut : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hcont_u : ContinuousOn (fun p ↦ u p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Icc a b))
    (hcont_ut : ContinuousOn (fun p ↦ ut p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Icc a b))
    (hut : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ u x y z s) (ut x y z t) t) :
    HasDerivAt (fun s ↦ contL2NormSq3D xL xR yL yR zL zR (fun x y z ↦ u x y z s))
      (2 * contL2Inner3D xL xR yL yR zL zR
        (fun x y z ↦ u x y z t₀) (fun x y z ↦ ut x y z t₀)) t₀ := by
  have hcp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦
      2 * u p.1 p.2.1 p.2.2.1 p.2.2.2 * ut p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Icc a b) :=
    (continuousOn_const.mul hcont_u).mul hcont_ut
  rcases ((isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc))).image_of_continuousOn hcp.norm).bddAbove with ⟨M, hM⟩
  let Fz : ℝ → (ℝ × ℝ) → ℝ := fun t q ↦ ∫ z in zL..zR, u q.1 q.2 z t * u q.1 q.2 z t
  let Fz' : ℝ → (ℝ × ℝ) → ℝ := fun t q ↦ ∫ z in zL..zR, 2 * u q.1 q.2 z t * ut q.1 q.2 z t
  let Fy : ℝ → ℝ → ℝ := fun t x ↦ ∫ y in yL..yR, Fz t (x, y)
  let Fy' : ℝ → ℝ → ℝ := fun t x ↦ ∫ y in yL..yR, Fz' t (x, y)
  have hFz_c : ∀ {g : ℝ × ℝ × ℝ × ℝ → ℝ},
      ContinuousOn g (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Icc a b) →
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ ∫ z in zL..zR, g (p.2, p.1.2, z, p.1.1))
        ((Icc a b ×ˢ Icc yL yR) ×ˢ Icc xL xR) := fun hg ↦
    continuousOn_intervalIntegral_of_compact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
      (uIcc_of_le hz ▸ hg.comp ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.prodMk
          (continuous_fst.comp (continuous_fst.comp continuous_fst))))).continuousOn
        fun _ hp ↦ ⟨hp.1.2, hp.1.1.2, hp.2, hp.1.1.1⟩)
  have hFy_c : ∀ {g : ℝ × ℝ × ℝ × ℝ → ℝ},
      ContinuousOn g (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Icc a b) →
      ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in yL..yR, ∫ z in zL..zR, g (p.2, y, z, p.1))
        (Icc a b ×ˢ Icc xL xR) := fun hg ↦
    continuousOn_intervalIntegral_of_compact (isCompact_Icc.prod isCompact_Icc)
      (uIcc_of_le hy ▸ (hFz_c hg).comp (((continuous_fst.comp continuous_fst).prodMk
        continuous_snd).prodMk (continuous_snd.comp continuous_fst)).continuousOn
        fun _ hp ↦ ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩)
  have houter := hasDerivAt_integral_of_compact_dom (F := Fy) (F' := Fy') hx ht₀
    (hFy_c (hcont_u.mul hcont_u)) (hFy_c hcp) ((M * |zR - zL|) * |yR - yL|)
    (fun x hxI t htI ↦ by
      have h_in : ∀ y ∈ Ι yL yR,
          ‖∫ z in zL..zR, 2 * u x y z t * ut x y z t‖ ≤ M * |zR - zL| := fun y hyI ↦
        (intervalIntegral.norm_integral_le_of_norm_le_const fun z hzI ↦ hM
          ⟨(x, y, z, t), ⟨hxI, (uIoc_subset_uIcc.trans (uIcc_of_le hy).subset) hyI,
            (uIoc_subset_uIcc.trans (uIcc_of_le hz).subset) hzI, htI⟩, rfl⟩).trans_eq (by ring)
      exact (intervalIntegral.norm_integral_le_of_norm_le_const h_in).trans_eq (by ring))
    (fun x hxI t htI ↦ by
      exact hasDerivAt_integral_of_compact_dom (F := fun s y ↦ Fz s (x, y))
        (F' := fun s y ↦ Fz' s (x, y)) hy htI
        ((hFz_c (hcont_u.mul hcont_u)).comp
          (continuous_id.prodMk continuous_const).continuousOn fun _ hp ↦ ⟨hp, hxI⟩)
        ((hFz_c hcp).comp
          (continuous_id.prodMk continuous_const).continuousOn fun _ hp ↦ ⟨hp, hxI⟩)
        (M * |zR - zL|)
        (fun y hyI s hsI ↦ (intervalIntegral.norm_integral_le_of_norm_le_const fun z hzI ↦ hM
          ⟨(x, y, z, s), ⟨hxI, hyI, (uIoc_subset_uIcc.trans (uIcc_of_le hz).subset) hzI, hsI⟩,
            rfl⟩).trans_eq (by ring))
        (fun y hyI s hsI ↦ by
          have hmap3 : ContinuousOn (fun p : ℝ × ℝ ↦ (x, y, p.2, p.1)) (Icc a b ×ˢ Icc zL zR) :=
            (continuous_const.prodMk (continuous_const.prodMk
              (continuous_snd.prodMk continuous_fst))).continuousOn
          exact hasDerivAt_integral_of_compact_dom hz hsI
            ((hcont_u.mul hcont_u).comp hmap3 fun _ hp ↦ ⟨hxI, hyI, hp.2, hp.1⟩)
            (hcp.comp hmap3 fun _ hp ↦ ⟨hxI, hyI, hp.2, hp.1⟩)
            M (fun z hzI r hrI ↦ hM ⟨(x, y, z, r), ⟨hxI, hyI, hzI, hrI⟩, rfl⟩)
            fun z hzI r hrI ↦ by
              convert (hut x hxI y hyI z hzI r hrI).mul (hut x hxI y hyI z hzI r hrI) using 1
              ring))
  have h_val : ∫ x in xL..xR, Fy' t₀ x =
      2 * contL2Inner3D xL xR yL yR zL zR (fun x y z ↦ u x y z t₀) (fun x y z ↦ ut x y z t₀) := by
    simp only [contL2Inner3D_def, Fy', Fz', mul_assoc, intervalIntegral.integral_const_mul]
  simpa only [contL2NormSq3D_def, contL2Inner3D_def, Fy, Fz] using houter.congr_deriv h_val

private lemma continuousOn_contL2NormSq3D {xL xR yL yR zL zR T : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR) (hz : zL ≤ zR) {u : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hcont_u : ContinuousOn (fun p ↦ u p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Icc 0 T)) :
    ContinuousOn (fun s ↦ contL2NormSq3D xL xR yL yR zL zR (fun x y z ↦ u x y z s)) (Icc 0 T) := by
  have hxyz : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦
      ∫ z in zL..zR, u p.1.1 p.1.2 z p.2 * u p.1.1 p.1.2 z p.2)
      ((Icc xL xR ×ˢ Icc yL yR) ×ˢ Icc 0 T) :=
    continuousOn_intervalIntegral_of_compact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
      (uIcc_of_le hz ▸ (hcont_u.mul hcont_u).comp
        ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).continuousOn
        fun _ hp ↦ ⟨hp.1.1.1, hp.1.1.2, hp.2, hp.1.2⟩)
  have hxy : ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ y in yL..yR, ∫ z in zL..zR, u p.1 y z p.2 * u p.1 y z p.2) (Icc xL xR ×ˢ Icc 0 T) :=
    continuousOn_intervalIntegral_of_compact (isCompact_Icc.prod isCompact_Icc)
      (uIcc_of_le hy ▸ hxyz.comp (((continuous_fst.comp continuous_fst).prodMk
        continuous_snd).prodMk (continuous_snd.comp continuous_fst)).continuousOn
        fun _ hp ↦ ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩)
  simp_rw [contL2NormSq3D_def, contL2Inner3D_def]
  exact continuousOn_intervalIntegral_of_compact (isCompact_Icc (a := 0) (b := T))
    (uIcc_of_le hx ▸ hxy.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ hp ↦ ⟨hp.2, hp.1⟩)

/-- Continuous 3D $L^2(\Omega)$ energy estimate (Theorem 2.1, `theo:well-posedness`,
`main.tex:222–227`) on $\Omega = [x_L, x_R] \times [y_L, y_R] \times [z_L, z_R]$ with spatially
varying $\mathbf{B}$, homogeneous Dirichlet-$x$ BCs, and periodic-$y$/$z$ BCs. -/
theorem theo_well_posedness {xL xR yL yR zL zR κPerp κPara : ℝ}
    (hx : xL ≤ xR) (hy : yL ≤ yR) (hz : zL ≤ zR) (hPerp : 0 ≤ κPerp) (hPara : 0 ≤ κPara)
    (B : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hB_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ B ![p.1, p.2.1, p.2.2])
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR))
    (hB_ne : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, B ![x, y, z] ≠ 0)
    (u ut ux uy uz flux0_x flux1_y flux2_z : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (hcont_u : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0))
    (hcont_ut : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ ut p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0))
    (hcont_ux : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ ux p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0))
    (hcont_uy : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ uy p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0))
    (hcont_uz : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ uz p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0))
    (hcont_flux0_x : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ flux0_x p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0))
    (hcont_flux1_y : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ flux1_y p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0))
    (hcont_flux2_z : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ flux2_z p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0))
    (hut : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
      HasDerivAt (fun s ↦ u x y z s) (ut x y z t) t)
    (hux : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
      HasDerivAt (fun s ↦ u s y z t) (ux x y z t) x)
    (huy : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
      HasDerivAt (fun s ↦ u x s z t) (uy x y z t) y)
    (huz : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
      HasDerivAt (fun s ↦ u x y s t) (uz x y z t) z)
    (hflux0_x : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
      HasDerivAt (fun s ↦ (diffTensor3D κPerp κPara (B ![s, y, z]) *ᵥ
        ![ux s y z t, uy s y z t, uz s y z t]) 0) (flux0_x x y z t) x)
    (hflux1_y : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
      HasDerivAt (fun s ↦ (diffTensor3D κPerp κPara (B ![x, s, z]) *ᵥ
        ![ux x s z t, uy x s z t, uz x s z t]) 1) (flux1_y x y z t) y)
    (hflux2_z : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
      HasDerivAt (fun s ↦ (diffTensor3D κPerp κPara (B ![x, y, s]) *ᵥ
        ![ux x y s t, uy x y s t, uz x y s t]) 2) (flux2_z x y z t) z)
    (hpde : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
      ut x y z t = flux0_x x y z t + flux1_y x y z t + flux2_z x y z t)
    (hic : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, u x y z 0 = f x y z)
    (hDir : ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0, u xL y z t = 0 ∧ u xR y z t = 0)
    (hPerY : ∀ x ∈ Icc xL xR, ∀ z ∈ Icc zL zR, ∀ t > 0,
      u x yL z t = u x yR z t ∧ ux x yL z t = ux x yR z t ∧
      uy x yL z t = uy x yR z t ∧ uz x yL z t = uz x yR z t ∧ B ![x, yL, z] = B ![x, yR, z])
    (hPerZ : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0,
      u x y zL t = u x y zR t ∧ ux x y zL t = ux x y zR t ∧
      uy x y zL t = uy x y zR t ∧ uz x y zL t = uz x y zR t ∧ B ![x, y, zL] = B ![x, y, zR]) :
    (∀ t > 0,
      HasDerivAt (fun s ↦ contL2NormSq3D xL xR yL yR zL zR (fun x y z ↦ u x y z s))
        (-2 * contL2Inner3D xL xR yL yR zL zR
          (fun x y z ↦ ![ux x y z t, uy x y z t, uz x y z t] ⬝ᵥ
            (diffTensor3D κPerp κPara (B ![x, y, z]) *ᵥ ![ux x y z t, uy x y z t, uz x y z t]))
          (fun _ _ _ ↦ 1)) t ∧
        -2 * contL2Inner3D xL xR yL yR zL zR
          (fun x y z ↦ ![ux x y z t, uy x y z t, uz x y z t] ⬝ᵥ
            (diffTensor3D κPerp κPara (B ![x, y, z]) *ᵥ ![ux x y z t, uy x y z t, uz x y z t]))
          (fun _ _ _ ↦ 1) ≤ 0) ∧
      (∀ t ≥ 0, contL2Norm3D xL xR yL yR zL zR (fun x y z ↦ u x y z t) ≤
        contL2Norm3D xL xR yL yR zL zR f) := by
  let flux (x y z t : ℝ) : Fin 3 → ℝ :=
    diffTensor3D κPerp κPara (B ![x, y, z]) *ᵥ ![ux x y z t, uy x y z t, uz x y z t]
  let rhs (t : ℝ) : ℝ := -2 * contL2Inner3D xL xR yL yR zL zR
    (fun x y z ↦ ![ux x y z t, uy x y z t, uz x y z t] ⬝ᵥ flux x y z t) (fun _ _ _ ↦ 1)
  have hderiv_all : ∀ t > (0 : ℝ),
      HasDerivAt (fun s ↦ contL2NormSq3D xL xR yL yR zL zR (fun x y z ↦ u x y z s)) (rhs t) t ∧
        rhs t ≤ 0 := fun t ht ↦ by
    have hsub : Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Icc (t / 2) (t + 1) ⊆
        Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0 :=
      Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl
        (Set.prod_mono Subset.rfl fun _ hs ↦ le_trans (by linarith) hs.1))
    have hleib := hasDerivAt_contL2NormSq3D hx hy hz (a := t / 2) (b := t + 1) (t₀ := t)
      ⟨by linarith, by linarith⟩ (hcont_u.mono hsub) (hcont_ut.mono hsub)
      fun x hxI y hyI z hzI s hs ↦ hut x hxI y hyI z hzI s (lt_trans (by linarith) hs.1)
    have hslice : ∀ {g : ℝ → ℝ → ℝ → ℝ → ℝ},
        ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0) →
        ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2 t)
          (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR) :=
      fun hg ↦ hg.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))).continuousOn
        fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2, ht.le⟩
    have hcu := hslice hcont_u
    have hcux := hslice hcont_ux
    have hcuy := hslice hcont_uy
    have hcuz := hslice hcont_uz
    have hcq : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ flux p.1 p.2.1 p.2.2 t i)
        (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR) := fun i ↦ by
      dsimp only [flux]
      exact continuousOn_diffTensor3D_mulVec_comp
        (ux := fun x y z ↦ ux x y z t) (uy := fun x y z ↦ uy x y z t)
        (uz := fun x y z ↦ uz x y z t) hB_cont hB_ne hcux hcuy hcuz i
    have hcf0 := hslice hcont_flux0_x
    have hcf1 := hslice hcont_flux1_y
    have hcf2 := hslice hcont_flux2_z
    have hadd1 := contL2Inner3D_add_right hx hy hz (u := fun x y z ↦ u x y z t)
      (v := fun x y z ↦ flux0_x x y z t + flux1_y x y z t) (w := fun x y z ↦ flux2_z x y z t)
      hcu (hcf0.add hcf1) hcf2
    have hadd2 := contL2Inner3D_add_right hx hy hz (u := fun x y z ↦ u x y z t)
      (v := fun x y z ↦ flux0_x x y z t) (w := fun x y z ↦ flux1_y x y z t) hcu hcf0 hcf1
    have hibp_x := contL2Inner3D_ibp_x hx hy hz hcu hcux (hcq 0) hcf0
      (fun _ hxI _ hyI _ hzI ↦ hux _ hxI _ hyI _ hzI t ht)
      (fun _ hxI _ hyI _ hzI ↦ hflux0_x _ hxI _ hyI _ hzI t ht)
      (fun y hyI z hzI ↦ by rw [(hDir y hyI z hzI t ht).1, (hDir y hyI z hzI t ht).2]; ring)
    have hibp_y := contL2Inner3D_ibp_y hx hy hz hcu hcuy (hcq 1) hcf1
      (fun _ hxI _ hyI _ hzI ↦ huy _ hxI _ hyI _ hzI t ht)
      (fun _ hxI _ hyI _ hzI ↦ hflux1_y _ hxI _ hyI _ hzI t ht)
      (fun x hxI z hzI ↦ by
        rcases hPerY x hxI z hzI t ht with ⟨hu, hux_eq, huy_eq, huz_eq, hB_eq⟩
        rw [hu, hux_eq, huy_eq, huz_eq, hB_eq]; ring)
    have hibp_z := contL2Inner3D_ibp_z hx hy hz hcuz hcf2
      (fun _ hxI _ hyI _ hzI ↦ huz _ hxI _ hyI _ hzI t ht)
      (fun _ hxI _ hyI _ hzI ↦ hflux2_z _ hxI _ hyI _ hzI t ht)
      (fun x hxI y hyI ↦ by
        rcases hPerZ x hxI y hyI t ht with ⟨hu, hux_eq, huy_eq, huz_eq, hB_eq⟩
        rw [hu, hux_eq, huy_eq, huz_eq, hB_eq]; ring)
    have hibp :
        contL2Inner3D xL xR yL yR zL zR (fun x y z ↦ u x y z t)
            (fun x y z ↦ flux0_x x y z t + flux1_y x y z t + flux2_z x y z t) =
          -(contL2Inner3D xL xR yL yR zL zR (fun x y z ↦ ux x y z t) (fun x y z ↦ flux x y z t 0) +
            contL2Inner3D xL xR yL yR zL zR (fun x y z ↦ uy x y z t) (fun x y z ↦ flux x y z t 1) +
            contL2Inner3D xL xR yL yR zL zR (fun x y z ↦ uz x y z t) (fun x y z ↦ flux x y z t 2))
              :=
      by linarith
    have hdot_split : contL2Inner3D xL xR yL yR zL zR
        (fun x y z ↦ ![ux x y z t, uy x y z t, uz x y z t] ⬝ᵥ flux x y z t) (fun _ _ _ ↦ 1) =
        contL2Inner3D xL xR yL yR zL zR (fun x y z ↦ ux x y z t) (fun x y z ↦ flux x y z t 0) +
        contL2Inner3D xL xR yL yR zL zR (fun x y z ↦ uy x y z t) (fun x y z ↦ flux x y z t 1) +
        contL2Inner3D xL xR yL yR zL zR (fun x y z ↦ uz x y z t) (fun x y z ↦ flux x y z t 2) := by
      have hsum : (fun x y z ↦ ![ux x y z t, uy x y z t, uz x y z t] ⬝ᵥ flux x y z t) =
          fun x y z ↦ ux x y z t * flux x y z t 0 + uy x y z t * flux x y z t 1 +
            uz x y z t * flux x y z t 2 := funext fun x ↦ funext fun y ↦ funext fun z ↦ by
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hsum, contL2Inner3D_symm,
        contL2Inner3D_add_right hx hy hz continuousOn_const ((hcux.mul (hcq 0)).add
          (hcuy.mul (hcq 1))) (hcuz.mul (hcq 2)),
        contL2Inner3D_add_right hx hy hz continuousOn_const (hcux.mul (hcq 0)) (hcuy.mul (hcq 1))]
      simp only [contL2Inner3D_def, one_mul]
    have h_rhs : 2 * contL2Inner3D xL xR yL yR zL zR
        (fun x y z ↦ u x y z t) (fun x y z ↦ ut x y z t) = rhs t := by
      rw [show contL2Inner3D xL xR yL yR zL zR (fun x y z ↦ u x y z t) (fun x y z ↦ ut x y z t) =
          contL2Inner3D xL xR yL yR zL zR (fun x y z ↦ u x y z t)
            (fun x y z ↦ flux0_x x y z t + flux1_y x y z t + flux2_z x y z t) from by
          simp only [contL2Inner3D_def]
          exact intervalIntegral.integral_congr fun x hx_m ↦ intervalIntegral.integral_congr
            fun y hy_m ↦ intervalIntegral.integral_congr fun z hz_m ↦ by
              rw [hpde x (uIcc_of_le hx ▸ hx_m) y (uIcc_of_le hy ▸ hy_m)
                z (uIcc_of_le hz ▸ hz_m) t ht],
        hibp, ← hdot_split]
      dsimp only [rhs]; ring
    have hrhs_le : rhs t ≤ 0 := by
      dsimp only [rhs]
      have hnonneg : 0 ≤ contL2Inner3D xL xR yL yR zL zR
          (fun x y z ↦ ![ux x y z t, uy x y z t, uz x y z t] ⬝ᵥ flux x y z t) (fun _ _ _ ↦ 1) := by
        rw [contL2Inner3D_def]
        exact intervalIntegral.integral_nonneg hx fun x _ ↦
          intervalIntegral.integral_nonneg hy fun y _ ↦
            intervalIntegral.integral_nonneg hz fun z _ ↦ by
              rw [mul_one]
              simpa [star_trivial] using
                (diffTensor3D_posSemidef hPerp hPara (B ![x, y, z])).dotProduct_mulVec_nonneg
                  ![ux x y z t, uy x y z t, uz x y z t]
      linarith
    exact ⟨h_rhs ▸ hleib, hrhs_le⟩
  refine ⟨hderiv_all, fun t ht ↦ ?_⟩
  rw [contL2Norm3D_def, contL2Norm3D_def]; refine Real.sqrt_le_sqrt ?_
  have hic0 : contL2NormSq3D xL xR yL yR zL zR (fun x y z ↦ u x y z 0) =
      contL2NormSq3D xL xR yL yR zL zR f := by
    simp only [contL2NormSq3D_def, contL2Inner3D_def]
    exact intervalIntegral.integral_congr fun x hx_m ↦ intervalIntegral.integral_congr
      fun y hy_m ↦ intervalIntegral.integral_congr fun z hz_m ↦ by
        rw [hic x (uIcc_of_le hx ▸ hx_m) y (uIcc_of_le hy ▸ hy_m) z (uIcc_of_le hz ▸ hz_m)]
  rw [← hic0]
  exact (antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (continuousOn_contL2NormSq3D hx hy hz
    (hcont_u.mono (Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl
      (Set.prod_mono Subset.rfl fun _ hs ↦ hs.1)))))
    (fun s hs ↦ ((hderiv_all s
      (interior_Icc (a := 0) (b := t) ▸ hs).1).1.differentiableAt).differentiableWithinAt)
    (fun s hs ↦ by
      have hs' := interior_Icc (a := 0) (b := t) ▸ hs
      rw [(hderiv_all s hs'.1).1.deriv]; exact (hderiv_all s hs'.1).2))
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

/-- Non-vacuity witness for `theo_well_posedness`: 3D eigenmode
$u(x, y, z, t) = e^{-25\pi^2 t} \sin(\pi x) \cos(2\pi(y + z))$ on $[0, 1]^3$ with
$\kappa_\perp = 1 < 3 = \kappa_\parallel$, spatially varying periodic
$\mathbf{B}(x, y, z) = (0, 2 + \sin(2\pi x), 2 + \sin(2\pi x))^T$, off-diagonal $\mathbf{K}$,
$f \neq 0$, and strict 3D $L^2(\Omega)$ decay. -/
theorem exists_wellPosedness_solution :
    ∃ (xL xR yL yR zL zR κPerp κPara : ℝ) (B : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (u ut ux uy uz flux0_x flux1_y flux2_z : ℝ → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ),
      xL < xR ∧ yL < yR ∧ zL < zR ∧ 0 < κPerp ∧ κPerp < κPara ∧ f ≠ 0 ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ B ![p.1, p.2.1, p.2.2])
        (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, B ![x, y, z] ≠ 0) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ ut p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ ux p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ uy p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ uz p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ flux0_x p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ flux1_y p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ flux2_z p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc zL zR ×ˢ Ici 0) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
        HasDerivAt (fun s ↦ u x y z s) (ut x y z t) t) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
        HasDerivAt (fun s ↦ u s y z t) (ux x y z t) x) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
        HasDerivAt (fun s ↦ u x s z t) (uy x y z t) y) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
        HasDerivAt (fun s ↦ u x y s t) (uz x y z t) z) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
        HasDerivAt (fun s ↦ (diffTensor3D κPerp κPara (B ![s, y, z]) *ᵥ
          ![ux s y z t, uy s y z t, uz s y z t]) 0) (flux0_x x y z t) x) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
        HasDerivAt (fun s ↦ (diffTensor3D κPerp κPara (B ![x, s, z]) *ᵥ
          ![ux x s z t, uy x s z t, uz x s z t]) 1) (flux1_y x y z t) y) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
        HasDerivAt (fun s ↦ (diffTensor3D κPerp κPara (B ![x, y, s]) *ᵥ
          ![ux x y s t, uy x y s t, uz x y s t]) 2) (flux2_z x y z t) z) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0,
        ut x y z t = flux0_x x y z t + flux1_y x y z t + flux2_z x y z t) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, u x y z 0 = f x y z) ∧
      (∀ y ∈ Icc yL yR, ∀ z ∈ Icc zL zR, ∀ t > 0, u xL y z t = 0 ∧ u xR y z t = 0) ∧
      (∀ x ∈ Icc xL xR, ∀ z ∈ Icc zL zR, ∀ t > 0,
        u x yL z t = u x yR z t ∧ ux x yL z t = ux x yR z t ∧
        uy x yL z t = uy x yR z t ∧ uz x yL z t = uz x yR z t ∧ B ![x, yL, z] = B ![x, yR, z]) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0,
        u x y zL t = u x y zR t ∧ ux x y zL t = ux x y zR t ∧
        uy x y zL t = uy x y zR t ∧ uz x y zL t = uz x y zR t ∧ B ![x, y, zL] = B ![x, y, zR]) ∧
      (∀ t > 0, contL2Norm3D xL xR yL yR zL zR (fun x y z ↦ u x y z t) <
        contL2Norm3D xL xR yL yR zL zR f) := by
  let lam : ℝ := 25 * Real.pi ^ 2
  let B : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun p ↦ ![0, 2 + Real.sin (2 * Real.pi * p 0), 2 + Real.sin (2 * Real.pi * p 0)]
  let u (x y z t : ℝ) : ℝ :=
    Real.exp (-lam * t) * Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * (y + z))
  let ut (x y z t : ℝ) : ℝ := -lam * u x y z t
  let ux (x y z t : ℝ) : ℝ :=
    Real.pi * Real.exp (-lam * t) * Real.cos (Real.pi * x) * Real.cos (2 * Real.pi * (y + z))
  let uy (x y z t : ℝ) : ℝ :=
    -(2 * Real.pi) * Real.exp (-lam * t) * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * (y + z))
  let uz (x y z t : ℝ) : ℝ := uy x y z t
  let flux0_x (x y z t : ℝ) : ℝ := -(Real.pi ^ 2) * u x y z t
  let flux1_y (x y z t : ℝ) : ℝ := -(12 * Real.pi ^ 2) * u x y z t
  let flux2_z (x y z t : ℝ) : ℝ := -(12 * Real.pi ^ 2) * u x y z t
  let f (x y z : ℝ) : ℝ := Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * (y + z))
  have hc_pos : ∀ s : ℝ, 0 < 2 + Real.sin (2 * Real.pi * s) := fun s ↦ by
    linarith [Real.neg_one_le_sin (2 * Real.pi * s)]
  have hB_ne : ∀ x y z : ℝ, B ![x, y, z] ≠ 0 := fun x y z h0 ↦
    ne_of_gt (hc_pos x) (by simpa [B] using congrFun h0 1)
  have hB_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ B ![p.1, p.2.1, p.2.2])
      (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1) := by
    have hcB : Continuous (fun p : ℝ × ℝ × ℝ ↦ 2 + Real.sin (2 * Real.pi * p.1)) :=
      continuous_const.add
        (Real.continuous_sin.comp (continuous_const.mul continuous_fst))
    exact continuousOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact continuousOn_const
      · exact hcB.continuousOn
      · exact hcB.continuousOn
  have htexp : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ Real.exp (-lam * p.2.2.2)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hyz_c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1 + p.2.2.1) :=
    (continuous_fst.comp continuous_snd).add
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hu_c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    (htexp.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst))).mul
      (Real.continuous_cos.comp (continuous_const.mul hyz_c))
  have hux_c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ ux p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    ((continuous_const.mul htexp).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).mul
      (Real.continuous_cos.comp (continuous_const.mul hyz_c))
  have huy_c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ uy p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    ((continuous_const.mul htexp).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_fst))).mul
      (Real.continuous_sin.comp (continuous_const.mul hyz_c))
  have hflux_eval : ∀ x y z t : ℝ,
      (diffTensor3D 1 3 (B ![x, y, z]) *ᵥ ![ux x y z t, uy x y z t, uz x y z t]) 0 = ux x y z t ∧
      (diffTensor3D 1 3 (B ![x, y, z]) *ᵥ ![ux x y z t, uy x y z t, uz x y z t]) 1 =
        2 * uy x y z t + uz x y z t ∧
      (diffTensor3D 1 3 (B ![x, y, z]) *ᵥ ![ux x y z t, uy x y z t, uz x y z t]) 2 =
        uy x y z t + 2 * uz x y z t := fun x y z t ↦ by
    have hc0 : 2 + Real.sin (2 * Real.pi * x) ≠ 0 := ne_of_gt (hc_pos x)
    rw [diffTensor3D_mulVec_eq_splitting 1 3 (hB_ne x y z)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradPerp_apply, gradParallel_apply,
      dotProduct, Fin.sum_univ_three, B, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hc0]; ring
  have hf_half : f (1 / 2) 0 0 = 1 := by
    simp only [f, add_zero, mul_zero, Real.cos_zero, mul_one]
    rw [show (Real.pi * (1 / 2) : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hf_ne : f ≠ 0 := fun hz ↦
    one_ne_zero (hf_half ▸ congrFun (congrFun (congrFun hz (1 / 2)) 0) 0)
  have hf_pos : 0 < contL2NormSq3D 0 1 0 1 0 1 f := by
    rw [contL2NormSq3D_def, contL2Inner3D_def]
    have hc_f0 : Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
        (Real.continuous_cos.comp (continuous_const.mul
          ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd))))
    have hcz_u : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z in (0 : ℝ)..1, f p.1 p.2 z * f p.1 p.2 z)
        (Icc 0 1 ×ˢ Set.uIcc (0 : ℝ) 1) :=
      continuousOn_intervalIntegral_of_compact (isCompact_Icc.prod isCompact_uIcc)
        ((hc_f0.mul hc_f0).comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).continuousOn
    have hcx : ContinuousOn
        (fun x : ℝ ↦ ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f x y z * f x y z) (Icc 0 1) :=
      continuousOn_intervalIntegral_of_compact isCompact_Icc hcz_u
    have hcz_half : ContinuousOn (fun y : ℝ ↦ ∫ z in (0 : ℝ)..1, f (1 / 2) y z * f (1 / 2) y z)
        (Icc 0 1) :=
      continuousOn_intervalIntegral_of_compact isCompact_Icc
        ((hc_f0.mul hc_f0).comp
          ((continuous_const : Continuous fun _ : ℝ × ℝ ↦ (1 / 2 : ℝ)).prodMk
            continuous_id)).continuousOn
    have hf00 : ContinuousOn (fun z : ℝ ↦ f (1 / 2) 0 z * f (1 / 2) 0 z) (Icc 0 1) :=
      ((hc_f0.mul hc_f0).comp
        ((continuous_const : Continuous fun _ : ℝ ↦ (1 / 2 : ℝ)).prodMk
          ((continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).prodMk
            continuous_id))).continuousOn
    refine intervalIntegral.integral_pos zero_lt_one hcx
      (fun _ _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_self_nonneg _)
      ⟨1 / 2, by norm_num, intervalIntegral.integral_pos zero_lt_one hcz_half
        (fun _ _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_self_nonneg _)
        ⟨0, ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_pos zero_lt_one hf00
          (fun _ _ ↦ mul_self_nonneg _)
          ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hf_half]; norm_num⟩⟩⟩
  refine ⟨0, 1, 0, 1, 0, 1, 1, 3, B, u, ut, ux, uy, uz, flux0_x, flux1_y, flux2_z, f,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, hf_ne,
    hB_cont, fun x _ y _ z _ ↦ hB_ne x y z,
    hu_c.continuousOn, (continuous_const.mul hu_c).continuousOn,
    hux_c.continuousOn, huy_c.continuousOn, huy_c.continuousOn,
    (continuous_const.mul hu_c).continuousOn, (continuous_const.mul hu_c).continuousOn,
    (continuous_const.mul hu_c).continuousOn,
    fun x _ y _ z _ t _ ↦ ((((hasDerivAt_id' t).const_mul (-lam)).exp.mul_const _).mul_const
      _).congr_deriv (by dsimp [ut, u]; ring),
    fun x _ y _ z _ t _ ↦ ((((hasDerivAt_id' x).const_mul Real.pi).sin.const_mul
      _).mul_const _).congr_deriv (by dsimp [ux]; ring),
    fun x _ y _ z _ t _ ↦ ((((hasDerivAt_id' y).add_const z).const_mul (2 * Real.pi)).cos.const_mul
      _).congr_deriv (by dsimp [uy]; ring),
    fun x _ y _ z _ t _ ↦ ((((hasDerivAt_id' z).const_add y).const_mul (2 * Real.pi)).cos.const_mul
      _).congr_deriv (by dsimp [uz, uy]; ring),
    fun x _ y _ z _ t _ ↦ ?_, fun x _ y _ z _ t _ ↦ ?_, fun x _ y _ z _ t _ ↦ ?_,
    fun _ _ _ _ _ _ _ _ ↦ by dsimp [ut, flux0_x, flux1_y, flux2_z, lam]; ring,
    fun _ _ _ _ _ _ ↦ by simp [u, f],
    fun _ _ _ _ _ _ ↦ by simp [u],
    fun x _ z _ t _ ↦ by
      have harg : 2 * Real.pi * (1 + z) = 2 * Real.pi * (0 + z) + 2 * Real.pi := by ring
      refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;>
        (dsimp [u, ux, uy, uz]; simp only [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]),
    fun x _ y _ t _ ↦ by
      have harg : 2 * Real.pi * (y + 1) = 2 * Real.pi * (y + 0) + 2 * Real.pi := by ring
      refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;>
        (dsimp [u, ux, uy, uz]; simp only [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]),
    fun t ht ↦ ?_⟩
  · convert (((hasDerivAt_id' x).const_mul Real.pi).cos.const_mul
      (Real.pi * Real.exp (-lam * t))).mul_const (Real.cos (2 * Real.pi * (y + z))) using 1
    · ext s; exact (hflux_eval s y z t).1
    · dsimp [flux0_x, u]; ring
  · convert ((((hasDerivAt_id' y).add_const z).const_mul (2 * Real.pi)).sin.const_mul
      (-(6 * Real.pi) * Real.exp (-lam * t) * Real.sin (Real.pi * x))) using 1
    · ext s; rw [(hflux_eval x s z t).2.1]; dsimp [uz, uy]; ring
    · dsimp [flux1_y, u]; ring
  · convert ((((hasDerivAt_id' z).const_add y).const_mul (2 * Real.pi)).sin.const_mul
      (-(6 * Real.pi) * Real.exp (-lam * t) * Real.sin (Real.pi * x))) using 1
    · ext s; rw [(hflux_eval x y s t).2.2]; dsimp [uz, uy]; ring
    · dsimp [flux2_z, u]; ring
  · have hsq : contL2NormSq3D 0 1 0 1 0 1 (fun x y z ↦ u x y z t) =
        (Real.exp (-lam * t)) ^ 2 * contL2NormSq3D 0 1 0 1 0 1 f := by
      simp only [contL2NormSq3D_def, contL2Inner3D_def]
      simp_rw [show ∀ x y z, u x y z t * u x y z t = (Real.exp (-lam * t)) ^ 2 * (f x y z * f x y z)
        from fun _ _ _ ↦ by dsimp only [u, f]; ring, intervalIntegral.integral_const_mul]
    rw [contL2Norm3D_def, contL2Norm3D_def, hsq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Real.exp_nonneg _)]
    nlinarith [Real.sqrt_pos.mpr hf_pos, Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (show 0 < lam by dsimp [lam]; positivity)) ht)]

end WellPosedness3D

end Papers.arxiv_2306_00423
