module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Al-Zafar Khan, Mervlyn Moodley,
   Francesco Petruccione, "Soliton Solutions and Conservation Laws for a Self-interacting Scalar
   Field in \(\phi^{4}\) Theory", arXiv:2305.09338 (v1), https://arxiv.org/abs/2305.09338v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Shared Minkowski Spacetime, Partial Derivatives, and $\Phi^{4}$ PDE/ODE Definitions

Canonical Minkowski spacetime carrier `ℝ × EuclideanSpace ℝ (Fin d)` equipped with the
`(+,-,...,-)` Minkowski inner product `-TauCeti.lorentzForm`, directional derivative API
`partialDir` with Schwarz symmetry of mixed second derivatives for `ContDiff ℝ 2` fields,
coordinate partial derivatives `dt` and `dspace`, the $(1+d)$-dimensional $\Phi^{4}$ wave
equation, the $(1+1)$-dimensional real and complex $\Phi^{4}$ PDEs, and the traveling-wave ODE.

## Main declarations

* `Papers.arxiv_2305_09338.MinkowskiSpace`, `Papers.arxiv_2305_09338.minkowskiInner`:
  $(1+d)$-dimensional Minkowski spacetime and signature `(+,-,...,-)` inner product.
* `Papers.arxiv_2305_09338.partialDir`: directional derivative via `fderiv ℝ`, with algebraic,
  coordinate-multiplier, chain, and Schwarz symmetry rules.
* `Papers.arxiv_2305_09338.dt`, `Papers.arxiv_2305_09338.dspace`,
  `Papers.arxiv_2305_09338.dalembert`: coordinate derivatives and d'Alembertian.
* `Papers.arxiv_2305_09338.phi4Residual`, `Papers.arxiv_2305_09338.IsPhi4Sol`,
  `Papers.arxiv_2305_09338.phi4Residual1DR`, `Papers.arxiv_2305_09338.phi4Residual1DC`,
  `Papers.arxiv_2305_09338.phi4ODEResidual`, `Papers.arxiv_2305_09338.phi4ODEResidualC`.

## Source correspondence

Read against `arXiv:2305.09338v1`: `\label{EOM}`, `\label{23}`.

## Formalization Notes

None in the shared definitions; statement discrepancies in individual equations and tables are
formalized in the corresponding section modules.
-/

public section

namespace Papers.arxiv_2305_09338

open Real
open scoped RealInnerProductSpace Topology

/-! ### Minkowski Spacetime Carrier -/

/-- $(1+d)$-dimensional Minkowski spacetime with time coordinate first and Euclidean spatial
coordinates second. -/
abbrev MinkowskiSpace (d : ℕ) : Type :=
  ℝ × EuclideanSpace ℝ (Fin d)

/-- Minkowski inner product of signature `(+,-,...,-)` on `MinkowskiSpace d`, defined as the
negation of `TauCeti.lorentzForm`. -/
noncomputable def minkowskiInner {d : ℕ} (p q : MinkowskiSpace d) : ℝ :=
  -TauCeti.lorentzForm p q

theorem minkowskiInner_def {d : ℕ} (p q : MinkowskiSpace d) :
    minkowskiInner p q = -TauCeti.lorentzForm p q := by
  rfl

@[simp]
theorem minkowskiInner_apply {d : ℕ} (p q : MinkowskiSpace d) :
    minkowskiInner p q = p.1 * q.1 - inner ℝ p.2 q.2 := by
  rw [minkowskiInner_def, TauCeti.lorentzForm_apply]
  ring

theorem minkowskiInner_comm {d : ℕ} (p q : MinkowskiSpace d) :
    minkowskiInner p q = minkowskiInner q p := by
  rw [minkowskiInner_def, minkowskiInner_def, TauCeti.lorentzForm_comm]

theorem minkowskiInner_self {d : ℕ} (p : MinkowskiSpace d) :
    minkowskiInner p p = p.1 ^ 2 - ‖p.2‖ ^ 2 := by
  rw [minkowskiInner_apply, real_inner_self_eq_norm_sq]
  ring

theorem minkowskiInner_neg_left {d : ℕ} (p q : MinkowskiSpace d) :
    minkowskiInner (-p) q = -minkowskiInner p q := by
  rw [minkowskiInner_apply, minkowskiInner_apply]
  change (-p.1) * q.1 - inner ℝ (-p.2) q.2 = -(p.1 * q.1 - inner ℝ p.2 q.2)
  rw [inner_neg_left]
  ring

theorem minkowskiInner_neg_right {d : ℕ} (p q : MinkowskiSpace d) :
    minkowskiInner p (-q) = -minkowskiInner p q := by
  rw [minkowskiInner_apply, minkowskiInner_apply]
  change p.1 * (-q.1) - inner ℝ p.2 (-q.2) = -(p.1 * q.1 - inner ℝ p.2 q.2)
  rw [inner_neg_right]
  ring

theorem minkowskiInner_neg_neg {d : ℕ} (p q : MinkowskiSpace d) :
    minkowskiInner (-p) (-q) = minkowskiInner p q := by
  rw [minkowskiInner_neg_left, minkowskiInner_neg_right, neg_neg]

/-! ### Directional Derivatives and Schwarz Symmetry -/

/-- Directional derivative of a map `φ : E → F` along `v : E` at `p : E`, given by
`fderiv ℝ φ p v`. -/
noncomputable def partialDir {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → F) (v : E) (p : E) : F :=
  fderiv ℝ φ p v

theorem partialDir_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → F) (v : E) (p : E) :
    partialDir φ v p = fderiv ℝ φ p v := by
  rfl

@[simp]
theorem partialDir_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (v p : E) :
    partialDir (fun _ ↦ c) v p = 0 := by
  simp [partialDir_def]

@[simp]
theorem partialDir_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (v p : E) :
    partialDir L v p = L v := by
  simp [partialDir_def, ContinuousLinearMap.fderiv]

theorem partialDir_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ ψ : E → F} {v p : E}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) :
    partialDir (fun q ↦ φ q + ψ q) v p = partialDir φ v p + partialDir ψ v p := by
  simp [partialDir_def, fderiv_fun_add hφ hψ]

theorem partialDir_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ ψ : E → F} {v p : E}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) :
    partialDir (fun q ↦ φ q - ψ q) v p = partialDir φ v p - partialDir ψ v p := by
  simp [partialDir_def, fderiv_fun_sub hφ hψ]

theorem partialDir_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → F) (v p : E) :
    partialDir (fun q ↦ -φ q) v p = -partialDir φ v p := by
  simp [partialDir_def, fderiv_fun_neg]

theorem partialDir_const_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ) (φ : E → F) (v p : E)
    (hφ : DifferentiableAt ℝ φ p) :
    partialDir (fun q ↦ a • φ q) v p = a • partialDir φ v p := by
  rw [partialDir_def]
  change (fderiv ℝ (a • φ) p) v = a • partialDir φ v p
  rw [(hφ.hasFDerivAt.const_smul a).fderiv]
  simp [partialDir_def]

theorem partialDir_const_mul {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] (a : 𝕜) (φ : E → 𝕜) (v p : E)
    (hφ : DifferentiableAt ℝ φ p) :
    partialDir (fun q ↦ a * φ q) v p = a * partialDir φ v p := by
  rw [partialDir_def]
  change (fderiv ℝ (fun q ↦ a * φ q) p) v = a * partialDir φ v p
  have hd : HasFDerivAt (fun q ↦ a * φ q) (a • fderiv ℝ φ p) p :=
    hφ.hasFDerivAt.const_mul a
  rw [hd.fderiv]
  simp [partialDir_def]

theorem partialDir_mul {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {φ ψ : E → 𝕜} {v p : E}
    (hφ : DifferentiableAt ℝ φ p) (hψ : DifferentiableAt ℝ ψ p) :
    partialDir (fun q ↦ φ q * ψ q) v p =
      partialDir φ v p * ψ p + φ p * partialDir ψ v p := by
  rw [partialDir_def]
  change (fderiv ℝ (φ * ψ) p) v = partialDir φ v p * ψ p + φ p * partialDir ψ v p
  rw [(hφ.hasFDerivAt.mul hψ.hasFDerivAt).fderiv]
  simp [partialDir_def]
  ring

theorem partialDir_pow {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {φ : E → 𝕜} {v p : E} (n : ℕ)
    (hφ : DifferentiableAt ℝ φ p) :
    partialDir (fun q ↦ φ q ^ n) v p = (n : 𝕜) * φ p ^ (n - 1) * partialDir φ v p := by
  rw [partialDir_def]
  change (fderiv ℝ (fun q ↦ φ q ^ n) p) v = _
  rw [(hφ.hasFDerivAt.pow n).fderiv]
  simp [partialDir_def]

theorem partialDir_clm_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {φ : E → ℝ} {v p : E} (hφ : DifferentiableAt ℝ φ p) :
    partialDir (fun q ↦ L q * φ q) v p = L v * φ p + L p * partialDir φ v p := by
  rw [partialDir_mul L.differentiableAt hφ, partialDir_clm]

theorem partialDir_comp_scalar {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {g : 𝕜 → 𝕜} {φ : E → 𝕜} {v p : E}
    (hg : DifferentiableAt 𝕜 g (φ p)) (hφ : DifferentiableAt ℝ φ p) :
    partialDir (fun q ↦ g (φ q)) v p = deriv g (φ p) * partialDir φ v p := by
  have hgdR : HasFDerivAt (𝕜 := ℝ) g
      ((ContinuousLinearMap.toSpanSingleton 𝕜 (deriv g (φ p))).restrictScalars ℝ) (φ p) :=
    hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hc := hgdR.comp p hφ.hasFDerivAt
  change partialDir (g ∘ φ) v p = _
  rw [partialDir_def, hc.fderiv, ContinuousLinearMap.comp_apply]
  simp [partialDir_def, smul_eq_mul, mul_comm]

theorem partialDir_comp_clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (L : E →L[ℝ] F) {v p : E} (hf : DifferentiableAt ℝ f (L p)) :
    partialDir (fun q ↦ f (L q)) v p = partialDir f (L v) (L p) := by
  have hc : HasFDerivAt (fun q ↦ f (L q)) ((fderiv ℝ f (L p)).comp L) p :=
    hf.hasFDerivAt.comp p L.hasFDerivAt
  rw [partialDir_def, hc.fderiv, ContinuousLinearMap.comp_apply, partialDir_def]

theorem partialDir_comp_linear_real {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : ℝ → F} (L : E →L[ℝ] ℝ) {v p : E}
    (hU : DifferentiableAt ℝ U (L p)) :
    partialDir (fun q ↦ U (L q)) v p = L v • deriv U (L p) := by
  have hc : HasFDerivAt (fun q ↦ U (L q)) ((fderiv ℝ U (L p)).comp L) p :=
    hU.hasFDerivAt.comp p L.hasFDerivAt
  rw [partialDir_def, hc.fderiv, ContinuousLinearMap.comp_apply, hU.hasDerivAt.hasFDerivAt.fderiv]
  simp

theorem differentiableAt_partialDir {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {v p : E}
    (hφ : ContDiffAt ℝ 2 φ p) :
    DifferentiableAt ℝ (partialDir φ v) p := by
  have hf : ContDiffAt ℝ 1 (fderiv ℝ φ) p := hφ.fderiv_right (m := 1) (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) p := hf.differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ F v).differentiableAt.comp p hd

theorem differentiable_partialDir {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} (v : E)
    (hφ : ContDiff ℝ 2 φ) :
    Differentiable ℝ (partialDir φ v) :=
  fun p ↦ differentiableAt_partialDir (hφ.contDiffAt (x := p))

theorem partialDir_comm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} {v w p : E}
    (hφ : ContDiffAt ℝ 2 φ p) :
    partialDir (partialDir φ v) w p = partialDir (partialDir φ w) v p := by
  have hf : ContDiffAt ℝ 1 (fderiv ℝ φ) p := hφ.fderiv_right (m := 1) (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) p := hf.differentiableAt (by norm_num)
  have h1 : HasFDerivAt (partialDir φ v)
      ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ φ) p)) p :=
    (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp p hd.hasFDerivAt
  have h2 : HasFDerivAt (partialDir φ w)
      ((ContinuousLinearMap.apply ℝ F w).comp (fderiv ℝ (fderiv ℝ φ) p)) p :=
    (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp p hd.hasFDerivAt
  rw [partialDir_def, h1.fderiv, partialDir_def, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hφ.isSymmSndFDerivAt (by norm_num) w v

/-! ### Spacetime Coordinate Derivatives and $\Phi^4$ Equations -/

/-- Unit timelike basis vector `(1, 0)` in `MinkowskiSpace d`. -/
def timeDir (d : ℕ) : MinkowskiSpace d :=
  (1, 0)

/-- Unit `i`-th spacelike basis vector `(0, e_i)` in `MinkowskiSpace d`. -/
noncomputable def spaceDir {d : ℕ} (i : Fin d) : MinkowskiSpace d :=
  (0, EuclideanSpace.single i 1)

/-- Time coordinate projection `p ↦ p.1` as a continuous linear functional. -/
noncomputable def timeCoordCLM (d : ℕ) : MinkowskiSpace d →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))

/-- Spatial `i`-th coordinate projection `p ↦ p.2 i` as a continuous linear functional. -/
noncomputable def spaceCoordCLM {d : ℕ} (i : Fin d) : MinkowskiSpace d →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))

@[simp]
theorem timeCoordCLM_apply {d : ℕ} (p : MinkowskiSpace d) :
    timeCoordCLM d p = p.1 := by
  rfl

@[simp]
theorem spaceCoordCLM_apply {d : ℕ} (i : Fin d) (p : MinkowskiSpace d) :
    spaceCoordCLM i p = p.2 i := by
  simp [spaceCoordCLM, EuclideanSpace.inner_single_left]

theorem timeCoordCLM_timeDir (d : ℕ) :
    timeCoordCLM d (timeDir d) = 1 := by
  rfl

theorem timeCoordCLM_spaceDir {d : ℕ} (i : Fin d) :
    timeCoordCLM d (spaceDir i) = 0 := by
  rfl

theorem spaceCoordCLM_timeDir {d : ℕ} (i : Fin d) :
    spaceCoordCLM i (timeDir d) = 0 := by
  simp [timeDir]

theorem spaceCoordCLM_spaceDir {d : ℕ} (i j : Fin d) :
    spaceCoordCLM i (spaceDir j) = if i = j then 1 else 0 := by
  rw [spaceCoordCLM_apply]
  change (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i = if i = j then 1 else 0
  simp [PiLp.single_apply]

/-- Time partial derivative $\partial_t \varphi$ on `MinkowskiSpace d`. -/
noncomputable def dt {d : ℕ} (φ : MinkowskiSpace d → ℝ) : MinkowskiSpace d → ℝ :=
  partialDir φ (timeDir d)

/-- Spatial partial derivative $\partial_{x_i} \varphi$ on `MinkowskiSpace d`. -/
noncomputable def dspace {d : ℕ} (φ : MinkowskiSpace d → ℝ) (i : Fin d) :
    MinkowskiSpace d → ℝ :=
  partialDir φ (spaceDir i)

theorem dt_def {d : ℕ} (φ : MinkowskiSpace d → ℝ) :
    dt φ = partialDir φ (timeDir d) := by
  rfl

theorem dspace_def {d : ℕ} (φ : MinkowskiSpace d → ℝ) (i : Fin d) :
    dspace φ i = partialDir φ (spaceDir i) := by
  rfl

@[simp]
theorem dt_apply {d : ℕ} (φ : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) :
    dt φ p = partialDir φ (timeDir d) p := by
  rfl

@[simp]
theorem dspace_apply {d : ℕ} (φ : MinkowskiSpace d → ℝ) (i : Fin d) (p : MinkowskiSpace d) :
    dspace φ i p = partialDir φ (spaceDir i) p := by
  rfl

theorem differentiableAt_dt {d : ℕ} {φ : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hφ : ContDiffAt ℝ 2 φ p) :
    DifferentiableAt ℝ (dt φ) p :=
  differentiableAt_partialDir hφ

theorem differentiableAt_dspace {d : ℕ} {φ : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hφ : ContDiffAt ℝ 2 φ p) :
    DifferentiableAt ℝ (dspace φ i) p :=
  differentiableAt_partialDir hφ

theorem dspace_dt_comm {d : ℕ} {φ : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hφ : ContDiffAt ℝ 2 φ p) :
    dspace (dt φ) i p = dt (dspace φ i) p :=
  partialDir_comm hφ

theorem dspace_dspace_comm {d : ℕ} {φ : MinkowskiSpace d → ℝ} {i j : Fin d}
    {p : MinkowskiSpace d} (hφ : ContDiffAt ℝ 2 φ p) :
    dspace (dspace φ i) j p = dspace (dspace φ j) i p :=
  partialDir_comm hφ

/-- d'Alembertian $\partial_\mu \partial^\mu \varphi = \varphi_{tt} - \Delta_x \varphi$
on `MinkowskiSpace d`. -/
noncomputable def dalembert (d : ℕ) (φ : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) : ℝ :=
  dt (dt φ) p - ∑ i : Fin d, dspace (dspace φ i) i p

theorem dalembert_def (d : ℕ) (φ : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) :
    dalembert d φ p = dt (dt φ) p - ∑ i : Fin d, dspace (dspace φ i) i p := by
  rfl

theorem dalembert_one (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    dalembert 1 φ p = dt (dt φ) p - dspace (dspace φ 0) 0 p := by
  simp [dalembert_def]

theorem dalembert_two (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    dalembert 2 φ p =
      dt (dt φ) p - dspace (dspace φ 0) 0 p - dspace (dspace φ 1) 1 p := by
  simp [dalembert_def, Fin.sum_univ_two]
  ring

theorem dalembert_three (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    dalembert 3 φ p =
      dt (dt φ) p - dspace (dspace φ 0) 0 p - dspace (dspace φ 1) 1 p -
        dspace (dspace φ 2) 2 p := by
  simp [dalembert_def, Fin.sum_univ_three]
  ring

/-- Residual $\partial_\mu \partial^\mu \varphi + m^2 \varphi + c \varphi^3$ of the
$(1+d)$-dimensional real $\Phi^4$ equation. -/
noncomputable def phi4Residual (d : ℕ) (m c : ℝ) (φ : MinkowskiSpace d → ℝ)
    (p : MinkowskiSpace d) : ℝ :=
  dalembert d φ p + m ^ 2 * φ p + c * φ p ^ 3

theorem phi4Residual_def (d : ℕ) (m c : ℝ) (φ : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) :
    phi4Residual d m c φ p = dalembert d φ p + m ^ 2 * φ p + c * φ p ^ 3 := by
  rfl

/-- Pointwise solution predicate for the $(1+d)$-dimensional real $\Phi^4$ equation at `p`. -/
def IsPhi4Sol (d : ℕ) (m c : ℝ) (φ : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) : Prop :=
  phi4Residual d m c φ p = 0

@[simp]
theorem isPhi4Sol_iff (d : ℕ) (m c : ℝ) (φ : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) :
    IsPhi4Sol d m c φ p ↔ phi4Residual d m c φ p = 0 := by
  rfl

/-- Residual $\phi_{tt} - \phi_{xx} + m^2 \phi + c \phi^3$ for a real $(1+1)$-dimensional
field `φ : ℝ × ℝ → ℝ` with coordinates `(x, t)`. -/
noncomputable def phi4Residual1DR (m c : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialDir (partialDir φ (0, 1)) (0, 1) p -
    partialDir (partialDir φ (1, 0)) (1, 0) p + m ^ 2 * φ p + c * φ p ^ 3

theorem phi4Residual1DR_def (m c : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    phi4Residual1DR m c φ p =
      partialDir (partialDir φ (0, 1)) (0, 1) p -
        partialDir (partialDir φ (1, 0)) (1, 0) p + m ^ 2 * φ p + c * φ p ^ 3 := by
  rfl

/-- Residual $\phi_{tt} - \phi_{xx} + m^2 \phi + c \phi^3$ for a complex-valued
$(1+1)$-dimensional field `φ : ℝ × ℝ → ℂ` with coordinates `(x, t)`. -/
noncomputable def phi4Residual1DC (m c : ℂ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialDir (partialDir φ (0, 1)) (0, 1) p -
    partialDir (partialDir φ (1, 0)) (1, 0) p + m ^ 2 * φ p + c * φ p ^ 3

theorem phi4Residual1DC_def (m c : ℂ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    phi4Residual1DC m c φ p =
      partialDir (partialDir φ (0, 1)) (0, 1) p -
        partialDir (partialDir φ (1, 0)) (1, 0) p + m ^ 2 * φ p + c * φ p ^ 3 := by
  rfl

private noncomputable def minkowski1LinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] MinkowskiSpace 1 where
  toFun p := (p.2, EuclideanSpace.single 0 p.1)
  invFun q := (q.2 0, q.1)
  map_add' p₁ p₂ := by
    ext i
    · rfl
    · fin_cases i; simp
  map_smul' a p := by
    ext i
    · rfl
    · fin_cases i; simp
  left_inv p := by
    ext <;> simp
  right_inv q := by
    ext i
    · rfl
    · fin_cases i; simp

/-- Canonical continuous linear equivalence `(x, t) ↦ (t, x e_0)` between `(x, t)`
coordinates on `ℝ × ℝ` and `MinkowskiSpace 1`. -/
noncomputable def minkowski1Equiv : (ℝ × ℝ) ≃L[ℝ] MinkowskiSpace 1 :=
  minkowski1LinearEquiv.toContinuousLinearEquiv

@[simp]
theorem minkowski1Equiv_apply (x t : ℝ) :
    minkowski1Equiv (x, t) = (t, EuclideanSpace.single 0 x) := by
  rfl

@[simp]
theorem minkowski1Equiv_symm_apply (q : MinkowskiSpace 1) :
    minkowski1Equiv.symm q = (q.2 0, q.1) := by
  rfl

theorem phi4Residual_one_comp_minkowski1Equiv {m c : ℝ} {φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hφ : ContDiffAt ℝ 2 φ p) :
    phi4Residual 1 m c (fun q ↦ φ (minkowski1Equiv.symm q)) (minkowski1Equiv p) =
      phi4Residual1DR m c φ p := by
  have hev : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 2 φ y := hφ.eventually (by simp)
  have hmem : ∀ᶠ q in 𝓝 (minkowski1Equiv p),
      ContDiffAt ℝ 2 φ (minkowski1Equiv.symm q) := by
    have hcont : ContinuousAt minkowski1Equiv.symm (minkowski1Equiv p) :=
      minkowski1Equiv.symm.continuous.continuousAt
    simpa using hcont.eventually hev
  have heq_dt :
      dt (fun q ↦ φ (minkowski1Equiv.symm q)) =ᶠ[𝓝 (minkowski1Equiv p)]
        fun q ↦ partialDir φ (0, 1) (minkowski1Equiv.symm q) := by
    filter_upwards [hmem] with q hq
    have hqd : DifferentiableAt ℝ φ (minkowski1Equiv.symm q) := hq.differentiableAt (by norm_num)
    rw [dt_apply]
    have h := partialDir_comp_clm (L := (minkowski1Equiv.symm : MinkowskiSpace 1 →L[ℝ] ℝ × ℝ))
      (v := timeDir 1) (p := q) hqd
    simpa [timeDir] using h
  have heq_dx :
      dspace (fun q ↦ φ (minkowski1Equiv.symm q)) 0 =ᶠ[𝓝 (minkowski1Equiv p)]
        fun q ↦ partialDir φ (1, 0) (minkowski1Equiv.symm q) := by
    filter_upwards [hmem] with q hq
    have hqd : DifferentiableAt ℝ φ (minkowski1Equiv.symm q) := hq.differentiableAt (by norm_num)
    rw [dspace_apply]
    have h := partialDir_comp_clm (L := (minkowski1Equiv.symm : MinkowskiSpace 1 →L[ℝ] ℝ × ℝ))
      (v := spaceDir (0 : Fin 1)) (p := q) hqd
    have hv : minkowski1Equiv.symm (spaceDir (0 : Fin 1)) = (1, 0) := by
      rw [minkowski1Equiv_symm_apply]
      ext <;> simp [spaceDir]
    simpa [hv] using h
  have hdt2 : dt (dt (fun q ↦ φ (minkowski1Equiv.symm q))) (minkowski1Equiv p) =
      partialDir (partialDir φ (0, 1)) (0, 1) p := by
    rw [dt_apply, partialDir_def, heq_dt.fderiv_eq, ← partialDir_def]
    have hd : DifferentiableAt ℝ (partialDir φ (0, 1)) p := differentiableAt_partialDir hφ
    have h := partialDir_comp_clm (L := (minkowski1Equiv.symm : MinkowskiSpace 1 →L[ℝ] ℝ × ℝ))
      (v := timeDir 1) (p := minkowski1Equiv p) (by simpa using hd)
    simpa [timeDir] using h
  have hdx2 : dspace (dspace (fun q ↦ φ (minkowski1Equiv.symm q)) 0) 0 (minkowski1Equiv p) =
      partialDir (partialDir φ (1, 0)) (1, 0) p := by
    rw [dspace_apply, partialDir_def, heq_dx.fderiv_eq, ← partialDir_def]
    have hd : DifferentiableAt ℝ (partialDir φ (1, 0)) p := differentiableAt_partialDir hφ
    have h := partialDir_comp_clm (L := (minkowski1Equiv.symm : MinkowskiSpace 1 →L[ℝ] ℝ × ℝ))
      (v := spaceDir (0 : Fin 1)) (p := minkowski1Equiv p) (by simpa using hd)
    have hv : minkowski1Equiv.symm (spaceDir (0 : Fin 1)) = (1, 0) := by
      rw [minkowski1Equiv_symm_apply]
      ext <;> simp [spaceDir]
    simpa [hv] using h
  rw [phi4Residual_def, dalembert_one, hdt2, hdx2, phi4Residual1DR_def]
  simp

/-- Traveling-wave ODE residual `(w^2 - 1) U''(ξ) + m^2 U(ξ) + c U(ξ)^3` over `ℝ`. -/
noncomputable def phi4ODEResidual (w m c : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (w ^ 2 - 1) * deriv (deriv U) ξ + m ^ 2 * U ξ + c * U ξ ^ 3

theorem phi4ODEResidual_def (w m c : ℝ) (U : ℝ → ℝ) (ξ : ℝ) :
    phi4ODEResidual w m c U ξ =
      (w ^ 2 - 1) * deriv (deriv U) ξ + m ^ 2 * U ξ + c * U ξ ^ 3 := by
  rfl

/-- Traveling-wave ODE residual `(w^2 - 1) U''(ξ) + m^2 U(ξ) + c U(ξ)^3` over `ℂ`. -/
noncomputable def phi4ODEResidualC (w m c : ℂ) (U : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  (w ^ 2 - 1) * deriv (deriv U) ξ + m ^ 2 * U ξ + c * U ξ ^ 3

theorem phi4ODEResidualC_def (w m c : ℂ) (U : ℂ → ℂ) (ξ : ℂ) :
    phi4ODEResidualC w m c U ξ =
      (w ^ 2 - 1) * deriv (deriv U) ξ + m ^ 2 * U ξ + c * U ξ ^ 3 := by
  rfl

/-- Spacetime divergence $\partial_t \Sigma^{[t]} + \sum_{i} \partial_{x_i} \Sigma^{[x_i]}$
on `MinkowskiSpace d`. -/
noncomputable def divSpacetime (d : ℕ) (σt : MinkowskiSpace d → ℝ)
    (σx : Fin d → MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) : ℝ :=
  dt σt p + ∑ i : Fin d, dspace (σx i) i p

theorem divSpacetime_def (d : ℕ) (σt : MinkowskiSpace d → ℝ)
    (σx : Fin d → MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) :
    divSpacetime d σt σx p = dt σt p + ∑ i : Fin d, dspace (σx i) i p := by
  rfl

theorem divSpacetime_one (σt σx : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    divSpacetime 1 σt (fun _ ↦ σx) p = dt σt p + dspace σx 0 p := by
  simp [divSpacetime_def]

theorem divSpacetime_two (σt σx σy : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    divSpacetime 2 σt ![σx, σy] p = dt σt p + dspace σx 0 p + dspace σy 1 p := by
  simp [divSpacetime_def, Fin.sum_univ_two]
  ring

theorem divSpacetime_three (σt σx σy σz : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    divSpacetime 3 σt ![σx, σy, σz] p =
      dt σt p + dspace σx 0 p + dspace σy 1 p + dspace σz 2 p := by
  simp [divSpacetime_def, Fin.sum_univ_three]
  ring

end Papers.arxiv_2305_09338

end
