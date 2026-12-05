module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François-Marie Le Régent and Pierre Rouchon, "Heisenberg formulation of adiabatic elimination for
open quantum systems with two time-scales", arXiv:2303.17308 (v2),
https://arxiv.org/abs/2303.17308. Original paper copyright (c) 2023 François-Marie Le Régent and
Pierre Rouchon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.ODE.HyperbolicLinear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2303_17308.PowerSeries
import Papers.arxiv_2303_17308.SemigroupBounds

/-!
# Singular Perturbations of Finite-Dimensional Linear Time-Invariant Systems

Analytic slow-fast block-diagonalization and invariant-subspace decomposition for perturbed
finite-dimensional real linear time-invariant differential equations
$\frac{\mathrm{d}}{\mathrm{d}t}\xi = (A_0 + \epsilon A_1)\xi$ with
$A_0 = P_0\,\mathrm{diag}(0, \Gamma_0)\,P_0^{-1}$ and Hurwitz-stable fast generator $\Gamma_0$.

## Main declarations

- `Papers.«arxiv-2303.17308».isUnit_of_isHurwitzStable`,
  `Papers.«arxiv-2303.17308».exists_norm_exp_toEuclideanCLM_le_of_isHurwitzStable`,
  `Papers.«arxiv-2303.17308».isHurwitzStable_of_norm_exp_toEuclideanCLM_le`: nonsingularity and
  Euclidean operator-exponential decay characterization of Hurwitz-stable real matrices.
- `Papers.«arxiv-2303.17308».slowCoordEmbed`, `Papers.«arxiv-2303.17308».fastCoordEmbed`,
  `Papers.«arxiv-2303.17308».slowInvariantSubspace`,
  `Papers.«arxiv-2303.17308».fastInvariantSubspace`,
  `Papers.«arxiv-2303.17308».finrank_slowInvariantSubspace`,
  `Papers.«arxiv-2303.17308».finrank_fastInvariantSubspace`,
  `Papers.«arxiv-2303.17308».isCompl_slowInvariantSubspace_fastInvariantSubspace`,
  `Papers.«arxiv-2303.17308».exp_toEuclideanCLM_slowCoordEmbed`,
  `Papers.«arxiv-2303.17308».exp_toEuclideanCLM_fastCoordEmbed`: slow and fast invariant
  subspaces, dimensions, direct-sum decomposition, and propagator intertwining.
- `Papers.«arxiv-2303.17308».linPerturbSlowGen`, `Papers.«arxiv-2303.17308».linPerturbFastGen`,
  `Papers.«arxiv-2303.17308».linPerturbFrame`,
  `Papers.«arxiv-2303.17308».exists_threshold_linPerturb`,
  `Papers.«arxiv-2303.17308».exists_analytic_slow_fast_blockDiag`,
  `Papers.«arxiv-2303.17308».slow_fast_ode_trajectory_evolution`,
  `Papers.«arxiv-2303.17308».exists_analytic_slow_fast_blockDiag_fin_one_witness`: explicit
  real-analytic families $P(\epsilon)$, $\Delta(\epsilon)$, $\Gamma(\epsilon)$ block-diagonalizing
  $A_0 + \epsilon A_1$, uniform Hurwitz decay, ODE propagation, and `Fin 1 ⊕ Fin 1` witness.

## Source correspondence

Cites Section 2.1 (`\label{sec:slowfastdyn}`, lines 152–186) of
`main.tex` (`arXiv:2303.17308v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17308

open scoped Matrix InnerProductSpace

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusTopologicalSpace Matrix.frobeniusCompleteSpace

section HurwitzProperties

private lemma mul_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsUnit P) : P * P⁻¹ = 1 :=
  Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)

private lemma inv_mul_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsUnit P) : P⁻¹ * P = 1 :=
  Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)

/-- Every Hurwitz-stable real matrix on a finite index type is invertible. -/
theorem isUnit_of_isHurwitzStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.IsHurwitzStable) : IsUnit Γ₀ := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  have hdetC : (Γ₀.map (algebraMap ℝ ℂ)).det = 0 := by
    change ((algebraMap ℝ ℂ).mapMatrix Γ₀).det = 0; rw [← RingHom.map_det, hdet, map_zero]
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetC
  simpa using
    (Matrix.isHurwitzStable_iff_forall_eigenvector Γ₀).mp hΓ₀ 0 v hv (by simpa using hmul)

/-- If a real matrix $\Gamma_0$ is Hurwitz stable, its Euclidean linear operator satisfies
$\|\exp(t\Gamma_0)\| \le K_0 \mathrm{e}^{-\alpha_0 t}$ for $t \ge 0$ with $K_0, \alpha_0 > 0$. -/
theorem exists_norm_exp_toEuclideanCLM_le_of_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ₀ : Matrix ι ι ℝ} (hΓ₀ : Γ₀.IsHurwitzStable) :
    ∃ K₀ > 0, ∃ α₀ > 0, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀)‖ ≤ K₀ * Real.exp (-α₀ * t) := by
  obtain ⟨K₀, α₀, hK₀, hα₀, hdec⟩ :=
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff Γ₀).mpr hΓ₀).exists_exp_decay
  exact ⟨K₀, hK₀, α₀, hα₀, hdec⟩

/-- Conversely, if $\|\exp(t\Gamma)\| \le K \mathrm{e}^{-\alpha t}$ for $t \ge 0$ with
$K, \alpha > 0$, then $\Gamma$ is Hurwitz stable. -/
theorem isHurwitzStable_of_norm_exp_toEuclideanCLM_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Matrix ι ι ℝ} {K α : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) Γ)‖ ≤ K * Real.exp (-α * t)) :
    Γ.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) Γ
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (v i).re
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ (v i).im
  have hLu : L u = z.re • u - z.im • w := by
    ext i; simpa [L, u, w, Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct] using
      congrArg Complex.re (congrFun hmv i)
  have hLw : L w = z.im • u + z.re • w := by
    ext i; simpa [L, u, w, Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct,
      add_comm] using congrArg Complex.im (congrFun hmv i)
  let sol (a b : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
    Real.exp (z.re * t) • (Real.cos (z.im * t) • a - Real.sin (z.im * t) • b)
  have hsol_bd (a b : EuclideanSpace ℝ ι) (ha : L a = z.re • a - z.im • b)
      (hb : L b = z.im • a + z.re • b) {t : ℝ} (ht : 0 ≤ t) :
      ‖sol a b t‖ ≤ K * Real.exp (-α * t) * ‖a‖ := by
    have hisol : ODE.IsLinearSol L 0 (sol a b) := ODE.isLinearSol_iff.mpr fun s ↦ by
      have de := (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul z.re)
      have dc := (Real.hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul z.im)
      have ds := (Real.hasDerivAt_sin _).comp s ((hasDerivAt_id s).const_mul z.im)
      refine (de.smul ((dc.smul_const a).sub (ds.smul_const b))).congr_deriv ?_
      dsimp only [sol, Pi.zero_apply]
      rw [add_zero, map_smul, map_sub, map_smul, map_smul, ha, hb]
      ext i; simp only [Function.comp_def, id_eq, Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    have heq := ODE.eq_exp_smul_of_isLinearSol_zero hisol t 0
    have h0 : sol a b 0 = a := by simp [sol]
    rw [sub_zero, h0] at heq; rw [heq]
    exact (ContinuousLinearMap.le_opNorm _ a).trans
      (mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg a))
  have huw_pos : 0 < ‖u‖ + ‖w‖ := by
    by_contra hle; push Not at hle
    have hu0 : u = 0 :=
      norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg w]) (norm_nonneg u))
    have hw0 : w = 0 :=
      norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg u]) (norm_nonneg w))
    exact hv (funext fun i ↦ Complex.ext (congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) hu0)
      (congrArg (fun x : EuclideanSpace ℝ ι ↦ x i) hw0))
  by_contra hge; push Not at hge
  have hpos : 0 < z.re + α := by linarith
  let t : ℝ := (2 * K) / (z.re + α)
  have ht : 0 ≤ t := div_nonneg (by positivity) hpos.le
  have h1 := hsol_bd u w hLu hLw ht
  have h2 := hsol_bd w (-u) (by rw [hLw, smul_neg, sub_neg_eq_add, add_comm])
    (by rw [map_neg, hLu, smul_neg]; abel) ht
  have hcomb (c d : ℝ) (hc : |c| ≤ 1) (hd : |d| ≤ 1) (x : EuclideanSpace ℝ ι)
      (hx : c • sol u w t + d • sol w (-u) t = Real.exp (z.re * t) • x) :
      Real.exp (z.re * t) * ‖x‖ ≤ K * Real.exp (-α * t) * (‖u‖ + ‖w‖) := by
    have hn : Real.exp (z.re * t) * ‖x‖ ≤ |c| * ‖sol u w t‖ + |d| * ‖sol w (-u) t‖ := by
      rw [← Real.norm_of_nonneg (Real.exp_pos _).le, ← norm_smul, ← hx]
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_add_le (c • sol u w t) (d • sol w (-u) t)
    nlinarith [norm_nonneg (sol u w t), norm_nonneg (sol w (-u) t)]
  have hnu := hcomb (Real.cos (z.im * t)) (Real.sin (z.im * t))
    (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) u (by
      ext i; simp only [sol, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul]
      linear_combination Real.exp (z.re * t) * u i * Real.cos_sq_add_sin_sq (z.im * t))
  have hnw := hcomb (-Real.sin (z.im * t)) (Real.cos (z.im * t))
    (by simpa using Real.abs_sin_le_one _) (Real.abs_cos_le_one _) w (by
      ext i; simp only [sol, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul]
      linear_combination Real.exp (z.re * t) * w i * Real.cos_sq_add_sin_sq (z.im * t))
  have hdiv : Real.exp (z.re * t) ≤ 2 * K * Real.exp (-α * t) :=
    le_of_mul_le_mul_right (by linarith : Real.exp (z.re * t) * (‖u‖ + ‖w‖) ≤
      2 * K * Real.exp (-α * t) * (‖u‖ + ‖w‖)) huw_pos
  have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (α * t)).le
  rw [← Real.exp_add, show z.re * t + α * t = (z.re + α) * t by ring, mul_div_cancel₀ _ hpos.ne',
    mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  linarith [Real.add_one_le_exp (2 * K)]

end HurwitzProperties

section InvariantSubspaces

variable {ι_s ι_f : Type*} [Fintype ι_s] [DecidableEq ι_s] [Fintype ι_f] [DecidableEq ι_f]

private def embedSlowZero : EuclideanSpace ℝ ι_s →L[ℝ] EuclideanSpace ℝ (ι_s ⊕ ι_f) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (Sum.elim x.ofLp (0 : ι_f → ℝ))
      map_add' := fun _ _ ↦ by ext (_ | _) <;> simp
      map_smul' := fun _ _ ↦ by ext (_ | _) <;> simp }

private def embedFastZero : EuclideanSpace ℝ ι_f →L[ℝ] EuclideanSpace ℝ (ι_s ⊕ ι_f) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (Sum.elim (0 : ι_s → ℝ) x.ofLp)
      map_add' := fun _ _ ↦ by ext (_ | _) <;> simp
      map_smul' := fun _ _ ↦ by ext (_ | _) <;> simp }

omit [DecidableEq ι_s] [DecidableEq ι_f] in
private lemma norm_embedFastZero (x : EuclideanSpace ℝ ι_f) :
    ‖embedFastZero (ι_s := ι_s) x‖ = ‖x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fintype.sum_sum_type]; simp [embedFastZero]

/-- Slow coordinate embedding $x_s \mapsto P (x_s, 0)$ into
$\mathbb{R}^{\iota_s \oplus \iota_f}$. -/
def slowCoordEmbed (P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) :
    EuclideanSpace ℝ ι_s →L[ℝ] EuclideanSpace ℝ (ι_s ⊕ ι_f) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) P).comp embedSlowZero

@[simp]
theorem slowCoordEmbed_apply (P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (x_s : EuclideanSpace ℝ ι_s) :
    slowCoordEmbed P x_s =
      Matrix.toEuclideanCLM (𝕜 := ℝ) P (WithLp.toLp 2 (Sum.elim x_s.ofLp (0 : ι_f → ℝ))) := by
  rw [slowCoordEmbed]; rfl

/-- Fast coordinate embedding $x_f \mapsto P (0, x_f)$ into
$\mathbb{R}^{\iota_s \oplus \iota_f}$. -/
def fastCoordEmbed (P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) :
    EuclideanSpace ℝ ι_f →L[ℝ] EuclideanSpace ℝ (ι_s ⊕ ι_f) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) P).comp embedFastZero

@[simp]
theorem fastCoordEmbed_apply (P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (x_f : EuclideanSpace ℝ ι_f) :
    fastCoordEmbed P x_f =
      Matrix.toEuclideanCLM (𝕜 := ℝ) P (WithLp.toLp 2 (Sum.elim (0 : ι_s → ℝ) x_f.ofLp)) := by
  rw [fastCoordEmbed]; rfl

/-- Slow linear subspace $\mathrm{range}(x_s \mapsto P(x_s, 0))$ of
$\mathbb{R}^{\iota_s \oplus \iota_f}$. -/
def slowInvariantSubspace (P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (ι_s ⊕ ι_f)) :=
  LinearMap.range (slowCoordEmbed P : EuclideanSpace ℝ ι_s →ₗ[ℝ] EuclideanSpace ℝ (ι_s ⊕ ι_f))

theorem slowInvariantSubspace_def (P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) :
    slowInvariantSubspace P =
      LinearMap.range (slowCoordEmbed P : EuclideanSpace ℝ ι_s →ₗ[ℝ]
        EuclideanSpace ℝ (ι_s ⊕ ι_f)) := by
  rw [slowInvariantSubspace]

@[simp]
theorem mem_slowInvariantSubspace_iff {P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ}
    {ξ : EuclideanSpace ℝ (ι_s ⊕ ι_f)} :
    ξ ∈ slowInvariantSubspace P ↔ ∃ x_s : EuclideanSpace ℝ ι_s, slowCoordEmbed P x_s = ξ := by
  rw [slowInvariantSubspace_def]; rfl

/-- Fast linear subspace $\mathrm{range}(x_f \mapsto P(0, x_f))$ of
$\mathbb{R}^{\iota_s \oplus \iota_f}$. -/
def fastInvariantSubspace (P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (ι_s ⊕ ι_f)) :=
  LinearMap.range (fastCoordEmbed P : EuclideanSpace ℝ ι_f →ₗ[ℝ] EuclideanSpace ℝ (ι_s ⊕ ι_f))

theorem fastInvariantSubspace_def (P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) :
    fastInvariantSubspace P =
      LinearMap.range (fastCoordEmbed P : EuclideanSpace ℝ ι_f →ₗ[ℝ]
        EuclideanSpace ℝ (ι_s ⊕ ι_f)) := by
  rw [fastInvariantSubspace]

@[simp]
theorem mem_fastInvariantSubspace_iff {P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ}
    {ξ : EuclideanSpace ℝ (ι_s ⊕ ι_f)} :
    ξ ∈ fastInvariantSubspace P ↔ ∃ x_f : EuclideanSpace ℝ ι_f, fastCoordEmbed P x_f = ξ := by
  rw [fastInvariantSubspace_def]; rfl

private lemma toEuclideanCLM_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (M * N) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M (Matrix.toEuclideanCLM (𝕜 := ℝ) N x) := by
  ext i; simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanCLM_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsUnit P) (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) P x) = x := by
  rw [← toEuclideanCLM_mul_apply, inv_mul_of_isUnit hP]; ext i; simp

private lemma toEuclideanCLM_apply_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsUnit P) (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) P (Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹ x) = x := by
  rw [← toEuclideanCLM_mul_apply, mul_inv_of_isUnit hP]; ext i; simp

/-- For invertible $P$, the slow subspace has dimension $|\iota_s|$. -/
theorem finrank_slowInvariantSubspace {P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ} (hP : IsUnit P) :
    Module.finrank ℝ (slowInvariantSubspace P) = Fintype.card ι_s := by
  refine (LinearMap.finrank_range_of_inj fun x y hxy ↦ ?_).trans finrank_euclideanSpace
  have h := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹) hxy
  simp only [ContinuousLinearMap.coe_coe, slowCoordEmbed_apply, toEuclideanCLM_inv_apply hP] at h
  ext i; exact congrArg (fun z : EuclideanSpace ℝ (ι_s ⊕ ι_f) ↦ z (Sum.inl i)) h

/-- For invertible $P$, the fast subspace has dimension $|\iota_f|$. -/
theorem finrank_fastInvariantSubspace {P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ} (hP : IsUnit P) :
    Module.finrank ℝ (fastInvariantSubspace P) = Fintype.card ι_f := by
  refine (LinearMap.finrank_range_of_inj fun x y hxy ↦ ?_).trans finrank_euclideanSpace
  have h := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹) hxy
  simp only [ContinuousLinearMap.coe_coe, fastCoordEmbed_apply, toEuclideanCLM_inv_apply hP] at h
  ext j; exact congrArg (fun z : EuclideanSpace ℝ (ι_s ⊕ ι_f) ↦ z (Sum.inr j)) h

/-- For invertible $P$, $\mathbb{R}^{\iota_s \oplus \iota_f}$ decomposes as the internal direct
sum of `slowInvariantSubspace P` and `fastInvariantSubspace P`. -/
theorem isCompl_slowInvariantSubspace_fastInvariantSubspace
    {P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ} (hP : IsUnit P) :
    IsCompl (slowInvariantSubspace P) (fastInvariantSubspace P) := by
  rw [isCompl_iff]; refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · intro ξ ⟨h1, h2⟩
    rw [SetLike.mem_coe, mem_slowInvariantSubspace_iff] at h1
    rw [SetLike.mem_coe, mem_fastInvariantSubspace_iff] at h2
    rcases h1 with ⟨x_s, rfl⟩; rcases h2 with ⟨x_f, hxf⟩
    have h := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹) hxf
    simp only [fastCoordEmbed_apply, slowCoordEmbed_apply, toEuclideanCLM_inv_apply hP] at h
    have hxs : x_s = 0 := by
      ext i; simpa using (congrArg (fun z : EuclideanSpace ℝ (ι_s ⊕ ι_f) ↦ z (Sum.inl i)) h).symm
    simp [hxs]
  · intro ξ _
    let η := Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹ ξ
    let x_s : EuclideanSpace ℝ ι_s := WithLp.toLp 2 fun i ↦ η (Sum.inl i)
    let x_f : EuclideanSpace ℝ ι_f := WithLp.toLp 2 fun j ↦ η (Sum.inr j)
    have hsum : WithLp.toLp 2 (Sum.elim x_s.ofLp (0 : ι_f → ℝ)) +
        WithLp.toLp 2 (Sum.elim (0 : ι_s → ℝ) x_f.ofLp) = η := by ext (_ | _) <;> simp [x_s, x_f]
    have hξ : slowCoordEmbed P x_s + fastCoordEmbed P x_f = ξ := by
      rw [slowCoordEmbed_apply, fastCoordEmbed_apply, ← map_add, hsum,
        toEuclideanCLM_apply_inv hP]
    exact hξ ▸ Submodule.add_mem_sup ⟨x_s, rfl⟩ ⟨x_f, rfl⟩

private lemma exp_intertwine {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (LA : E₂ →L[ℝ] E₂) (LB : E₁ →L[ℝ] E₁) (E : E₁ →L[ℝ] E₂)
    (hgen : ∀ y, LA (E y) = E (LB y)) (t : ℝ) (x : E₁) :
    NormedSpace.exp (t • LA) (E x) = E (NormedSpace.exp (t • LB) x) := by
  let g : ℝ → E₂ := fun s ↦ E (NormedSpace.exp (s • LB) x)
  have hg : ODE.IsLinearSol LA 0 g := ODE.isLinearSol_iff.mpr fun s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • LB) x)
        (LB (NormedSpace.exp (s • LB) x)) s := by
      simpa [ContinuousLinearMap.mul_def] using
        (hasDerivAt_exp_smul_const' LB s).clm_apply (hasDerivAt_const s x)
    exact (E.hasFDerivAt.comp_hasDerivAt s hd).congr_deriv
      (by simpa [g] using (hgen (NormedSpace.exp (s • LB) x)).symm)
  have heq := ODE.eq_exp_smul_of_isLinearSol_zero hg t 0
  have h0 : g 0 = E x := by
    dsimp [g]; rw [zero_smul ℝ LB, NormedSpace.exp_zero, one_apply_eq_self]
  rw [sub_zero, h0] at heq; exact heq.symm

/-- Propagator intertwining on the slow subspace: under $A = P\,\mathrm{diag}(\Delta, \Gamma)\,
P^{-1}$, $\exp(t A)$ on `slowCoordEmbed P x_s` is governed by $\exp(t \Delta)$. -/
theorem exp_toEuclideanCLM_slowCoordEmbed {A P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ}
    {Δ : Matrix ι_s ι_s ℝ} {Γ : Matrix ι_f ι_f ℝ} (hP : IsUnit P)
    (hA : A = P * Matrix.fromBlocks Δ 0 0 Γ * P⁻¹) (t : ℝ) (x_s : EuclideanSpace ℝ ι_s) :
    NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (slowCoordEmbed P x_s) =
      slowCoordEmbed P (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) Δ) x_s) :=
  exp_intertwine _ _ (slowCoordEmbed P) (fun y ↦ by
    rw [hA, slowCoordEmbed_apply, toEuclideanCLM_mul_apply, toEuclideanCLM_inv_apply hP,
      toEuclideanCLM_mul_apply, slowCoordEmbed_apply]
    congr 1; ext (_ | _) <;>
      simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]) t x_s

/-- Propagator intertwining on the fast subspace: under $A = P\,\mathrm{diag}(\Delta, \Gamma)\,
P^{-1}$, $\exp(t A)$ on `fastCoordEmbed P x_f` is governed by $\exp(t \Gamma)$. -/
theorem exp_toEuclideanCLM_fastCoordEmbed {A P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ}
    {Δ : Matrix ι_s ι_s ℝ} {Γ : Matrix ι_f ι_f ℝ} (hP : IsUnit P)
    (hA : A = P * Matrix.fromBlocks Δ 0 0 Γ * P⁻¹) (t : ℝ) (x_f : EuclideanSpace ℝ ι_f) :
    NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (fastCoordEmbed P x_f) =
      fastCoordEmbed P (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) Γ) x_f) :=
  exp_intertwine _ _ (fastCoordEmbed P) (fun y ↦ by
    rw [hA, fastCoordEmbed_apply, toEuclideanCLM_mul_apply, toEuclideanCLM_inv_apply hP,
      toEuclideanCLM_mul_apply, fastCoordEmbed_apply]
    congr 1; ext (_ | _) <;>
      simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]) t x_f

/-- Invariance of `slowInvariantSubspace P` under $\exp(t A)$. -/
theorem exp_mem_slowInvariantSubspace {A P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ}
    {Δ : Matrix ι_s ι_s ℝ} {Γ : Matrix ι_f ι_f ℝ} (hP : IsUnit P)
    (hA : A = P * Matrix.fromBlocks Δ 0 0 Γ * P⁻¹) (t : ℝ)
    {ξ : EuclideanSpace ℝ (ι_s ⊕ ι_f)} (hξ : ξ ∈ slowInvariantSubspace P) :
    NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) ξ ∈ slowInvariantSubspace P := by
  rcases mem_slowInvariantSubspace_iff.mp hξ with ⟨x_s, rfl⟩
  exact ⟨_, (exp_toEuclideanCLM_slowCoordEmbed hP hA t x_s).symm⟩

/-- Invariance of `fastInvariantSubspace P` under $\exp(t A)$. -/
theorem exp_mem_fastInvariantSubspace {A P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ}
    {Δ : Matrix ι_s ι_s ℝ} {Γ : Matrix ι_f ι_f ℝ} (hP : IsUnit P)
    (hA : A = P * Matrix.fromBlocks Δ 0 0 Γ * P⁻¹) (t : ℝ)
    {ξ : EuclideanSpace ℝ (ι_s ⊕ ι_f)} (hξ : ξ ∈ fastInvariantSubspace P) :
    NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) ξ ∈ fastInvariantSubspace P := by
  rcases mem_fastInvariantSubspace_iff.mp hξ with ⟨x_f, rfl⟩
  exact ⟨_, (exp_toEuclideanCLM_fastCoordEmbed hP hA t x_f).symm⟩

/-- Classical trajectories $\frac{\mathrm{d}}{\mathrm{d}t}\xi(t) = A\xi(t)$ of a
block-diagonalized system evolve along `slowCoordEmbed P` via $\exp(t\Delta)$ and along
`fastCoordEmbed P` via $\exp(t\Gamma)$. -/
theorem slow_fast_ode_trajectory_evolution
    {A P : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ} {Δ : Matrix ι_s ι_s ℝ} {Γ : Matrix ι_f ι_f ℝ}
    (hP : IsUnit P) (hA : A = P * Matrix.fromBlocks Δ 0 0 Γ * P⁻¹)
    {ξ : ℝ → EuclideanSpace ℝ (ι_s ⊕ ι_f)}
    (hξ : ∀ t : ℝ, HasDerivAt ξ (Matrix.toEuclideanCLM (𝕜 := ℝ) A (ξ t)) t) :
    (∀ x_s : EuclideanSpace ℝ ι_s, ξ 0 = slowCoordEmbed P x_s →
      ∀ t : ℝ, ξ t = slowCoordEmbed P
        (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) Δ) x_s)) ∧
    (∀ x_f : EuclideanSpace ℝ ι_f, ξ 0 = fastCoordEmbed P x_f →
      ∀ t : ℝ, ξ t = fastCoordEmbed P
        (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) Γ) x_f)) := by
  have hsol : ODE.IsLinearSol (Matrix.toEuclideanCLM (𝕜 := ℝ) A) 0 ξ :=
    ODE.isLinearSol_iff.mpr fun t ↦ by simpa using hξ t
  have heq : ∀ t : ℝ, ξ t = NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (ξ 0) :=
    fun t ↦ by simpa using ODE.eq_exp_smul_of_isLinearSol_zero hsol t 0
  exact ⟨fun x_s h0 t ↦ by rw [heq t, h0, exp_toEuclideanCLM_slowCoordEmbed hP hA t x_s],
    fun x_f h0 t ↦ by rw [heq t, h0, exp_toEuclideanCLM_fastCoordEmbed hP hA t x_f]⟩

end InvariantSubspaces

/-! ### Explicit Riccati–Sylvester power-series block-diagonalization -/

section AnalyticBlockDiagonalization

variable {ι_s ι_f : Type*} [Fintype ι_s] [DecidableEq ι_s] [Fintype ι_f] [DecidableEq ι_f]

private lemma opNorm_toEuclideanCLM_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    have hMsq : ‖M‖ ^ 2 = ∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
      · simp_rw [Real.rpow_two]
      · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, hMsq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let r_i : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j ↦ M i j
    have hinner : Matrix.toEuclideanCLM (𝕜 := ℝ) M x i = ⟪r_i, x⟫_ℝ := by
      rw [Matrix.toEuclideanCLM_apply_apply]
      simp [r_i, PiLp.inner_apply, mul_comm]
    have hcs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x i‖ ≤ ‖r_i‖ * ‖x‖ := by
      rw [hinner]; exact norm_inner_le_norm r_i x
    have hri : ‖r_i‖ ^ 2 = ∑ j : ι, ‖M i j‖ ^ 2 := PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ ℝ) r_i
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x i‖ ^ 2
        ≤ (‖r_i‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = (∑ j : ι, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by rw [mul_pow, hri]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) M x),
    mul_nonneg (norm_nonneg M) (norm_nonneg x)]

private def matMulCLM (l m n : Type*) [Fintype l] [Fintype m] [Fintype n] :
    Matrix l m ℝ →L[ℝ] Matrix m n ℝ →L[ℝ] Matrix l n ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (X : Matrix l m ℝ) (Y : Matrix m n ℝ) ↦ X * Y)
      (fun X₁ X₂ Y ↦ Matrix.add_mul X₁ X₂ Y) (fun r X Y ↦ Matrix.smul_mul r X Y)
      (fun X Y₁ Y₂ ↦ Matrix.mul_add X Y₁ Y₂) (fun r X Y ↦ Matrix.mul_smul X r Y))
    1 fun X Y ↦ by simpa only [LinearMap.mk₂_apply, one_mul] using Matrix.frobenius_norm_mul X Y

@[simp]
private lemma matMulCLM_apply {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (X : Matrix l m ℝ) (Y : Matrix m n ℝ) : matMulCLM l m n X Y = X * Y := by
  simp [matMulCLM, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]

private lemma matMulCLM_flip_apply {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (Y : Matrix m n ℝ) (X : Matrix l m ℝ) : (matMulCLM l m n).flip Y X = X * Y := by
  simp [ContinuousLinearMap.flip_apply]

private lemma mul_tsum_pow_smul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) {f : ℕ → Matrix m n ℝ} {ε : ℝ}
    (hf : Summable (fun k : ℕ ↦ ‖(ε ^ k) • f k‖)) :
    Summable (fun k : ℕ ↦ ‖(ε ^ k) • (A * f k)‖) ∧
      A * (∑' k : ℕ, (ε ^ k) • f k) = ∑' k : ℕ, (ε ^ k) • (A * f k) := by
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hf.mul_left ‖A‖), ?_⟩
  · rw [norm_smul, norm_smul, ← mul_assoc, mul_comm ‖A‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
  · simpa using (matMulCLM l m n A).map_tsum hf.of_norm

private lemma tsum_pow_smul_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {f : ℕ → Matrix l m ℝ} (B : Matrix m n ℝ) {ε : ℝ}
    (hf : Summable (fun k : ℕ ↦ ‖(ε ^ k) • f k‖)) :
    Summable (fun k : ℕ ↦ ‖(ε ^ k) • (f k * B)‖) ∧
      (∑' k : ℕ, (ε ^ k) • f k) * B = ∑' k : ℕ, (ε ^ k) • (f k * B) := by
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hf.mul_right ‖B‖), ?_⟩
  · rw [norm_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
  · simpa using ((matMulCLM l m n).flip B).map_tsum hf.of_norm

private lemma analyticAt_matMul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m n ℝ} {ε : ℝ}
    (hf : AnalyticAt ℝ f ε) (hg : AnalyticAt ℝ g ε) :
    AnalyticAt ℝ (fun x ↦ f x * g x) ε :=
  (((matMulCLM l m n).analyticAt_bilinear (f ε, g ε)).comp₂ hf hg).congr
    (Filter.Eventually.of_forall fun x ↦ matMulCLM_apply (f x) (g x))

omit [DecidableEq ι_s] [DecidableEq ι_f] in
private lemma analyticAt_fromBlocks {f₁₁ : ℝ → Matrix ι_s ι_s ℝ} {f₁₂ : ℝ → Matrix ι_s ι_f ℝ}
    {f₂₁ : ℝ → Matrix ι_f ι_s ℝ} {f₂₂ : ℝ → Matrix ι_f ι_f ℝ} {ε : ℝ}
    (h₁₁ : AnalyticAt ℝ f₁₁ ε) (h₁₂ : AnalyticAt ℝ f₁₂ ε)
    (h₂₁ : AnalyticAt ℝ f₂₁ ε) (h₂₂ : AnalyticAt ℝ f₂₂ ε) :
    AnalyticAt ℝ (fun x ↦ Matrix.fromBlocks (f₁₁ x) (f₁₂ x) (f₂₁ x) (f₂₂ x)) ε := by
  let L₁₁ : Matrix ι_s ι_s ℝ →L[ℝ] Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ :=
    LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ Matrix.fromBlocks M 0 0 0,
      fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩, fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩
  let L₁₂ : Matrix ι_s ι_f ℝ →L[ℝ] Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ :=
    LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ Matrix.fromBlocks 0 M 0 0,
      fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩, fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩
  let L₂₁ : Matrix ι_f ι_s ℝ →L[ℝ] Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ :=
    LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ Matrix.fromBlocks 0 0 M 0,
      fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩, fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩
  let L₂₂ : Matrix ι_f ι_f ℝ →L[ℝ] Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ :=
    LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ Matrix.fromBlocks 0 0 0 M,
      fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩, fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩
  refine ((((L₁₁.analyticAt _).comp h₁₁).add ((L₁₂.analyticAt _).comp h₁₂)).add
    (((L₂₁.analyticAt _).comp h₂₁).add ((L₂₂.analyticAt _).comp h₂₂))).congr
    (Filter.Eventually.of_forall fun x ↦ by ext (_ | _) (_ | _) <;> simp [L₁₁, L₁₂, L₂₁, L₂₂])

omit [DecidableEq ι_s] [DecidableEq ι_f] in
private lemma frobenius_norm_fromBlocks_le (A₁₁ : Matrix ι_s ι_s ℝ) (A₁₂ : Matrix ι_s ι_f ℝ)
    (A₂₁ : Matrix ι_f ι_s ℝ) (A₂₂ : Matrix ι_f ι_f ℝ) :
    ‖Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂‖ ≤ ‖A₁₁‖ + ‖A₁₂‖ + ‖A₂₁‖ + ‖A₂₂‖ := by
  have hsplit : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ =
      (Matrix.fromBlocks A₁₁ 0 0 0 + Matrix.fromBlocks 0 A₁₂ 0 0) +
        (Matrix.fromBlocks 0 0 A₂₁ 0 + Matrix.fromBlocks 0 0 0 A₂₂) := by
    ext (_ | _) (_ | _) <;> simp
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq ?_)
  simp [Matrix.frobenius_norm_def, Fintype.sum_sum_type]; ring

private lemma map_tsum_eq_smul_tsum_of_succ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {X : ℕ → E} {R : ℕ → F} {ε : ℝ}
    (hX0 : X 0 = 0) (hsucc : ∀ n, L (X (n + 1)) = R n)
    (hX : Summable (fun n ↦ (ε ^ n) • X n)) (hR : Summable (fun n ↦ (ε ^ n) • R n)) :
    L (∑' n : ℕ, (ε ^ n) • X n) = ε • ∑' n : ℕ, (ε ^ n) • R n := by
  rw [L.map_tsum hX, shift_tsum_pow_smul hR]
  refine tsum_congr fun n ↦ ?_
  cases n with
  | zero => simp [hX0]
  | succ m => simp [map_smul, hsucc m]

private def riccatiSeq (B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ) :
    ℕ → Matrix ι_f ι_s ℝ
  | 0 => 0
  | n + 1 =>
    -Γ₀⁻¹ * ((if n = 0 then B.toBlocks₂₁ else 0) +
      (B.toBlocks₂₂ * riccatiSeq B Γ₀ n - riccatiSeq B Γ₀ n * B.toBlocks₁₁) -
      ∑ k : Fin (n + 1), riccatiSeq B Γ₀ k.1 * B.toBlocks₁₂ * riccatiSeq B Γ₀ (n - k.1))

omit [DecidableEq ι_s] in
@[simp]
private lemma riccatiSeq_zero (B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ) :
    riccatiSeq B Γ₀ 0 = 0 := by simp [riccatiSeq]

omit [DecidableEq ι_s] in
private lemma riccatiSeq_succ (B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ)
    (n : ℕ) :
    riccatiSeq B Γ₀ (n + 1) =
      -Γ₀⁻¹ * ((if n = 0 then B.toBlocks₂₁ else 0) +
        (B.toBlocks₂₂ * riccatiSeq B Γ₀ n - riccatiSeq B Γ₀ n * B.toBlocks₁₁) -
        ∑ k ∈ Finset.range (n + 1),
          riccatiSeq B Γ₀ k * B.toBlocks₁₂ * riccatiSeq B Γ₀ (n - k)) := by
  rw [riccatiSeq, ← Fin.sum_univ_eq_sum_range]

private def riccatiSum (B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ)
    (ε : ℝ) : Matrix ι_f ι_s ℝ :=
  ∑' n : ℕ, (ε ^ n) • riccatiSeq B Γ₀ n

omit [DecidableEq ι_s] in
private lemma exists_riccatiSeq_bound (B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ)
    (Γ₀ : Matrix ι_f ι_f ℝ) :
    ∃ M_X > 0, ∃ K_X ≥ 1, ∀ n, ‖riccatiSeq B Γ₀ n‖ ≤ M_X * K_X ^ n := by
  let C₀ : ℝ := ‖Γ₀⁻¹‖ * ‖B.toBlocks₂₁‖
  let C₁ : ℝ := ‖Γ₀⁻¹‖ * (‖B.toBlocks₂₂‖ + ‖B.toBlocks₁₁‖)
  let C₂ : ℝ := ‖Γ₀⁻¹‖ * ‖B.toBlocks₁₂‖
  obtain ⟨M, hM, K, hK, hbd⟩ := catalan_quadratic_bound_inhomog
    (a := fun n ↦ ‖riccatiSeq B Γ₀ n‖) (fun _ ↦ norm_nonneg _)
    (C₀ := C₀) (C₁ := C₁) (C₂ := C₂) (by positivity) (by positivity) (by positivity) fun n ↦ by
      rw [riccatiSeq_succ, Matrix.neg_mul, norm_neg]
      have ht0 : ‖if n = 0 then B.toBlocks₂₁ else 0‖ ≤ if n = 0 then ‖B.toBlocks₂₁‖ else 0 := by
        split_ifs <;> simp
      have ht1 : ‖B.toBlocks₂₂ * riccatiSeq B Γ₀ n - riccatiSeq B Γ₀ n * B.toBlocks₁₁‖ ≤
          (‖B.toBlocks₂₂‖ + ‖B.toBlocks₁₁‖) * ‖riccatiSeq B Γ₀ n‖ :=
        (norm_sub_le _ _).trans ((add_le_add (Matrix.frobenius_norm_mul _ _)
          (Matrix.frobenius_norm_mul _ _)).trans_eq (by ring))
      have ht2 : ‖∑ k ∈ Finset.range (n + 1),
            riccatiSeq B Γ₀ k * B.toBlocks₁₂ * riccatiSeq B Γ₀ (n - k)‖ ≤
          ‖B.toBlocks₁₂‖ * ∑ k ∈ Finset.range (n + 1),
            ‖riccatiSeq B Γ₀ k‖ * ‖riccatiSeq B Γ₀ (n - k)‖ :=
        (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ (Matrix.frobenius_norm_mul _ _).trans
            ((mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _)
              (norm_nonneg _)).trans_eq (by ring))).trans_eq (Finset.mul_sum _ _ _).symm)
      have hmul := (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht0 ht1)) ht2))
        (norm_nonneg Γ₀⁻¹))
      have hif : ‖Γ₀⁻¹‖ * (if n = 0 then ‖B.toBlocks₂₁‖ else 0) = if n = 0 then C₀ else 0 := by
        split_ifs <;> simp [C₀]
      dsimp only [C₁, C₂]; linarith
  exact ⟨M, hM, max K 1, le_max_right K 1, fun n ↦ (hbd n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le (le_max_left K 1) n) hM.le)⟩

omit [DecidableEq ι_s] in
private lemma riccatiSum_eq {B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ} {Γ₀ : Matrix ι_f ι_f ℝ}
    (hΓ₀ : IsUnit Γ₀) {M_X K_X : ℝ} (hK_X : 0 < K_X)
    (hbd : ∀ n, ‖riccatiSeq B Γ₀ n‖ ≤ M_X * K_X ^ n) {ε : ℝ} (hε : |ε| < K_X⁻¹) :
    Γ₀ * riccatiSum B Γ₀ ε + ε • B.toBlocks₂₁ + ε • (B.toBlocks₂₂ * riccatiSum B Γ₀ ε) -
      ε • (riccatiSum B Γ₀ ε * B.toBlocks₁₁) -
      ε • (riccatiSum B Γ₀ ε * B.toBlocks₁₂ * riccatiSum B Γ₀ ε) = 0 := by
  let X := riccatiSeq B Γ₀
  have hX_norm := summable_norm_pow_smul_of_bound hK_X hbd hε
  obtain ⟨hXB_norm, hXB_eq⟩ := tsum_pow_smul_mul B.toBlocks₁₂ hX_norm
  obtain ⟨hB22X_norm, hB22X_eq⟩ := mul_tsum_pow_smul B.toBlocks₂₂ hX_norm
  obtain ⟨hXB11_norm, hXB11_eq⟩ := tsum_pow_smul_mul B.toBlocks₁₁ hX_norm
  have hcauchy : riccatiSum B Γ₀ ε * B.toBlocks₁₂ * riccatiSum B Γ₀ ε =
      ∑' n : ℕ, (ε ^ n) • ∑ k ∈ Finset.range (n + 1), X k * B.toBlocks₁₂ * X (n - k) := by
    rw [riccatiSum, hXB_eq]
    simpa [X] using bilinear_tsum_pow_smul_eq (matMulCLM ι_f ι_f ι_s) hXB_norm hX_norm
  have hcauchy_sum : Summable (fun n : ℕ ↦
      (ε ^ n) • ∑ k ∈ Finset.range (n + 1), X k * B.toBlocks₁₂ * X (n - k)) := by
    simpa [X] using
      (summable_norm_bilinear_cauchy (matMulCLM ι_f ι_f ι_s) hXB_norm hX_norm).of_norm
  let bSeq (n : ℕ) : Matrix ι_f ι_s ℝ := if n = 0 then B.toBlocks₂₁ else 0
  have hb_sum : Summable (fun n : ℕ ↦ (ε ^ n) • bSeq n) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [bSeq, hn]
  let lSeq (n : ℕ) : Matrix ι_f ι_s ℝ := B.toBlocks₂₂ * X n - X n * B.toBlocks₁₁
  have hl_sum : Summable (fun n : ℕ ↦ (ε ^ n) • lSeq n) :=
    (hB22X_norm.of_norm.sub hXB11_norm.of_norm).congr fun n ↦ (smul_sub _ _ _).symm
  let S (n : ℕ) : Matrix ι_f ι_s ℝ :=
    bSeq n + lSeq n - ∑ k ∈ Finset.range (n + 1), X k * B.toBlocks₁₂ * X (n - k)
  have hS_sum : Summable (fun n : ℕ ↦ (ε ^ n) • -S n) :=
    (((hb_sum.add hl_sum).sub hcauchy_sum).neg).congr fun n ↦ by simp [S, smul_add, smul_sub]
  have hΓ_eq : Γ₀ * riccatiSum B Γ₀ ε = ε • ∑' n : ℕ, (ε ^ n) • -S n := by
    simpa [riccatiSum, X] using map_tsum_eq_smul_tsum_of_succ (matMulCLM ι_f ι_f ι_s Γ₀)
      (riccatiSeq_zero B Γ₀) (fun n ↦ by
        simp only [matMulCLM_apply, X, riccatiSeq_succ, S, bSeq, lSeq]
        rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, mul_inv_of_isUnit hΓ₀,
          Matrix.one_mul]) hX_norm.of_norm hS_sum
  have hS_eval : (∑' n : ℕ, (ε ^ n) • -S n) = -(B.toBlocks₂₁ +
      (B.toBlocks₂₂ * riccatiSum B Γ₀ ε - riccatiSum B Γ₀ ε * B.toBlocks₁₁) -
      riccatiSum B Γ₀ ε * B.toBlocks₁₂ * riccatiSum B Γ₀ ε) := by
    have h1 : (∑' n : ℕ, (ε ^ n) • -S n) = -∑' n : ℕ, (ε ^ n) • S n := by
      rw [← tsum_neg]; exact tsum_congr fun n ↦ smul_neg _ _
    have h2 : (∑' n : ℕ, (ε ^ n) • S n) = (∑' n : ℕ, (ε ^ n) • bSeq n) +
        (∑' n : ℕ, (ε ^ n) • lSeq n) -
        ∑' n : ℕ, (ε ^ n) • ∑ k ∈ Finset.range (n + 1), X k * B.toBlocks₁₂ * X (n - k) := by
      rw [← hb_sum.tsum_add hl_sum, ← (hb_sum.add hl_sum).tsum_sub hcauchy_sum]
      exact tsum_congr fun n ↦ by simp [S, smul_add, smul_sub]
    have hl_eq : (∑' n : ℕ, (ε ^ n) • lSeq n) =
        B.toBlocks₂₂ * riccatiSum B Γ₀ ε - riccatiSum B Γ₀ ε * B.toBlocks₁₁ := by
      rw [riccatiSum, hB22X_eq, hXB11_eq, ← hB22X_norm.of_norm.tsum_sub hXB11_norm.of_norm]
      exact tsum_congr fun n ↦ smul_sub _ _ _
    rw [h1, h2, tsum_eq_single 0 (fun n hn ↦ by simp [bSeq, hn]), hl_eq, hcauchy]; simp [bSeq]
  rw [hΓ_eq, hS_eval, smul_neg, smul_sub, smul_add, smul_sub]; abel

private def deltaCoeffSeq (B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ)
    (n : ℕ) : Matrix ι_s ι_s ℝ :=
  (if n = 0 then B.toBlocks₁₁ else 0) + B.toBlocks₁₂ * riccatiSeq B Γ₀ n

private def gammaPertCoeffSeq (B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ)
    (n : ℕ) : Matrix ι_f ι_f ℝ :=
  (if n = 0 then B.toBlocks₂₂ else 0) - riccatiSeq B Γ₀ n * B.toBlocks₁₂

private def sylvesterSeq (B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ) :
    ℕ → Matrix ι_s ι_f ℝ
  | 0 => 0
  | n + 1 =>
    ((if n = 0 then B.toBlocks₁₂ else 0) +
      ∑ k : Fin (n + 1),
        (deltaCoeffSeq B Γ₀ k.1 * sylvesterSeq B Γ₀ (n - k.1) -
          sylvesterSeq B Γ₀ (n - k.1) * gammaPertCoeffSeq B Γ₀ k.1)) * Γ₀⁻¹

omit [DecidableEq ι_s] in
@[simp]
private lemma sylvesterSeq_zero (B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ) :
    sylvesterSeq B Γ₀ 0 = 0 := by simp [sylvesterSeq]

omit [DecidableEq ι_s] in
private lemma sylvesterSeq_succ (B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ)
    (n : ℕ) :
    sylvesterSeq B Γ₀ (n + 1) =
      ((if n = 0 then B.toBlocks₁₂ else 0) +
        ∑ k ∈ Finset.range (n + 1),
          (deltaCoeffSeq B Γ₀ k * sylvesterSeq B Γ₀ (n - k) -
            sylvesterSeq B Γ₀ (n - k) * gammaPertCoeffSeq B Γ₀ k)) * Γ₀⁻¹ := by
  rw [sylvesterSeq, ← Fin.sum_univ_eq_sum_range]

private def sylvesterSum (B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ)
    (ε : ℝ) : Matrix ι_s ι_f ℝ :=
  ∑' n : ℕ, (ε ^ n) • sylvesterSeq B Γ₀ n

omit [DecidableEq ι_s] in
private lemma exists_sylvesterSeq_bound (B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ)
    (Γ₀ : Matrix ι_f ι_f ℝ) {M_X K_X : ℝ} (hM_X : 0 < M_X) (hK_X1 : 1 ≤ K_X)
    (hXbd : ∀ n, ‖riccatiSeq B Γ₀ n‖ ≤ M_X * K_X ^ n) :
    ∃ M_Y > 0, ∃ K_Y ≥ K_X, ∀ n, ‖sylvesterSeq B Γ₀ n‖ ≤ M_Y * K_Y ^ n := by
  have hK_X : 0 < K_X := lt_of_lt_of_le zero_lt_one hK_X1
  let C_D : ℝ := ‖B.toBlocks₁₁‖ + ‖B.toBlocks₁₂‖ * M_X
  let C_G : ℝ := ‖B.toBlocks₂₂‖ + M_X * ‖B.toBlocks₁₂‖
  have hD_bd (k : ℕ) : ‖deltaCoeffSeq B Γ₀ k‖ ≤ C_D * K_X ^ k := by
    have h1 : ‖if k = 0 then B.toBlocks₁₁ else 0‖ ≤ ‖B.toBlocks₁₁‖ * K_X ^ k := by
      split_ifs with hk; · simp [hk]
      · simpa using mul_nonneg (norm_nonneg B.toBlocks₁₁) (pow_nonneg hK_X.le k)
    exact (norm_add_le _ _).trans ((add_le_add h1 ((Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hXbd k) (norm_nonneg _)))).trans_eq (by dsimp [C_D]; ring))
  have hG_bd (k : ℕ) : ‖gammaPertCoeffSeq B Γ₀ k‖ ≤ C_G * K_X ^ k := by
    have h1 : ‖if k = 0 then B.toBlocks₂₂ else 0‖ ≤ ‖B.toBlocks₂₂‖ * K_X ^ k := by
      split_ifs with hk; · simp [hk]
      · simpa using mul_nonneg (norm_nonneg B.toBlocks₂₂) (pow_nonneg hK_X.le k)
    exact (norm_sub_le _ _).trans ((add_le_add h1 ((Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (hXbd k) (norm_nonneg _)))).trans_eq (by dsimp [C_G]; ring))
  let a (n : ℕ) : ℝ := ‖sylvesterSeq B Γ₀ n‖ / K_X ^ n + 1
  have ha1 (n : ℕ) : 1 ≤ a n := le_add_of_nonneg_left (div_nonneg (norm_nonneg _) (by positivity))
  obtain ⟨M, hM, K, hK, hbd⟩ := catalan_quadratic_bound (a := a) (fun n ↦ by linarith [ha1 n])
    (C₁ := ‖Γ₀⁻¹‖ * ‖B.toBlocks₁₂‖ + 1) (C₂ := ‖Γ₀⁻¹‖ * (C_D + C_G))
    (by positivity) (by dsimp [C_D, C_G]; positivity) fun n ↦ by
      have hpow1 : K_X ^ n ≤ K_X ^ (n + 1) := by
        rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hK_X.le n) hK_X1
      have hif : ‖if n = 0 then B.toBlocks₁₂ else 0‖ ≤ ‖B.toBlocks₁₂‖ * K_X ^ (n + 1) := by
        split_ifs with hn
        · simpa [hn] using le_mul_of_one_le_right (norm_nonneg B.toBlocks₁₂) hK_X1
        · simpa using mul_nonneg (norm_nonneg B.toBlocks₁₂) (pow_nonneg hK_X.le (n + 1))
      have hsum : ‖∑ k ∈ Finset.range (n + 1),
            (deltaCoeffSeq B Γ₀ k * sylvesterSeq B Γ₀ (n - k) -
              sylvesterSeq B Γ₀ (n - k) * gammaPertCoeffSeq B Γ₀ k)‖ ≤
          (C_D + C_G) * K_X ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), a k * a (n - k) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
          (Finset.mul_sum _ _ _).symm)
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hak : 0 ≤ a k := by linarith [ha1 k]
        have hank : 0 ≤ a (n - k) := by linarith [ha1 (n - k)]
        have hY_le : ‖sylvesterSeq B Γ₀ (n - k)‖ ≤ a k * a (n - k) * K_X ^ (n - k) := by
          have h0 : ‖sylvesterSeq B Γ₀ (n - k)‖ ≤ a (n - k) * K_X ^ (n - k) := by
            have hd : ‖sylvesterSeq B Γ₀ (n - k)‖ / K_X ^ (n - k) ≤ a (n - k) := by
              dsimp [a]; linarith
            rwa [div_le_iff₀ (by positivity)] at hd
          exact h0.trans (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left hank (ha1 k)) (by positivity))
        have hkp : K_X ^ k * K_X ^ (n - k) ≤ K_X ^ (n + 1) := by
          rwa [← pow_add, Nat.add_sub_of_le hkn]
        have hd_k := (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul (hD_bd k) hY_le
          (norm_nonneg _) (by dsimp [C_D]; positivity))
        have hg_k := (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul hY_le (hG_bd k)
          (norm_nonneg _) (by positivity))
        refine (norm_sub_le _ _).trans ((add_le_add hd_k hg_k).trans ?_)
        have hc : 0 ≤ (C_D + C_G) * (a k * a (n - k)) := by
          have : 0 ≤ C_D + C_G := by dsimp [C_D, C_G]; positivity
          exact mul_nonneg this (mul_nonneg hak hank)
        calc C_D * K_X ^ k * (a k * a (n - k) * K_X ^ (n - k)) +
              a k * a (n - k) * K_X ^ (n - k) * (C_G * K_X ^ k)
            = (C_D + C_G) * (a k * a (n - k)) * (K_X ^ k * K_X ^ (n - k)) := by ring
          _ ≤ (C_D + C_G) * (a k * a (n - k)) * K_X ^ (n + 1) := mul_le_mul_of_nonneg_left hkp hc
          _ = (C_D + C_G) * K_X ^ (n + 1) * (a k * a (n - k)) := by ring
      have hnum : ‖sylvesterSeq B Γ₀ (n + 1)‖ ≤
          (‖Γ₀⁻¹‖ * ‖B.toBlocks₁₂‖ + ‖Γ₀⁻¹‖ * (C_D + C_G) *
            ∑ k ∈ Finset.range (n + 1), a k * a (n - k)) * K_X ^ (n + 1) := by
        rw [sylvesterSeq_succ]
        have hm := (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_add_le _ _).trans (add_le_add hif hsum)) (norm_nonneg Γ₀⁻¹))
        linarith
      have hdiv : ‖sylvesterSeq B Γ₀ (n + 1)‖ / K_X ^ (n + 1) ≤
          ‖Γ₀⁻¹‖ * ‖B.toBlocks₁₂‖ + ‖Γ₀⁻¹‖ * (C_D + C_G) *
            ∑ k ∈ Finset.range (n + 1), a k * a (n - k) :=
        (div_le_iff₀ (by positivity)).mpr hnum
      have han := ha1 n
      have hBpos : 0 ≤ ‖Γ₀⁻¹‖ * ‖B.toBlocks₁₂‖ := by positivity
      dsimp [a]; nlinarith
  refine ⟨M, hM, K_X * max K 1, le_mul_of_one_le_right hK_X.le (le_max_right K 1), fun n ↦ ?_⟩
  have h1 : ‖sylvesterSeq B Γ₀ n‖ / K_X ^ n ≤ M * (max K 1) ^ n :=
    (by dsimp [a]; linarith : ‖sylvesterSeq B Γ₀ n‖ / K_X ^ n ≤ a n).trans
      ((hbd n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hK.le (le_max_left K 1) n) hM.le))
  exact ((div_le_iff₀ (by positivity)).mp h1).trans_eq (by rw [mul_pow]; ring)

omit [DecidableEq ι_s] in
private lemma sylvesterSum_eq {B : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ} {Γ₀ : Matrix ι_f ι_f ℝ}
    (hΓ₀ : IsUnit Γ₀) {M_X K_X M_Y K_Y : ℝ} (hM_X : 0 < M_X) (hK_X : 0 < K_X) (hK_Y : K_X ≤ K_Y)
    (hXbd : ∀ n, ‖riccatiSeq B Γ₀ n‖ ≤ M_X * K_X ^ n)
    (hYbd : ∀ n, ‖sylvesterSeq B Γ₀ n‖ ≤ M_Y * K_Y ^ n) {ε : ℝ} (hε : |ε| < K_Y⁻¹) :
    sylvesterSum B Γ₀ ε * (Γ₀ + ε • B.toBlocks₂₂ - ε • (riccatiSum B Γ₀ ε * B.toBlocks₁₂)) -
      (ε • B.toBlocks₁₁ + ε • (B.toBlocks₁₂ * riccatiSum B Γ₀ ε)) * sylvesterSum B Γ₀ ε =
      ε • B.toBlocks₁₂ := by
  have hKY_pos : 0 < K_Y := lt_of_lt_of_le hK_X hK_Y
  have hXbd' (n : ℕ) : ‖riccatiSeq B Γ₀ n‖ ≤ M_X * K_Y ^ n :=
    (hXbd n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK_X.le hK_Y n) hM_X.le)
  have hY_norm := summable_norm_pow_smul_of_bound hKY_pos hYbd hε
  have hX_norm := summable_norm_pow_smul_of_bound hKY_pos hXbd' hε
  obtain ⟨hB12X_norm, hB12X_eq⟩ := mul_tsum_pow_smul B.toBlocks₁₂ hX_norm
  obtain ⟨hXB12_norm, hXB12_eq⟩ := tsum_pow_smul_mul B.toBlocks₁₂ hX_norm
  let D := deltaCoeffSeq B Γ₀
  let G := gammaPertCoeffSeq B Γ₀
  let Y := sylvesterSeq B Γ₀
  have h0_s : Summable (fun n : ℕ ↦ ‖(ε ^ n) • (if n = 0 then B.toBlocks₁₁ else 0)‖) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
  have h0_f : Summable (fun n : ℕ ↦ ‖(ε ^ n) • (if n = 0 then B.toBlocks₂₂ else 0)‖) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
  have hD_norm : Summable (fun n : ℕ ↦ ‖(ε ^ n) • D n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by dsimp [D, deltaCoeffSeq]; rw [smul_add]; exact norm_add_le _ _)
      (h0_s.add hB12X_norm)
  have hG_norm : Summable (fun n : ℕ ↦ ‖(ε ^ n) • G n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by dsimp [G, gammaPertCoeffSeq]; rw [smul_sub]; exact norm_sub_le _ _)
      (h0_f.add hXB12_norm)
  have hD_eq : ∑' n : ℕ, (ε ^ n) • D n = B.toBlocks₁₁ + B.toBlocks₁₂ * riccatiSum B Γ₀ ε := by
    rw [show (∑' n : ℕ, (ε ^ n) • D n) =
        (∑' n : ℕ, (ε ^ n) • (if n = 0 then B.toBlocks₁₁ else 0)) +
          ∑' n : ℕ, (ε ^ n) • (B.toBlocks₁₂ * riccatiSeq B Γ₀ n) from by
      rw [← h0_s.of_norm.tsum_add hB12X_norm.of_norm]
      exact tsum_congr fun n ↦ by simp [D, deltaCoeffSeq, smul_add],
      tsum_eq_single 0 (fun n hn ↦ by simp [hn]), riccatiSum, hB12X_eq]; simp
  have hG_eq : ∑' n : ℕ, (ε ^ n) • G n = B.toBlocks₂₂ - riccatiSum B Γ₀ ε * B.toBlocks₁₂ := by
    rw [show (∑' n : ℕ, (ε ^ n) • G n) =
        (∑' n : ℕ, (ε ^ n) • (if n = 0 then B.toBlocks₂₂ else 0)) -
          ∑' n : ℕ, (ε ^ n) • (riccatiSeq B Γ₀ n * B.toBlocks₁₂) from by
      rw [← h0_f.of_norm.tsum_sub hXB12_norm.of_norm]
      exact tsum_congr fun n ↦ by simp [G, gammaPertCoeffSeq, smul_sub],
      tsum_eq_single 0 (fun n hn ↦ by simp [hn]), riccatiSum, hXB12_eq]; simp
  have hDY : (∑' n : ℕ, (ε ^ n) • D n) * sylvesterSum B Γ₀ ε =
      ∑' n : ℕ, (ε ^ n) • ∑ r ∈ Finset.range (n + 1), D r * Y (n - r) := by
    simpa [sylvesterSum, Y] using
      bilinear_tsum_pow_smul_eq (matMulCLM ι_s ι_s ι_f) hD_norm hY_norm
  have hYG : sylvesterSum B Γ₀ ε * (∑' n : ℕ, (ε ^ n) • G n) =
      ∑' n : ℕ, (ε ^ n) • ∑ r ∈ Finset.range (n + 1), Y (n - r) * G r := by
    simpa [sylvesterSum, Y] using
      bilinear_tsum_pow_smul_eq (matMulCLM ι_s ι_f ι_f).flip hG_norm hY_norm
  have hDY_sum : Summable (fun n : ℕ ↦
      (ε ^ n) • ∑ r ∈ Finset.range (n + 1), D r * Y (n - r)) := by
    simpa [Y] using
      (summable_norm_bilinear_cauchy (matMulCLM ι_s ι_s ι_f) hD_norm hY_norm).of_norm
  have hYG_sum : Summable (fun n : ℕ ↦
      (ε ^ n) • ∑ r ∈ Finset.range (n + 1), Y (n - r) * G r) := by
    simpa [Y] using
      (summable_norm_bilinear_cauchy (matMulCLM ι_s ι_f ι_f).flip hG_norm hY_norm).of_norm
  let b12Seq (n : ℕ) : Matrix ι_s ι_f ℝ := if n = 0 then B.toBlocks₁₂ else 0
  have hb12_sum : Summable (fun n : ℕ ↦ (ε ^ n) • b12Seq n) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [b12Seq, hn]
  let S (n : ℕ) : Matrix ι_s ι_f ℝ :=
    b12Seq n + ∑ r ∈ Finset.range (n + 1), (D r * Y (n - r) - Y (n - r) * G r)
  have hdiff_sum : Summable (fun n : ℕ ↦
      (ε ^ n) • ∑ r ∈ Finset.range (n + 1), (D r * Y (n - r) - Y (n - r) * G r)) :=
    (hDY_sum.sub hYG_sum).congr fun n ↦ by simp [smul_sub, Finset.sum_sub_distrib]
  have hS_sum : Summable (fun n : ℕ ↦ (ε ^ n) • S n) :=
    (hb12_sum.add hdiff_sum).congr fun n ↦ by simp [S, smul_add]
  have hYΓ_eq : sylvesterSum B Γ₀ ε * Γ₀ = ε • ∑' n : ℕ, (ε ^ n) • S n := by
    simpa [sylvesterSum, Y] using map_tsum_eq_smul_tsum_of_succ ((matMulCLM ι_s ι_f ι_f).flip Γ₀)
      (sylvesterSeq_zero B Γ₀) (fun n ↦ by
        simp only [matMulCLM_flip_apply, Y, sylvesterSeq_succ, S, b12Seq, D, G]
        rw [Matrix.mul_assoc, inv_mul_of_isUnit hΓ₀, Matrix.mul_one]) hY_norm.of_norm hS_sum
  have hS_eval : (∑' n : ℕ, (ε ^ n) • S n) = B.toBlocks₁₂ +
      ((B.toBlocks₁₁ + B.toBlocks₁₂ * riccatiSum B Γ₀ ε) * sylvesterSum B Γ₀ ε -
        sylvesterSum B Γ₀ ε * (B.toBlocks₂₂ - riccatiSum B Γ₀ ε * B.toBlocks₁₂)) := by
    have hdiff_eq : (∑' n : ℕ, (ε ^ n) • ∑ r ∈ Finset.range (n + 1),
          (D r * Y (n - r) - Y (n - r) * G r)) =
        (∑' n : ℕ, (ε ^ n) • ∑ r ∈ Finset.range (n + 1), D r * Y (n - r)) -
          ∑' n : ℕ, (ε ^ n) • ∑ r ∈ Finset.range (n + 1), Y (n - r) * G r := by
      rw [← hDY_sum.tsum_sub hYG_sum]
      exact tsum_congr fun n ↦ by simp [smul_sub, Finset.sum_sub_distrib]
    have hadd : (∑' n : ℕ, (ε ^ n) • S n) = (∑' n : ℕ, (ε ^ n) • b12Seq n) +
        ∑' n : ℕ, (ε ^ n) • ∑ r ∈ Finset.range (n + 1), (D r * Y (n - r) - Y (n - r) * G r) := by
      rw [← hb12_sum.tsum_add hdiff_sum]; exact tsum_congr fun n ↦ by simp [S, smul_add]
    rw [hadd, tsum_eq_single 0 (fun n hn ↦ by simp [b12Seq, hn]), hdiff_eq, ← hDY, ← hYG, hD_eq,
      hG_eq]; simp [b12Seq]
  calc sylvesterSum B Γ₀ ε * (Γ₀ + ε • B.toBlocks₂₂ - ε • (riccatiSum B Γ₀ ε * B.toBlocks₁₂)) -
        (ε • B.toBlocks₁₁ + ε • (B.toBlocks₁₂ * riccatiSum B Γ₀ ε)) * sylvesterSum B Γ₀ ε
      = sylvesterSum B Γ₀ ε * Γ₀ -
          ε • ((B.toBlocks₁₁ + B.toBlocks₁₂ * riccatiSum B Γ₀ ε) * sylvesterSum B Γ₀ ε -
            sylvesterSum B Γ₀ ε * (B.toBlocks₂₂ - riccatiSum B Γ₀ ε * B.toBlocks₁₂)) := by
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]; abel
    _ = ε • B.toBlocks₁₂ := by rw [hYΓ_eq, hS_eval, smul_add]; abel

/-- Explicit perturbed slow block generator $\Delta(\epsilon) \in M_{\iota_s}(\mathbb{R})$ of the
perturbed linear system $A_0 + \epsilon A_1$. -/
def linPerturbSlowGen (A₁ P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ)
    (ε : ℝ) : Matrix ι_s ι_s ℝ :=
  let B := P₀⁻¹ * A₁ * P₀
  ε • B.toBlocks₁₁ + ε • (B.toBlocks₁₂ * riccatiSum B Γ₀ ε)

/-- Explicit perturbed fast block generator $\Gamma(\epsilon) \in M_{\iota_f}(\mathbb{R})$ of the
perturbed linear system $A_0 + \epsilon A_1$. -/
def linPerturbFastGen (A₁ P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ)
    (ε : ℝ) : Matrix ι_f ι_f ℝ :=
  let B := P₀⁻¹ * A₁ * P₀
  Γ₀ + ε • B.toBlocks₂₂ - ε • (riccatiSum B Γ₀ ε * B.toBlocks₁₂)

/-- Explicit slow-fast block-diagonalizing change-of-basis family $P(\epsilon) \in
M_{\iota_s \oplus \iota_f}(\mathbb{R})$. -/
def linPerturbFrame (A₁ P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ)
    (ε : ℝ) : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ :=
  let B := P₀⁻¹ * A₁ * P₀
  P₀ * Matrix.fromBlocks 1 0 (riccatiSum B Γ₀ ε) 1 *
    Matrix.fromBlocks 1 (sylvesterSum B Γ₀ ε) 0 1

private def linPerturbFrameInv (A₁ P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ)
    (Γ₀ : Matrix ι_f ι_f ℝ) (ε : ℝ) : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ :=
  let B := P₀⁻¹ * A₁ * P₀
  Matrix.fromBlocks 1 (-sylvesterSum B Γ₀ ε) 0 1 *
    Matrix.fromBlocks 1 0 (-riccatiSum B Γ₀ ε) 1 * P₀⁻¹

@[simp]
theorem linPerturbSlowGen_zero (A₁ P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ)
    (Γ₀ : Matrix ι_f ι_f ℝ) : linPerturbSlowGen A₁ P₀ Γ₀ 0 = 0 := by simp [linPerturbSlowGen]

@[simp]
theorem linPerturbFastGen_zero (A₁ P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ)
    (Γ₀ : Matrix ι_f ι_f ℝ) : linPerturbFastGen A₁ P₀ Γ₀ 0 = Γ₀ := by simp [linPerturbFastGen]

@[simp]
theorem linPerturbFrame_zero (A₁ P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ)
    (Γ₀ : Matrix ι_f ι_f ℝ) : linPerturbFrame A₁ P₀ Γ₀ 0 = P₀ := by
  have hX0 : riccatiSum (P₀⁻¹ * A₁ * P₀) Γ₀ 0 = 0 := by
    rw [riccatiSum, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp
  have hY0 : sylvesterSum (P₀⁻¹ * A₁ * P₀) Γ₀ 0 = 0 := by
    rw [sylvesterSum, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp
  simp [linPerturbFrame, hX0, hY0, Matrix.fromBlocks_one]

private lemma linPerturbFrame_mul_inv {P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ}
    (hP₀ : IsUnit P₀) (A₁ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ) (ε : ℝ) :
    linPerturbFrame A₁ P₀ Γ₀ ε * linPerturbFrameInv A₁ P₀ Γ₀ ε = 1 := by
  let B := P₀⁻¹ * A₁ * P₀
  have hU : Matrix.fromBlocks (1 : Matrix ι_s ι_s ℝ) (sylvesterSum B Γ₀ ε) 0
        (1 : Matrix ι_f ι_f ℝ) *
      Matrix.fromBlocks (1 : Matrix ι_s ι_s ℝ) (-sylvesterSum B Γ₀ ε) 0
        (1 : Matrix ι_f ι_f ℝ) = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hL : Matrix.fromBlocks (1 : Matrix ι_s ι_s ℝ) 0 (riccatiSum B Γ₀ ε)
        (1 : Matrix ι_f ι_f ℝ) *
      Matrix.fromBlocks (1 : Matrix ι_s ι_s ℝ) 0 (-riccatiSum B Γ₀ ε)
        (1 : Matrix ι_f ι_f ℝ) = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  calc linPerturbFrame A₁ P₀ Γ₀ ε * linPerturbFrameInv A₁ P₀ Γ₀ ε
      = P₀ * Matrix.fromBlocks 1 0 (riccatiSum B Γ₀ ε) 1 *
          (Matrix.fromBlocks 1 (sylvesterSum B Γ₀ ε) 0 1 *
            Matrix.fromBlocks 1 (-sylvesterSum B Γ₀ ε) 0 1) *
          Matrix.fromBlocks 1 0 (-riccatiSum B Γ₀ ε) 1 * P₀⁻¹ := by
        simp only [linPerturbFrame, linPerturbFrameInv, B, Matrix.mul_assoc]
    _ = P₀ * (Matrix.fromBlocks 1 0 (riccatiSum B Γ₀ ε) 1 *
          Matrix.fromBlocks 1 0 (-riccatiSum B Γ₀ ε) 1) * P₀⁻¹ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc P₀]
    _ = 1 := by rw [hL, Matrix.mul_one, mul_inv_of_isUnit hP₀]

private lemma inv_mul_linPerturbFrame {P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ}
    (hP₀ : IsUnit P₀) (A₁ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ) (ε : ℝ) :
    linPerturbFrameInv A₁ P₀ Γ₀ ε * linPerturbFrame A₁ P₀ Γ₀ ε = 1 := by
  let B := P₀⁻¹ * A₁ * P₀
  have hL : Matrix.fromBlocks (1 : Matrix ι_s ι_s ℝ) 0 (-riccatiSum B Γ₀ ε)
        (1 : Matrix ι_f ι_f ℝ) *
      Matrix.fromBlocks (1 : Matrix ι_s ι_s ℝ) 0 (riccatiSum B Γ₀ ε)
        (1 : Matrix ι_f ι_f ℝ) = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hU : Matrix.fromBlocks (1 : Matrix ι_s ι_s ℝ) (-sylvesterSum B Γ₀ ε) 0
        (1 : Matrix ι_f ι_f ℝ) *
      Matrix.fromBlocks (1 : Matrix ι_s ι_s ℝ) (sylvesterSum B Γ₀ ε) 0
        (1 : Matrix ι_f ι_f ℝ) = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  calc linPerturbFrameInv A₁ P₀ Γ₀ ε * linPerturbFrame A₁ P₀ Γ₀ ε
      = Matrix.fromBlocks 1 (-sylvesterSum B Γ₀ ε) 0 1 *
          Matrix.fromBlocks 1 0 (-riccatiSum B Γ₀ ε) 1 * (P₀⁻¹ * P₀) *
          Matrix.fromBlocks 1 0 (riccatiSum B Γ₀ ε) 1 *
          Matrix.fromBlocks 1 (sylvesterSum B Γ₀ ε) 0 1 := by
        simp only [linPerturbFrame, linPerturbFrameInv, B, Matrix.mul_assoc]
    _ = Matrix.fromBlocks 1 (-sylvesterSum B Γ₀ ε) 0 1 *
          (Matrix.fromBlocks 1 0 (-riccatiSum B Γ₀ ε) 1 *
            Matrix.fromBlocks 1 0 (riccatiSum B Γ₀ ε) 1) *
          Matrix.fromBlocks 1 (sylvesterSum B Γ₀ ε) 0 1 := by
        rw [inv_mul_of_isUnit hP₀, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hL, Matrix.mul_one, hU]

/-- When $P_0$ is invertible, `linPerturbFrame A₁ P₀ Γ₀ ε` is invertible for all $\epsilon \in
\mathbb{R}$. -/
theorem isUnit_linPerturbFrame {P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ}
    (hP₀ : IsUnit P₀) (A₁ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ) (ε : ℝ) :
    IsUnit (linPerturbFrame A₁ P₀ Γ₀ ε) :=
  ⟨⟨linPerturbFrame A₁ P₀ Γ₀ ε, linPerturbFrameInv A₁ P₀ Γ₀ ε,
    linPerturbFrame_mul_inv hP₀ A₁ Γ₀ ε, inv_mul_linPerturbFrame hP₀ A₁ Γ₀ ε⟩, rfl⟩

private lemma linPerturbFrame_inv_eq {P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ}
    (hP₀ : IsUnit P₀) (A₁ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ) (Γ₀ : Matrix ι_f ι_f ℝ) (ε : ℝ) :
    (linPerturbFrame A₁ P₀ Γ₀ ε)⁻¹ = linPerturbFrameInv A₁ P₀ Γ₀ ε := by
  calc (linPerturbFrame A₁ P₀ Γ₀ ε)⁻¹
      = (linPerturbFrameInv A₁ P₀ Γ₀ ε * linPerturbFrame A₁ P₀ Γ₀ ε) *
          (linPerturbFrame A₁ P₀ Γ₀ ε)⁻¹ := by
        rw [inv_mul_linPerturbFrame hP₀ A₁ Γ₀ ε, Matrix.one_mul]
    _ = linPerturbFrameInv A₁ P₀ Γ₀ ε *
          (linPerturbFrame A₁ P₀ Γ₀ ε * (linPerturbFrame A₁ P₀ Γ₀ ε)⁻¹) := by
        rw [Matrix.mul_assoc]
    _ = linPerturbFrameInv A₁ P₀ Γ₀ ε := by
        rw [mul_inv_of_isUnit (isUnit_linPerturbFrame hP₀ A₁ Γ₀ ε), Matrix.mul_one]

/-- **Explicit Analytic Slow–Fast Block-Diagonalization**: on $|\epsilon| < \epsilon_0$, the
explicit families `linPerturbFrame`, `linPerturbSlowGen`, and `linPerturbFastGen` (together with
`(linPerturbFrame ·)⁻¹`) are real-analytic, block-diagonalize $A_0 + \epsilon A_1$, and satisfy
uniform Hurwitz exponential decay. -/
theorem exists_threshold_linPerturb
    {A₀ A₁ P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ} (hP₀ : IsUnit P₀)
    {Γ₀ : Matrix ι_f ι_f ℝ} (hΓ₀ : Γ₀.IsHurwitzStable)
    (hA₀ : A₀ = P₀ * Matrix.fromBlocks 0 0 0 Γ₀ * P₀⁻¹) :
    let P := linPerturbFrame A₁ P₀ Γ₀
    let Δ := linPerturbSlowGen A₁ P₀ Γ₀
    let Γ := linPerturbFastGen A₁ P₀ Γ₀
    ∃ ε₀ > 0, ∃ K > 0, ∃ C_fast > 0, ∃ γ > 0,
      P 0 = P₀ ∧ Δ 0 = 0 ∧ Γ 0 = Γ₀ ∧
      ∀ ε : ℝ, |ε| < ε₀ →
        AnalyticAt ℝ P ε ∧ AnalyticAt ℝ (fun x ↦ (P x)⁻¹) ε ∧
        AnalyticAt ℝ Δ ε ∧ AnalyticAt ℝ Γ ε ∧ IsUnit (P ε) ∧ (Γ ε).IsHurwitzStable ∧
        (∀ t : ℝ, 0 ≤ t →
          ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ ε))‖ ≤ K * Real.exp (-γ * t)) ∧
        A₀ + ε • A₁ = P ε * Matrix.fromBlocks (Δ ε) 0 0 (Γ ε) * (P ε)⁻¹ ∧
        (∀ t : ℝ, 0 ≤ t → ∀ ξ ∈ fastInvariantSubspace (P ε),
          ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (A₀ + ε • A₁)) ξ‖ ≤
            C_fast * Real.exp (-γ * t) * ‖ξ‖) := by
  have hΓ₀_unit : IsUnit Γ₀ := isUnit_of_isHurwitzStable hΓ₀
  obtain ⟨K₀, hK₀, α₀, hα₀, hdec₀⟩ := exists_norm_exp_toEuclideanCLM_le_of_isHurwitzStable hΓ₀
  let B := P₀⁻¹ * A₁ * P₀
  obtain ⟨M_X, hM_X, K_X, hK_X1, hXbd⟩ := exists_riccatiSeq_bound B Γ₀
  obtain ⟨M_Y, hM_Y, K_Y, hK_Y_ge, hYbd⟩ := exists_sylvesterSeq_bound B Γ₀ hM_X hK_X1 hXbd
  have hK_X : 0 < K_X := lt_of_lt_of_le zero_lt_one hK_X1
  have hK_Y : 0 < K_Y := lt_of_lt_of_le hK_X hK_Y_ge
  let C_pert : ℝ := ‖B.toBlocks₂₂‖ + M_X * ‖B.toBlocks₁₂‖
  let ε₂ : ℝ := (α₀ / 2) / (K₀ * C_pert + 1)
  let ε₀ : ℝ := min (2 * K_Y)⁻¹ ε₂
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by dsimp [ε₂, C_pert]; positivity)
  let C_LX : ℝ := ‖(1 : Matrix ι_s ι_s ℝ)‖ + 0 + M_X + ‖(1 : Matrix ι_f ι_f ℝ)‖
  let C_UY : ℝ := ‖(1 : Matrix ι_s ι_s ℝ)‖ + M_Y + 0 + ‖(1 : Matrix ι_f ι_f ℝ)‖
  let C_P : ℝ := ‖P₀‖ * C_LX * C_UY + 1
  let C_Pinv : ℝ := C_UY * C_LX * ‖P₀⁻¹‖ + 1
  let C_fast : ℝ := C_P * K₀ * C_Pinv
  refine ⟨ε₀, hε₀_pos, K₀, hK₀, C_fast, by dsimp [C_fast, C_P, C_Pinv, C_LX, C_UY]; positivity,
    α₀ / 2, by positivity, linPerturbFrame_zero A₁ P₀ Γ₀, linPerturbSlowGen_zero A₁ P₀ Γ₀,
    linPerturbFastGen_zero A₁ P₀ Γ₀, fun ε hε ↦ ?_⟩
  have hε_le_KY : |ε| ≤ (2 * K_Y)⁻¹ := hε.le.trans (min_le_left _ _)
  have hε_le_KX : |ε| ≤ (2 * K_X)⁻¹ := hε_le_KY.trans (inv_anti₀ (by positivity) (by linarith))
  have hε_lt_KY : |ε| < K_Y⁻¹ := lt_of_le_of_lt hε_le_KY (inv_strictAnti₀ hK_Y (by linarith))
  have hε_lt_KX : |ε| < K_X⁻¹ := lt_of_le_of_lt hε_le_KX (inv_strictAnti₀ hK_X (by linarith))
  have hanX := analyticAt_tsum_pow_smul_of_bound hK_X hXbd hε_lt_KX
  have hanY := analyticAt_tsum_pow_smul_of_bound hK_Y hYbd hε_lt_KY
  have hanΔ : AnalyticAt ℝ (linPerturbSlowGen A₁ P₀ Γ₀) ε :=
    ((analyticAt_id (𝕜 := ℝ) (z := ε)).smul analyticAt_const).add
      ((analyticAt_id (𝕜 := ℝ) (z := ε)).smul (analyticAt_matMul analyticAt_const hanX))
  have hanΓ : AnalyticAt ℝ (linPerturbFastGen A₁ P₀ Γ₀) ε :=
    (analyticAt_const.add ((analyticAt_id (𝕜 := ℝ) (z := ε)).smul analyticAt_const)).sub
      ((analyticAt_id (𝕜 := ℝ) (z := ε)).smul (analyticAt_matMul hanX analyticAt_const))
  have hanP : AnalyticAt ℝ (linPerturbFrame A₁ P₀ Γ₀) ε :=
    analyticAt_matMul
      (analyticAt_matMul analyticAt_const
        (analyticAt_fromBlocks analyticAt_const analyticAt_const hanX analyticAt_const))
      (analyticAt_fromBlocks analyticAt_const hanY analyticAt_const analyticAt_const)
  have hanPinv : AnalyticAt ℝ (fun x ↦ (linPerturbFrame A₁ P₀ Γ₀ x)⁻¹) ε :=
    (analyticAt_matMul
      (analyticAt_matMul
        (analyticAt_fromBlocks analyticAt_const hanY.neg analyticAt_const analyticAt_const)
        (analyticAt_fromBlocks analyticAt_const analyticAt_const hanX.neg analyticAt_const))
      analyticAt_const).congr
      (Filter.Eventually.of_forall fun x ↦ (linPerturbFrame_inv_eq hP₀ A₁ Γ₀ x).symm)
  have hX_norm_le : ‖riccatiSum B Γ₀ ε‖ ≤ M_X := by
    have hsub := norm_tsum_pow_smul_sub_zero_le hK_X hXbd hε_le_KX
    rw [riccatiSeq_zero, sub_zero] at hsub
    exact hsub.trans
      ((mul_le_mul_of_nonneg_left hε_le_KX (by positivity)).trans_eq (by field_simp))
  have hY_norm_le : ‖sylvesterSum B Γ₀ ε‖ ≤ M_Y := by
    have hsub := norm_tsum_pow_smul_sub_zero_le hK_Y hYbd hε_le_KY
    rw [sylvesterSeq_zero, sub_zero] at hsub
    exact hsub.trans
      ((mul_le_mul_of_nonneg_left hε_le_KY (by positivity)).trans_eq (by field_simp))
  have hΓ_pert_le : K₀ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (linPerturbFastGen A₁ P₀ Γ₀ ε - Γ₀)‖ ≤ α₀ / 2 := by
    have hdiff : linPerturbFastGen A₁ P₀ Γ₀ ε - Γ₀ =
        ε • (B.toBlocks₂₂ - riccatiSum B Γ₀ ε * B.toBlocks₁₂) := by
      simp only [linPerturbFastGen, smul_sub]; abel
    have hfnorm : ‖linPerturbFastGen A₁ P₀ Γ₀ ε - Γ₀‖ ≤ |ε| * C_pert := by
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg ε)
      exact add_le_add le_rfl ((Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_right hX_norm_le (norm_nonneg _)))
    have hop := (opNorm_toEuclideanCLM_le _).trans hfnorm
    have hε_lt2 : |ε| ≤ ε₂ := hε.le.trans (min_le_right _ _)
    have hden_pos : 0 < K₀ * C_pert + 1 := by dsimp [C_pert]; positivity
    calc K₀ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (linPerturbFastGen A₁ P₀ Γ₀ ε - Γ₀)‖
        ≤ (K₀ * C_pert) * |ε| :=
          (mul_le_mul_of_nonneg_left hop hK₀.le).trans_eq (by ring)
      _ ≤ (K₀ * C_pert + 1) * ε₂ :=
          mul_le_mul (by linarith) hε_lt2 (abs_nonneg ε) hden_pos.le
      _ = α₀ / 2 := mul_div_cancel₀ _ hden_pos.ne'
  have hΓ_decay : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (linPerturbFastGen A₁ P₀ Γ₀ ε))‖ ≤
        K₀ * Real.exp (-(α₀ / 2) * t) := fun t ht ↦ by
    have hsplit : Matrix.toEuclideanCLM (𝕜 := ℝ) (linPerturbFastGen A₁ P₀ Γ₀ ε) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀ +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (linPerturbFastGen A₁ P₀ Γ₀ ε - Γ₀) := by
      rw [← map_add, add_sub_cancel]
    rw [hsplit]
    exact (norm_exp_add_le_of_exp_decay hK₀ hdec₀ ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hK₀.le)
  have hP_unit := isUnit_linPerturbFrame hP₀ A₁ Γ₀ ε
  have hBlockDiag : A₀ + ε • A₁ = linPerturbFrame A₁ P₀ Γ₀ ε *
      Matrix.fromBlocks (linPerturbSlowGen A₁ P₀ Γ₀ ε) 0 0
        (linPerturbFastGen A₁ P₀ Γ₀ ε) * (linPerturbFrame A₁ P₀ Γ₀ ε)⁻¹ := by
    have hRic := riccatiSum_eq hΓ₀_unit hK_X hXbd hε_lt_KX
    have hSyl := sylvesterSum_eq hΓ₀_unit hM_X hK_X hK_Y_ge hXbd hYbd hε_lt_KY
    have hstep0 : (A₀ + ε • A₁) * P₀ = P₀ * Matrix.fromBlocks (ε • B.toBlocks₁₁)
        (ε • B.toBlocks₁₂) (ε • B.toBlocks₂₁) (Γ₀ + ε • B.toBlocks₂₂) := by
      have hA₁P₀ : A₁ * P₀ = P₀ * B := by
        calc A₁ * P₀ = (P₀ * P₀⁻¹) * A₁ * P₀ := by rw [mul_inv_of_isUnit hP₀, Matrix.one_mul]
          _ = P₀ * B := by dsimp only [B]; simp only [Matrix.mul_assoc]
      have hA₀P₀ : A₀ * P₀ = P₀ * Matrix.fromBlocks 0 0 0 Γ₀ := by
        rw [hA₀, Matrix.mul_assoc, inv_mul_of_isUnit hP₀, Matrix.mul_one]
      rw [Matrix.add_mul, Matrix.smul_mul, hA₀P₀, hA₁P₀, ← Matrix.mul_smul, ← Matrix.mul_add]
      congr 1; conv_lhs => rw [← Matrix.fromBlocks_toBlocks B]
      ext (_ | _) (_ | _) <;> simp
    have hstep1 : Matrix.fromBlocks (ε • B.toBlocks₁₁) (ε • B.toBlocks₁₂)
          (ε • B.toBlocks₂₁) (Γ₀ + ε • B.toBlocks₂₂) *
          Matrix.fromBlocks 1 0 (riccatiSum B Γ₀ ε) 1 =
        Matrix.fromBlocks 1 0 (riccatiSum B Γ₀ ε) 1 *
          Matrix.fromBlocks (linPerturbSlowGen A₁ P₀ Γ₀ ε) (ε • B.toBlocks₁₂)
            0 (linPerturbFastGen A₁ P₀ Γ₀ ε) := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      congr 1
      · simp [linPerturbSlowGen, B]
      · simp
      · dsimp only [linPerturbSlowGen, B] at hRic ⊢
        simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, add_zero, ← Matrix.mul_assoc]
        exact eq_of_sub_eq_zero (by convert hRic using 1; abel)
      · dsimp only [linPerturbFastGen, B]
        simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, zero_add, Matrix.mul_smul]
        abel
    have hstep2 : Matrix.fromBlocks (linPerturbSlowGen A₁ P₀ Γ₀ ε) (ε • B.toBlocks₁₂)
          0 (linPerturbFastGen A₁ P₀ Γ₀ ε) * Matrix.fromBlocks 1 (sylvesterSum B Γ₀ ε) 0 1 =
        Matrix.fromBlocks 1 (sylvesterSum B Γ₀ ε) 0 1 *
          Matrix.fromBlocks (linPerturbSlowGen A₁ P₀ Γ₀ ε) 0 0
            (linPerturbFastGen A₁ P₀ Γ₀ ε) := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      congr 1
      · simp
      · dsimp only [linPerturbSlowGen, linPerturbFastGen, B] at hSyl ⊢
        simp only [Matrix.mul_one, Matrix.mul_zero, zero_add]
        rw [← hSyl]; abel
      · simp
      · simp
    have hAP : (A₀ + ε • A₁) * linPerturbFrame A₁ P₀ Γ₀ ε =
        linPerturbFrame A₁ P₀ Γ₀ ε * Matrix.fromBlocks (linPerturbSlowGen A₁ P₀ Γ₀ ε) 0 0
          (linPerturbFastGen A₁ P₀ Γ₀ ε) := by
      calc (A₀ + ε • A₁) * linPerturbFrame A₁ P₀ Γ₀ ε
          = ((A₀ + ε • A₁) * P₀) * Matrix.fromBlocks 1 0 (riccatiSum B Γ₀ ε) 1 *
              Matrix.fromBlocks 1 (sylvesterSum B Γ₀ ε) 0 1 := by
            simp only [linPerturbFrame, B, Matrix.mul_assoc]
        _ = P₀ * (Matrix.fromBlocks (ε • B.toBlocks₁₁) (ε • B.toBlocks₁₂)
              (ε • B.toBlocks₂₁) (Γ₀ + ε • B.toBlocks₂₂) *
              Matrix.fromBlocks 1 0 (riccatiSum B Γ₀ ε) 1) *
              Matrix.fromBlocks 1 (sylvesterSum B Γ₀ ε) 0 1 := by rw [hstep0, Matrix.mul_assoc P₀]
        _ = P₀ * Matrix.fromBlocks 1 0 (riccatiSum B Γ₀ ε) 1 *
              (Matrix.fromBlocks (linPerturbSlowGen A₁ P₀ Γ₀ ε) (ε • B.toBlocks₁₂)
                0 (linPerturbFastGen A₁ P₀ Γ₀ ε) *
                Matrix.fromBlocks 1 (sylvesterSum B Γ₀ ε) 0 1) := by
            rw [hstep1]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hstep2]; simp only [linPerturbFrame, B, Matrix.mul_assoc]
    calc A₀ + ε • A₁
        = (A₀ + ε • A₁) * (linPerturbFrame A₁ P₀ Γ₀ ε * (linPerturbFrame A₁ P₀ Γ₀ ε)⁻¹) := by
          rw [mul_inv_of_isUnit hP_unit, Matrix.mul_one]
      _ = ((A₀ + ε • A₁) * linPerturbFrame A₁ P₀ Γ₀ ε) * (linPerturbFrame A₁ P₀ Γ₀ ε)⁻¹ := by
          rw [Matrix.mul_assoc]
      _ = _ := by rw [hAP]
  have hLX_le : ‖(Matrix.fromBlocks 1 0 (riccatiSum B Γ₀ ε) 1 :
      Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ)‖ ≤ C_LX := by
    have h := frobenius_norm_fromBlocks_le (1 : Matrix ι_s ι_s ℝ) 0 (riccatiSum B Γ₀ ε)
      (1 : Matrix ι_f ι_f ℝ)
    simp only [norm_zero] at h; dsimp [C_LX]; linarith
  have hUY_le : ‖(Matrix.fromBlocks 1 (sylvesterSum B Γ₀ ε) 0 1 :
      Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ)‖ ≤ C_UY := by
    have h := frobenius_norm_fromBlocks_le (1 : Matrix ι_s ι_s ℝ) (sylvesterSum B Γ₀ ε) 0
      (1 : Matrix ι_f ι_f ℝ)
    simp only [norm_zero] at h; dsimp [C_UY]; linarith
  have hLX_neg_le : ‖(Matrix.fromBlocks 1 0 (-riccatiSum B Γ₀ ε) 1 :
      Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ)‖ ≤ C_LX := by
    have h := frobenius_norm_fromBlocks_le (1 : Matrix ι_s ι_s ℝ) 0 (-riccatiSum B Γ₀ ε)
      (1 : Matrix ι_f ι_f ℝ)
    simp only [norm_zero, norm_neg] at h; dsimp [C_LX]; linarith
  have hUY_neg_le : ‖(Matrix.fromBlocks 1 (-sylvesterSum B Γ₀ ε) 0 1 :
      Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ)‖ ≤ C_UY := by
    have h := frobenius_norm_fromBlocks_le (1 : Matrix ι_s ι_s ℝ) (-sylvesterSum B Γ₀ ε) 0
      (1 : Matrix ι_f ι_f ℝ)
    simp only [norm_zero, norm_neg] at h; dsimp [C_UY]; linarith
  have hP_op_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (linPerturbFrame A₁ P₀ Γ₀ ε)‖ ≤ C_P := by
    have hfn : ‖linPerturbFrame A₁ P₀ Γ₀ ε‖ ≤ ‖P₀‖ * C_LX * C_UY :=
      (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul ((Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_left hLX_le (norm_nonneg _))) hUY_le (norm_nonneg _)
        (by dsimp [C_LX]; positivity))
    exact (opNorm_toEuclideanCLM_le _).trans (hfn.trans (by dsimp [C_P]; linarith))
  have hPinv_op_le :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (linPerturbFrame A₁ P₀ Γ₀ ε)⁻¹‖ ≤ C_Pinv := by
    rw [linPerturbFrame_inv_eq hP₀ A₁ Γ₀ ε]
    have hfn : ‖linPerturbFrameInv A₁ P₀ Γ₀ ε‖ ≤ C_UY * C_LX * ‖P₀⁻¹‖ :=
      (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
        ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul hUY_neg_le hLX_neg_le (norm_nonneg _)
          (by dsimp [C_UY]; positivity))) (norm_nonneg _))
    exact (opNorm_toEuclideanCLM_le _).trans (hfn.trans (by dsimp [C_Pinv]; linarith))
  have hfast_sub_decay : ∀ t : ℝ, 0 ≤ t →
      ∀ ξ ∈ fastInvariantSubspace (linPerturbFrame A₁ P₀ Γ₀ ε),
        ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (A₀ + ε • A₁)) ξ‖ ≤
          C_fast * Real.exp (-(α₀ / 2) * t) * ‖ξ‖ := by
    intro t ht ξ hξ
    rw [mem_fastInvariantSubspace_iff] at hξ
    rcases hξ with ⟨x_f, rfl⟩
    rw [exp_toEuclideanCLM_fastCoordEmbed hP_unit hBlockDiag t x_f]
    have hxf_norm : ‖x_f‖ ≤ C_Pinv * ‖fastCoordEmbed (linPerturbFrame A₁ P₀ Γ₀ ε) x_f‖ := by
      have hid : embedFastZero x_f = Matrix.toEuclideanCLM (𝕜 := ℝ) (linPerturbFrame A₁ P₀ Γ₀ ε)⁻¹
          (fastCoordEmbed (linPerturbFrame A₁ P₀ Γ₀ ε) x_f) := by
        rw [fastCoordEmbed_apply, toEuclideanCLM_inv_apply hP_unit]; rfl
      calc ‖x_f‖ = ‖embedFastZero (ι_s := ι_s) x_f‖ := (norm_embedFastZero x_f).symm
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (linPerturbFrame A₁ P₀ Γ₀ ε)⁻¹
              (fastCoordEmbed (linPerturbFrame A₁ P₀ Γ₀ ε) x_f)‖ := by rw [hid]
        _ ≤ C_Pinv * ‖fastCoordEmbed (linPerturbFrame A₁ P₀ Γ₀ ε) x_f‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hPinv_op_le (norm_nonneg _))
    let y_f := NormedSpace.exp
      (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (linPerturbFastGen A₁ P₀ Γ₀ ε)) x_f
    calc ‖fastCoordEmbed (linPerturbFrame A₁ P₀ Γ₀ ε) y_f‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (linPerturbFrame A₁ P₀ Γ₀ ε)‖ * ‖y_f‖ := by
          change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (linPerturbFrame A₁ P₀ Γ₀ ε)
            (embedFastZero (ι_s := ι_s) y_f)‖ ≤ _
          simpa only [norm_embedFastZero] using
            ContinuousLinearMap.le_opNorm
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (linPerturbFrame A₁ P₀ Γ₀ ε))
              (embedFastZero (ι_s := ι_s) y_f)
      _ ≤ C_P * (K₀ * Real.exp (-(α₀ / 2) * t) * ‖x_f‖) :=
          mul_le_mul hP_op_le ((ContinuousLinearMap.le_opNorm _ x_f).trans
            (mul_le_mul_of_nonneg_right (hΓ_decay t ht) (norm_nonneg x_f)))
            (norm_nonneg _) (by dsimp [C_P, C_LX, C_UY]; positivity)
      _ ≤ C_P * (K₀ * Real.exp (-(α₀ / 2) * t) *
            (C_Pinv * ‖fastCoordEmbed (linPerturbFrame A₁ P₀ Γ₀ ε) x_f‖)) := by gcongr
      _ = C_fast * Real.exp (-(α₀ / 2) * t) *
            ‖fastCoordEmbed (linPerturbFrame A₁ P₀ Γ₀ ε) x_f‖ := by dsimp [C_fast]; ring
  exact ⟨hanP, hanPinv, hanΔ, hanΓ, hP_unit,
    isHurwitzStable_of_norm_exp_toEuclideanCLM_le hK₀ (by positivity) hΓ_decay,
    hΓ_decay, hBlockDiag, hfast_sub_decay⟩

/-- **Analytic Slow–Fast Block Decomposition for Linear Singular Perturbations**: if
$A_0 = P_0\,\mathrm{diag}(0, \Gamma_0)\,P_0^{-1}$ with $P_0$ invertible and $\Gamma_0$ Hurwitz
stable, there exist real-analytic families $P(\epsilon)$, $\Delta(\epsilon)$, and
$\Gamma(\epsilon)$ on $|\epsilon| < \epsilon_0$ with $P(0) = P_0$, $\Delta(0) = 0$, and
$\Gamma(0) = \Gamma_0$ block-diagonalizing $A_0 + \epsilon A_1$ into a $|\iota_s|$-dimensional
slow subspace governed by $\exp(t\Delta(\epsilon))$ and a $|\iota_f|$-dimensional exponentially
stable fast subspace governed by $\exp(t\Gamma(\epsilon))$. -/
theorem exists_analytic_slow_fast_blockDiag
    {A₀ A₁ P₀ : Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ} (hP₀ : IsUnit P₀)
    {Γ₀ : Matrix ι_f ι_f ℝ} (hΓ₀ : Γ₀.IsHurwitzStable)
    (hA₀ : A₀ = P₀ * Matrix.fromBlocks 0 0 0 Γ₀ * P₀⁻¹) :
    ∃ (P : ℝ → Matrix (ι_s ⊕ ι_f) (ι_s ⊕ ι_f) ℝ)
      (Δ : ℝ → Matrix ι_s ι_s ℝ) (Γ : ℝ → Matrix ι_f ι_f ℝ)
      (ε₀ K C_fast γ : ℝ),
      0 < ε₀ ∧ 0 < K ∧ 0 < C_fast ∧ 0 < γ ∧
      P 0 = P₀ ∧ Δ 0 = 0 ∧ Γ 0 = Γ₀ ∧
      ∀ ε : ℝ, |ε| < ε₀ →
        AnalyticAt ℝ P ε ∧ AnalyticAt ℝ (fun x ↦ (P x)⁻¹) ε ∧
        AnalyticAt ℝ Δ ε ∧ AnalyticAt ℝ Γ ε ∧
        IsUnit (P ε) ∧ (Γ ε).IsHurwitzStable ∧
        (∀ t : ℝ, 0 ≤ t →
          ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ ε))‖ ≤ K * Real.exp (-γ * t)) ∧
        A₀ + ε • A₁ = P ε * Matrix.fromBlocks (Δ ε) 0 0 (Γ ε) * (P ε)⁻¹ ∧
        Module.finrank ℝ (slowInvariantSubspace (P ε)) = Fintype.card ι_s ∧
        Module.finrank ℝ (fastInvariantSubspace (P ε)) = Fintype.card ι_f ∧
        IsCompl (slowInvariantSubspace (P ε)) (fastInvariantSubspace (P ε)) ∧
        (∀ t : ℝ, ∀ x_s : EuclideanSpace ℝ ι_s,
          NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (A₀ + ε • A₁))
              (slowCoordEmbed (P ε) x_s) =
            slowCoordEmbed (P ε)
              (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (Δ ε)) x_s)) ∧
        (∀ t : ℝ, ∀ x_f : EuclideanSpace ℝ ι_f,
          NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (A₀ + ε • A₁))
              (fastCoordEmbed (P ε) x_f) =
            fastCoordEmbed (P ε)
              (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ ε)) x_f)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ ξ ∈ fastInvariantSubspace (P ε),
          ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) (A₀ + ε • A₁)) ξ‖ ≤
            C_fast * Real.exp (-γ * t) * ‖ξ‖) := by
  obtain ⟨ε₀, hε₀, K, hK, C_fast, hCf, γ, hγ, hP0, hΔ0, hΓ0, hall⟩ :=
    exists_threshold_linPerturb hP₀ hΓ₀ hA₀
  refine ⟨linPerturbFrame A₁ P₀ Γ₀, linPerturbSlowGen A₁ P₀ Γ₀, linPerturbFastGen A₁ P₀ Γ₀,
    ε₀, K, C_fast, γ, hε₀, hK, hCf, hγ, hP0, hΔ0, hΓ0, fun ε hε ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, hPu, h6, h7, hbd, h9⟩ := hall ε hε
  exact ⟨h1, h2, h3, h4, hPu, h6, h7, hbd, finrank_slowInvariantSubspace hPu,
    finrank_fastInvariantSubspace hPu, isCompl_slowInvariantSubspace_fastInvariantSubspace hPu,
    exp_toEuclideanCLM_slowCoordEmbed hPu hbd, exp_toEuclideanCLM_fastCoordEmbed hPu hbd, h9⟩

end AnalyticBlockDiagonalization

/-! ### Non-degenerate `Fin 1 ⊕ Fin 1` witness -/

section WitnessExample

/-- Non-identity shear frame $P_0 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ on
`Fin 1 ⊕ Fin 1`. -/
def exampleShearFrame : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 1 0 1

/-- Hurwitz-stable fast $1 \times 1$ block $\Gamma_0 = -I_1$. -/
def exampleFastBlock : Matrix (Fin 1) (Fin 1) ℝ := -1

/-- Non-diagonal unperturbed slow-fast matrix $A_0 = P_0\,\mathrm{diag}(0, -1)\,P_0^{-1}$. -/
def exampleUnperturbedMat : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  exampleShearFrame * Matrix.fromBlocks 0 0 0 exampleFastBlock * exampleShearFrame⁻¹

/-- Off-diagonal coupling perturbation $A_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def examplePerturbMat : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 1 1 0

/-- Joint non-vacuity witness on `Fin 1 ⊕ Fin 1`: `exampleShearFrame` ($P_0 \ne I$),
`exampleFastBlock` ($\Gamma_0 = -1$), `exampleUnperturbedMat`, and `examplePerturbMat` ($A_0 A_1
\ne A_1 A_0$) jointly satisfy all hypotheses of `exists_analytic_slow_fast_blockDiag` with
one-dimensional slow and fast invariant subspaces. -/
theorem exists_analytic_slow_fast_blockDiag_fin_one_witness :
    exampleShearFrame ≠ 1 ∧
    exampleUnperturbedMat * examplePerturbMat ≠ examplePerturbMat * exampleUnperturbedMat ∧
    IsUnit exampleShearFrame ∧
    exampleFastBlock.IsHurwitzStable ∧
    (∃ (P : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (Δ : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (Γ : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (ε₀ K C_fast γ : ℝ),
      0 < ε₀ ∧ 0 < K ∧ 0 < C_fast ∧ 0 < γ ∧
      P 0 = exampleShearFrame ∧ Δ 0 = 0 ∧ Γ 0 = exampleFastBlock ∧
      ∀ ε : ℝ, |ε| < ε₀ →
        AnalyticAt ℝ P ε ∧ IsUnit (P ε) ∧ (Γ ε).IsHurwitzStable ∧
        exampleUnperturbedMat + ε • examplePerturbMat =
          P ε * Matrix.fromBlocks (Δ ε) 0 0 (Γ ε) * (P ε)⁻¹ ∧
        Module.finrank ℝ (slowInvariantSubspace (P ε)) = 1 ∧
        Module.finrank ℝ (fastInvariantSubspace (P ε)) = 1) := by
  let P₀_inv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 (-1) 0 1
  have hmul1 : exampleShearFrame * P₀_inv = 1 := by
    dsimp [exampleShearFrame, P₀_inv]
    rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hmul2 : P₀_inv * exampleShearFrame = 1 := by
    dsimp [exampleShearFrame, P₀_inv]
    rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hP₀ : IsUnit exampleShearFrame := ⟨⟨exampleShearFrame, P₀_inv, hmul1, hmul2⟩, rfl⟩
  have hP₀_inv_eq : exampleShearFrame⁻¹ = P₀_inv := by
    calc exampleShearFrame⁻¹ = (P₀_inv * exampleShearFrame) * exampleShearFrame⁻¹ := by
          rw [hmul2, Matrix.one_mul]
      _ = P₀_inv * (exampleShearFrame * exampleShearFrame⁻¹) := by rw [Matrix.mul_assoc]
      _ = P₀_inv := by rw [mul_inv_of_isUnit hP₀, Matrix.mul_one]
  have hne1 : exampleShearFrame ≠ 1 := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
      M (Sum.inl 0) (Sum.inr 0)) h
    simp [exampleShearFrame] at h01
  have hA₀_eq : exampleUnperturbedMat = Matrix.fromBlocks 0 (-1) 0 (-1) := by
    rw [show exampleUnperturbedMat = exampleShearFrame *
          Matrix.fromBlocks 0 0 0 exampleFastBlock * exampleShearFrame⁻¹ from rfl,
      hP₀_inv_eq]
    dsimp [exampleShearFrame, exampleFastBlock, P₀_inv]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  have hncomm :
      exampleUnperturbedMat * examplePerturbMat ≠ examplePerturbMat * exampleUnperturbedMat := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
      M (Sum.inl 0) (Sum.inl 0)) h
    rw [hA₀_eq] at h00; dsimp [examplePerturbMat] at h00
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h00; simp at h00
  have hΓ₀ : exampleFastBlock.IsHurwitzStable := by
    rw [← Matrix.isHurwitzStable_toEuclideanCLM_iff]
    have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) exampleFastBlock =
        -(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
      ext x i; simp [exampleFastBlock]
    rw [heq]; exact ContinuousLinearMap.isHurwitzStable_neg_id
  obtain ⟨P, Δ, Γ, ε₀, K, C_fast, γ, hε₀, hK, hCf, hγ, hP0, hΔ0, hΓ0, hall⟩ :=
    exists_analytic_slow_fast_blockDiag (A₀ := exampleUnperturbedMat) (A₁ := examplePerturbMat)
      hP₀ hΓ₀ rfl
  refine ⟨hne1, hncomm, hP₀, hΓ₀, P, Δ, Γ, ε₀, K, C_fast, γ, hε₀, hK, hCf, hγ, hP0, hΔ0, hΓ0,
    fun ε hε ↦ ?_⟩
  obtain ⟨hanP, _, _, _, hPu, hΓh, _, hbd, hds, hdf, _⟩ := hall ε hε
  exact ⟨hanP, hPu, hΓh, hbd, by simpa using hds, by simpa using hdf⟩

end WitnessExample

end Papers.arxiv_2303_17308
