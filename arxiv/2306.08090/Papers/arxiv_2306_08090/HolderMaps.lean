module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningshan Wang, Reza Hamrah, Amit K. Sanyal,
   Mark N. Glauser, "Geometric Active Disturbance Rejection Control of Rotorcraft on $SE(3)$
   with Fast Finite-Time Stability", arXiv:2306.08090, https://arxiv.org/abs/2306.08090v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2306_08090.PowerAndNoiseBounds

/-!
# Hölder Nonlinearities, Jacobian Spectral Bounds, and Euclidean Norm API

Under standard Lean axioms, this module formalizes the Euclidean 2-norm wrapper `euclidNorm` on
`ι → ℝ` (via `WithLp.toLp 2`), Rayleigh-quotient extremal eigenvalue characterizations, and the
Hölder-continuous vector fields $\phi_1, \phi_2 : \mathbb{R}^n \to \mathbb{R}^n$ together with
their Jacobian $\phi_1'(e_1)$ and Properties 1 and 2 from Section III of Wang, Hamrah, Sanyal, and
Glauser (`arXiv:2306.08090v1`).

## Main declarations

* `Papers.arxiv_2306_08090.euclidNorm`: canonical Euclidean 2-norm on `ι → ℝ` (`WithLp.toLp 2`).
* `Papers.arxiv_2306_08090.minEigenvalue_eq_of_rayleigh`,
  `Papers.arxiv_2306_08090.maxEigenvalue_eq_of_rayleigh`: Rayleigh characterizations of extremal
  eigenvalues of real symmetric matrices.
* `Papers.arxiv_2306_08090.holderPhi1`, `Papers.arxiv_2306_08090.holderPhi2`,
  `Papers.arxiv_2306_08090.holderPhi1Jacobian`: Hölder vector fields $\phi_1, \phi_2$ and
  Jacobian $\phi_1'$.
* `Papers.arxiv_2306_08090.continuous_holderPhi1`,
  `Papers.arxiv_2306_08090.continuous_holderPhi2`: global continuity of $\phi_1, \phi_2$ on
  $\mathbb{R}^n$.
* `Papers.arxiv_2306_08090.hasDerivWithinAt_holderPhi1`,
  `Papers.arxiv_2306_08090.holderPhi1Jacobian_mulVec_holderPhi1`: Property 1
  ($\mathrm{d}\phi_1/\mathrm{d}e_1 = \phi_1'$ and $\phi_2 = \phi_1' \phi_1$).
* `Papers.arxiv_2306_08090.posDef_holderPhi1Jacobian`,
  `Papers.arxiv_2306_08090.minEigenvalue_holderPhi1Jacobian`,
  `Papers.arxiv_2306_08090.maxEigenvalue_holderPhi1Jacobian_le`,
  `Papers.arxiv_2306_08090.maxEigenvalue_holderPhi1Jacobian_eq`: Property 2 (positive
  definiteness and extremal eigenvalues of $\phi_1'(e_1)$).

## Source correspondence

* `IEEE_TCST_FFTSESO.tex`, Section III (`\eqref{eqn:phi1phi2}`,
  `\eqref{eqn:Property1A}`–`\eqref{eqn:Property2B min}`, lines 191–254).

## Formalization Notes

* Equation `\eqref{eqn:Property2B max}` states $\lambda_{\max}\{\phi_1'(e_1)\} = k_3 +
  (e_1^\top e_1)^{\frac{1-p}{3p-2}}$ for $e_1 \in \mathbb{R}^n$: the upper bound holds for all
  $n \ge 1$ (`maxEigenvalue_holderPhi1Jacobian_le`), while exact equality holds for $n \ge 2$
  (`maxEigenvalue_holderPhi1Jacobian_eq`). When $n = 1$ and $e_1 \ne 0$, the rank-one projection
  $e_1 e_1^\top / (e_1^\top e_1)$ equals $I_1$, so the sole eigenvalue is
  $k_3 + (e_1^\top e_1)^{\frac{1-p}{3p-2}} \frac{p}{3p-2}$ (`holderPhi1Jacobian_fin_one_eq_smul`),
  giving $\lambda_{\max}\{\phi_1'(e_1)\} < k_3 + (e_1^\top e_1)^{\frac{1-p}{3p-2}}$
  (`maxEigenvalue_holderPhi1Jacobian_fin_one_lt`).
-/

public section

open Set Filter Topology Real Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2306_08090

/-! ### Canonical Euclidean 2-norm and Rayleigh extremal eigenvalue characterizations -/

section EuclidNorm

variable {ι : Type*} [Fintype ι]

/-- Canonical Euclidean 2-norm `‖WithLp.toLp 2 x‖ = √(x ⬝ᵥ x)` on `ι → ℝ`. -/
noncomputable def euclidNorm (x : ι → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖

/-- Definitional unfolding of `euclidNorm`. -/
theorem euclidNorm_def (x : ι → ℝ) :
    euclidNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ := by rfl

/-- Nonnegativity of `euclidNorm`. -/
theorem euclidNorm_nonneg (x : ι → ℝ) : 0 ≤ euclidNorm x := norm_nonneg _

/-- `euclidNorm 0 = 0`. -/
@[simp]
theorem euclidNorm_zero : euclidNorm (0 : ι → ℝ) = 0 := by simp [euclidNorm]

/-- `euclidNorm (-x) = euclidNorm x`. -/
@[simp]
theorem euclidNorm_neg (x : ι → ℝ) : euclidNorm (-x) = euclidNorm x := by
  rw [euclidNorm, WithLp.toLp_neg, norm_neg, ← euclidNorm]

/-- `euclidNorm (c • x) = |c| * euclidNorm x`. -/
theorem euclidNorm_smul (c : ℝ) (x : ι → ℝ) :
    euclidNorm (c • x) = |c| * euclidNorm x := by
  rw [euclidNorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, ← euclidNorm]

/-- Triangle inequality for `euclidNorm`. -/
theorem euclidNorm_add_le (x y : ι → ℝ) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  rw [euclidNorm, WithLp.toLp_add]; exact norm_add_le _ _

/-- Square of `euclidNorm` equals `dotProduct x x`. -/
@[simp]
theorem euclidNorm_sq (x : ι → ℝ) : euclidNorm x ^ 2 = dotProduct x x := by
  rw [euclidNorm, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- `euclidNorm x = √(x ⬝ᵥ x)`. -/
theorem euclidNorm_eq_sqrt_dotProduct (x : ι → ℝ) :
    euclidNorm x = Real.sqrt (dotProduct x x) := by
  rw [← euclidNorm_sq, Real.sqrt_sq (euclidNorm_nonneg x)]

/-- `euclidNorm x = 0 ↔ x = 0`. -/
@[simp]
theorem euclidNorm_eq_zero_iff {x : ι → ℝ} : euclidNorm x = 0 ↔ x = 0 := by
  rw [euclidNorm, norm_eq_zero]
  exact ⟨fun h => funext fun i => congrFun (congrArg WithLp.ofLp h) i, fun h => by subst h; rfl⟩

/-- Strict positivity of `euclidNorm x` when `x ≠ 0`. -/
theorem euclidNorm_pos_of_ne_zero {x : ι → ℝ} (hx : x ≠ 0) : 0 < euclidNorm x :=
  lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm (euclidNorm_eq_zero_iff.not.2 hx))

/-- Strict positivity characterization `0 < dotProduct x x ↔ x ≠ 0`. -/
theorem dotProduct_self_pos_iff {x : ι → ℝ} : 0 < dotProduct x x ↔ x ≠ 0 := by
  rw [← euclidNorm_sq]
  exact ⟨fun h hx => by rw [hx, euclidNorm_zero] at h; norm_num at h,
    fun hx => sq_pos_of_pos (euclidNorm_pos_of_ne_zero hx)⟩

/-- Strict positivity `0 < x ⬝ᵥ M *ᵥ x` for `x ≠ 0` when `M.PosDef`. -/
theorem dotProduct_pos_of_posDef [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x (M *ᵥ x) := by
  classical
  have hxp : 0 < dotProduct x x := dotProduct_self_pos_iff.2 hx
  have hmin : 0 < hM.isHermitian.minEigenvalue := hM.minEigenvalue_pos
  have hle := hM.isHermitian.minEigenvalue_mul_dotProduct_le x
  nlinarith

/-- Cauchy–Schwarz inequality for `dotProduct` and `euclidNorm`. -/
theorem abs_dotProduct_le_euclidNorm_mul (x y : ι → ℝ) :
    |dotProduct x y| ≤ euclidNorm x * euclidNorm y := by
  have hinner : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = dotProduct y x := by
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm, ← hinner, ← Real.norm_eq_abs, euclidNorm, euclidNorm]
  exact norm_inner_le_norm _ _

/-- Squared Euclidean norm on a direct sum `Sum.elim u v`. -/
theorem euclidNorm_sum_elim_sq {κ : Type*} [Fintype κ] (u : ι → ℝ) (v : κ → ℝ) :
    euclidNorm (Sum.elim u v) ^ 2 = euclidNorm u ^ 2 + euclidNorm v ^ 2 := by
  simp [euclidNorm_sq, dotProduct]

/-- Bilinear form bound `|x ⬝ᵥ A *ᵥ y| ≤ λ_max(A) * euclidNorm x * euclidNorm y` for symmetric
positive-definite `A`. -/
theorem abs_dotProduct_mulVec_le_maxEigenvalue [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (x y : ι → ℝ) :
    |dotProduct x (A *ᵥ y)| ≤
      hA.isHermitian.maxEigenvalue * euclidNorm x * euclidNorm y := by
  have hinner : ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 y)⟫_ℝ =
      dotProduct x (A *ᵥ y) :=
    Matrix.inner_toEuclideanCLM A (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rw [← hinner, ← Real.norm_eq_abs]
  calc
    ‖⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 y)⟫_ℝ‖ ≤
        ‖WithLp.toLp 2 x‖ * ‖A.toEuclideanLin (WithLp.toLp 2 y)‖ := norm_inner_le_norm _ _
    _ ≤ ‖WithLp.toLp 2 x‖ * (‖A‖ * ‖WithLp.toLp 2 y‖) := by
        gcongr
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 y)
    _ = hA.isHermitian.maxEigenvalue * euclidNorm x * euclidNorm y := by
        rw [hA.posSemidef.l2_opNorm_eq_maxEigenvalue, euclidNorm, euclidNorm]; ring

/-- Lower bound `μ ≤ hM.minEigenvalue` from a global Rayleigh-quotient lower bound. -/
theorem le_minEigenvalue_of_rayleigh [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {μ : ℝ}
    (hle : ∀ v : ι → ℝ, μ * dotProduct v v ≤ dotProduct v (M *ᵥ v)) :
    μ ≤ hM.minEigenvalue := by
  obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
  let u : ι → ℝ := (hM.eigenvectorBasis i).ofLp
  have hmul : M *ᵥ u = hM.minEigenvalue • u := by
    simpa [u, hi] using hM.mulVec_eigenvectorBasis i
  have hnorm : dotProduct u u = 1 := by
    rw [← euclidNorm_sq, euclidNorm]
    have hb : WithLp.toLp 2 u = hM.eigenvectorBasis i := rfl
    rw [hb, hM.eigenvectorBasis.norm_eq_one i, one_pow]
  have h := hle u
  rw [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one, mul_one] at h
  exact h

/-- Positive-definiteness criterion from a positive Rayleigh lower bound on `[Nonempty ι]`. -/
theorem posDef_of_rayleigh_pos [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {μ : ℝ} (hμ : 0 < μ)
    (hle : ∀ v : ι → ℝ, μ * dotProduct v v ≤ dotProduct v (M *ᵥ v)) :
    M.PosDef := by
  classical
  exact hM.posDef_iff_minEigenvalue_pos.2 (hμ.trans_le (le_minEigenvalue_of_rayleigh hM hle))

/-- Exact characterization `hM.minEigenvalue = μ` via a global Rayleigh lower bound and a nonzero
attaining vector. -/
theorem minEigenvalue_eq_of_rayleigh [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {μ : ℝ}
    (hle : ∀ v : ι → ℝ, μ * dotProduct v v ≤ dotProduct v (M *ᵥ v))
    (hex : ∃ v : ι → ℝ, v ≠ 0 ∧ dotProduct v (M *ᵥ v) ≤ μ * dotProduct v v) :
    hM.minEigenvalue = μ := by
  refine le_antisymm ?_ (le_minEigenvalue_of_rayleigh hM hle)
  rcases hex with ⟨v, hv, hv_le⟩
  have hv_pos : 0 < dotProduct v v := dotProduct_self_pos_iff.2 hv
  have hmin := hM.minEigenvalue_mul_dotProduct_le v
  nlinarith

/-- Upper bound `hM.maxEigenvalue ≤ μ` from a global Rayleigh-quotient upper bound. -/
theorem maxEigenvalue_le_of_rayleigh [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {μ : ℝ}
    (hle : ∀ v : ι → ℝ, dotProduct v (M *ᵥ v) ≤ μ * dotProduct v v) :
    hM.maxEigenvalue ≤ μ := by
  have h := le_minEigenvalue_of_rayleigh hM.neg (μ := -μ) fun v => by
    rw [neg_mulVec, dotProduct_neg]; linarith [hle v]
  rw [hM.minEigenvalue_neg] at h
  linarith

/-- Exact characterization `hM.maxEigenvalue = μ` via a global Rayleigh upper bound and a nonzero
attaining vector. -/
theorem maxEigenvalue_eq_of_rayleigh [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {μ : ℝ}
    (hle : ∀ v : ι → ℝ, dotProduct v (M *ᵥ v) ≤ μ * dotProduct v v)
    (hex : ∃ v : ι → ℝ, v ≠ 0 ∧ μ * dotProduct v v ≤ dotProduct v (M *ᵥ v)) :
    hM.maxEigenvalue = μ := by
  refine le_antisymm (maxEigenvalue_le_of_rayleigh hM hle) ?_
  rcases hex with ⟨v, hv, hv_ge⟩
  have hv_pos : 0 < dotProduct v v := dotProduct_self_pos_iff.2 hv
  have hmax := hM.dotProduct_le_maxEigenvalue_mul v
  nlinarith

end EuclidNorm

/-! ### Hölder nonlinearities `φ₁`, `φ₂` and Jacobian `φ₁'` (Properties P1 & P2) -/

section HolderMaps

private theorem continuous_dotProduct_rpow_smul {n : ℕ} {r : ℝ} (hr : -1 / 2 < r) :
    Continuous (fun x : Fin n → ℝ => (dotProduct x x) ^ r • x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    rw [ContinuousAt, show (dotProduct (0 : Fin n → ℝ) 0) ^ r • (0 : Fin n → ℝ) = 0 by simp,
      tendsto_pi_nhds]
    intro i
    have hcont_dot : Continuous (fun x : Fin n → ℝ => dotProduct x x) := by
      simp only [dotProduct]; fun_prop
    have hr_pos : 0 < r + 1 / 2 := by linarith
    have hmaj_lim : Tendsto (fun x : Fin n → ℝ => (dotProduct x x) ^ (r + 1 / 2)) (𝓝 0) (𝓝 0) := by
      have hc := ((hcont_dot.continuousAt (x := 0)).rpow_const (Or.inr hr_pos.le)).tendsto
      rwa [dotProduct_zero, Real.zero_rpow hr_pos.ne'] at hc
    refine squeeze_zero_norm (fun x => ?_) hmaj_lim
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    by_cases hx : x = 0
    · subst hx
      simp only [dotProduct_zero, Pi.zero_apply, abs_zero, mul_zero]; positivity
    · have hpos : 0 < dotProduct x x := dotProduct_self_pos_iff.2 hx
      have hcoord : |x i| ≤ (dotProduct x x) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        have hle : x i * x i ≤ ∑ j : Fin n, x j * x j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
        simpa [dotProduct, sq] using hle
      rw [abs_of_pos (Real.rpow_pos_of_pos hpos r), Real.rpow_add hpos]
      exact mul_le_mul_of_nonneg_left hcoord (Real.rpow_pos_of_pos hpos r).le
  · have hpos : 0 < dotProduct x₀ x₀ := dotProduct_self_pos_iff.2 hx₀
    have hcont_dot : Continuous (fun x : Fin n → ℝ => dotProduct x x) := by
      simp only [dotProduct]; fun_prop
    exact (hcont_dot.continuousAt.rpow_const (Or.inl hpos.ne')).smul continuousAt_id

/-- First Hölder vector field $\phi_1(e_1) = k_3 e_1 + (e_1^\top e_1)^{\frac{1-p}{3p-2}} e_1$
from equation `\eqref{eqn:phi1phi2}`. -/
noncomputable def holderPhi1 {n : ℕ} (p k₃ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  k₃ • x + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) • x

/-- Second Hölder vector field
$\phi_2(e_1) = k_3^2 e_1 + \frac{2k_3(2p-1)}{3p-2}(e_1^\top e_1)^{\frac{1-p}{3p-2}} e_1 +
\frac{p}{3p-2}(e_1^\top e_1)^{\frac{2(1-p)}{3p-2}} e_1$ from equation `\eqref{eqn:phi1phi2}`. -/
noncomputable def holderPhi2 {n : ℕ} (p k₃ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (k₃ ^ 2) • x + ((2 * k₃ * (2 * p - 1) / (3 * p - 2)) *
      (dotProduct x x) ^ ((1 - p) / (3 * p - 2))) • x +
    ((p / (3 * p - 2)) * (dotProduct x x) ^ ((2 * (1 - p)) / (3 * p - 2))) • x

/-- Jacobian matrix $\phi_1'(e_1) = k_3 I + (e_1^\top e_1)^{\frac{1-p}{3p-2}}
H(e_1, \frac{p-1}{3p-2})$ from Property 1 (`\eqref{eqn:Property1A}`). -/
noncomputable def holderPhi1Jacobian {n : ℕ} (p k₃ : ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  k₃ • 1 + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) •
    reflectionPerturbMatrix x ((p - 1) / (3 * p - 2))

/-- Definitional unfolding of `holderPhi1`. -/
theorem holderPhi1_def {n : ℕ} (p k₃ : ℝ) (x : Fin n → ℝ) :
    holderPhi1 p k₃ x = k₃ • x + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) • x := by rfl

/-- Definitional unfolding of `holderPhi2`. -/
theorem holderPhi2_def {n : ℕ} (p k₃ : ℝ) (x : Fin n → ℝ) :
    holderPhi2 p k₃ x =
      (k₃ ^ 2) • x + ((2 * k₃ * (2 * p - 1) / (3 * p - 2)) *
          (dotProduct x x) ^ ((1 - p) / (3 * p - 2))) • x +
        ((p / (3 * p - 2)) * (dotProduct x x) ^ ((2 * (1 - p)) / (3 * p - 2))) • x := by rfl

/-- Definitional unfolding of `holderPhi1Jacobian`. -/
theorem holderPhi1Jacobian_def {n : ℕ} (p k₃ : ℝ) (x : Fin n → ℝ) :
    holderPhi1Jacobian p k₃ x =
      k₃ • 1 + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) •
        reflectionPerturbMatrix x ((p - 1) / (3 * p - 2)) := by rfl

/-- `holderPhi1` vanishes at the origin. -/
@[simp]
theorem holderPhi1_zero {n : ℕ} (p k₃ : ℝ) : holderPhi1 p k₃ (0 : Fin n → ℝ) = 0 := by
  simp [holderPhi1]

/-- `holderPhi2` vanishes at the origin. -/
@[simp]
theorem holderPhi2_zero {n : ℕ} (p k₃ : ℝ) : holderPhi2 p k₃ (0 : Fin n → ℝ) = 0 := by
  simp [holderPhi2]

/-- Oddness `holderPhi1 p k₃ (-x) = -holderPhi1 p k₃ x`. -/
theorem holderPhi1_neg {n : ℕ} (p k₃ : ℝ) (x : Fin n → ℝ) :
    holderPhi1 p k₃ (-x) = -holderPhi1 p k₃ x := by
  simp [holderPhi1, smul_neg, neg_add_rev, add_comm]

/-- Continuity of `holderPhi1 p k₃` on `ℝⁿ` for `1 < p`. -/
theorem continuous_holderPhi1 {n : ℕ} {p : ℝ} (hp₁ : 1 < p) (k₃ : ℝ) :
    Continuous (holderPhi1 (n := n) p k₃) := by
  have hden : 0 < 3 * p - 2 := by linarith
  have hr : -1 / 2 < (1 - p) / (3 * p - 2) := by
    rw [div_lt_div_iff₀ (by norm_num) hden]; linarith
  exact ((continuous_const : Continuous fun _ : Fin n → ℝ => k₃).smul continuous_id).add
    (continuous_dotProduct_rpow_smul hr)

/-- Continuity of `holderPhi2 p k₃` on `ℝⁿ` for `p ∈ (1, 2)`. -/
theorem continuous_holderPhi2 {n : ℕ} {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) (k₃ : ℝ) :
    Continuous (holderPhi2 (n := n) p k₃) := by
  have hden : 0 < 3 * p - 2 := by linarith
  have hr₁ : -1 / 2 < (1 - p) / (3 * p - 2) := by
    rw [div_lt_div_iff₀ (by norm_num) hden]; linarith
  have hr₂ : -1 / 2 < (2 * (1 - p)) / (3 * p - 2) := by
    rw [div_lt_div_iff₀ (by norm_num) hden]; linarith
  have hc₀ : Continuous (fun x : Fin n → ℝ => (k₃ ^ 2) • x) :=
    (continuous_const : Continuous fun _ : Fin n → ℝ => k₃ ^ 2).smul continuous_id
  have hc₁ : Continuous (fun x : Fin n → ℝ =>
      ((2 * k₃ * (2 * p - 1) / (3 * p - 2)) *
        (dotProduct x x) ^ ((1 - p) / (3 * p - 2))) • x) := by
    have h := (continuous_const : Continuous fun _ : Fin n → ℝ =>
      2 * k₃ * (2 * p - 1) / (3 * p - 2)).smul (continuous_dotProduct_rpow_smul (n := n) hr₁)
    exact h.congr fun x => by simp [mul_smul]
  have hc₂ : Continuous (fun x : Fin n → ℝ =>
      ((p / (3 * p - 2)) * (dotProduct x x) ^ ((2 * (1 - p)) / (3 * p - 2))) • x) := by
    have h := (continuous_const : Continuous fun _ : Fin n → ℝ =>
      p / (3 * p - 2)).smul (continuous_dotProduct_rpow_smul (n := n) hr₂)
    exact h.congr fun x => by simp [mul_smul]
  exact (hc₀.add hc₁).add hc₂

/-- Zero characterization `holderPhi1 p k₃ x = 0 ↔ x = 0` when `0 < k₃`. -/
theorem holderPhi1_eq_zero_iff {n : ℕ} {p k₃ : ℝ} (hk₃ : 0 < k₃) {x : Fin n → ℝ} :
    holderPhi1 p k₃ x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, holderPhi1_zero]⟩
  by_contra hx
  have hpos : 0 < dotProduct x x := dotProduct_self_pos_iff.2 hx
  have hc_pos : 0 < k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) :=
    add_pos hk₃ (Real.rpow_pos_of_pos hpos _)
  have hsmul : (k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2))) • x = 0 := by
    rwa [add_smul, ← holderPhi1_def]
  exact hx ((smul_eq_zero.1 hsmul).resolve_left hc_pos.ne')

/-- Squared norm expansion of `holderPhi1 p k₃ x` for `x ≠ 0` and `1 < p`. -/
theorem dotProduct_holderPhi1_self_of_ne_zero {n : ℕ} {p k₃ : ℝ} (hp₁ : 1 < p)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    dotProduct (holderPhi1 p k₃ x) (holderPhi1 p k₃ x) =
      k₃ ^ 2 * dotProduct x x +
        2 * k₃ * (dotProduct x x) ^ ((2 * p - 1) / (3 * p - 2)) +
        (dotProduct x x) ^ (p / (3 * p - 2)) := by
  have hden : 3 * p - 2 ≠ 0 := by linarith
  have hs : 0 < dotProduct x x := dotProduct_self_pos_iff.2 hx
  have hsmul : holderPhi1 p k₃ x = (k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2))) • x := by
    rw [add_smul, holderPhi1_def]
  rw [hsmul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hr₁ : (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) * dotProduct x x =
      (dotProduct x x) ^ ((2 * p - 1) / (3 * p - 2)) := by
    have hexp : (2 * p - 1) / (3 * p - 2) = (1 - p) / (3 * p - 2) + 1 := by
      rw [div_add_one hden]; congr 1; ring
    rw [hexp, Real.rpow_add hs, Real.rpow_one]
  have hr₂ : (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) *
      (dotProduct x x) ^ ((2 * p - 1) / (3 * p - 2)) =
      (dotProduct x x) ^ (p / (3 * p - 2)) := by
    rw [← Real.rpow_add hs, ← add_div]
    congr 2; ring
  calc
    (k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2))) *
        ((k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2))) * dotProduct x x)
      = k₃ ^ 2 * dotProduct x x +
          2 * k₃ * ((dotProduct x x) ^ ((1 - p) / (3 * p - 2)) * dotProduct x x) +
          (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) *
            ((dotProduct x x) ^ ((1 - p) / (3 * p - 2)) * dotProduct x x) := by ring
    _ = k₃ ^ 2 * dotProduct x x +
          2 * k₃ * (dotProduct x x) ^ ((2 * p - 1) / (3 * p - 2)) +
          (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) *
            (dotProduct x x) ^ ((2 * p - 1) / (3 * p - 2)) := by rw [hr₁]
    _ = k₃ ^ 2 * dotProduct x x +
          2 * k₃ * (dotProduct x x) ^ ((2 * p - 1) / (3 * p - 2)) +
          (dotProduct x x) ^ (p / (3 * p - 2)) := by rw [hr₂]

/-- Lower bound `k₃ ^ 2 * (x ⬝ᵥ x) ≤ holderPhi1 p k₃ x ⬝ᵥ holderPhi1 p k₃ x` when `0 ≤ k₃`
and `1 < p`. -/
theorem sq_mul_dotProduct_le_holderPhi1 {n : ℕ} {p k₃ : ℝ} (hp₁ : 1 < p) (hk₃ : 0 ≤ k₃)
    (x : Fin n → ℝ) :
    k₃ ^ 2 * dotProduct x x ≤ dotProduct (holderPhi1 p k₃ x) (holderPhi1 p k₃ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [dotProduct_holderPhi1_self_of_ne_zero hp₁ hx]
    have hs : 0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    linarith [mul_nonneg (mul_nonneg zero_le_two hk₃)
        (Real.rpow_nonneg hs ((2 * p - 1) / (3 * p - 2))),
      Real.rpow_nonneg hs (p / (3 * p - 2))]

/-- Fractional-power lower bound `(x ⬝ᵥ x) ^ (p / (3p - 2)) ≤ holderPhi1 p k₃ x ⬝ᵥ
holderPhi1 p k₃ x` when `0 ≤ k₃` and `1 < p`. -/
theorem rpow_dotProduct_le_holderPhi1 {n : ℕ} {p k₃ : ℝ} (hp₁ : 1 < p) (hk₃ : 0 ≤ k₃)
    (x : Fin n → ℝ) :
    (dotProduct x x) ^ (p / (3 * p - 2)) ≤
      dotProduct (holderPhi1 p k₃ x) (holderPhi1 p k₃ x) := by
  have hden : 0 < 3 * p - 2 := by linarith
  by_cases hx : x = 0
  · subst hx
    have hp_pos : 0 < p / (3 * p - 2) := div_pos (by linarith) hden
    simp [Real.zero_rpow hp_pos.ne']
  · rw [dotProduct_holderPhi1_self_of_ne_zero hp₁ hx]
    have hs : 0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    linarith [mul_nonneg (sq_nonneg k₃) hs,
      mul_nonneg (mul_nonneg zero_le_two hk₃)
        (Real.rpow_nonneg hs ((2 * p - 1) / (3 * p - 2)))]

/-- Quadratic upper bound `holderPhi1 p k₃ x ⬝ᵥ holderPhi1 p k₃ x ≤ 2 * k₃ ^ 2 * (x ⬝ᵥ x) +
2 * (x ⬝ᵥ x) ^ (p / (3p - 2))` when `1 < p`. -/
theorem dotProduct_holderPhi1_self_le {n : ℕ} {p : ℝ} (hp₁ : 1 < p) (k₃ : ℝ) (x : Fin n → ℝ) :
    dotProduct (holderPhi1 p k₃ x) (holderPhi1 p k₃ x) ≤
      2 * k₃ ^ 2 * dotProduct x x + 2 * (dotProduct x x) ^ (p / (3 * p - 2)) := by
  have hden : 0 < 3 * p - 2 := by linarith
  by_cases hx : x = 0
  · subst hx
    have hp_pos : 0 < p / (3 * p - 2) := div_pos (by linarith) hden
    simp [Real.zero_rpow hp_pos.ne']
  · rw [dotProduct_holderPhi1_self_of_ne_zero hp₁ hx]
    have hs : 0 < dotProduct x x := dotProduct_self_pos_iff.2 hx
    let a : ℝ := k₃ * Real.sqrt (dotProduct x x)
    let b : ℝ := (dotProduct x x) ^ ((p / (3 * p - 2)) / 2)
    have ha_sq : a ^ 2 = k₃ ^ 2 * dotProduct x x := by
      dsimp [a]; rw [mul_pow, Real.sq_sqrt hs.le]
    have hb_sq : b ^ 2 = (dotProduct x x) ^ (p / (3 * p - 2)) := by
      dsimp [b]; rw [sq, ← Real.rpow_add hs]; congr 1; ring
    have hab : a * b = k₃ * (dotProduct x x) ^ ((2 * p - 1) / (3 * p - 2)) := by
      dsimp [a, b]
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hs]
      congr 2
      rw [eq_div_iff hden.ne']
      calc
        (1 / 2 + p / (3 * p - 2) / 2) * (3 * p - 2)
          = (3 * p - 2) / 2 + (p / (3 * p - 2) * (3 * p - 2)) / 2 := by ring
        _ = (3 * p - 2) / 2 + p / 2 := by rw [div_mul_cancel₀ _ hden.ne']
        _ = 2 * p - 1 := by ring
    nlinarith [sq_nonneg (a - b), ha_sq, hb_sq, hab]

/-- **Property 1A (`\eqref{eqn:Property1A}`)**: chain rule for `holderPhi1 p k₃ (g τ)` away from
`g t = 0`. -/
theorem hasDerivWithinAt_holderPhi1 {n : ℕ} {g : ℝ → Fin n → ℝ} {g' : Fin n → ℝ}
    {s : Set ℝ} {t : ℝ} (p k₃ : ℝ) (hg : HasDerivWithinAt g g' s t) (hgt : g t ≠ 0) :
    HasDerivWithinAt (fun τ => holderPhi1 p k₃ (g τ))
      (holderPhi1Jacobian p k₃ (g t) *ᵥ g') s t := by
  have hexp : -((p - 1) / (3 * p - 2)) = (1 - p) / (3 * p - 2) := by ring
  have hd_pow := hasDerivWithinAt_dotProduct_rpow_neg_smul ((p - 1) / (3 * p - 2)) hg hgt
  rw [hexp] at hd_pow
  refine ((hg.const_smul k₃).add hd_pow).congr_deriv ?_
  simp [holderPhi1Jacobian_def, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- Two-sided `HasDerivAt` chain rule for `holderPhi1 p k₃ (g τ)` away from `g t = 0`. -/
theorem hasDerivAt_holderPhi1 {n : ℕ} {g : ℝ → Fin n → ℝ} {g' : Fin n → ℝ} {t : ℝ}
    (p k₃ : ℝ) (hg : HasDerivAt g g' t) (hgt : g t ≠ 0) :
    HasDerivAt (fun τ => holderPhi1 p k₃ (g τ)) (holderPhi1Jacobian p k₃ (g t) *ᵥ g') t := by
  rw [← hasDerivWithinAt_univ] at hg ⊢
  exact hasDerivWithinAt_holderPhi1 p k₃ hg hgt

private theorem one_sub_two_holderExp {p : ℝ} (hp₁ : 1 < p) :
    1 - 2 * ((p - 1) / (3 * p - 2)) = p / (3 * p - 2) := by
  have hden : 3 * p - 2 ≠ 0 := by linarith
  rw [eq_div_iff hden]
  calc
    (1 - 2 * ((p - 1) / (3 * p - 2))) * (3 * p - 2)
      = 3 * p - 2 - 2 * ((p - 1) / (3 * p - 2) * (3 * p - 2)) := by ring
    _ = 3 * p - 2 - 2 * (p - 1) := by rw [div_mul_cancel₀ _ hden]
    _ = p := by ring

/-- **Property 1B (`\eqref{eqn:Property1B}`)**: algebraic identity
$\phi_2(e_1) = \phi_1'(e_1) \phi_1(e_1)$ on $\mathbb{R}^n$ for $1 < p$. -/
theorem holderPhi1Jacobian_mulVec_holderPhi1 {n : ℕ} {p : ℝ} (hp₁ : 1 < p) (k₃ : ℝ)
    (x : Fin n → ℝ) :
    holderPhi1Jacobian p k₃ x *ᵥ holderPhi1 p k₃ x = holderPhi2 p k₃ x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hden : 3 * p - 2 ≠ 0 := by linarith
    have hs : 0 < dotProduct x x := dotProduct_self_pos_iff.2 hx
    have hself := reflectionPerturbMatrix_mulVec_self hx ((p - 1) / (3 * p - 2))
    rw [one_sub_two_holderExp hp₁] at hself
    have hr_sq : (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) *
        (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) =
        (dotProduct x x) ^ ((2 * (1 - p)) / (3 * p - 2)) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    have hk_coeff : k₃ * (1 + p / (3 * p - 2)) = 2 * k₃ * (2 * p - 1) / (3 * p - 2) := by
      rw [eq_div_iff hden]
      calc
        k₃ * (1 + p / (3 * p - 2)) * (3 * p - 2)
          = k₃ * (3 * p - 2 + p / (3 * p - 2) * (3 * p - 2)) := by ring
        _ = k₃ * (3 * p - 2 + p) := by rw [div_mul_cancel₀ _ hden]
        _ = 2 * k₃ * (2 * p - 1) := by ring
    let c : ℝ := (dotProduct x x) ^ ((1 - p) / (3 * p - 2))
    have hmul_x : holderPhi1Jacobian p k₃ x *ᵥ x =
        (k₃ + c * (p / (3 * p - 2))) • x := by
      simp only [holderPhi1Jacobian_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hself, smul_smul, add_smul, c]
    have hphi1_smul : holderPhi1 p k₃ x = (k₃ + c) • x := by
      rw [holderPhi1_def, add_smul]
    rw [hphi1_smul, Matrix.mulVec_smul, hmul_x, smul_smul, holderPhi2_def, ← add_smul, ← add_smul]
    congr 1
    calc
      (k₃ + c) * (k₃ + c * (p / (3 * p - 2)))
        = k₃ ^ 2 + k₃ * (1 + p / (3 * p - 2)) * c + (p / (3 * p - 2)) * (c * c) := by ring
      _ = k₃ ^ 2 + 2 * k₃ * (2 * p - 1) / (3 * p - 2) * c +
            p / (3 * p - 2) * (dotProduct x x) ^ (2 * (1 - p) / (3 * p - 2)) := by
          rw [hk_coeff]; dsimp [c]; rw [hr_sq]

/-- Symmetry of `holderPhi1Jacobian p k₃ x`. -/
theorem isSymm_holderPhi1Jacobian {n : ℕ} (p k₃ : ℝ) (x : Fin n → ℝ) :
    (holderPhi1Jacobian p k₃ x).IsSymm :=
  (Matrix.isSymm_one.smul k₃).add
    ((isSymm_reflectionPerturbMatrix x ((p - 1) / (3 * p - 2))).smul _)

/-- Hermitianness of `holderPhi1Jacobian p k₃ x` over `ℝ`. -/
theorem isHermitian_holderPhi1Jacobian {n : ℕ} (p k₃ : ℝ) (x : Fin n → ℝ) :
    (holderPhi1Jacobian p k₃ x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (isSymm_holderPhi1Jacobian p k₃ x)

/-- Explicit Rayleigh-quotient sandwich for `holderPhi1Jacobian p k₃ x` when `x ≠ 0` and
`1 < p`. -/
theorem dotProduct_holderPhi1Jacobian_bounds_of_ne_zero {n : ℕ} {p k₃ : ℝ} (hp₁ : 1 < p)
    {x : Fin n → ℝ} (hx : x ≠ 0) (w : Fin n → ℝ) :
    (k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) * (p / (3 * p - 2))) * dotProduct w w ≤
        dotProduct w (holderPhi1Jacobian p k₃ x *ᵥ w) ∧
      dotProduct w (holderPhi1Jacobian p k₃ x *ᵥ w) ≤
        (k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2))) * dotProduct w w := by
  have hden : 0 < 3 * p - 2 := by linarith
  have hs : 0 < dotProduct x x := dotProduct_self_pos_iff.2 hx
  let c : ℝ := (dotProduct x x) ^ ((1 - p) / (3 * p - 2))
  let α : ℝ := (p - 1) / (3 * p - 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hs _
  have hα_pos : 0 < α := div_pos (by linarith) hden
  have h12α : 1 - 2 * α = p / (3 * p - 2) := one_sub_two_holderExp hp₁
  have hquad : dotProduct w (holderPhi1Jacobian p k₃ x *ᵥ w) =
      k₃ * dotProduct w w + c * (dotProduct w w -
        (2 * α * (dotProduct x w) ^ 2) / dotProduct x x) := by
    simp only [holderPhi1Jacobian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      reflectionPerturbMatrix_mulVec, dotProduct_add, dotProduct_smul, dotProduct_sub,
      smul_eq_mul, dotProduct_comm w x]
    dsimp [c, α]; ring
  have hcs : (dotProduct x w) ^ 2 ≤ dotProduct x x * dotProduct w w := by
    have h := abs_dotProduct_le_euclidNorm_mul x w
    have hsq := mul_self_le_mul_self (abs_nonneg _) h
    rw [← sq, ← sq, sq_abs, mul_pow, euclidNorm_sq, euclidNorm_sq] at hsq
    exact hsq
  have hdiv_le : (2 * α * (dotProduct x w) ^ 2) / dotProduct x x ≤ 2 * α * dotProduct w w := by
    rw [div_le_iff₀ hs]
    nlinarith
  have hdiv_nn : 0 ≤ (2 * α * (dotProduct x w) ^ 2) / dotProduct x x :=
    div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hs.le
  rw [hquad]
  constructor
  · calc
      (k₃ + c * (p / (3 * p - 2))) * dotProduct w w =
          k₃ * dotProduct w w + c * (dotProduct w w - 2 * α * dotProduct w w) := by
            rw [← h12α]; ring
      _ ≤ k₃ * dotProduct w w + c * (dotProduct w w -
            (2 * α * (dotProduct x w) ^ 2) / dotProduct x x) := by
          nlinarith
  · nlinarith

/-- **Property 2 (`PosDef`)**: `holderPhi1Jacobian p k₃ x` is symmetric positive definite on `ℝⁿ`
for all `x : Fin n → ℝ` whenever `1 < p` and `0 < k₃`. -/
theorem posDef_holderPhi1Jacobian {n : ℕ} {p k₃ : ℝ} (hp₁ : 1 < p) (hk₃ : 0 < k₃)
    (x : Fin n → ℝ) :
    (holderPhi1Jacobian p k₃ x).PosDef := by
  cases n with
  | zero =>
      exact ⟨isHermitian_holderPhi1Jacobian p k₃ x,
        fun w hw => (hw (Subsingleton.elim w 0)).elim⟩
  | succ m =>
      refine posDef_of_rayleigh_pos (isHermitian_holderPhi1Jacobian p k₃ x) hk₃ fun w => ?_
      by_cases hx : x = 0
      · subst hx
        have hexp_ne : (1 - p) / (3 * p - 2) ≠ 0 :=
          div_ne_zero (by linarith) (by linarith)
        simp [holderPhi1Jacobian_def, Real.zero_rpow hexp_ne, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul]
      · have hden : 0 < 3 * p - 2 := by linarith
        have hc_nn : 0 ≤ (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) * (p / (3 * p - 2)) :=
          mul_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) _)
            (div_pos (by linarith) hden).le
        have hlo := (dotProduct_holderPhi1Jacobian_bounds_of_ne_zero (k₃ := k₃) hp₁ hx w).1
        have hww : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
        nlinarith

/-- **Property 2 (`\eqref{eqn:Property2B min}`)**: exact minimum eigenvalue of $\phi_1'(e_1)$ for
$e_1 \ne 0$ in any dimension $n \ge 1$. -/
theorem minEigenvalue_holderPhi1Jacobian {n : ℕ} [NeZero n] {p k₃ : ℝ} (hp₁ : 1 < p)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    (isHermitian_holderPhi1Jacobian p k₃ x).minEigenvalue =
      k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) * (p / (3 * p - 2)) := by
  refine minEigenvalue_eq_of_rayleigh (isHermitian_holderPhi1Jacobian p k₃ x)
    (fun w => (dotProduct_holderPhi1Jacobian_bounds_of_ne_zero hp₁ hx w).1) ⟨x, hx, ?_⟩
  have hself := reflectionPerturbMatrix_mulVec_self hx ((p - 1) / (3 * p - 2))
  rw [one_sub_two_holderExp hp₁] at hself
  simp only [holderPhi1Jacobian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hself, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith

/-- Upper bound $\lambda_{\max}\{\phi_1'(e_1)\} \le k_3 + (e_1^\top e_1)^{\frac{1-p}{3p-2}}$ for
$e_1 \ne 0$ in all dimensions $n \ge 1$. -/
theorem maxEigenvalue_holderPhi1Jacobian_le {n : ℕ} [NeZero n] {p k₃ : ℝ} (hp₁ : 1 < p)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    (isHermitian_holderPhi1Jacobian p k₃ x).maxEigenvalue ≤
      k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) :=
  maxEigenvalue_le_of_rayleigh (isHermitian_holderPhi1Jacobian p k₃ x)
    fun w => (dotProduct_holderPhi1Jacobian_bounds_of_ne_zero hp₁ hx w).2

/-- **Property 2 (`\eqref{eqn:Property2B max}`)**: exact maximum eigenvalue of $\phi_1'(e_1)$ for
$e_1 \ne 0$ in dimensions $n \ge 2$. -/
theorem maxEigenvalue_holderPhi1Jacobian_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p k₃ : ℝ}
    (hp₁ : 1 < p) {x : Fin n → ℝ} (hx : x ≠ 0) :
    (isHermitian_holderPhi1Jacobian p k₃ x).maxEigenvalue =
      k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) := by
  refine maxEigenvalue_eq_of_rayleigh (isHermitian_holderPhi1Jacobian p k₃ x)
    (fun w => (dotProduct_holderPhi1Jacobian_bounds_of_ne_zero hp₁ hx w).2) ?_
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by intro h; simpa [i₀, i₁] using congrArg Fin.val h
  by_cases hx01 : x i₀ = 0 ∧ x i₁ = 0
  · let w : Fin n → ℝ := Pi.single i₀ 1
    have hw_ne : w ≠ 0 := by
      intro h; have := congrFun h i₀; simp [w] at this
    have horth : dotProduct x w = 0 := by dsimp [w]; simp [hx01.1]
    refine ⟨w, hw_ne, ?_⟩
    have hmul : holderPhi1Jacobian p k₃ x *ᵥ w =
        k₃ • w + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) • w := by
      rw [holderPhi1Jacobian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, reflectionPerturbMatrix_mulVec_of_dotProduct_eq_zero _ horth]
    rw [hmul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linarith
  · let w : Fin n → ℝ := Pi.single i₀ (-x i₁) + Pi.single i₁ (x i₀)
    have hw_ne : w ≠ 0 := by
      intro h
      have h0 := congrFun h i₀
      have h1 := congrFun h i₁
      simp only [w, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi₀₁,
        Pi.single_eq_of_ne hi₀₁.symm, add_zero, zero_add, Pi.zero_apply, neg_eq_zero] at h0 h1
      exact hx01 ⟨h1, h0⟩
    have horth : dotProduct x w = 0 := by
      dsimp [w]; simp [dotProduct_add]; ring
    refine ⟨w, hw_ne, ?_⟩
    have hmul : holderPhi1Jacobian p k₃ x *ᵥ w =
        (k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2))) • w := by
      rw [holderPhi1Jacobian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, reflectionPerturbMatrix_mulVec_of_dotProduct_eq_zero _ horth, add_smul]
    rw [hmul, dotProduct_smul, smul_eq_mul]

/-- One-dimensional boundary formula (`n = 1`, `x ≠ 0`):
$\phi_1'(x) = \bigl(k_3 + (x^\top x)^{\frac{1-p}{3p-2}} \frac{p}{3p-2}\bigr) I_1$, showing that
$\lambda_{\max}\{\phi_1'(x)\} < k_3 + (x^\top x)^{\frac{1-p}{3p-2}}$ when $n = 1$ and $1 < p$. -/
theorem holderPhi1Jacobian_fin_one_eq_smul {p k₃ : ℝ} (hp₁ : 1 < p)
    {x : Fin 1 → ℝ} (hx : x ≠ 0) :
    holderPhi1Jacobian p k₃ x =
      (k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) * (p / (3 * p - 2))) • 1 := by
  have hx0 : x 0 ≠ 0 := fun h0 => hx (funext fun i => by fin_cases i; exact h0)
  have hself := reflectionPerturbMatrix_mulVec_self hx ((p - 1) / (3 * p - 2))
  rw [one_sub_two_holderExp hp₁] at hself
  have h0 := congrFun hself 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul] at h0
  have hH00 : reflectionPerturbMatrix x ((p - 1) / (3 * p - 2)) 0 0 = p / (3 * p - 2) :=
    mul_right_cancel₀ hx0 h0
  ext i j; fin_cases i; fin_cases j
  change holderPhi1Jacobian p k₃ x 0 0 = _
  rw [holderPhi1Jacobian_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, hH00, mul_one]

/-- Strict inequality refuting equality in `\eqref{eqn:Property2B max}` when `n = 1`,
`1 < p`, and `x ≠ 0`. -/
theorem maxEigenvalue_holderPhi1Jacobian_fin_one_lt {p k₃ : ℝ} (hp₁ : 1 < p)
    {x : Fin 1 → ℝ} (hx : x ≠ 0) :
    (isHermitian_holderPhi1Jacobian p k₃ x).maxEigenvalue <
      k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) := by
  have hmax : (isHermitian_holderPhi1Jacobian p k₃ x).maxEigenvalue =
      k₃ + (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) * (p / (3 * p - 2)) := by
    refine maxEigenvalue_eq_of_rayleigh _ (fun v => ?_) ⟨x, hx, ?_⟩
    · simp [holderPhi1Jacobian_fin_one_eq_smul hp₁ hx, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    · simp [holderPhi1Jacobian_fin_one_eq_smul hp₁ hx, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
  have hcoeff_lt : p / (3 * p - 2) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hc_pos : 0 < (dotProduct x x) ^ ((1 - p) / (3 * p - 2)) :=
    Real.rpow_pos_of_pos (dotProduct_self_pos_iff.2 hx) _
  rw [hmax]
  nlinarith

end HolderMaps

end Papers.arxiv_2306_08090
