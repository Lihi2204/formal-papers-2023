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

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Fractional-Power Inequalities, Perturbation Matrices, and Noise-Difference Bounds

Under standard Lean axioms, this module formalizes the concave fractional-power subadditivity
inequalities (Lemma 4), the symmetric rank-one perturbation matrix
$H(x, k) = I - \frac{2k}{x^\top x} x x^\top$ and its power-weighted vector chain rule
(Definition 1), and the global maximization at $x = -\mu / 2$ and uniform Hölder norm bound of
the noise-difference map $Y(x) = \|x\|^{-2\alpha} x - \|x + \mu\|^{-2\alpha}(x + \mu)$ on real
inner product spaces (Lemma 5 and Appendix) from Wang, Hamrah, Sanyal, and Glauser
(`arXiv:2306.08090v1`).

## Main declarations

* `Papers.arxiv_2306_08090.rpow_inv_add_ge_of_one_lt`,
  `Papers.arxiv_2306_08090.rpow_inv_add_gt_of_one_lt`,
  `Papers.arxiv_2306_08090.rpow_inv_add₃_le`,
  `Papers.arxiv_2306_08090.rpow_inv_add₄_le`,
  `Papers.arxiv_2306_08090.finset_sum_rpow_inv_le`:
  subadditivity and strict subadditivity of $x \mapsto x^{1/p}$ for $1 < p$.
* `Papers.arxiv_2306_08090.reflectionPerturbMatrix`,
  `Papers.arxiv_2306_08090.reflectionPerturbMatrix3`,
  `Papers.arxiv_2306_08090.isSymm_reflectionPerturbMatrix`,
  `Papers.arxiv_2306_08090.hasDerivWithinAt_dotProduct_rpow_neg_smul`,
  `Papers.arxiv_2306_08090.hasDerivAt_dotProduct_rpow_neg_smul`:
  symmetric rank-one perturbation matrix $H(x, k)$ and its derivative chain-rule API.
* `Papers.arxiv_2306_08090.noiseDiffVec`, `Papers.arxiv_2306_08090.noiseDiffSq`,
  `Papers.arxiv_2306_08090.noiseDiffSq_le_neg_half`,
  `Papers.arxiv_2306_08090.noiseDiffSq_lt_neg_half_of_ne`,
  `Papers.arxiv_2306_08090.isMaxOn_noiseDiffSq_compl`,
  `Papers.arxiv_2306_08090.norm_noiseDiffVec_le`:
  strict global maximum at $x = -(1/2) \cdot \mu$ and uniform Hölder norm bound for the
  noise-difference map.

## Source correspondence

* `IEEE_TCST_FFTSESO.tex`, Section II (`\label{lem:Binom}`, lines 152–184) and Appendix
  (lines 1326–1400).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_08090

open Set Filter Topology Real InnerProductSpace
open scoped RealInnerProductSpace Matrix

/-! ### Concave fractional-power subadditivity -/

/-- Strict subadditivity of `x ↦ x ^ γ` on `(0, ∞)` for `γ < 1`. -/
theorem add_rpow_lt {x y γ : ℝ} (hx : 0 < x) (hy : 0 < y) (hγ₁ : γ < 1) :
    (x + y) ^ γ < x ^ γ + y ^ γ := by
  have hxy : 0 < x + y := add_pos hx hy
  have h1 : x / (x + y) < (x / (x + y)) ^ γ := by
    have hd : 0 < x / (x + y) := div_pos hx hxy
    have hlt : x / (x + y) < 1 := (div_lt_one hxy).2 (lt_add_of_pos_right x hy)
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hd hlt hγ₁
  have h2 : y / (x + y) < (y / (x + y)) ^ γ := by
    have hd : 0 < y / (x + y) := div_pos hy hxy
    have hlt : y / (x + y) < 1 := (div_lt_one hxy).2 (lt_add_of_pos_left y hx)
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hd hlt hγ₁
  have hsum : 1 < (x / (x + y)) ^ γ + (y / (x + y)) ^ γ := by
    have hunit : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hxy.ne']
    linarith
  have hpos : 0 < (x + y) ^ γ := Real.rpow_pos_of_pos hxy γ
  have hmul := mul_lt_mul_of_pos_right hsum hpos
  rwa [one_mul, add_mul, Real.div_rpow hx.le hxy.le, Real.div_rpow hy.le hxy.le,
    div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at hmul

/-- Subadditive concave power inequality `(x + y) ^ (1 / p) ≤ x ^ (1 / p) + y ^ (1 / p)`
for nonnegative `x, y` and `1 < p` (generalizing `p ∈ (1, 2)`). -/
theorem rpow_inv_add_ge_of_one_lt {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 < p) :
    (x + y) ^ (1 / p) ≤ x ^ (1 / p) + y ^ (1 / p) := by
  exact Real.rpow_add_le_add_rpow hx hy (by positivity)
    (div_le_one_of_le₀ hp.le (by positivity))

/-- Strict concave power inequality `(x + y) ^ (1 / p) < x ^ (1 / p) + y ^ (1 / p)`
for positive `x, y` and `1 < p` (generalizing `p ∈ (1, 2)`). -/
theorem rpow_inv_add_gt_of_one_lt {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : 1 < p) :
    (x + y) ^ (1 / p) < x ^ (1 / p) + y ^ (1 / p) :=
  add_rpow_lt hx hy ((div_lt_one (zero_lt_one.trans hp)).2 hp)

/-- Three-term concave power inequality for `1 < p` and nonnegative reals. -/
theorem rpow_inv_add₃_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hp : 1 < p) :
    (a + b + c) ^ (1 / p) ≤ a ^ (1 / p) + b ^ (1 / p) + c ^ (1 / p) := by
  linarith [rpow_inv_add_ge_of_one_lt (add_nonneg ha hb) hc hp,
    rpow_inv_add_ge_of_one_lt ha hb hp]

/-- Four-term concave power inequality for `1 < p` and nonnegative reals. -/
theorem rpow_inv_add₄_le {a b c d p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 1 < p) :
    (a + b + c + d) ^ (1 / p) ≤ a ^ (1 / p) + b ^ (1 / p) + c ^ (1 / p) + d ^ (1 / p) := by
  linarith [rpow_inv_add_ge_of_one_lt (add_nonneg (add_nonneg ha hb) hc) hd hp,
    rpow_inv_add₃_le ha hb hc hp]

/-- Finite-sum concave power inequality `(∑ i ∈ s, f i) ^ (1 / p) ≤ ∑ i ∈ s, (f i) ^ (1 / p)`
for nonnegative terms and `1 < p`. -/
theorem finset_sum_rpow_inv_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hp : 1 < p) :
    (∑ i ∈ s, f i) ^ (1 / p) ≤ ∑ i ∈ s, f i ^ (1 / p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      Real.zero_rpow (one_div_ne_zero (zero_lt_one.trans hp).ne')]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    linarith [rpow_inv_add_ge_of_one_lt ha hs hp,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Hölder difference inequality `|a ^ γ - b ^ γ| ≤ |a - b| ^ γ` for `a, b ≥ 0` and
`0 < γ ≤ 1`. -/
theorem abs_rpow_sub_rpow_le {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ₀ : 0 < γ)
    (hγ₁ : γ ≤ 1) :
    |a ^ γ - b ^ γ| ≤ |a - b| ^ γ := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hba)
  have hsub : 0 ≤ a - b := sub_nonneg.2 hba
  rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb hba hγ₀.le)), abs_of_nonneg hsub,
    sub_le_iff_le_add']
  calc
    a ^ γ = (b + (a - b)) ^ γ := by ring_nf
    _ ≤ b ^ γ + (a - b) ^ γ := Real.rpow_add_le_add_rpow hb hsub hγ₀.le hγ₁

/-! ### Symmetric rank-one perturbation matrix `H(x, k)` -/

section ReflectionPerturbMatrix

private theorem dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : x ≠ 0) : 0 < dotProduct x x := by
  rcases Function.ne_iff.1 hx with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.2 hi₀⟩

private theorem hasDerivWithinAt_dotProduct_self {ι : Type*} [Fintype ι] {g : ℝ → ι → ℝ}
    {g' : ι → ℝ} {s : Set ℝ} {t : ℝ} (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun τ => dotProduct (g τ) (g τ)) (2 * dotProduct (g t) g') s t := by
  have hpi : ∀ i, HasDerivWithinAt (fun τ => g τ i) (g' i) s t :=
    fun i => (hasDerivWithinAt_pi.1 hg) i
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivWithinAt (fun τ => g τ i * g τ i) (2 * (g t i * g' i)) s t := by
    intro i _
    convert (hpi i).mul (hpi i) using 1
    ring
  convert HasDerivWithinAt.sum hterm using 1
  · ext τ; simp [dotProduct]
  · simp [dotProduct, Finset.mul_sum]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric rank-one perturbation matrix `H(x, k) = I - (2k / (xᵀ x)) x xᵀ` on `ι → ℝ`. -/
noncomputable def reflectionPerturbMatrix (x : ι → ℝ) (k : ℝ) : Matrix ι ι ℝ :=
  1 - (2 * k / dotProduct x x) • Matrix.vecMulVec x x

/-- Specialization of `reflectionPerturbMatrix` to `ℝ³`, matching `H : ℝ³ × ℝ → Sym(3)`. -/
noncomputable abbrev reflectionPerturbMatrix3 (x : Fin 3 → ℝ) (k : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  reflectionPerturbMatrix x k

/-- Definitional unfolding of `reflectionPerturbMatrix`. -/
theorem reflectionPerturbMatrix_def (x : ι → ℝ) (k : ℝ) :
    reflectionPerturbMatrix x k = 1 - (2 * k / dotProduct x x) • Matrix.vecMulVec x x := by rfl

/-- Matrix entry formula for `reflectionPerturbMatrix`. -/
@[simp, grind =]
theorem reflectionPerturbMatrix_apply (x : ι → ℝ) (k : ℝ) (i j : ι) :
    reflectionPerturbMatrix x k i j =
      (1 : Matrix ι ι ℝ) i j - (2 * k / dotProduct x x) * (x i * x j) := by
  simp [reflectionPerturbMatrix, Matrix.vecMulVec_apply]

/-- At `x = 0`, `reflectionPerturbMatrix 0 k` evaluates to the identity matrix. -/
@[simp]
theorem reflectionPerturbMatrix_zero_left (k : ℝ) :
    reflectionPerturbMatrix (0 : ι → ℝ) k = 1 := by simp [reflectionPerturbMatrix]

/-- At `k = 0`, `reflectionPerturbMatrix x 0` evaluates to the identity matrix. -/
@[simp]
theorem reflectionPerturbMatrix_zero_right (x : ι → ℝ) :
    reflectionPerturbMatrix x 0 = 1 := by simp [reflectionPerturbMatrix]

/-- `reflectionPerturbMatrix x k` is symmetric (`H(x, k) ∈ Sym(n)`). -/
theorem isSymm_reflectionPerturbMatrix (x : ι → ℝ) (k : ℝ) :
    (reflectionPerturbMatrix x k).IsSymm := by
  ext i j
  simp [reflectionPerturbMatrix, Matrix.transpose_apply, Matrix.one_apply, eq_comm,
    Matrix.vecMulVec_apply, mul_comm]

/-- Specialization: `reflectionPerturbMatrix3 x k` lies in `Sym(3)`. -/
theorem isSymm_reflectionPerturbMatrix3 (x : Fin 3 → ℝ) (k : ℝ) :
    (reflectionPerturbMatrix3 x k).IsSymm := isSymm_reflectionPerturbMatrix x k

/-- Action of `reflectionPerturbMatrix x k` on an arbitrary vector `v`. -/
theorem reflectionPerturbMatrix_mulVec (x v : ι → ℝ) (k : ℝ) :
    reflectionPerturbMatrix x k *ᵥ v =
      v - ((2 * k * dotProduct x v) / dotProduct x x) • x := by
  ext i
  simp only [reflectionPerturbMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  ring

/-- Eigenvalue action of `reflectionPerturbMatrix x k` along `x ≠ 0`:
`H(x, k) x = (1 - 2k) x`. -/
theorem reflectionPerturbMatrix_mulVec_self {x : ι → ℝ} (hx : x ≠ 0) (k : ℝ) :
    reflectionPerturbMatrix x k *ᵥ x = (1 - 2 * k) • x := by
  rw [reflectionPerturbMatrix_mulVec,
    mul_div_cancel_right₀ _ (dotProduct_self_pos_of_ne_zero hx).ne']
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Orthogonal action of `reflectionPerturbMatrix x k`: vectors orthogonal to `x` are fixed. -/
theorem reflectionPerturbMatrix_mulVec_of_dotProduct_eq_zero {x v : ι → ℝ} (k : ℝ)
    (horth : dotProduct x v = 0) :
    reflectionPerturbMatrix x k *ᵥ v = v := by
  rw [reflectionPerturbMatrix_mulVec, horth, mul_zero, zero_div, zero_smul, sub_zero]

/-- `HasDerivWithinAt` chain-rule formula for `τ ↦ (g(τ)ᵀ g(τ)) ^ (-k) • g(τ)` in terms of
`reflectionPerturbMatrix`:
`d/dτ ((gᵀ g)^{-k} g) = (gᵀ g)^{-k} H(g, k) g'`. -/
theorem hasDerivWithinAt_dotProduct_rpow_neg_smul {g : ℝ → ι → ℝ} {g' : ι → ℝ} {s : Set ℝ}
    {t : ℝ} (k : ℝ) (hg : HasDerivWithinAt g g' s t) (hgt : g t ≠ 0) :
    HasDerivWithinAt (fun τ => (dotProduct (g τ) (g τ)) ^ (-k) • g τ)
      ((dotProduct (g t) (g t)) ^ (-k) • (reflectionPerturbMatrix (g t) k *ᵥ g')) s t := by
  have hpos : 0 < dotProduct (g t) (g t) := dotProduct_self_pos_of_ne_zero hgt
  have hrpow := (hasDerivWithinAt_dotProduct_self hg).rpow_const (p := -k) (Or.inl hpos.ne')
  refine (hrpow.smul hg).congr_deriv ?_
  rw [reflectionPerturbMatrix_mulVec]
  have hrpow_sub : (dotProduct (g t) (g t)) ^ (-k - 1) =
      (dotProduct (g t) (g t)) ^ (-k) / dotProduct (g t) (g t) := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hrpow_sub]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Chain-rule time-derivative formula for `s ↦ (g(s)ᵀ g(s)) ^ (-k) • g(s)` in terms of
`reflectionPerturbMatrix`:
`d/ds ((gᵀ g)^{-k} g) = (gᵀ g)^{-k} H(g, k) g'`. -/
theorem hasDerivAt_dotProduct_rpow_neg_smul {g : ℝ → ι → ℝ} {g' : ι → ℝ} {t : ℝ} (k : ℝ)
    (hg : HasDerivAt g g' t) (hgt : g t ≠ 0) :
    HasDerivAt (fun s => (dotProduct (g s) (g s)) ^ (-k) • g s)
      ((dotProduct (g t) (g t)) ^ (-k) • (reflectionPerturbMatrix (g t) k *ᵥ g')) t := by
  rw [← hasDerivWithinAt_univ] at hg ⊢
  exact hasDerivWithinAt_dotProduct_rpow_neg_smul k hg hgt

/-- Fréchet derivative of `x ↦ ‖x‖ ^ (-2 * k) • x` on a real inner product space `E` at `x ≠ 0`. -/
theorem hasFDerivAt_norm_rpow_neg_two_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) (k : ℝ) :
    HasFDerivAt (fun y : E => ‖y‖ ^ (-2 * k) • y)
      ((‖x‖ ^ (-2 * k)) •
        (ContinuousLinearMap.id ℝ E -
          (2 * k / ‖x‖ ^ 2) • (innerSL ℝ x).smulRight x)) x := by
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
  have hrpow : HasFDerivAt (fun y : E => (‖y‖ ^ 2) ^ (-k))
      (((-k) * (‖x‖ ^ 2) ^ (-k - 1)) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (Or.inl hsq_pos.ne')
  have heq : (fun y : E => ‖y‖ ^ (-2 * k) • y) = (fun y : E => (‖y‖ ^ 2) ^ (-k) • y) := by
    ext y
    have hpow : (‖y‖ ^ 2) ^ (-k) = ‖y‖ ^ (-2 * k) := by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
      ring_nf
    rw [hpow]
  rw [heq]
  refine (hrpow.smul (hasFDerivAt_id x)).congr_fderiv ?_
  ext v
  have hrpow_sub : (‖x‖ ^ 2) ^ (-k - 1) = ‖x‖ ^ (-2 * k) / ‖x‖ ^ 2 := by
    rw [sub_eq_add_neg, Real.rpow_add hsq_pos, Real.rpow_neg_one, div_eq_mul_inv,
      ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
    ring_nf
  have hrpow_base : (‖x‖ ^ 2) ^ (-k) = ‖x‖ ^ (-2 * k) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
    ring_nf
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, sub_apply, innerSL_apply_apply, hrpow_sub, hrpow_base,
    smul_sub, smul_smul, id_eq]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- Fréchet derivative of `x ↦ ‖x‖ ^ (-2 * k) • x` on `EuclideanSpace ℝ ι` expressed directly
via `Matrix.toEuclideanLin (reflectionPerturbMatrix x k)`. -/
theorem hasFDerivAt_euclidean_rpow_neg_smul {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) (k : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι => ‖y‖ ^ (-2 * k) • y)
      ((‖x‖ ^ (-2 * k)) •
        (Matrix.toEuclideanLin (reflectionPerturbMatrix x.ofLp k)).toContinuousLinearMap) x := by
  refine (hasFDerivAt_norm_rpow_neg_two_smul hx k).congr_fderiv ?_
  ext v i
  have hnorm : ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hcomm : dotProduct v.ofLp x.ofLp = dotProduct x.ofLp v.ofLp := dotProduct_comm _ _
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    reflectionPerturbMatrix_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    PiLp.smul_apply, PiLp.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hnorm, hcomm]
  ring

end ReflectionPerturbMatrix

/-! ### Noise-robustness global maximum on real inner product spaces -/

section NoiseRobustness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Noise-difference vector field `Y(x) = ‖x‖ ^ (-2α) • x - ‖x + μ‖ ^ (-2α) • (x + μ)`. -/
noncomputable def noiseDiffVec (α : ℝ) (μ x : E) : E :=
  ‖x‖ ^ (-2 * α) • x - ‖x + μ‖ ^ (-2 * α) • (x + μ)

/-- Squared norm objective `φ(x) = ⟪Y(x), Y(x)⟫` of the noise-difference vector field. -/
noncomputable def noiseDiffSq (α : ℝ) (μ x : E) : ℝ :=
  ⟪noiseDiffVec α μ x, noiseDiffVec α μ x⟫

/-- Definitional unfolding of `noiseDiffVec`. -/
theorem noiseDiffVec_def (α : ℝ) (μ x : E) :
    noiseDiffVec α μ x = ‖x‖ ^ (-2 * α) • x - ‖x + μ‖ ^ (-2 * α) • (x + μ) := by rfl

/-- Definitional unfolding of `noiseDiffSq`. -/
theorem noiseDiffSq_def (α : ℝ) (μ x : E) :
    noiseDiffSq α μ x = ⟪noiseDiffVec α μ x, noiseDiffVec α μ x⟫ := by rfl

/-- `noiseDiffSq` equals `‖noiseDiffVec α μ x‖ ^ 2`. -/
@[simp, grind =]
theorem noiseDiffSq_eq_norm_sq (α : ℝ) (μ x : E) :
    noiseDiffSq α μ x = ‖noiseDiffVec α μ x‖ ^ 2 :=
  real_inner_self_eq_norm_sq (noiseDiffVec α μ x)

/-- `noiseDiffSq` is nonnegative everywhere. -/
theorem noiseDiffSq_nonneg (α : ℝ) (μ x : E) : 0 ≤ noiseDiffSq α μ x := by
  rw [noiseDiffSq_eq_norm_sq]; exact sq_nonneg _

/-- At zero noise `μ = 0`, `noiseDiffVec α 0 x = 0`. -/
@[simp]
theorem noiseDiffVec_zero_noise (α : ℝ) (x : E) : noiseDiffVec α 0 x = 0 := by simp [noiseDiffVec]

/-- At zero noise `μ = 0`, `noiseDiffSq α 0 x = 0`. -/
theorem noiseDiffSq_zero_noise (α : ℝ) (x : E) : noiseDiffSq α 0 x = 0 := by simp [noiseDiffSq]

private theorem rpow_neg_two_mul_self {s : ℝ} (hs : 0 < s) (α : ℝ) :
    s ^ (-2 * α) * s = s ^ (1 - 2 * α) := by
  rw [show (1 - 2 * α : ℝ) = -2 * α + 1 by ring, Real.rpow_add hs, Real.rpow_one]

/-- Strict positivity of `noiseDiffSq α μ x` on `E` whenever `μ ≠ 0` and `α < 1 / 2`. -/
theorem noiseDiffSq_pos {α : ℝ} {μ : E} (hμ : μ ≠ 0) (hα₁ : α < 1 / 2) (x : E) :
    0 < noiseDiffSq α μ x := by
  rw [noiseDiffSq_eq_norm_sq]
  refine sq_pos_of_ne_zero fun hzero => ?_
  have heq : ‖x‖ ^ (-2 * α) • x = ‖x + μ‖ ^ (-2 * α) • (x + μ) :=
    sub_eq_zero.1 (norm_eq_zero.1 hzero)
  have hγ : 0 < 1 - 2 * α := by linarith
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_add, smul_zero, eq_comm, smul_eq_zero] at heq
    exact heq.elim (Real.rpow_pos_of_pos (norm_pos_iff.2 hμ) _).ne' hμ
  · by_cases hxm : x + μ = 0
    · rw [hxm, smul_zero, smul_eq_zero] at heq
      exact heq.elim (Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) _).ne' hx0
    · have ha : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hb : 0 < ‖x + μ‖ := norm_pos_iff.2 hxm
      have hnorm := congrArg norm heq
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hb.le _),
        rpow_neg_two_mul_self ha α, rpow_neg_two_mul_self hb α] at hnorm
      have hab : ‖x‖ = ‖x + μ‖ := by
        have h1 : (‖x‖ ^ (1 - 2 * α)) ^ ((1 - 2 * α)⁻¹) =
            (‖x + μ‖ ^ (1 - 2 * α)) ^ ((1 - 2 * α)⁻¹) :=
          congrArg (fun t : ℝ => t ^ ((1 - 2 * α)⁻¹)) hnorm
        rwa [← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, mul_inv_cancel₀ hγ.ne',
          Real.rpow_one, Real.rpow_one] at h1
      rw [hab] at heq
      have hxx : x = x + μ :=
        smul_right_injective E (Real.rpow_pos_of_pos hb _).ne' heq
      exact hμ (by rw [← add_sub_cancel_left x μ, ← hxx, sub_self])

/-- Explicit evaluation of `noiseDiffVec` at the midpoint `x = -(1 / 2) • μ`. -/
theorem noiseDiffVec_neg_half (α : ℝ) (μ : E) :
    noiseDiffVec α μ (-(1 / 2 : ℝ) • μ) = -(2 ^ (2 * α) * ‖μ‖ ^ (-2 * α)) • μ := by
  by_cases hμ : μ = 0
  · subst hμ; simp [noiseDiffVec]
  · have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.2 hμ
    have hadd : (-(1 / 2 : ℝ) • μ) + μ = (1 / 2 : ℝ) • μ := by
      calc
        (-(1 / 2 : ℝ) • μ) + μ = (-(1 / 2 : ℝ)) • μ + (1 : ℝ) • μ := by rw [one_smul]
        _ = (-(1 / 2 : ℝ) + 1) • μ := (add_smul _ _ _).symm
        _ = (1 / 2 : ℝ) • μ := by norm_num
    have hnorm1 : ‖(-(1 / 2 : ℝ) • μ)‖ = 2⁻¹ * ‖μ‖ := by rw [norm_smul, Real.norm_eq_abs]; norm_num
    have hnorm2 : ‖(1 / 2 : ℝ) • μ‖ = 2⁻¹ * ‖μ‖ := by rw [norm_smul, Real.norm_eq_abs]; norm_num
    have hrpow : (2⁻¹ * ‖μ‖) ^ (-2 * α) = 2 ^ (2 * α) * ‖μ‖ ^ (-2 * α) := by
      rw [Real.mul_rpow (by positivity) hμ_pos.le, ← Real.rpow_neg_one 2,
        ← Real.rpow_mul zero_le_two, show (-1 : ℝ) * (-2 * α) = 2 * α by ring]
    rw [noiseDiffVec, hadd, hnorm1, hnorm2, hrpow, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring

/-- Explicit evaluation of `noiseDiffSq` at the midpoint `x = -(1 / 2) • μ` for `μ ≠ 0`. -/
theorem noiseDiffSq_neg_half {μ : E} (hμ : μ ≠ 0) (α : ℝ) :
    noiseDiffSq α μ (-(1 / 2 : ℝ) • μ) = 2 ^ (4 * α) * ‖μ‖ ^ (2 * (1 - 2 * α)) := by
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  rw [noiseDiffSq_eq_norm_sq, noiseDiffVec_neg_half, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hμ_pos _)),
    mul_assoc, rpow_neg_two_mul_self hμ_pos α, mul_pow,
    ← Real.rpow_natCast (2 ^ (2 * α)) 2, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast (‖μ‖ ^ (1 - 2 * α)) 2, ← Real.rpow_mul hμ_pos.le]
  ring_nf

private theorem two_div_rpow_eq {γ : ℝ} : 2 / (2 : ℝ) ^ γ = 2 ^ (1 - γ) := by
  rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one, Real.rpow_neg two_pos.le,
    div_eq_mul_inv]

private theorem two_term_concave_sq_le {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    (a ^ γ + b ^ γ) ^ 2 ≤ 2 ^ (2 - 2 * γ) * ((a + b) ^ γ) ^ 2 := by
  have hconc : (1 / 2 : ℝ) * a ^ γ + (1 / 2 : ℝ) * b ^ γ ≤
      ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ γ := by
    have h := (Real.concaveOn_rpow hγ₀.le hγ₁.le).2
    exact h (mem_Ici.2 ha) (mem_Ici.2 hb) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
  rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconc
  have hlin : a ^ γ + b ^ γ ≤ 2 ^ (1 - γ) * (a + b) ^ γ := by
    have hmul : a ^ γ + b ^ γ ≤ 2 * ((a + b) ^ γ / 2 ^ γ) := by linarith
    calc
      a ^ γ + b ^ γ ≤ 2 * ((a + b) ^ γ / 2 ^ γ) := hmul
      _ = (2 / 2 ^ γ) * (a + b) ^ γ := by ring
      _ = 2 ^ (1 - γ) * (a + b) ^ γ := by rw [two_div_rpow_eq]
  have hsq : (a ^ γ + b ^ γ) ^ 2 ≤ (2 ^ (1 - γ) * (a + b) ^ γ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin 2
  have h2sq : ((2 : ℝ) ^ (1 - γ)) ^ 2 = 2 ^ (2 - 2 * γ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; ring_nf
  calc
    (a ^ γ + b ^ γ) ^ 2 ≤ (2 ^ (1 - γ)) ^ 2 * ((a + b) ^ γ) ^ 2 := by
      linarith [mul_pow (2 ^ (1 - γ)) ((a + b) ^ γ) 2]
    _ = 2 ^ (2 - 2 * γ) * ((a + b) ^ γ) ^ 2 := by rw [h2sq]

private theorem two_term_concave_sq_lt {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    (a ^ γ + b ^ γ) ^ 2 < 2 ^ (2 - 2 * γ) * ((a + b) ^ γ) ^ 2 := by
  have hconc : (1 / 2 : ℝ) * a ^ γ + (1 / 2 : ℝ) * b ^ γ <
      ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ γ := by
    have h := (Real.strictConcaveOn_rpow hγ₀ hγ₁).2
    exact h (mem_Ici.2 ha) (mem_Ici.2 hb) hab (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by positivity) (by positivity) (by norm_num)
  rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconc
  have hlin : a ^ γ + b ^ γ < 2 ^ (1 - γ) * (a + b) ^ γ := by
    have hmul : a ^ γ + b ^ γ < 2 * ((a + b) ^ γ / 2 ^ γ) := by linarith
    calc
      a ^ γ + b ^ γ < 2 * ((a + b) ^ γ / 2 ^ γ) := hmul
      _ = (2 / 2 ^ γ) * (a + b) ^ γ := by ring
      _ = 2 ^ (1 - γ) * (a + b) ^ γ := by rw [two_div_rpow_eq]
  have hsq : (a ^ γ + b ^ γ) ^ 2 < (2 ^ (1 - γ) * (a + b) ^ γ) ^ 2 :=
    pow_lt_pow_left₀ hlin (by positivity) (by decide)
  have h2sq : ((2 : ℝ) ^ (1 - γ)) ^ 2 = 2 ^ (2 - 2 * γ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; ring_nf
  calc
    (a ^ γ + b ^ γ) ^ 2 < (2 ^ (1 - γ)) ^ 2 * ((a + b) ^ γ) ^ 2 := by
      linarith [mul_pow (2 ^ (1 - γ)) ((a + b) ^ γ) 2]
    _ = 2 ^ (2 - 2 * γ) * ((a + b) ^ γ) ^ 2 := by rw [h2sq]

/-- Strict global maximum of `noiseDiffSq α μ`: for `μ ≠ 0` and `0 < α < 1 / 2`,
every `x ≠ -(1 / 2) • μ` satisfies `noiseDiffSq α μ x < noiseDiffSq α μ (-(1 / 2) • μ)`. -/
theorem noiseDiffSq_lt_neg_half_of_ne {α : ℝ} {μ x : E} (hμ : μ ≠ 0) (hα₀ : 0 < α)
    (hα₁ : α < 1 / 2) (hx_ne : x ≠ -(1 / 2 : ℝ) • μ) :
    noiseDiffSq α μ x < noiseDiffSq α μ (-(1 / 2 : ℝ) • μ) := by
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  rw [noiseDiffSq_neg_half hμ α]
  have hc_gt : 1 < (2 : ℝ) ^ (4 * α) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (x := 2) one_lt_two (by positivity : (0 : ℝ) < 4 * α)
  have hμ_rpow_sq : (‖μ‖ ^ (-2 * α) * ‖μ‖) ^ 2 = ‖μ‖ ^ (2 * (1 - 2 * α)) := by
    rw [rpow_neg_two_mul_self hμ_pos α, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hμ_pos.le]
    ring_nf
  by_cases hx0 : x = 0
  · subst hx0
    rw [noiseDiffSq_eq_norm_sq, show noiseDiffVec α μ 0 = -(‖μ‖ ^ (-2 * α) • μ) by
        simp [noiseDiffVec], norm_neg, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hμ_pos.le _), hμ_rpow_sq]
    exact lt_mul_of_one_lt_left (Real.rpow_pos_of_pos hμ_pos _) hc_gt
  · by_cases hxm : x + μ = 0
    · have hv : noiseDiffVec α μ x = -(‖μ‖ ^ (-2 * α) • μ) := by
        rw [noiseDiffVec, hxm, eq_neg_of_add_eq_zero_left hxm, norm_neg, smul_zero, sub_zero,
          smul_neg]
      rw [noiseDiffSq_eq_norm_sq, hv, norm_neg, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hμ_pos.le _), hμ_rpow_sq]
      exact lt_mul_of_one_lt_left (Real.rpow_pos_of_pos hμ_pos _) hc_gt
    · let γ : ℝ := 1 - 2 * α
      have hγ_def : γ = 1 - 2 * α := rfl
      have hγ₀ : 0 < γ := by rw [hγ_def]; linarith
      have hγ₁ : γ < 1 := by rw [hγ_def]; linarith
      let a : ℝ := ‖x‖
      let b : ℝ := ‖x + μ‖
      let M : ℝ := ‖μ‖ ^ 2
      have ha : 0 < a := norm_pos_iff.2 hx0
      have hb : 0 < b := norm_pos_iff.2 hxm
      have hM_pos : 0 < M := sq_pos_of_pos hμ_pos
      have hsub_μ : (x + μ) - x = μ := add_sub_cancel_left x μ
      have hinner_x : -2 * ⟪x, x + μ⟫ = M - a ^ 2 - b ^ 2 := by
        have hns := norm_sub_sq_real (x + μ) x
        rw [hsub_μ, real_inner_comm] at hns
        change M = b ^ 2 - 2 * ⟪x, x + μ⟫ + a ^ 2 at hns
        linarith
      have ha_mul : a ^ (γ - 1) * a = a ^ γ := by
        conv_rhs => rw [show γ = (γ - 1) + 1 by ring, Real.rpow_add ha, Real.rpow_one]
      have hb_mul : b ^ (γ - 1) * b = b ^ γ := by
        conv_rhs => rw [show γ = (γ - 1) + 1 by ring, Real.rpow_add hb, Real.rpow_one]
      have ha_sq : (a ^ γ) ^ 2 = a ^ (2 * γ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le]; ring_nf
      have hb_sq : (b ^ γ) ^ 2 = b ^ (2 * γ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.le]; ring_nf
      have hphi_expand : noiseDiffSq α μ x =
          a ^ (2 * γ) + b ^ (2 * γ) + a ^ (γ - 1) * b ^ (γ - 1) * (M - a ^ 2 - b ^ 2) := by
        have hexp : -2 * α = γ - 1 := by rw [hγ_def]; ring
        rw [noiseDiffSq_eq_norm_sq, noiseDiffVec, hexp, norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
          Real.norm_of_nonneg (Real.rpow_nonneg hb.le _),
          inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
        change (a ^ (γ - 1) * a) ^ 2 - 2 * (a ^ (γ - 1) * (b ^ (γ - 1) * ⟪x, x + μ⟫)) +
            (b ^ (γ - 1) * b) ^ 2 =
            a ^ (2 * γ) + b ^ (2 * γ) + a ^ (γ - 1) * b ^ (γ - 1) * (M - a ^ 2 - b ^ 2)
        rw [ha_mul, hb_mul, ha_sq, hb_sq, ← hinner_x]
        ring
      have h4ab : 0 < 4 * a * b := by positivity
      let θ : ℝ := (M - (a - b) ^ 2) / (4 * a * b)
      have h4ab_θ : 4 * a * b * θ = M - (a - b) ^ 2 := by dsimp [θ]; field_simp [h4ab.ne']
      have hM_low : (a - b) ^ 2 ≤ M := by
        have htri : |a - b| ≤ ‖μ‖ := by
          dsimp [a, b]; simpa [hsub_μ, abs_sub_comm] using abs_norm_sub_norm_le (x + μ) x
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htri 2
      have hM_high : M ≤ (a + b) ^ 2 := by
        have htri : ‖μ‖ ≤ a + b := by
          dsimp [a, b]
          simpa only [hsub_μ, add_comm ‖x + μ‖ ‖x‖] using norm_sub_le (x + μ) x
        exact pow_le_pow_left₀ hμ_pos.le htri 2
      have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.2 hM_low) h4ab.le
      have h1θ₀ : 0 ≤ 1 - θ := by
        rw [show 1 - θ = ((a + b) ^ 2 - M) / (4 * a * b) by dsimp [θ]; field_simp [h4ab.ne']; ring]
        exact div_nonneg (sub_nonneg.2 hM_high) h4ab.le
      have hphi_conv : noiseDiffSq α μ x =
          (1 - θ) * (a ^ γ - b ^ γ) ^ 2 + θ * (a ^ γ + b ^ γ) ^ 2 := by
        have hM_sub : M - a ^ 2 - b ^ 2 = 4 * a * b * θ - 2 * a * b := by linarith [h4ab_θ]
        rw [hphi_expand, hM_sub, ← ha_sq, ← hb_sq, ← ha_mul, ← hb_mul]
        ring
      have hrhs_eq : 2 ^ (4 * α) * ‖μ‖ ^ (2 * (1 - 2 * α)) = 2 ^ (2 - 2 * γ) * M ^ γ := by
        rw [show 4 * α = 2 - 2 * γ by rw [hγ_def]; ring]
        congr 1
        dsimp [M]; rw [hγ_def, ← Real.rpow_natCast ‖μ‖ 2, ← Real.rpow_mul hμ_pos.le]; ring_nf
      rw [hphi_conv, hrhs_eq]
      have hM_comb : (1 - θ) * (a - b) ^ 2 + θ * (a + b) ^ 2 = M := by linarith [h4ab_θ]
      have hdiff_pow : ((a - b) ^ 2) ^ γ = (|a - b| ^ γ) ^ 2 := by
        rw [← sq_abs (a - b), ← Real.rpow_natCast |a - b| 2, ← Real.rpow_mul (abs_nonneg _),
          ← Real.rpow_natCast (|a - b| ^ γ) 2, ← Real.rpow_mul (abs_nonneg _)]
        ring_nf
      have hsum_pow : ((a + b) ^ 2) ^ γ = ((a + b) ^ γ) ^ 2 := by
        rw [← Real.rpow_natCast (a + b) 2, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((a + b) ^ γ) 2, ← Real.rpow_mul (by positivity)]
        ring_nf
      have hc_gt' : 1 < (2 : ℝ) ^ (2 - 2 * γ) := by
        rwa [show 2 - 2 * γ = 4 * α by rw [hγ_def]; ring]
      have hc_pos : 0 < (2 : ℝ) ^ (2 - 2 * γ) := zero_lt_one.trans hc_gt'
      have hterm1_base : (a ^ γ - b ^ γ) ^ 2 ≤ (|a - b| ^ γ) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (abs_rpow_sub_rpow_le ha.le hb.le hγ₀ hγ₁.le) 2
      have hconc_M : (1 - θ) * (|a - b| ^ γ) ^ 2 + θ * ((a + b) ^ γ) ^ 2 ≤ M ^ γ := by
        have hc : (1 - θ) * ((a - b) ^ 2) ^ γ + θ * ((a + b) ^ 2) ^ γ ≤
            ((1 - θ) * (a - b) ^ 2 + θ * (a + b) ^ 2) ^ γ := by
          have h := (Real.concaveOn_rpow hγ₀.le hγ₁.le).2
          exact h (mem_Ici.2 (sq_nonneg _)) (mem_Ici.2 (sq_nonneg _))
            (a := 1 - θ) (b := θ) h1θ₀ hθ₀ (by ring)
        rwa [hM_comb, hdiff_pow, hsum_pow] at hc
      have ht2 : θ * (a ^ γ + b ^ γ) ^ 2 ≤ 2 ^ (2 - 2 * γ) * (θ * ((a + b) ^ γ) ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left (two_term_concave_sq_le ha.le hb.le hγ₀ hγ₁) hθ₀]
      by_cases hab_eq : a = b
      · have hθ_pos : 0 < θ := by
          dsimp [θ]; rw [hab_eq, sub_self, sq, mul_zero, sub_zero]
          exact div_pos hM_pos (by positivity)
        rcases h1θ₀.eq_or_lt with h1θ_zero | h1θ_pos
        · exfalso
          have hθ1 : θ = 1 := by linarith
          have hM_4a : M = 4 * a ^ 2 := by
            have h1 := hM_comb
            rw [← h1θ_zero, zero_mul, zero_add, hθ1, one_mul, hab_eq] at h1
            rw [hab_eq]; linarith
          have h1 := parallelogram_law_with_norm ℝ x (x + μ)
          have hnorm_sum_sq : ‖x + (x + μ)‖ ^ 2 = 0 := by
            rw [show x - (x + μ) = -μ by abel, norm_neg] at h1
            change ‖x + (x + μ)‖ ^ 2 + M = 2 * (a ^ 2 + b ^ 2) at h1
            rw [hM_4a, ← hab_eq] at h1; linarith
          have h2x : (2 : ℝ) • x + μ = 0 := by
            simpa [two_smul, add_assoc] using norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sum_sq)
          exact hx_ne <| by
            calc
              x = (1 / 2 : ℝ) • ((2 : ℝ) • x) := by rw [smul_smul]; norm_num
              _ = (1 / 2 : ℝ) • (-μ) := by rw [eq_neg_of_add_eq_zero_left h2x]
              _ = -(1 / 2 : ℝ) • μ := by rw [smul_neg, neg_smul]
        · have hne_end : (a - b) ^ 2 ≠ (a + b) ^ 2 := by
            rw [hab_eq, sub_self]; linarith [show 0 < (b + b) ^ 2 by positivity]
          have hstrict_M : (1 - θ) * (|a - b| ^ γ) ^ 2 + θ * ((a + b) ^ γ) ^ 2 < M ^ γ := by
            have hsc : (1 - θ) * ((a - b) ^ 2) ^ γ + θ * ((a + b) ^ 2) ^ γ <
                ((1 - θ) * (a - b) ^ 2 + θ * (a + b) ^ 2) ^ γ := by
              have h := (Real.strictConcaveOn_rpow hγ₀ hγ₁).2
              exact h (mem_Ici.2 (sq_nonneg _)) (mem_Ici.2 (sq_nonneg _)) hne_end
                (a := 1 - θ) (b := θ) h1θ_pos hθ_pos (by ring)
            rwa [hM_comb, hdiff_pow, hsum_pow] at hsc
          have ht1 : (1 - θ) * (a ^ γ - b ^ γ) ^ 2 ≤
              2 ^ (2 - 2 * γ) * ((1 - θ) * (|a - b| ^ γ) ^ 2) :=
            (mul_le_mul_of_nonneg_left hterm1_base h1θ₀).trans
              (le_mul_of_one_le_left (by positivity) hc_gt'.le)
          linarith [mul_lt_mul_of_pos_left hstrict_M hc_pos]
      · rcases h1θ₀.eq_or_lt with h1θ_zero | h1θ_pos
        · have hθ1 : θ = 1 := by linarith
          rw [← h1θ_zero, zero_mul, zero_add, hθ1, one_mul] at hconc_M ⊢
          exact (two_term_concave_sq_lt ha.le hb.le hab_eq hγ₀ hγ₁).trans_le
            (mul_le_mul_of_nonneg_left hconc_M hc_pos.le)
        · have hab_pos : 0 < (|a - b| ^ γ) ^ 2 :=
            sq_pos_of_pos (Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hab_eq)) γ)
          have ht1_strict : (1 - θ) * (a ^ γ - b ^ γ) ^ 2 <
              2 ^ (2 - 2 * γ) * ((1 - θ) * (|a - b| ^ γ) ^ 2) :=
            (mul_le_mul_of_nonneg_left hterm1_base h1θ₀).trans_lt
              (lt_mul_of_one_lt_left (mul_pos h1θ_pos hab_pos) hc_gt')
          linarith [mul_le_mul_of_nonneg_left hconc_M hc_pos.le]

/-- Global maximum of `noiseDiffSq α μ`: for `μ ≠ 0` and `0 < α < 1 / 2`,
`noiseDiffSq α μ x ≤ noiseDiffSq α μ (-(1 / 2) • μ)` for all `x : E`. -/
theorem noiseDiffSq_le_neg_half {α : ℝ} {μ : E} (hμ : μ ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (x : E) :
    noiseDiffSq α μ x ≤ noiseDiffSq α μ (-(1 / 2 : ℝ) • μ) := by
  by_cases hx : x = -(1 / 2 : ℝ) • μ
  · rw [hx]
  · exact (noiseDiffSq_lt_neg_half_of_ne hμ hα₀ hα₁ hx).le

/-- `-(1 / 2) • μ` maximizes `noiseDiffSq α μ` on `E \ {0, -μ}` for `μ ≠ 0` and `0 < α < 1 / 2`. -/
theorem isMaxOn_noiseDiffSq_compl {α : ℝ} {μ : E} (hμ : μ ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    IsMaxOn (noiseDiffSq α μ) ({0, -μ}ᶜ : Set E) (-(1 / 2 : ℝ) • μ) :=
  fun x _ => noiseDiffSq_le_neg_half hμ hα₀ hα₁ x

/-- `-(1 / 2) • μ` maximizes `noiseDiffSq α μ` on `Set.univ` for `μ ≠ 0` and `0 < α < 1 / 2`. -/
theorem isMaxOn_noiseDiffSq_univ {α : ℝ} {μ : E} (hμ : μ ≠ 0) (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    IsMaxOn (noiseDiffSq α μ) Set.univ (-(1 / 2 : ℝ) • μ) :=
  fun x _ => noiseDiffSq_le_neg_half hμ hα₀ hα₁ x

/-- Unconditional uniform Hölder norm bound on `noiseDiffVec`:
`‖noiseDiffVec α μ x‖ ≤ 2 ^ (2 * α) * ‖μ‖ ^ (1 - 2 * α)` for all `μ, x : E` and `0 < α < 1 / 2`. -/
theorem norm_noiseDiffVec_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (μ x : E) :
    ‖noiseDiffVec α μ x‖ ≤ 2 ^ (2 * α) * ‖μ‖ ^ (1 - 2 * α) := by
  by_cases hμ : μ = 0
  · subst hμ
    simp [Real.zero_rpow (by linarith : (1 - 2 * α : ℝ) ≠ 0)]
  · have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.2 hμ
    have hsq := noiseDiffSq_le_neg_half hμ hα₀ hα₁ x
    rw [noiseDiffSq_eq_norm_sq, noiseDiffSq_neg_half hμ α,
      show 2 ^ (4 * α) * ‖μ‖ ^ (2 * (1 - 2 * α)) = (2 ^ (2 * α) * ‖μ‖ ^ (1 - 2 * α)) ^ 2 by
        rw [mul_pow, ← Real.rpow_natCast (2 ^ (2 * α)) 2, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast (‖μ‖ ^ (1 - 2 * α)) 2, ← Real.rpow_mul hμ_pos.le]; ring_nf] at hsq
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

end NoiseRobustness

end Papers.arxiv_2306_08090
