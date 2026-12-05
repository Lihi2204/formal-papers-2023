module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2306_14235.ProblemSetup

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Calculus.Gradient

/-!
# Matrix Factorizations, Spectral Bounds, and Lipschitz Estimates for `arXiv:2306.14235`

Matrix analysis for the Jacobian recurrence under standard Lean axioms: positive semidefiniteness
and `L_g` upper bounds for `∇²_h g` on `int(ℋ)`; spectral norm bounds for diagonal, rank-one, and
block-diagonal matrices; Lipschitz continuity of `B(h)` (Lemma 23) and `diag(1 / h)` (Lemma 24);
orthogonal-complement factorization `B(h) = Λ Λᵀ` and `‖B(h)‖ ≤ 1` (Lemma 17, Remark 5(b)); and
congruence bounds, symmetry/spectrum of `M̂`, sharp spectral bounds for `M(α, h, h, y)`
(Lemma 18(a)–(c)), and invertibility of `I - M` (Lemma 19).
-/

public section

namespace Papers.arxiv_2306_14235

open scoped InnerProductSpace Matrix Topology

section SpectralAndHessianBounds

private lemma inner_toEuclideanLin_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) (v : EuclideanSpace ℝ κ) :
    ⟪v, M.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, star_trivial]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma posSemidef_of_inner_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hSym : M.IsSymm)
    (hNN : ∀ v : EuclideanSpace ℝ κ, 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ) : M.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSym.eq)
    fun x ↦ by rw [← inner_toEuclideanLin_eq M (WithLp.toLp 2 x)]; exact hNN _

private lemma inner_nonneg_of_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ κ) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq]; exact hM.dotProduct_mulVec_nonneg v.ofLp

private lemma inner_smul_one_sub {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) (c : ℝ) (v : EuclideanSpace ℝ κ) :
    ⟪v, (c • (1 : Matrix κ κ ℝ) - M).toEuclideanLin v⟫_ℝ =
      c * ‖v‖ ^ 2 - ⟪v, M.toEuclideanLin v⟫_ℝ := by
  rw [show (c • (1 : Matrix κ κ ℝ) - M).toEuclideanLin v = c • v - M.toEuclideanLin v by
    ext p; simp [Matrix.toLpLin_apply], inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq]

variable {ι : Type*} {β : ι → Type*} {α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Positive semidefiniteness of `∇²_h g(h, y)` on `P.Uh ×ˢ P.Uy` when `h > 0`. -/
theorem hessianH_posSemidef (P : ProblemData ι β α) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh_uh : h ∈ P.Uh) (hh_pos : ∀ p, 0 < h.ofLp p) (hy : y ∈ P.Uy) :
    (hessianH P.g h y).PosSemidef := by
  have hg_at (h' : LowerSpace ι β) (hh' : h' ∈ P.Uh) : ContDiffAt ℝ 2 P.g (joinZY h' y) :=
    P.hg_contDiff.contDiffAt (P.domain_isOpen.mem_nhds (P.joinZY_mem_domain hh' hy))
  refine posSemidef_of_inner_nonneg (hessianH_isSymm P.g (hg_at h hh_uh)) fun v ↦ ?_
  let Upos : Set (LowerSpace ι β) := {h' | ∀ p, 0 < h'.ofLp p}
  have hUpos_open : IsOpen Upos := by
    rw [show Upos = ⋂ p : Σ i, β i, {h' : LowerSpace ι β | 0 < h'.ofLp p} by ext; simp [Upos]]
    exact isOpen_iInter_of_finite fun p ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ p)
  let γ : ℝ → LowerSpace ι β := fun t ↦ h + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have h0_mem : γ 0 ∈ P.Uh ∩ Upos := by simpa [γ, Upos] using And.intro hh_uh hh_pos
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (((P.hUh_open.inter hUpos_open).preimage hγ_cont).mem_nhds h0_mem)
  have hI_sub : ∀ t ∈ Set.Ioo (-δ) δ, γ t ∈ P.Uh ∩ Upos := fun t ht ↦ hball <| by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] using ht
  let ψ : LowerSpace ι β → ℝ := fun h' ↦ P.g (joinZY h' y)
  have hψ_cont (h' : LowerSpace ι β) (hh' : h' ∈ P.Uh) : ContDiffAt ℝ 2 ψ h' := by
    have hin : ContDiffAt ℝ 2 (fun u ↦ joinZYLeftCLM u + joinZYRightCLM y) h' :=
      (joinZYLeftCLM (ι := ι) (β := β) (α := α)).contDiff.contDiffAt.add contDiffAt_const
    have hg' : ContDiffAt ℝ 2 P.g (joinZYLeftCLM h' + joinZYRightCLM y) := by
      rw [← joinZY_eq_add_clm]; exact hg_at h' hh'
    rw [show ψ = P.g ∘ fun u ↦ joinZYLeftCLM u + joinZYRightCLM y from
      funext fun u ↦ by dsimp [ψ]; rw [joinZY_eq_add_clm]]; exact hg'.comp h' hin
  let φ : ℝ → ℝ := fun t ↦ ψ (γ t)
  have hconv : ConvexOn ℝ (Set.Ioo (-δ) δ) φ := by
    refine ⟨convex_Ioo (-δ) δ, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hlin : γ (a * t₁ + b * t₂) = a • γ t₁ + b • γ t₂ := by
      dsimp [γ]; nth_rw 1 [show h = a • h + b • h by rw [← add_smul, hab, one_smul]]
      simp only [add_smul, smul_add, smul_smul]; abel
    dsimp [φ, ψ]; rw [hlin]
    exact (P.hg_convex y hy).2 (mem_nonnegOrthant_iff.mpr fun p ↦ ((hI_sub t₁ ht₁).2 p).le)
      (mem_nonnegOrthant_iff.mpr fun p ↦ ((hI_sub t₂ ht₂).2 p).le) ha hb hab
  have hγ_deriv (t : ℝ) : HasDerivAt γ v t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add h
  have hφ_deriv : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt φ (⟪gradH P.g (γ t) y, v⟫_ℝ) t := fun t ht ↦ by
    refine (((hψ_cont (γ t) (hI_sub t ht).1).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).congr_deriv ?_
    rw [← inner_gradient_left, ← gradH_eq_gradient P.g
      ((hg_at (γ t) (hI_sub t ht).1).differentiableAt (by simp))]
  have hmono := hconv.monotoneOn_deriv fun t ht ↦ (hφ_deriv t ht).differentiableAt
  let θ : ℝ → ℝ := fun t ↦ ⟪gradH P.g (γ t) y, v⟫_ℝ
  have hgrad_near : (fun h' ↦ gradH P.g h' y) =ᶠ[𝓝 h] gradient ψ := by
    filter_upwards [P.hUh_open.mem_nhds hh_uh] with h' hh'
    exact gradH_eq_gradient P.g ((hg_at h' hh').differentiableAt (by simp))
  have hgrad_diff := (((hψ_cont h hh_uh).gradient_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).congr_of_eventuallyEq hgrad_near
  have hθ_deriv : HasDerivAt θ ⟪v, (hessianH P.g h y).toEuclideanLin v⟫_ℝ 0 := by
    let L : LowerSpace ι β →L[ℝ] ℝ := innerSL ℝ v
    have hθ_eq : θ = fun t ↦ L (gradH P.g (γ t) y) := by ext t; simp [θ, L, real_inner_comm]
    have hga : HasFDerivAt (fun h' ↦ gradH P.g h' y) (fderiv ℝ (fun h' ↦ gradH P.g h' y) h)
        (γ 0) := by simpa [γ] using hgrad_diff.hasFDerivAt
    rw [hθ_eq]
    refine (L.hasFDerivAt.comp_hasDerivAt 0 (hga.comp_hasDerivAt 0 (hγ_deriv 0))).congr_deriv ?_
    simp [L, hessianH_toEuclideanLin]
  refine ge_of_tendsto (by simpa [slope_def_field, sub_zero, div_eq_inv_mul] using
    hθ_deriv.tendsto_slope_zero_right) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have htI : t ∈ Set.Ioo (-δ) δ := ⟨by linarith [ht.1], ht.2⟩
  have h0I : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hle : deriv φ 0 ≤ deriv φ t := hmono h0I htI ht.1.le
  rw [(hφ_deriv 0 h0I).deriv, (hφ_deriv t htI).deriv] at hle
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hle)

/-- Nonnegativity of `⟪v, ∇²_h g(h, y) v⟫` on `posSimplexProd ι β ×ˢ P.C`. -/
theorem inner_hessianH_nonneg (P : ProblemData ι β α) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C) (v : LowerSpace ι β) :
    0 ≤ ⟪v, (hessianH P.g h y).toEuclideanLin v⟫_ℝ :=
  let h' := mem_posSimplexProd_iff.mp hh
  inner_nonneg_of_posSemidef (hessianH_posSemidef P (P.hUh_cov h'.1) h'.2 (P.hUy_cov hy)) v

/-- Upper bound `⟪v, ∇²_h g(h, y) v⟫ ≤ P.Lg * ‖v‖ ^ 2` on `posSimplexProd ι β ×ˢ P.C`. -/
theorem inner_hessianH_le (P : ProblemData ι β α) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C) (v : LowerSpace ι β) :
    ⟪v, (hessianH P.g h y).toEuclideanLin v⟫_ℝ ≤ P.Lg * ‖v‖ ^ 2 := by
  have hnorm := P.hL4 h (mem_posSimplexProd_iff.mp hh).1 y hy
  have h1 := (real_inner_le_norm v ((hessianH P.g h y).toEuclideanLin v)).trans
    (mul_le_mul_of_nonneg_left ((Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))) (norm_nonneg _))
  linarith [h1, show ‖v‖ * (P.Lg * ‖v‖) = P.Lg * ‖v‖ ^ 2 by ring]

/-- Positive semidefiniteness of `P.Lg • 1 - ∇²_h g(h, y)` on `posSimplexProd ι β ×ˢ P.C`. -/
theorem posSemidef_Lg_smul_one_sub_hessianH (P : ProblemData ι β α) {h : LowerSpace ι β}
    {y : UpperSpace α} (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C) :
    (P.Lg • (1 : Matrix (Σ i, β i) (Σ i, β i) ℝ) - hessianH P.g h y).PosSemidef := by
  have h' := mem_posSimplexProd_iff.mp hh
  have hcont := P.hg_contDiff.contDiffAt
    (P.domain_isOpen.mem_nhds (P.joinZY_mem_domain (P.hUh_cov h'.1) (P.hUy_cov hy)))
  refine posSemidef_of_inner_nonneg
    ((Matrix.isSymm_one.smul P.Lg).sub (hessianH_isSymm P.g hcont)) fun v ↦ ?_
  rw [inner_smul_one_sub, sub_nonneg]; exact inner_hessianH_le P hh hy v

/-- A real diagonal matrix with entries `|d p| ≤ C` has spectral norm at most `C`. -/
theorem spectralNorm_diagonal_le {κ : Type*} [Fintype κ] [DecidableEq κ] (d : κ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hd : ∀ p, |d p| ≤ C) : Matrix.spectralNorm (Matrix.diagonal d) ≤ C := by
  refine (Matrix.spectralNorm_le_iff hC).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [show ((Matrix.diagonal d).toEuclideanLin x).ofLp p = d p * x.ofLp p by
    simpa [Matrix.toLpLin_apply] using Matrix.mulVec_diagonal d x.ofLp p,
    norm_mul, mul_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd p) 2) (sq_nonneg _)

/-- The spectral norm of the rank-one outer product `u vᵀ` is at most `‖u‖ * ‖v‖`. -/
theorem spectralNorm_vecMulVec_le {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (u : EuclideanSpace ℝ κ₁) (v : EuclideanSpace ℝ κ₂) :
    Matrix.spectralNorm (Matrix.vecMulVec u.ofLp v.ofLp) ≤ ‖u‖ * ‖v‖ := by
  refine (Matrix.spectralNorm_le_iff (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mpr fun x ↦ ?_
  have hlin : (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin x = ⟪v, x⟫_ℝ • u := by
    ext i; simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, mul_assoc, ← Finset.mul_sum]
    rw [mul_comm (u.ofLp i)]
    exact congrArg (· * u.ofLp i) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  rw [hlin, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v x)
    (norm_nonneg _)).trans_eq (by ring)

/-- A block-diagonal matrix whose blocks have spectral norm at most `C` has norm at most `C`. -/
theorem spectralNorm_blockDiagonal'_le {κ : Type*} [Fintype κ] [DecidableEq κ] {β γ : κ → Type*}
    [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
    (M : ∀ i, Matrix (β i) (γ i) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i, Matrix.spectralNorm (M i) ≤ C) :
    Matrix.spectralNorm (Matrix.blockDiagonal' M) ≤ C := by
  refine (Matrix.spectralNorm_le_iff hC).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp ?_
  rw [mul_pow, norm_sq_lowerSpace_eq_sum_blockVec, norm_sq_lowerSpace_eq_sum_blockVec,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hblk : blockVec ((Matrix.blockDiagonal' M).toEuclideanLin x) i =
      (M i).toEuclideanLin (blockVec x i) := by
    ext j; simp only [blockVec_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
      dotProduct, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single i]
    · simp [Matrix.blockDiagonal'_apply_eq]
    · intro i' hi'; exact Finset.sum_eq_zero fun k _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hi'.symm, zero_mul]
  rw [hblk]
  have h1 := (Matrix.norm_toEuclideanLin_le_spectralNorm (M i) (blockVec x i)).trans
    (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow C ‖blockVec x i‖ 2)

end SpectralAndHessianBounds

section LipschitzMatrices

private lemma mem_simplexBlock_iff' {ι : Type*} {β : ι → Type*} {i : ι} [Fintype (β i)]
    {p : BlockSpace β i} : p ∈ simplexBlock β i ↔ (∀ j, 0 ≤ p.ofLp j) ∧ ∑ j, p.ofLp j = 1 := by
  rw [simplexBlock_def, Set.mem_ofPred_eq, Convexity.StdSimplex.range_toFun_comp_weights]
  simp [Set.mem_iInter]

private lemma le_one_of_mem_simplexBlock {ι : Type*} {β : ι → Type*} {i : ι} [Finite (β i)]
    {p : BlockSpace β i} (hp : p ∈ simplexBlock β i) (j : β i) : p.ofLp j ≤ 1 := by
  let : Fintype (β i) := Fintype.ofFinite (β i); have hp' := mem_simplexBlock_iff'.mp hp
  simpa [hp'.2] using Finset.single_le_sum (fun j' _ ↦ hp'.1 j') (Finset.mem_univ j)

private lemma le_one_of_mem_simplexProd {ι : Type*} {β : ι → Type*} [∀ i, Finite (β i)]
    {h : LowerSpace ι β} (hh : h ∈ simplexProd ι β) (i : ι) (j : β i) : h.ofLp ⟨i, j⟩ ≤ 1 := by
  let : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  have hi := (mem_simplexProd_iff.mp hh) i
  simpa [hi.2] using Finset.single_le_sum (fun j' _ ↦ hi.1 j') (Finset.mem_univ j)

/-- Algebraic difference identity for single-block covariance matrices `B^i(p) - B^i(q)`. -/
theorem BBlock_sub_eq {ι : Type*} {β : ι → Type*} {i : ι} [DecidableEq (β i)]
    (p q : BlockSpace β i) :
    BBlock p - BBlock q = Matrix.diagonal (p.ofLp - q.ofLp) -
      (1 / 2 : ℝ) • (Matrix.vecMulVec (p.ofLp - q.ofLp) (p.ofLp + q.ofLp) +
        Matrix.vecMulVec (p.ofLp + q.ofLp) (p.ofLp - q.ofLp)) := by
  ext j₁ j₂; simp only [Matrix.sub_apply, BBlock_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Each covariance block `B^i` is `3`-Lipschitz in spectral norm on `simplexBlock β i`. -/
theorem spectralNorm_BBlock_sub_le {ι : Type*} {β : ι → Type*} {i : ι} [Fintype (β i)]
    [DecidableEq (β i)] {p q : BlockSpace β i} (hp : p ∈ simplexBlock β i)
    (hq : q ∈ simplexBlock β i) : Matrix.spectralNorm (BBlock p - BBlock q) ≤ 3 * ‖p - q‖ := by
  have hnorm (r : BlockSpace β i) (hr : r ∈ simplexBlock β i) : ‖r‖ ≤ 1 := by
    have hr' := mem_simplexBlock_iff'.mp hr
    refine (sq_le_sq₀ (norm_nonneg r) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq, ← hr'.2]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [Real.norm_of_nonneg (hr'.1 j), sq]
      exact mul_le_of_le_one_left (hr'.1 j) (le_one_of_mem_simplexBlock hr j)
  rw [BBlock_sub_eq]
  have h1 := spectralNorm_diagonal_le (p.ofLp - q.ofLp) (norm_nonneg _) fun j ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) j
  have hsum : ‖p + q‖ ≤ 2 := (norm_add_le p q).trans (by linarith [hnorm p hp, hnorm q hq])
  have h2 : Matrix.spectralNorm ((1 / 2 : ℝ) • (Matrix.vecMulVec (p.ofLp - q.ofLp)
      (p.ofLp + q.ofLp) + Matrix.vecMulVec (p.ofLp + q.ofLp) (p.ofLp - q.ofLp))) ≤
      2 * ‖p - q‖ := by
    rw [Matrix.spectralNorm_smul, abs_of_nonneg (by norm_num)]
    have h3 : Matrix.spectralNorm (Matrix.vecMulVec (p.ofLp - q.ofLp) (p.ofLp + q.ofLp) +
        Matrix.vecMulVec (p.ofLp + q.ofLp) (p.ofLp - q.ofLp)) ≤
        ‖p - q‖ * ‖p + q‖ + ‖p + q‖ * ‖p - q‖ :=
      (Matrix.spectralNorm_add_le _ _).trans (add_le_add
        (spectralNorm_vecMulVec_le (p - q) (p + q)) (spectralNorm_vecMulVec_le (p + q) (p - q)))
    nlinarith [h3, hsum, norm_nonneg (p - q)]
  have hsub := Matrix.spectralNorm_sub_le (Matrix.diagonal (p.ofLp - q.ofLp))
    ((1 / 2 : ℝ) • (Matrix.vecMulVec (p.ofLp - q.ofLp) (p.ofLp + q.ofLp) +
      Matrix.vecMulVec (p.ofLp + q.ofLp) (p.ofLp - q.ofLp)))
  exact hsub.trans (by linarith [h1, h2])

/-- The block-diagonal matrix `B` is `3`-Lipschitz in spectral norm on `simplexProd ι β`. -/
theorem spectralNorm_BMat_sub_le {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {h h' : LowerSpace ι β}
    (hh : h ∈ simplexProd ι β) (hh' : h' ∈ simplexProd ι β) :
    Matrix.spectralNorm (BMat h - BMat h') ≤ 3 * ‖h - h'‖ := by
  rw [BMat_def, BMat_def, ← Matrix.blockDiagonal'_sub]
  refine spectralNorm_blockDiagonal'_le _ (by positivity) fun i ↦ ?_
  have hle : ‖blockVec h i - blockVec h' i‖ ≤ ‖h - h'‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_lowerSpace_eq_sum_blockVec,
      show blockVec h i - blockVec h' i = blockVec (h - h') i by ext j; simp]
    exact Finset.single_le_sum (fun i' _ ↦ sq_nonneg ‖blockVec (h - h') i'‖) (Finset.mem_univ i)
  rw [simplexProd_def] at hh hh'
  exact (spectralNorm_BBlock_sub_le (hh i) (hh' i)).trans (by linarith)

/-- The inverse diagonal `diagInv` is `(1 / ν ^ 2)`-Lipschitz on `nuMinSimplexProd ι β ν`. -/
theorem spectralNorm_diagInv_sub_le {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {ν : ℝ} (hν : 0 < ν) {h h' : LowerSpace ι β}
    (hh : h ∈ nuMinSimplexProd ι β ν) (hh' : h' ∈ nuMinSimplexProd ι β ν) :
    Matrix.spectralNorm (diagInv h - diagInv h') ≤ (1 / ν ^ 2) * ‖h - h'‖ := by
  have h1 := mem_nuMinSimplexProd_iff.mp hh; have h2 := mem_nuMinSimplexProd_iff.mp hh'
  rw [show diagInv h - diagInv h' = Matrix.diagonal (fun p ↦ (h.ofLp p)⁻¹ - (h'.ofLp p)⁻¹) by
    ext p q; simp only [Matrix.sub_apply, diagInv_apply, Matrix.diagonal_apply]
    split_ifs <;> ring]
  refine spectralNorm_diagonal_le _ (by positivity) fun p ↦ ?_
  have hp0 := lt_of_lt_of_le hν (h1.2 p); have hp'0 := lt_of_lt_of_le hν (h2.2 p)
  rw [show (h.ofLp p)⁻¹ - (h'.ofLp p)⁻¹ = (h'.ofLp p - h.ofLp p) / (h.ofLp p * h'.ofLp p) by
    field_simp, abs_div, abs_of_pos (mul_pos hp0 hp'0), abs_sub_comm, one_div, inv_mul_eq_div]
  have hnum : |h.ofLp p - h'.ofLp p| ≤ ‖h - h'‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (h - h') p
  have hden : ν ^ 2 ≤ h.ofLp p * h'.ofLp p := by
    rw [sq]; exact mul_le_mul (h1.2 p) (h2.2 p) hν.le hp0.le
  exact (div_le_div_of_nonneg_right hnum (mul_pos hp0 hp'0).le).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hν) hden)

/-- The inverse diagonal `diagInv` is `(1 / nuMin ι β Ωg η ^ 2)`-Lipschitz on
`interiorSimplexProd ι β Ωg η`. -/
theorem spectralNorm_diagInv_sub_le_interior {ι : Type*} {β : ι → Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]
    [∀ i, DecidableEq (β i)] {Ωg η : ℝ} {h h' : LowerSpace ι β}
    (hh : h ∈ interiorSimplexProd ι β Ωg η) (hh' : h' ∈ interiorSimplexProd ι β Ωg η) :
    Matrix.spectralNorm (diagInv h - diagInv h') ≤ (1 / nuMin ι β Ωg η ^ 2) * ‖h - h'‖ := by
  rw [interiorSimplexProd_def] at hh hh'; exact spectralNorm_diagInv_sub_le (nuMin_pos ι β) hh hh'

end LipschitzMatrices

section BFactorization

/-- Block-column matrix `√H` whose `i`-th column stores `√h_i` in the `i`-th block. -/
noncomputable def sqrtHMat {ι : Type*} {β : ι → Type*} [DecidableEq ι] (h : LowerSpace ι β) :
    Matrix (Σ i, β i) ι ℝ := Matrix.of fun p i' ↦ if p.1 = i' then Real.sqrt (h.ofLp p) else 0

/-- Definitional unfolding of `sqrtHMat`. -/
theorem sqrtHMat_def {ι : Type*} {β : ι → Type*} [DecidableEq ι] (h : LowerSpace ι β) :
    sqrtHMat h = Matrix.of fun p i' ↦ if p.1 = i' then Real.sqrt (h.ofLp p) else 0 := (rfl)

/-- Entrywise evaluation of `sqrtHMat`. -/
@[simp] theorem sqrtHMat_apply {ι : Type*} {β : ι → Type*} [DecidableEq ι]
    (h : LowerSpace ι β) (p : Σ i, β i) (i' : ι) :
    sqrtHMat h p i' = if p.1 = i' then Real.sqrt (h.ofLp p) else 0 := (rfl)

/-- Block-column matrix `H` whose `i`-th column stores `h_i` in the `i`-th block. -/
def HMat {ι : Type*} {β : ι → Type*} [DecidableEq ι] (h : LowerSpace ι β) :
    Matrix (Σ i, β i) ι ℝ := Matrix.of fun p i' ↦ if p.1 = i' then h.ofLp p else 0

/-- Definitional unfolding of `HMat`. -/
theorem HMat_def {ι : Type*} {β : ι → Type*} [DecidableEq ι] (h : LowerSpace ι β) :
    HMat h = Matrix.of fun p i' ↦ if p.1 = i' then h.ofLp p else 0 := (rfl)

/-- Entrywise evaluation of `HMat`. -/
@[simp] theorem HMat_apply {ι : Type*} {β : ι → Type*} [DecidableEq ι]
    (h : LowerSpace ι β) (p : Σ i, β i) (i' : ι) :
    HMat h p i' = if p.1 = i' then h.ofLp p else 0 := (rfl)

/-- Diagonal square-root matrix `diag(√h)`. -/
noncomputable def diagSqrt {ι : Type*} {β : ι → Type*} [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (h : LowerSpace ι β) : Matrix (Σ i, β i) (Σ i, β i) ℝ :=
  Matrix.diagonal (fun p ↦ Real.sqrt (h.ofLp p))

/-- Definitional unfolding of `diagSqrt`. -/
theorem diagSqrt_def {ι : Type*} {β : ι → Type*} [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (h : LowerSpace ι β) : diagSqrt h = Matrix.diagonal (fun p ↦ Real.sqrt (h.ofLp p)) := (rfl)

/-- Entrywise evaluation of `diagSqrt`. -/
@[simp] theorem diagSqrt_apply {ι : Type*} {β : ι → Type*} [DecidableEq ι]
    [∀ i, DecidableEq (β i)] (h : LowerSpace ι β) (p q : Σ i, β i) :
    diagSqrt h p q = if p = q then Real.sqrt (h.ofLp p) else 0 := by
  simp [diagSqrt_def, Matrix.diagonal_apply]

/-- Every covariance block `B^i(p)` on `simplexBlock β i` factors as `Λ^i (Λ^i)ᵀ`. -/
theorem exists_factor_BBlock {ι : Type*} {β : ι → Type*} {i : ι} [Fintype (β i)]
    [DecidableEq (β i)] {p : BlockSpace β i} (hp : p ∈ simplexBlock β i) :
    let u : Matrix (β i) Unit ℝ := Matrix.replicateCol Unit (fun j ↦ Real.sqrt (p.ofLp j))
    ∃ V : Matrix (β i) (Fin (Fintype.card (β i) - 1)) ℝ,
      V.IsOrthonormalCols ∧ uᵀ * V = 0 ∧ u * uᵀ + V * Vᵀ = 1 ∧
        let Λ := Matrix.diagonal (fun j ↦ Real.sqrt (p.ofLp j)) * V; BBlock p = Λ * Λᵀ := by
  dsimp only; have hp' := mem_simplexBlock_iff'.mp hp
  let u : Matrix (β i) Unit ℝ := Matrix.replicateCol Unit (fun j ↦ Real.sqrt (p.ofLp j))
  have hu : u.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext r s; cases r; cases s
    simp only [u, Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply,
      Matrix.one_apply_eq]
    exact (Finset.sum_congr rfl fun j _ ↦ Real.mul_self_sqrt (hp'.1 j)).trans hp'.2
  obtain ⟨V₀, hV₀, huV₀, hsum₀⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype hu
  let e : Fin (Fintype.card (β i) - 1) ≃ Fin (Fintype.card (β i) - Fintype.card Unit) :=
    finCongr (by simp)
  let V : Matrix (β i) (Fin (Fintype.card (β i) - 1)) ℝ := V₀.submatrix id e
  have hsub (j : β i) (k : Fin (Fintype.card (β i) - 1)) : V j k = V₀ j (e k) := rfl
  have hV : V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    have hid := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hV₀) (e a)) (e b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      e.apply_eq_iff_eq] at hid
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hsub] using hid
  have huV : uᵀ * V = 0 := by
    ext a b; have h0 := congr_fun (congr_fun huV₀ a) (e b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h0
    simpa [Matrix.mul_apply, Matrix.transpose_apply, hsub] using h0
  have hsum : u * uᵀ + V * Vᵀ = 1 := by
    rw [show V * Vᵀ = V₀ * V₀ᵀ from by
      ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, hsub]
      exact e.sum_comp fun k ↦ V₀ j₁ k * V₀ j₂ k]
    exact hsum₀
  refine ⟨V, hV, huV, hsum, ?_⟩
  let D : Matrix (β i) (β i) ℝ := Matrix.diagonal (fun j ↦ Real.sqrt (p.ofLp j))
  have hB : BBlock p = D * (1 - u * uᵀ) * D := by
    ext j₁ j₂; simp only [BBlock_apply, D, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.sub_apply, Matrix.one_apply, u, Matrix.transpose_apply, Matrix.replicateCol_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq,
      mul_ite, mul_zero, Fintype.sum_unique]
    have hs₁ := Real.mul_self_sqrt (hp'.1 j₁); have hs₂ := Real.mul_self_sqrt (hp'.1 j₂)
    by_cases h12 : j₁ = j₂
    · subst h12; simp only [↓reduceIte]; (conv_lhs => rw [← hs₁]); ring
    · simp only [h12, ↓reduceIte, zero_sub]; (conv_lhs => rw [← hs₁, ← hs₂]); ring
  rw [hB, ← eq_sub_of_add_eq' hsum]
  simp only [D, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Every covariance block `B^i(p)` on `simplexBlock β i` is positive semidefinite. -/
theorem BBlock_posSemidef {ι : Type*} {β : ι → Type*} {i : ι} [Finite (β i)]
    [DecidableEq (β i)] {p : BlockSpace β i} (hp : p ∈ simplexBlock β i) :
    (BBlock p).PosSemidef := by
  let : Fintype (β i) := Fintype.ofFinite (β i)
  obtain ⟨V, _, _, _, hB⟩ := exists_factor_BBlock hp; rw [hB]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (Matrix.diagonal (fun j ↦ Real.sqrt (p.ofLp j)) * V)

/-- Every covariance block `B^i(p)` on `simplexBlock β i` has spectral norm at most `1`. -/
theorem spectralNorm_BBlock_le_one {ι : Type*} {β : ι → Type*} {i : ι} [Fintype (β i)]
    [DecidableEq (β i)] {p : BlockSpace β i} (hp : p ∈ simplexBlock β i) :
    Matrix.spectralNorm (BBlock p) ≤ 1 := by
  obtain ⟨V, hV, _, _, hB⟩ := exists_factor_BBlock hp
  have hD : Matrix.spectralNorm (Matrix.diagonal (fun j ↦ Real.sqrt (p.ofLp j))) ≤ 1 :=
    spectralNorm_diagonal_le _ zero_le_one fun j ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      exact le_one_of_mem_simplexBlock hp j
  have hΛ : Matrix.spectralNorm (Matrix.diagonal (fun j ↦ Real.sqrt (p.ofLp j)) * V) ≤ 1 :=
    (Matrix.spectralNorm_mul_le _ _).trans (by
      simpa using mul_le_mul hD hV.spectralNorm_le_one (Matrix.spectralNorm_nonneg _) zero_le_one)
  rw [hB, Matrix.spectralNorm_mul_transpose_self]
  exact (sq_le_one_iff₀ (Matrix.spectralNorm_nonneg _)).mpr hΛ

/-- The block-diagonal covariance `B(h)` on `simplexProd ι β` factors as `Λ Λᵀ`. -/
theorem exists_factor_BMat {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {h : LowerSpace ι β}
    (hh : h ∈ simplexProd ι β) :
    ∃ V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ,
      Vᵀ * V = 1 ∧ (sqrtHMat h)ᵀ * V = 0 ∧ sqrtHMat h * (sqrtHMat h)ᵀ + V * Vᵀ = 1 ∧
        (let Λ := diagSqrt h * V; BMat h = Λ * Λᵀ) := by
  have hh_blk : ∀ i, blockVec h i ∈ simplexBlock β i := fun i ↦ by
    rw [simplexProd_def] at hh; exact hh i
  let V_i (i : ι) := (exists_factor_BBlock (hh_blk i)).choose
  have hV_spec (i : ι) := (exists_factor_BBlock (hh_blk i)).choose_spec
  let V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ := Matrix.blockDiagonal' V_i
  have hVtV : Vᵀ * V = 1 := by
    simp only [V, Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]
    rw [show (fun i ↦ (V_i i)ᵀ * V_i i) = 1 from
      funext fun i ↦ Matrix.isOrthonormalCols_iff.mp (hV_spec i).1]
    exact Matrix.blockDiagonal'_one
  have hHV : (sqrtHMat h)ᵀ * V = 0 := by
    ext i' ⟨i, k⟩; simp only [Matrix.mul_apply, Matrix.transpose_apply, sqrtHMat_apply, V,
      Matrix.blockDiagonal'_apply, Matrix.zero_apply, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single i fun r hr ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hr]]
    by_cases hii : i = i'
    · subst hii; simpa [V_i, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.replicateCol_apply] using congr_fun (congr_fun (hV_spec i).2.1 ()) k
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [hii]
  have hsum : sqrtHMat h * (sqrtHMat h)ᵀ + V * Vᵀ = 1 := by
    rw [show V * Vᵀ = Matrix.blockDiagonal' (fun i ↦ V_i i * (V_i i)ᵀ) by
      simp [V, Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp only [Matrix.add_apply, Matrix.mul_apply, sqrtHMat_apply,
      Matrix.transpose_apply, Matrix.blockDiagonal'_apply, Matrix.one_apply]
    rw [Fintype.sum_eq_single i₁ fun x hx ↦ by simp [hx.symm]]
    by_cases h12 : i₁ = i₂
    · subst h12; simpa [V_i, Matrix.mul_apply, Matrix.transpose_apply, Matrix.replicateCol_apply,
        Matrix.add_apply, Matrix.one_apply] using congr_fun (congr_fun (hV_spec i₁).2.2.1 j₁) j₂
    · simp [h12, Ne.symm h12]
  refine ⟨V, hVtV, hHV, hsum, ?_⟩; dsimp only
  have hD : diagSqrt h = Matrix.blockDiagonal'
      (fun i ↦ Matrix.diagonal (fun j ↦ Real.sqrt ((blockVec h i).ofLp j))) := by
    rw [diagSqrt_def, Matrix.blockDiagonal'_diagonal]; congr 1; funext ⟨i, j⟩; simp [blockVec_apply]
  rw [hD, ← Matrix.blockDiagonal'_mul, Matrix.blockDiagonal'_transpose,
    ← Matrix.blockDiagonal'_mul, BMat_def]; congr 1; funext i; exact (hV_spec i).2.2.2

/-- The block-diagonal covariance matrix `B(h)` is positive semidefinite on `simplexProd ι β`. -/
theorem BMat_posSemidef {ι : Type*} {β : ι → Type*} [Finite ι] [DecidableEq ι]
    [∀ i, Finite (β i)] [∀ i, DecidableEq (β i)] {h : LowerSpace ι β}
    (hh : h ∈ simplexProd ι β) : (BMat h).PosSemidef := by
  have := Fintype.ofFinite ι; let : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  obtain ⟨V, _, _, _, hB⟩ := exists_factor_BMat hh; rw [hB]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (diagSqrt h * V)

/-- The block-diagonal covariance `B(h)` has spectral norm at most `1` on `simplexProd ι β`. -/
theorem spectralNorm_BMat_le_one {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] {h : LowerSpace ι β}
    (hh : h ∈ simplexProd ι β) : Matrix.spectralNorm (BMat h) ≤ 1 := by
  rw [BMat_def]; exact spectralNorm_blockDiagonal'_le _ zero_le_one fun i ↦
    spectralNorm_BBlock_le_one (by rw [simplexProd_def] at hh; exact hh i)

end BFactorization

section CongruenceIdentities

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)]

/-- Block-norm bound `Hᵀ * H ⪯ 1` on `simplexProd ι β`. -/
theorem posSemidef_one_sub_HMat_transpose_mul_HMat {h : LowerSpace ι β}
    (hh : h ∈ simplexProd ι β) : (1 - (HMat h)ᵀ * HMat h).PosSemidef := by
  have hdiag : (HMat h)ᵀ * HMat h =
      Matrix.diagonal (fun i : ι ↦ ∑ j : β i, (h.ofLp ⟨i, j⟩) ^ 2) := by
    ext i₁ i₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, HMat_apply,
      Matrix.diagonal_apply, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single i₁ fun r hr ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hr]]
    by_cases h12 : i₁ = i₂ <;> simp [h12, sq]
  rw [show (1 : Matrix ι ι ℝ) - (HMat h)ᵀ * HMat h = Matrix.diagonal (fun i : ι ↦
      1 - ∑ j : β i, (h.ofLp ⟨i, j⟩) ^ 2) by
    rw [hdiag]; ext i₁ i₂; by_cases h12 : i₁ = i₂ <;> simp [h12], Matrix.posSemidef_diagonal_iff]
  intro i; have hi := (mem_simplexProd_iff.mp hh) i
  have hle : ∑ j : β i, (h.ofLp ⟨i, j⟩) ^ 2 ≤ ∑ j : β i, h.ofLp ⟨i, j⟩ := Finset.sum_le_sum
    fun j _ ↦ by rw [sq]; exact mul_le_of_le_one_left (hi.1 j) (le_one_of_mem_simplexProd hh i j)
  linarith [hi.2]

section WithDecidable

variable [∀ i, DecidableEq (β i)]

private lemma lambda_congr_eq (h : LowerSpace ι β)
    (V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ)
    (M : Matrix (Σ i, β i) (Σ i, β i) ℝ) :
    (diagSqrt h * V)ᵀ * M * (diagSqrt h * V) = Vᵀ * (diagSqrt h * M * diagSqrt h) * V := by
  simp only [Matrix.transpose_mul, diagSqrt_def, Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma diagSqrt_mul_self_eq {h : LowerSpace ι β} (hh : ∀ p, 0 ≤ h.ofLp p) :
    diagSqrt h * diagSqrt h = Matrix.diagonal h.ofLp := by
  ext p q; simp only [diagSqrt_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hpq : p = q <;> simp [hpq, Real.mul_self_sqrt (hh _)]

private lemma diagSqrt_mul_diagInv_mul_diagSqrt_eq {h : LowerSpace ι β} (hh : ∀ p, 0 < h.ofLp p) :
    diagSqrt h * diagInv h * diagSqrt h = 1 := by
  ext p q; simp only [diagSqrt_def, diagInv_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte]
    rw [mul_right_comm, Real.mul_self_sqrt (hh p).le, mul_inv_cancel₀ (hh p).ne']
  · simp [hpq]

private lemma diagSqrt_mul_diagInv_sq_mul_diagSqrt_eq {h : LowerSpace ι β}
    (hh : ∀ p, 0 < h.ofLp p) :
    diagSqrt h * (diagInv h * diagInv h) * diagSqrt h = diagInv h := by
  ext p q; simp only [diagSqrt_def, diagInv_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte]
    rw [mul_assoc, mul_left_comm (Real.sqrt _), Real.mul_self_sqrt (hh p).le]
    field_simp [(hh p).ne']
  · simp [hpq]

private lemma diagSqrt_mul_sqrtHMat_eq {h : LowerSpace ι β} (hh : ∀ p, 0 ≤ h.ofLp p) :
    diagSqrt h * sqrtHMat h = HMat h := by
  ext ⟨i, j⟩ i'; rw [diagSqrt_def, Matrix.diagonal_mul]
  by_cases h12 : i = i' <;> simp [h12, Real.mul_self_sqrt (hh ⟨i, j⟩)]

private lemma posSemidef_congr_diag_sub {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Finite κ₂] [DecidableEq κ₂] {Q : Matrix κ₁ κ₂ ℝ} (hQ : Qᵀ * Q = 1) (d : κ₁ → ℝ) (c : ℝ)
    (hd : ∀ p, c ≤ d p) :
    (Qᵀ * Matrix.diagonal d * Q - c • (1 : Matrix κ₂ κ₂ ℝ)).PosSemidef := by
  rw [show Qᵀ * Matrix.diagonal d * Q - c • (1 : Matrix κ₂ κ₂ ℝ) =
      Qᵀ * Matrix.diagonal (fun p ↦ d p - c) * Q by
    rw [show Matrix.diagonal (fun p ↦ d p - c) = Matrix.diagonal d - c • 1 by
      ext p q; by_cases hpq : p = q <;> simp [hpq]]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hQ]]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_diagonal_iff.mpr fun p ↦ sub_nonneg.mpr (hd p)).conjTranspose_mul_mul_same
      Q

private lemma posSemidef_sub_congr_diag {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [Finite κ₂] [DecidableEq κ₂] {Q : Matrix κ₁ κ₂ ℝ} (hQ : Qᵀ * Q = 1) (d : κ₁ → ℝ) (c : ℝ)
    (hd : ∀ p, d p ≤ c) :
    (c • (1 : Matrix κ₂ κ₂ ℝ) - Qᵀ * Matrix.diagonal d * Q).PosSemidef := by
  rw [show c • (1 : Matrix κ₂ κ₂ ℝ) - Qᵀ * Matrix.diagonal d * Q =
      Qᵀ * Matrix.diagonal (fun p ↦ c - d p) * Q by
    rw [show Matrix.diagonal (fun p ↦ c - d p) = c • 1 - Matrix.diagonal d by
      ext p q; by_cases hpq : p = q <;> simp [hpq]]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hQ]]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_diagonal_iff.mpr fun p ↦ sub_nonneg.mpr (hd p)).conjTranspose_mul_mul_same
      Q

/-- Lower congruence bound `ν • 1 ⪯ Λᵀ * Λ` on `nuMinSimplexProd ι β ν`. -/
theorem posSemidef_lambda_transpose_mul_self_sub {ν : ℝ} {h : LowerSpace ι β}
    (hh : h ∈ nuMinSimplexProd ι β ν)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ} (hV : Vᵀ * V = 1) :
    let Λ := diagSqrt h * V; (Λᵀ * Λ - ν • 1).PosSemidef := by
  dsimp only; have h1 := mem_nuMinSimplexProd_iff.mp hh
  have hc := lambda_congr_eq h V 1; simp only [Matrix.mul_one] at hc
  rw [hc, diagSqrt_mul_self_eq (mem_nonnegOrthant_iff.mp (simplexProd_subset_nonnegOrthant h1.1))]
  exact posSemidef_congr_diag_sub hV h.ofLp ν h1.2

/-- Upper congruence bound `Λᵀ * Λ ⪯ 1` on `simplexProd ι β`. -/
theorem posSemidef_one_sub_lambda_transpose_mul_self {h : LowerSpace ι β}
    (hh : h ∈ simplexProd ι β)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ} (hV : Vᵀ * V = 1) :
    let Λ := diagSqrt h * V; (1 - Λᵀ * Λ).PosSemidef := by
  dsimp only; have hc := lambda_congr_eq h V 1; simp only [Matrix.mul_one] at hc
  rw [hc, diagSqrt_mul_self_eq (mem_nonnegOrthant_iff.mp (simplexProd_subset_nonnegOrthant hh)),
    ← one_smul ℝ (1 : Matrix _ _ ℝ)]
  exact posSemidef_sub_congr_diag hV h.ofLp 1 fun ⟨i, j⟩ ↦ le_one_of_mem_simplexProd hh i j

/-- Exact congruence normalization `Λᵀ * diagInv h * Λ = 1` on `posSimplexProd ι β`. -/
theorem lambda_transpose_mul_diagInv_mul_lambda {h : LowerSpace ι β} (hh : ∀ p, 0 < h.ofLp p)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ} (hV : Vᵀ * V = 1) :
    let Λ := diagSqrt h * V; Λᵀ * diagInv h * Λ = 1 := by
  dsimp only; rw [lambda_congr_eq, diagSqrt_mul_diagInv_mul_diagSqrt_eq hh, Matrix.mul_one, hV]

/-- Lower congruence bound `1 ⪯ Λᵀ * diagInv h ^ 2 * Λ` on `posSimplexProd ι β`. -/
theorem posSemidef_lambda_transpose_mul_diagInv_sq_mul_lambda_sub_one {h : LowerSpace ι β}
    (hh : h ∈ posSimplexProd ι β)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ} (hV : Vᵀ * V = 1) :
    let Λ := diagSqrt h * V; (Λᵀ * (diagInv h * diagInv h) * Λ - 1).PosSemidef := by
  dsimp only; have h1 := mem_posSimplexProd_iff.mp hh
  rw [lambda_congr_eq, diagSqrt_mul_diagInv_sq_mul_diagSqrt_eq h1.2, diagInv_def,
    ← one_smul ℝ (1 : Matrix _ _ ℝ)]
  exact posSemidef_congr_diag_sub hV (fun p ↦ (h.ofLp p)⁻¹) 1 fun ⟨i, j⟩ ↦
    (one_le_inv₀ (h1.2 ⟨i, j⟩)).mpr (le_one_of_mem_simplexProd h1.1 i j)

/-- Upper congruence bound `Λᵀ * diagInv h ^ 2 * Λ ⪯ (1 / ν) • 1` on `nuMinSimplexProd`. -/
theorem posSemidef_inv_nu_smul_one_sub_lambda_transpose_mul_diagInv_sq_mul_lambda {ν : ℝ}
    (hν : 0 < ν) {h : LowerSpace ι β} (hh : h ∈ nuMinSimplexProd ι β ν)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ} (hV : Vᵀ * V = 1) :
    let Λ := diagSqrt h * V; ((1 / ν) • 1 - Λᵀ * (diagInv h * diagInv h) * Λ).PosSemidef := by
  dsimp only; have h1 := mem_nuMinSimplexProd_iff.mp hh
  rw [lambda_congr_eq, diagSqrt_mul_diagInv_sq_mul_diagSqrt_eq
    (fun p ↦ lt_of_lt_of_le hν (h1.2 p)), diagInv_def]
  exact posSemidef_sub_congr_diag hV (fun p ↦ (h.ofLp p)⁻¹) (1 / ν) fun p ↦
    by rw [one_div]; exact inv_anti₀ hν (h1.2 p)

/-- Orthogonality identity `Λᵀ * diagInv h * HMat h = 0`. -/
theorem lambda_transpose_mul_diagInv_mul_HMat {h : LowerSpace ι β} (hh : ∀ p, 0 < h.ofLp p)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ} (hHV : (sqrtHMat h)ᵀ * V = 0) :
    (diagSqrt h * V)ᵀ * diagInv h * HMat h = 0 := by
  have hVtH : Vᵀ * sqrtHMat h = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hHV
  rw [← diagSqrt_mul_sqrtHMat_eq fun p ↦ (hh p).le, Matrix.transpose_mul, diagSqrt_def,
    Matrix.diagonal_transpose, ← diagSqrt_def]
  calc Vᵀ * diagSqrt h * diagInv h * (diagSqrt h * sqrtHMat h)
      = Vᵀ * (diagSqrt h * diagInv h * diagSqrt h) * sqrtHMat h := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [diagSqrt_mul_diagInv_mul_diagSqrt_eq hh, Matrix.mul_one, hVtH]

/-- Exact normalization `(HMat h)ᵀ * diagInv h * HMat h = 1` on `simplexProd ι β`. -/
theorem HMat_transpose_mul_diagInv_mul_HMat {h : LowerSpace ι β} (hh : h ∈ simplexProd ι β) :
    (HMat h)ᵀ * diagInv h * HMat h = 1 := by
  rw [Matrix.mul_assoc]
  have hDH (p : Σ i, β i) (i₂ : ι) : (diagInv h * HMat h) p i₂ = (h.ofLp p)⁻¹ * HMat h p i₂ := by
    rw [diagInv_def, Matrix.diagonal_mul]
  ext i₁ i₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, hDH, HMat_apply,
    Matrix.one_apply, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single i₁ fun r hr ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hr]]
  by_cases h12 : i₁ = i₂
  · subst h12; simp only [↓reduceIte]
    exact (Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj0 : h.ofLp ⟨i₁, j⟩ = 0 <;> simp [hj0]).trans ((mem_simplexProd_iff.mp hh) i₁).2
  · simp [h12]

/-- Transposed orthogonality identity `(HMat h)ᵀ * diagInv h * Λ = 0`. -/
theorem HMat_transpose_mul_diagInv_mul_lambda {h : LowerSpace ι β} (hh : ∀ p, 0 < h.ofLp p)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ} (hHV : (sqrtHMat h)ᵀ * V = 0) :
    (HMat h)ᵀ * diagInv h * (diagSqrt h * V) = 0 := by
  have ht := congrArg Matrix.transpose (lambda_transpose_mul_diagInv_mul_HMat hh hHV)
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    show (diagInv h)ᵀ = diagInv h by rw [diagInv_def, Matrix.diagonal_transpose],
    Matrix.transpose_zero, ← Matrix.mul_assoc] at ht

end WithDecidable

end CongruenceIdentities

section MMatrixBounds

variable {ι : Type*} {β : ι → Type*} {α : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, DecidableEq (β i)]
  [Fintype α] [Nonempty α] [DecidableEq α]

/-- Reduced symmetric Jacobian transition matrix `M̂(α, h, y, V)`. -/
noncomputable def MHat (P : ProblemData ι β α) (αk : ℝ) (h : LowerSpace ι β) (y : UpperSpace α)
    (V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ) :
    Matrix (Σ i, Fin (Fintype.card (β i) - 1)) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ :=
  let Λ := diagSqrt h * V; (1 - P.η * αk) • 1 - αk • (Λᵀ * hessianH P.g h y * Λ)

/-- Definitional unfolding of `MHat`. -/
theorem MHat_def (P : ProblemData ι β α) (αk : ℝ) (h : LowerSpace ι β) (y : UpperSpace α)
    (V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ) :
    MHat P αk h y V =
      (1 - P.η * αk) • 1 - αk • ((diagSqrt h * V)ᵀ * hessianH P.g h y * (diagSqrt h * V)) :=
  (rfl)

/-- The reduced transition matrix `MHat` is Hermitian on `P.Uh ×ˢ P.Uy`. -/
theorem MHat_isHermitian (P : ProblemData ι β α) (αk : ℝ) {h : LowerSpace ι β}
    {y : UpperSpace α} (hh : h ∈ P.Uh) (hy : y ∈ P.Uy)
    (V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ) :
    (MHat P αk h y V).IsHermitian := by
  have hH : (hessianH P.g h y).IsSymm := hessianH_isSymm P.g (P.hg_contDiff.contDiffAt
    (P.domain_isOpen.mem_nhds (P.joinZY_mem_domain hh hy)))
  simp only [MHat_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]

/-- Lower PSD bound `(1 - (L_g + η) α) I ⪯ M̂` for `0 ≤ α`. -/
theorem posSemidef_MHat_sub_lower (P : ProblemData ι β α) {αk : ℝ} (hα : 0 ≤ αk)
    {h : LowerSpace ι β} {y : UpperSpace α} (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ} (hV : Vᵀ * V = 1) :
    (MHat P αk h y V - (1 - (P.Lg + P.η) * αk) • 1).PosSemidef := by
  have h1 := (posSemidef_Lg_smul_one_sub_hessianH P hh hy).conjTranspose_mul_mul_same
    (diagSqrt h * V)
  have h2 := (posSemidef_one_sub_lambda_transpose_mul_self
    (mem_posSimplexProd_iff.mp hh).1 hV).smul P.hLg_nonneg
  rw [show MHat P αk h y V - (1 - (P.Lg + P.η) * αk) • 1 =
      αk • (P.Lg • (1 - (diagSqrt h * V)ᵀ * (diagSqrt h * V)) +
        (diagSqrt h * V)ᴴ * (P.Lg • 1 - hessianH P.g h y) * (diagSqrt h * V)) by
    simp only [MHat_def, Matrix.conjTranspose_eq_transpose_of_trivial, smul_sub, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    ext p q; by_cases hpq : p = q <;> simp [hpq]; ring]
  exact (h2.add h1).smul hα

/-- Upper PSD bound `M̂ ⪯ (1 - η α) I` for `0 ≤ α`. -/
theorem posSemidef_upper_sub_MHat (P : ProblemData ι β α) {αk : ℝ} (hα : 0 ≤ αk)
    {h : LowerSpace ι β} {y : UpperSpace α} (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C)
    (V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ) :
    ((1 - P.η * αk) • 1 - MHat P αk h y V).PosSemidef := by
  have h' := mem_posSimplexProd_iff.mp hh
  rw [show (1 - P.η * αk) • 1 - MHat P αk h y V =
    αk • ((diagSqrt h * V)ᵀ * hessianH P.g h y * (diagSqrt h * V)) by rw [MHat_def]; abel]
  have hhess := (hessianH_posSemidef P (P.hUh_cov h'.1) h'.2
    (P.hUy_cov hy)).conjTranspose_mul_mul_same (diagSqrt h * V)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hhess; exact hhess.smul hα

/-- Nonnegativity of `1 - (L_g + η) α` when `α ≤ 1 / (L_g + η)`. -/
theorem one_sub_Lg_add_eta_mul_nonneg (P : ProblemData ι β α) {αk : ℝ}
    (hα : αk ≤ 1 / (P.Lg + P.η)) : 0 ≤ 1 - (P.Lg + P.η) * αk := by
  have hpos := add_pos_of_nonneg_of_pos P.hLg_nonneg P.hη_pos
  exact sub_nonneg.mpr <| (mul_le_mul_of_nonneg_left hα hpos.le).trans_eq
    (mul_one_div_cancel hpos.ne')

/-- Combined symmetry and two-sided Loewner sandwich for `MHat`. -/
theorem MHat_spectral_bounds (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ 1 / (P.Lg + P.η)) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ} (hV : Vᵀ * V = 1) :
    (MHat P αk h y V).IsHermitian ∧
      (MHat P αk h y V - (1 - (P.Lg + P.η) * αk) • 1).PosSemidef ∧
      ((1 - P.η * αk) • 1 - MHat P αk h y V).PosSemidef ∧ 0 ≤ 1 - (P.Lg + P.η) * αk :=
  let h' := mem_posSimplexProd_iff.mp hh
  ⟨MHat_isHermitian P αk (P.hUh_cov h'.1) (P.hUy_cov hy) V,
    posSemidef_MHat_sub_lower P hα_pos.le hh hy hV,
    posSemidef_upper_sub_MHat P hα_pos.le hh hy V, one_sub_Lg_add_eta_mul_nonneg P hα_le⟩

/-- Factored form `M(α, h, h, y) = Λ (Λᵀ ((1 - η α) diagInv h - α ∇²_h g(h, y)))`. -/
theorem MMat_eq_factor (P : ProblemData ι β α) (αk : ℝ) {h : LowerSpace ι β} (y : UpperSpace α)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ}
    (hB : BMat h = (diagSqrt h * V) * (diagSqrt h * V)ᵀ) :
    let Λ := diagSqrt h * V
    MMat P αk h h y = Λ * (Λᵀ * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y)) := by
  dsimp only; rw [MMat_def, hB, Matrix.mul_assoc]

/-- Swapped-factor identity relating `M(α, h, h, y)` to `MHat(α, h, y, V)`. -/
theorem MHat_eq_factor_mul (P : ProblemData ι β α) (αk : ℝ) {h : LowerSpace ι β}
    (hh : ∀ p, 0 < h.ofLp p) (y : UpperSpace α)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ} (hV : Vᵀ * V = 1) :
    let Λ := diagSqrt h * V
    MHat P αk h y V = (Λᵀ * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y)) * Λ := by
  dsimp only; rw [MHat_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc,
    lambda_transpose_mul_diagInv_mul_lambda hh hV]

/-- Characteristic polynomial factorization `charpoly(M) = X ^ |ι| * charpoly(M̂)`. -/
theorem charpoly_MMat_eq (P : ProblemData ι β α) (αk : ℝ) {h : LowerSpace ι β}
    (hh : ∀ p, 0 < h.ofLp p) (y : UpperSpace α)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ}
    (hV : Vᵀ * V = 1) (hB : BMat h = (diagSqrt h * V) * (diagSqrt h * V)ᵀ) :
    (MMat P αk h h y).charpoly = Polynomial.X ^ Fintype.card ι * (MHat P αk h y V).charpoly := by
  have hcard : Fintype.card (Σ i, Fin (Fintype.card (β i) - 1)) + Fintype.card ι =
      Fintype.card (Σ i, β i) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have : 1 ≤ Fintype.card (β i) := Fintype.card_pos; omega
  rw [MMat_eq_factor P αk y hB, MHat_eq_factor_mul P αk hh y hV]
  have hcp := Matrix.charpoly_mul_comm_of_le (diagSqrt h * V)
    ((diagSqrt h * V)ᵀ * ((1 - P.η * αk) • diagInv h - αk • hessianH P.g h y)) (by omega)
  rwa [show Fintype.card (Σ i, β i) -
    Fintype.card (Σ i, Fin (Fintype.card (β i) - 1)) = Fintype.card ι by omega] at hcp

private lemma spectrum_MHat_bounds (P : ProblemData ι β α) {αk : ℝ} (hα : 0 ≤ αk)
    {h : LowerSpace ι β} {y : UpperSpace α} (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C)
    {V : Matrix (Σ i, β i) (Σ i, Fin (Fintype.card (β i) - 1)) ℝ} (hV : Vᵀ * V = 1) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (MHat P αk h y V)) :
    1 - (P.Lg + P.η) * αk ≤ μ ∧ μ ≤ 1 - P.η * αk := by
  have h' := mem_posSimplexProd_iff.mp hh
  have hH := MHat_isHermitian P αk (P.hUh_cov h'.1) (P.hUy_cov hy) V
  rw [hH.spectrum_real_eq_range_eigenvalues] at hμ; obtain ⟨k, rfl⟩ := hμ
  let v := hH.eigenvectorBasis k; have hv := hH.eigenvectorBasis.orthonormal.1 k
  have hv_eq : ⟪v, (MHat P αk h y V).toEuclideanLin v⟫_ℝ = hH.eigenvalues k := by
    have he : (MHat P αk h y V).toEuclideanLin v = hH.eigenvalues k • v := by
      ext p; simpa [Matrix.toLpLin_apply, v] using congr_fun (hH.mulVec_eigenvectorBasis k) p
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  have hup := inner_nonneg_of_posSemidef (posSemidef_upper_sub_MHat P hα hh hy V) v
  have hlo := inner_nonneg_of_posSemidef (posSemidef_MHat_sub_lower P hα hh hy hV) v
  rw [inner_smul_one_sub, hv, one_pow, mul_one, hv_eq] at hup
  rw [show (MHat P αk h y V - (1 - (P.Lg + P.η) * αk) • 1).toEuclideanLin v =
    (MHat P αk h y V).toEuclideanLin v - (1 - (P.Lg + P.η) * αk) • v by
    ext p; simp [Matrix.toLpLin_apply], inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one, hv_eq] at hlo
  exact ⟨by linarith, by linarith⟩

/-- Sharp spectral characterization of `M(α, h, h, y)`: zero lies in the spectrum, and every
eigenvalue `μ` is either `0` or in `[1 - (L_g + η) α, 1 - η α]`. -/
theorem MMat_mulVec_eigenvalue_bounds (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (hα_le : αk ≤ 1 / (P.Lg + P.η)) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C) :
    0 ∈ spectrum ℝ (MMat P αk h h y) ∧ ∀ μ ∈ spectrum ℝ (MMat P αk h h y),
      (μ = 0 ∨ (1 - (P.Lg + P.η) * αk ≤ μ ∧ μ ≤ 1 - P.η * αk)) ∧
        0 ≤ μ ∧ μ ≤ 1 - P.η * αk ∧ 1 - P.η * αk < 1 := by
  have h' := mem_posSimplexProd_iff.mp hh
  obtain ⟨V, hV, _, _, hB⟩ := exists_factor_BMat h'.1
  have hchar := charpoly_MMat_eq P αk h'.2 y hV hB
  have h0 : (0 : ℝ) ∈ spectrum ℝ (MMat P αk h h y) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow Fintype.card_ne_zero, zero_mul]
  have h1_lt : 1 - P.η * αk < 1 := by linarith [mul_pos P.hη_pos hα_pos]
  have hlo_nn := one_sub_Lg_add_eta_mul_nonneg P hα_le
  have hup_nn : 0 ≤ 1 - P.η * αk := by
    linarith [mul_le_mul_of_nonneg_right (show P.η ≤ P.Lg + P.η by linarith [P.hLg_nonneg])
      hα_pos.le]
  refine ⟨h0, fun μ hμ ↦ ?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero] at hμ
  rcases hμ with hpow | heval
  · obtain rfl : μ = 0 := eq_zero_of_pow_eq_zero hpow; exact ⟨Or.inl rfl, le_rfl, hup_nn, h1_lt⟩
  · have hb := spectrum_MHat_bounds P hα_pos.le hh hy hV
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr heval)
    exact ⟨Or.inr hb, hlo_nn.trans hb.1, hb.2, h1_lt⟩

/-- Spectral bounds for `M(α, h, h, y)` specialized to `0 < α ≤ P.barAlpha`. -/
theorem MMat_mulVec_eigenvalue_bounds_of_le_barAlpha (P : ProblemData ι β α) {αk : ℝ}
    (hα_pos : 0 < αk) (hα_le : αk ≤ P.barAlpha) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C) :
    0 ∈ spectrum ℝ (MMat P αk h h y) ∧ ∀ μ ∈ spectrum ℝ (MMat P αk h h y),
      (μ = 0 ∨ (1 - (P.Lg + P.η) * αk ≤ μ ∧ μ ≤ 1 - P.η * αk)) ∧
        0 ≤ μ ∧ μ ≤ 1 - P.η * αk ∧ 1 - P.η * αk < 1 :=
  MMat_mulVec_eigenvalue_bounds P hα_pos (hα_le.trans P.barAlpha_le_inv_Lg_add_eta) hh hy

/-- For any positive step size `0 < α`, `1 - M(α, h, h, y)` is invertible on
`posSimplexProd ι β ×ˢ P.C`. -/
theorem isUnit_one_sub_MMat_of_pos (P : ProblemData ι β α) {αk : ℝ} (hα : 0 < αk)
    {h : LowerSpace ι β} {y : UpperSpace α} (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C) :
    IsUnit (1 - MMat P αk h h y) := by
  have h' := mem_posSimplexProd_iff.mp hh
  obtain ⟨V, hV, _, _, hB⟩ := exists_factor_BMat h'.1
  have hchar := charpoly_MMat_eq P αk h'.2 y hV hB
  have hnot_mem : (1 : ℝ) ∉ spectrum ℝ (MMat P αk h h y) := fun hmem ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul] at hmem
    linarith [(spectrum_MHat_bounds P hα.le hh hy hV
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hmem)).2, mul_pos P.hη_pos hα]
  rwa [spectrum.mem_iff, map_one, not_not] at hnot_mem

/-- Invertibility of `1 - M(α, h, h, y)` for `0 < α ≤ 1 / (L_g + η)`. -/
theorem isUnit_one_sub_MMat (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (_hα_le : αk ≤ 1 / (P.Lg + P.η)) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C) : IsUnit (1 - MMat P αk h h y) :=
  isUnit_one_sub_MMat_of_pos P hα_pos hh hy

/-- Invertibility of `1 - M(α, h, h, y)` for `0 < α ≤ P.barAlpha`. -/
theorem isUnit_one_sub_MMat_of_le_barAlpha (P : ProblemData ι β α) {αk : ℝ} (hα_pos : 0 < αk)
    (_hα_le : αk ≤ P.barAlpha) {h : LowerSpace ι β} {y : UpperSpace α}
    (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C) : IsUnit (1 - MMat P αk h h y) :=
  isUnit_one_sub_MMat_of_pos P hα_pos hh hy

/-- Uniqueness of the Jacobian fixed point `R = M(α, h, h, y) R + U`. -/
theorem eq_inv_one_sub_MMat_mul_of_eq (P : ProblemData ι β α) {αk : ℝ} (hα : 0 < αk)
    {h : LowerSpace ι β} {y : UpperSpace α} (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C)
    {R U : Matrix (Σ i, β i) α ℝ} (hR : R = MMat P αk h h y * R + U) :
    R = (1 - MMat P αk h h y)⁻¹ * U := by
  have hu := (1 - MMat P αk h h y).isUnit_iff_isUnit_det.mp
    (isUnit_one_sub_MMat_of_pos P hα hh hy)
  have hd : (1 - MMat P αk h h y) * R = U := by
    rw [Matrix.sub_mul, Matrix.one_mul]; exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hR)
  rw [← hd, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

/-- Characterization of `R = M(α, h, h, y) R + U` via matrix inversion. -/
theorem eq_inv_one_sub_MMat_mul_iff (P : ProblemData ι β α) {αk : ℝ} (hα : 0 < αk)
    {h : LowerSpace ι β} {y : UpperSpace α} (hh : h ∈ posSimplexProd ι β) (hy : y ∈ P.C)
    (R U : Matrix (Σ i, β i) α ℝ) :
    R = MMat P αk h h y * R + U ↔ R = (1 - MMat P αk h h y)⁻¹ * U := by
  refine ⟨eq_inv_one_sub_MMat_mul_of_eq P hα hh hy, fun hR ↦ ?_⟩
  have hu := (1 - MMat P αk h h y).isUnit_iff_isUnit_det.mp
    (isUnit_one_sub_MMat_of_pos P hα hh hy)
  have hd : (1 - MMat P αk h h y) * R = U := by
    rw [hR, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  rw [Matrix.sub_mul, Matrix.one_mul] at hd; rw [add_comm]; exact sub_eq_iff_eq_add.mp hd

end MMatrixBounds

end Papers.arxiv_2306_14235
