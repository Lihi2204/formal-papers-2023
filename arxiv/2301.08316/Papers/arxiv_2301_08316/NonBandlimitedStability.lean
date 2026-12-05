module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailey Rester, Anzhelika Vasilyeva, James
   V. Lambers, "Convergence Analysis of a Krylov Subspace Spectral Method for the 1-D Wave
   Equation in an Inhomogeneous Medium", arXiv:2301.08316 (v2),
   https://arxiv.org/abs/2301.08316. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08316.StabilityG12G21

/-!
# Unconditional Stability for General Non-Bandlimited Potentials

Direct $\ell^2$-operator-norm proof of unconditional $C_N$-stability (`thm33new`) for the
two-node KSS method with constant leading coefficient $p \equiv \bar{p}$ and any bounded
$2\pi$-periodic potential $q$ with $\bar{q} > 0$, together with non-bandlimited benchmark
witnesses (`exampleQ1`, `exampleQ0`) from Section 4.4.

## Main declarations

* `discWaveOpFourier_constP_sub_constWaveDiag`: exact Fourier-space factorization
  $\hat{L}_N - C_N^{\mathrm{diag}} = U_N \tilde{Q}_N U_N^H$ when $p \equiv \bar{p}$.
* `thm33new_explicit`: explicit $C_N$-operator norm bound
  $\|S_N(\Delta t)\|_{C_N} \le 1 + (5 / \sqrt{\bar{q}}) \|\tilde{q}\|_\infty |\Delta t|$
  for any bounded periodic $q$ with $\bar{q} > 0$ and any $\bar{p} \ge 0$.
* `thm33new`, `thm33new_of_continuous`, `thm33new_of_const`: existential constant-coefficient
  stability theorems matching Section 4.4 Theorem 4.1 (`thm33new`).
* `exampleQ1`, `exampleQ1_witness`, `exampleQ0`, `exampleQ0_witness`: non-bandlimited continuous
  and piecewise constant Section 4.4 benchmark potentials (`eqnumexpQ1`, `eqnumexpQ0`) and their
  instantiations of `thm33new_of_continuous` and `thm33new`.

## Source correspondence

Corresponds to Section 4.4 (`eqnumexpQ1`, `eqnumexpQ0`, and Theorem 4.1 `\label{thm33new}`, lines
1813--1880) of `Rester_Vasilyeva_Lambers_ETNA.tex`
(`arXiv:2301.08316v2`).

## Formalization notes

* Theorem 4.1 (`thm33new`) in `Rester_Vasilyeva_Lambers_ETNA.tex` assumes $q''$ is piecewise
  $C^1$ and proves an $\ell^\infty$ row-sum estimate on `gramFourier11`--`gramFourier22` via
  Fourier decay $|\hat{q}(\omega)| \le C_0 \|\tilde{q}\|_\infty / (|\omega|^3 + 1)$ (whose
  draft proof at lines 1892--1977 relies on that decay bound and leaves `gramFourier12`,
  `gramFourier21`, and `gramFourier22` incomplete). Splitting `kssConjFourier` directly into
  the unitary free propagator `freeBlock` plus a diagonal-scaled fluctuation block `pertBlock`
  yields the stronger stability bound `thm33new` for every bounded $2\pi$-periodic $q$ with
  $\bar{q} > 0$, including discontinuous potentials such as `exampleQ0`.
-/

public section

noncomputable section

open Complex Matrix Real
open scoped BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2301_08316

local instance instFactTwoPiPosNBS : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### 1. Fourier Fluctuation Operator and Norm Bound -/

section FluctuationOperator

private lemma diagonal_const_mul_one {n : Type*} [DecidableEq n] (c : ℂ) :
    diagonal (fun _ : n ↦ c) = c • (1 : Matrix n n ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Exact Fourier-space identity $\hat{L}_N - C_N^{\mathrm{diag}} = U_N \tilde{Q}_N U_N^H$ for
constant leading coefficient $p \equiv \bar{p}$. -/
lemma discWaveOpFourier_constP_sub_constWaveDiag (pbar : ℝ) (q : AddCircle (2 * π) → ℝ)
    (M : ℕ) [NeZero M] :
    discWaveOpFourier (fun _ ↦ pbar) q M - constWaveDiag pbar (meanCoeff q) M =
      dftModeMatrix M * diagGridMatrix (fluctPart q) M * (dftModeMatrix M)ᴴ := by
  have hU1 : (dftModeMatrix M)ᴴ * dftModeMatrix M = 1 := dftModeMatrix_conjTranspose_mul_self M
  have hU2 : dftModeMatrix M * (dftModeMatrix M)ᴴ = 1 := dftModeMatrix_mul_conjTranspose M
  have hP : diagGridMatrix (fun _ ↦ pbar) M = (pbar : ℂ) • (1 : Matrix _ _ ℂ) := by
    rw [diagGridMatrix_def]; exact diagonal_const_mul_one _
  have hderiv :
      dftModeMatrix M * ((derivMatrix M)ᴴ * diagGridMatrix (fun _ ↦ pbar) M * derivMatrix M) *
          (dftModeMatrix M)ᴴ =
        diagonal (fun i : Fin (gridSize M) ↦ ((pbar * (waveFreq M i : ℝ) ^ 2 : ℝ) : ℂ)) := by
    rw [hP, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hsplit :
        dftModeMatrix M * ((derivMatrix M)ᴴ * derivMatrix M) * (dftModeMatrix M)ᴴ =
          (dftModeMatrix M * (derivMatrix M)ᴴ * (dftModeMatrix M)ᴴ) *
            (dftModeMatrix M * derivMatrix M * (dftModeMatrix M)ᴴ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((dftModeMatrix M)ᴴ) (dftModeMatrix M), hU1, Matrix.one_mul]
    rw [hsplit, derivMatrix_conjTranspose_fourier_eq, derivMatrix_fourier_eq,
      Matrix.neg_mul, diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.smul_apply, Matrix.neg_apply, diagonal_apply_eq, smul_eq_mul]
      rw [mul_mul_mul_comm, Complex.I_mul_I]; push_cast; ring
    · simp [hij]
  have hQ : diagGridMatrix q M =
      (meanCoeff q : ℂ) • (1 : Matrix _ _ ℂ) + diagGridMatrix (fluctPart q) M := by
    rw [diagGridMatrix_def, diagGridMatrix_def, ← diagonal_const_mul_one]
    ext i j; by_cases hij : i = j <;> simp [hij, fluctPart_apply]
  have hQconj : dftModeMatrix M * ((meanCoeff q : ℂ) • (1 : Matrix _ _ ℂ)) *
      (dftModeMatrix M)ᴴ = diagonal (fun _ : Fin (gridSize M) ↦ (meanCoeff q : ℂ)) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU2, diagonal_const_mul_one]
  rw [discWaveOpFourier_def, discWaveOp_def, Matrix.mul_add, Matrix.add_mul, hderiv, hQ,
    Matrix.mul_add, Matrix.add_mul, hQconj, ← add_assoc]
  have hC :
      diagonal (fun i : Fin (gridSize M) ↦ ((pbar * (waveFreq M i : ℝ) ^ 2 : ℝ) : ℂ)) +
          diagonal (fun _ : Fin (gridSize M) ↦ (meanCoeff q : ℂ)) =
        constWaveDiag pbar (meanCoeff q) M := by
    rw [diagonal_add, constWaveDiag_def]
    congr 1; ext i; simp [kssNode_def]
  rw [hC, add_sub_cancel_left]

private lemma norm_toEuclideanCLM_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) {R : ℝ} (hR : 0 ≤ R) (hd : ∀ i, ‖d i‖ ≤ R) (y : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (diagonal d) y‖ ≤ R * ‖y‖ := by
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (diagonal d) y‖ ^ 2 ≤ (R * ‖y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcomp : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (diagonal d) y) i = d i * y i := by
      change (diagonal d *ᵥ y.ofLp) i = d i * y i
      rw [Matrix.mulVec_diagonal]
    rw [hcomp, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)
  have hnn : 0 ≤ R * ‖y‖ := mul_nonneg hR (norm_nonneg y)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

private lemma bddAbove_fluctPart_abs {q : AddCircle (2 * π) → ℝ}
    (hq_bdd : ∃ B : ℝ, ∀ x, |q x| ≤ B) :
    BddAbove (Set.range fun x : AddCircle (2 * π) ↦ |fluctPart q x|) := by
  obtain ⟨B, hB⟩ := hq_bdd
  refine ⟨B + |meanCoeff q|, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [fluctPart_apply]
  exact (abs_sub _ _).trans (add_le_add (hB x) le_rfl)

private lemma norm_fluctFourierOp_le {q : AddCircle (2 * π) → ℝ}
    (hbdd : BddAbove (Set.range fun x : AddCircle (2 * π) ↦ |fluctPart q x|))
    (M : ℕ) [NeZero M] (x : EuclideanSpace ℂ (Fin (gridSize M))) :
    ‖Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ)
        (dftModeMatrix M * diagGridMatrix (fluctPart q) M * (dftModeMatrix M)ᴴ) x‖ ≤
      fluctSupNorm q * ‖x‖ := by
  have hU_mem := dftModeMatrix_mem_unitaryGroup M
  have hUh_mem : (dftModeMatrix M)ᴴ ∈ Matrix.unitaryGroup (Fin (gridSize M)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    have h := Matrix.mem_unitaryGroup_iff.mp hU_mem
    simp [Matrix.star_eq_conjTranspose] at h ⊢
  let U : EuclideanSpace ℂ (Fin (gridSize M)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (gridSize M)) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨dftModeMatrix M, hU_mem⟩
  let Uh : EuclideanSpace ℂ (Fin (gridSize M)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (gridSize M)) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨(dftModeMatrix M)ᴴ, hUh_mem⟩
  have heq :
      Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ)
          (dftModeMatrix M * diagGridMatrix (fluctPart q) M * (dftModeMatrix M)ᴴ) x =
        U (Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ)
          (diagGridMatrix (fluctPart q) M) (Uh x)) := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.ofLp_toEuclideanCLM, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    change (dftModeMatrix M * diagGridMatrix (fluctPart q) M * (dftModeMatrix M)ᴴ) *ᵥ x.ofLp =
      dftModeMatrix M *ᵥ (diagGridMatrix (fluctPart q) M *ᵥ ((dftModeMatrix M)ᴴ *ᵥ x.ofLp))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [heq, U.norm_map, diagGridMatrix_def]
  refine (norm_toEuclideanCLM_diagonal_le _ (fluctSupNorm_nonneg q) (fun j ↦ ?_) (Uh x)).trans_eq
    (by rw [Uh.norm_map])
  rw [Complex.norm_real, Real.norm_eq_abs, fluctSupNorm_def]
  exact le_csSup hbdd ⟨gridPoint M j, rfl⟩

end FluctuationOperator

/-! ### 2. Direct Block Splitting of `kssConjFourier` and Stability Theorems -/

section DirectStability

private lemma norm_sq_rot_pair {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (a b : ℂ) :
    ‖(c : ℂ) * a + (s : ℂ) * b‖ ^ 2 + ‖-(s : ℂ) * a + (c : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, neg_zero]
  linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * hcs

private lemma norm_freeBlock_le {pbar qbar : ℝ} (M : ℕ) (dt : ℝ)
    (v : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    ‖Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ)
        (Matrix.fromBlocks
          (diagonal fun i ↦ (Real.cos (Real.sqrt (kssNode pbar qbar (waveFreq M i)) * dt) : ℂ))
          (diagonal fun i ↦ (Real.sin (Real.sqrt (kssNode pbar qbar (waveFreq M i)) * dt) : ℂ))
          (diagonal fun i ↦ (-Real.sin (Real.sqrt (kssNode pbar qbar (waveFreq M i)) * dt) : ℂ))
          (diagonal fun i ↦ (Real.cos (Real.sqrt (kssNode pbar qbar (waveFreq M i)) * dt) : ℂ)))
        v‖ ≤ ‖v‖ := by
  let l : Fin (gridSize M) → ℝ := fun i ↦ kssNode pbar qbar (waveFreq M i)
  let c : Fin (gridSize M) → ℝ := fun i ↦ Real.cos (Real.sqrt (l i) * dt)
  let s : Fin (gridSize M) → ℝ := fun i ↦ Real.sin (Real.sqrt (l i) * dt)
  let F := Matrix.fromBlocks
    (diagonal fun i ↦ (c i : ℂ)) (diagonal fun i ↦ (s i : ℂ))
    (diagonal fun i ↦ (-s i : ℂ)) (diagonal fun i ↦ (c i : ℂ))
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ) F v‖ ^ 2 =
      ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) F v) (Sum.inl i) =
        (c i : ℂ) * v (Sum.inl i) + (s i : ℂ) * v (Sum.inr i) := by
      change (F *ᵥ v.ofLp) (Sum.inl i) = _
      simp [F, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply]
    have h2 : (Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) F v) (Sum.inr i) =
        -(s i : ℂ) * v (Sum.inl i) + (c i : ℂ) * v (Sum.inr i) := by
      change (F *ᵥ v.ofLp) (Sum.inr i) = _
      simp [F, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.diagonal_apply, neg_mul]
    rw [h1, h2]
    exact norm_sq_rot_pair (Real.cos_sq_add_sin_sq _) (v (Sum.inl i)) (v (Sum.inr i))
  have hle : ‖Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) F v‖ ^ 2 ≤ ‖v‖ ^ 2 := hsq.le
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt hle

private lemma norm_fromBlocks_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix ι ι ℂ) {R₁₁ R₁₂ R₂₁ R₂₂ : ℝ}
    (hR11 : 0 ≤ R₁₁) (hR12 : 0 ≤ R₁₂) (hR21 : 0 ≤ R₂₁) (hR22 : 0 ≤ R₂₂)
    (h11 : ∀ x : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₁₁ x‖ ≤ R₁₁ * ‖x‖)
    (h12 : ∀ x : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₁₂ x‖ ≤ R₁₂ * ‖x‖)
    (h21 : ∀ x : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₂₁ x‖ ≤ R₂₁ * ‖x‖)
    (h22 : ∀ x : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₂₂ x‖ ≤ R₂₂ * ‖x‖)
    (v : EuclideanSpace ℂ (ι ⊕ ι)) :
    ‖Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℂ) (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) v‖ ≤
      (R₁₁ + R₁₂ + R₂₁ + R₂₂) * ‖v‖ := by
  let v₁ : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ v (Sum.inl i))
  let v₂ : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ v (Sum.inr i))
  have hv₁ : ‖v₁‖ ≤ ‖v‖ := by
    have hsq : ‖v₁‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v)]
    exact Real.sqrt_le_sqrt hsq
  have hv₂ : ‖v₂‖ ≤ ‖v‖ := by
    have hsq : ‖v₂‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v)]
    exact Real.sqrt_le_sqrt hsq
  let w := Matrix.toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℂ) (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) v
  let w₁ : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ w (Sum.inl i))
  let w₂ : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ w (Sum.inr i))
  have hw₁_eq : w₁ =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₁₁ v₁ +
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₁₂ v₂ := by
    apply WithLp.ofLp_injective 2; ext i
    change (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ v.ofLp) (Sum.inl i) =
      (A₁₁ *ᵥ v₁.ofLp + A₁₂ *ᵥ v₂.ofLp) i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v₁, v₂]
  have hw₂_eq : w₂ =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₂₁ v₁ +
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₂₂ v₂ := by
    apply WithLp.ofLp_injective 2; ext i
    change (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ v.ofLp) (Sum.inr i) =
      (A₂₁ *ᵥ v₁.ofLp + A₂₂ *ᵥ v₂.ofLp) i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v₁, v₂]
  have hw_sq : ‖w‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  have hw_le : ‖w‖ ≤ ‖w₁‖ + ‖w₂‖ := by
    have hsq : ‖w‖ ^ 2 ≤ (‖w₁‖ + ‖w₂‖) ^ 2 := by
      rw [hw_sq]; nlinarith [norm_nonneg w₁, norm_nonneg w₂]
    rw [← Real.sqrt_sq (norm_nonneg w),
      ← Real.sqrt_sq (add_nonneg (norm_nonneg w₁) (norm_nonneg w₂))]
    exact Real.sqrt_le_sqrt hsq
  have h1 : ‖w₁‖ ≤ (R₁₁ + R₁₂) * ‖v‖ := by
    rw [hw₁_eq]
    calc ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₁₁ v₁ +
            Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₁₂ v₂‖
        ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₁₁ v₁‖ +
            ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₁₂ v₂‖ := norm_add_le _ _
      _ ≤ R₁₁ * ‖v₁‖ + R₁₂ * ‖v₂‖ := add_le_add (h11 v₁) (h12 v₂)
      _ ≤ R₁₁ * ‖v‖ + R₁₂ * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hv₁ hR11) (mul_le_mul_of_nonneg_left hv₂ hR12)
      _ = (R₁₁ + R₁₂) * ‖v‖ := by ring
  have h2 : ‖w₂‖ ≤ (R₂₁ + R₂₂) * ‖v‖ := by
    rw [hw₂_eq]
    calc ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₂₁ v₁ +
            Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₂₂ v₂‖
        ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₂₁ v₁‖ +
            ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A₂₂ v₂‖ := norm_add_le _ _
      _ ≤ R₂₁ * ‖v₁‖ + R₂₂ * ‖v₂‖ := add_le_add (h21 v₁) (h22 v₂)
      _ ≤ R₂₁ * ‖v‖ + R₂₂ * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hv₁ hR21) (mul_le_mul_of_nonneg_left hv₂ hR22)
      _ = (R₂₁ + R₂₂) * ‖v‖ := by ring
  calc ‖w‖ ≤ ‖w₁‖ + ‖w₂‖ := hw_le
    _ ≤ (R₁₁ + R₁₂) * ‖v‖ + (R₂₁ + R₂₂) * ‖v‖ := add_le_add h1 h2
    _ = (R₁₁ + R₁₂ + R₂₁ + R₂₂) * ‖v‖ := by ring

private lemma norm_diag_mul_fluct_mul_diag_le
    {M : ℕ} (dL dR : Fin (gridSize M) → ℂ) {RL RR : ℝ}
    (hRL : 0 ≤ RL) (hRR : 0 ≤ RR) (hdL : ∀ i, ‖dL i‖ ≤ RL) (hdR : ∀ i, ‖dR i‖ ≤ RR)
    {C : ℝ} (hC : 0 ≤ C) (Q : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ)
    (hQ : ∀ y : EuclideanSpace ℂ (Fin (gridSize M)),
      ‖Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ) Q y‖ ≤ C * ‖y‖)
    (x : EuclideanSpace ℂ (Fin (gridSize M))) :
    ‖Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ)
        (diagonal dL * Q * diagonal dR) x‖ ≤
      RL * RR * C * ‖x‖ := by
  let DL := Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ) (diagonal dL)
  let DR := Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ) (diagonal dR)
  let Qop := Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ) Q
  have hcomp :
      Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ)
          (diagonal dL * Q * diagonal dR) x =
        DL (Qop (DR x)) := by
    rw [map_mul, map_mul]; rfl
  rw [hcomp]
  have h1 : ‖DL (Qop (DR x))‖ ≤ RL * ‖Qop (DR x)‖ :=
    norm_toEuclideanCLM_diagonal_le _ hRL hdL _
  have h2 : ‖Qop (DR x)‖ ≤ C * ‖DR x‖ := hQ _
  have h3 : ‖DR x‖ ≤ RR * ‖x‖ :=
    norm_toEuclideanCLM_diagonal_le _ hRR hdR _
  calc ‖DL (Qop (DR x))‖ ≤ RL * ‖Qop (DR x)‖ := h1
    _ ≤ RL * (C * ‖DR x‖) := mul_le_mul_of_nonneg_left h2 hRL
    _ ≤ RL * (C * (RR * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC) hRL
    _ = RL * RR * C * ‖x‖ := by ring

private lemma kssConjFourier_constP_split {pbar : ℝ} (hpbar : 0 ≤ pbar)
    (q : AddCircle (2 * π) → ℝ) (hq_pos : 0 < meanCoeff q) (M : ℕ) [NeZero M] (dt : ℝ) :
    kssConjFourier (fun _ ↦ pbar) q pbar (meanCoeff q) M dt =
      Matrix.fromBlocks
        (diagonal fun i ↦
          (Real.cos (Real.sqrt (kssNode pbar (meanCoeff q) (waveFreq M i)) * dt) : ℂ))
        (diagonal fun i ↦
          (Real.sin (Real.sqrt (kssNode pbar (meanCoeff q) (waveFreq M i)) * dt) : ℂ))
        (diagonal fun i ↦
          -(Real.sin (Real.sqrt (kssNode pbar (meanCoeff q) (waveFreq M i)) * dt) : ℂ))
        (diagonal fun i ↦
          (Real.cos (Real.sqrt (kssNode pbar (meanCoeff q) (waveFreq M i)) * dt) : ℂ)) +
      Matrix.fromBlocks
        (diagonal (fun i ↦ ((Real.sqrt (kssNode pbar (meanCoeff q) (waveFreq M i)) *
            kssSlope (kssFun11 dt) (kssNode pbar (meanCoeff q) (waveFreq M i)) : ℝ) : ℂ)) *
          (dftModeMatrix M * diagGridMatrix (fluctPart q) M * (dftModeMatrix M)ᴴ) *
          diagonal (fun i ↦
            ((Real.sqrt (kssNode pbar (meanCoeff q) (waveFreq M i)) : ℂ)⁻¹)))
        (diagonal (fun i ↦ ((Real.sqrt (kssNode pbar (meanCoeff q) (waveFreq M i)) *
            kssSlope (kssFun12 dt) (kssNode pbar (meanCoeff q) (waveFreq M i)) : ℝ) : ℂ)) *
          (dftModeMatrix M * diagGridMatrix (fluctPart q) M * (dftModeMatrix M)ᴴ) *
          diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ)))
        (diagonal (fun i ↦
            ((kssSlope (kssFun21 dt) (kssNode pbar (meanCoeff q) (waveFreq M i)) : ℝ) : ℂ)) *
          (dftModeMatrix M * diagGridMatrix (fluctPart q) M * (dftModeMatrix M)ᴴ) *
          diagonal (fun i ↦
            ((Real.sqrt (kssNode pbar (meanCoeff q) (waveFreq M i)) : ℂ)⁻¹)))
        (diagonal (fun i ↦
            ((kssSlope (kssFun22 dt) (kssNode pbar (meanCoeff q) (waveFreq M i)) : ℝ) : ℂ)) *
          (dftModeMatrix M * diagGridMatrix (fluctPart q) M * (dftModeMatrix M)ᴴ) *
          diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ))) := by
  let qbar := meanCoeff q
  let l : Fin (gridSize M) → ℝ := fun i ↦ kssNode pbar qbar (waveFreq M i)
  let s : Fin (gridSize M) → ℝ := fun i ↦ Real.sqrt (l i)
  have hl_pos : ∀ i, 0 < l i := fun i ↦ kssNode_pos hpbar hq_pos _
  have hs_pos : ∀ i, 0 < s i := fun i ↦ Real.sqrt_pos.mpr (hl_pos i)
  have hQfluct := discWaveOpFourier_constP_sub_constWaveDiag pbar q M
  have h1 : diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ)) = 1 := by
    simp [Matrix.diagonal_one]
  rw [kssConjFourier_def, Matrix.fromBlocks_add]
  simp only [kssSubBlockFourier_def, hQfluct]
  congr 1
  · rw [Matrix.mul_add, Matrix.add_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    · congr 1; ext i
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        kssFun11_of_nonneg (hl_pos i).le]
      have hs_ne : Real.sqrt (kssNode pbar (meanCoeff q) (waveFreq M i)) ≠ 0 := (hs_pos i).ne'
      congr 1; dsimp only [l, qbar]; field_simp [hs_ne]
    · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
      congr 2; ext i; rw [Complex.ofReal_mul]
  · rw [Matrix.mul_add, diagonal_mul_diagonal]
    congr 1
    · congr 1; ext i
      rw [← Complex.ofReal_mul, kssFun12_of_pos (hl_pos i)]
      congr 1; dsimp only [s, l, qbar]; exact mul_div_cancel₀ _ (hs_pos i).ne'
    · rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, diagonal_mul_diagonal]
      congr 2; ext i; rw [Complex.ofReal_mul]
  · rw [Matrix.add_mul, diagonal_mul_diagonal]
    congr 1
    · congr 1; ext i
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, kssFun21_of_nonneg (hl_pos i).le]
      have hs_ne : Real.sqrt (kssNode pbar (meanCoeff q) (waveFreq M i)) ≠ 0 := (hs_pos i).ne'
      rw [neg_mul, Complex.ofReal_neg]; congr 2; dsimp only [l, qbar]; field_simp [hs_ne]
  · congr 1
    · congr 1; ext i; rw [kssFun22_def, kssFun11_of_nonneg (hl_pos i).le]
    · rw [h1, Matrix.mul_one]

private lemma abs_sqrt_mul_kssSlope11_le {pbar qbar : ℝ} (hpbar : 0 ≤ pbar) (hqbar : 0 < qbar)
    (dt : ℝ) (ω : ℤ) :
    |Real.sqrt (kssNode pbar qbar ω) * kssSlope (kssFun11 dt) (kssNode pbar qbar ω)| ≤ |dt| := by
  have hl := kssNode_pos hpbar hqbar ω
  have hs := Real.sqrt_pos.mpr hl
  rw [abs_mul, abs_of_pos hs]
  calc Real.sqrt (kssNode pbar qbar ω) * |kssSlope (kssFun11 dt) (kssNode pbar qbar ω)|
      ≤ Real.sqrt (kssNode pbar qbar ω) * (|dt| / Real.sqrt (kssNode pbar qbar ω)) :=
        mul_le_mul_of_nonneg_left (abs_kssSlope_kssFun11_le_div_sqrt hl) hs.le
    _ = |dt| := mul_div_cancel₀ _ hs.ne'

private lemma abs_inv_sqrt_kssNode_le {pbar qbar : ℝ} (hpbar : 0 ≤ pbar) (hqbar : 0 < qbar)
    (ω : ℤ) :
    |(Real.sqrt (kssNode pbar qbar ω))⁻¹| ≤ (Real.sqrt qbar)⁻¹ := by
  have hl := kssNode_pos hpbar hqbar ω
  have hs := Real.sqrt_pos.mpr hl
  have hq_le : qbar ≤ kssNode pbar qbar ω := by
    rw [kssNode_def]; nlinarith [sq_nonneg (ω : ℝ)]
  rw [abs_inv, abs_of_pos hs]
  exact inv_anti₀ (Real.sqrt_pos.mpr hqbar) (Real.sqrt_le_sqrt hq_le)

private lemma abs_sqrt_mul_kssSlope12_le {pbar qbar : ℝ} (hpbar : 0 ≤ pbar) (hqbar : 0 < qbar)
    (dt : ℝ) (ω : ℤ) :
    |Real.sqrt (kssNode pbar qbar ω) * kssSlope (kssFun12 dt) (kssNode pbar qbar ω)| ≤
      2 * |dt| / Real.sqrt qbar := by
  have hl := kssNode_pos hpbar hqbar ω
  have hs := Real.sqrt_pos.mpr hl
  have hq_le : qbar ≤ kssNode pbar qbar ω := by
    rw [kssNode_def]; nlinarith [sq_nonneg (ω : ℝ)]
  rw [abs_mul, abs_of_pos hs]
  calc Real.sqrt (kssNode pbar qbar ω) * |kssSlope (kssFun12 dt) (kssNode pbar qbar ω)|
      ≤ Real.sqrt (kssNode pbar qbar ω) * (2 * |dt| / kssNode pbar qbar ω) :=
        mul_le_mul_of_nonneg_left (abs_kssSlope_kssFun12_le hl) hs.le
    _ = 2 * |dt| / Real.sqrt (kssNode pbar qbar ω) := by
        have hsq : Real.sqrt (kssNode pbar qbar ω) ^ 2 = kssNode pbar qbar ω := Real.sq_sqrt hl.le
        field_simp [hs.ne', hl.ne']
        rw [hsq, mul_comm]
    _ ≤ 2 * |dt| / Real.sqrt qbar :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hqbar)
          (Real.sqrt_le_sqrt hq_le)

private lemma abs_kssSlope22_le {pbar qbar : ℝ} (hpbar : 0 ≤ pbar) (hqbar : 0 < qbar)
    (dt : ℝ) (ω : ℤ) :
    |kssSlope (kssFun22 dt) (kssNode pbar qbar ω)| ≤ |dt| / Real.sqrt qbar := by
  have hl := kssNode_pos hpbar hqbar ω
  have hq_le : qbar ≤ kssNode pbar qbar ω := by
    rw [kssNode_def]; nlinarith [sq_nonneg (ω : ℝ)]
  exact (abs_kssSlope_kssFun22_le_div_sqrt hl).trans
    (div_le_div_of_nonneg_left (abs_nonneg dt) (Real.sqrt_pos.mpr hqbar) (Real.sqrt_le_sqrt hq_le))

/-- Explicit unconditional $C_N$-operator norm bound for constant leading coefficient
$p \equiv \bar{p} \ge 0$ and any bounded $2\pi$-periodic potential $q$ with $\bar{q} > 0$. -/
theorem thm33new_explicit {pbar : ℝ} (hpbar : 0 ≤ pbar) {q : AddCircle (2 * π) → ℝ}
    (hq_bdd : ∃ B : ℝ, ∀ x, |q x| ≤ B) (hq_pos : 0 < meanCoeff q)
    (M : ℕ) [NeZero M] (dt : ℝ) :
    cDiscOpNorm (fun _ ↦ pbar) q pbar (meanCoeff q) M dt ≤
      1 + (5 / Real.sqrt (meanCoeff q)) * fluctSupNorm q * |dt| := by
  have hbdd := bddAbove_fluctPart_abs hq_bdd
  let qbar := meanCoeff q
  let Qfluct := dftModeMatrix M * diagGridMatrix (fluctPart q) M * (dftModeMatrix M)ᴴ
  have hQfluct_le : ∀ y : EuclideanSpace ℂ (Fin (gridSize M)),
      ‖Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ) Qfluct y‖ ≤
        fluctSupNorm q * ‖y‖ :=
    norm_fluctFourierOp_le hbdd M
  have hF_nn : 0 ≤ fluctSupNorm q := fluctSupNorm_nonneg q
  have hsq_nn : 0 ≤ Real.sqrt qbar := Real.sqrt_nonneg qbar
  have hP11 := norm_diag_mul_fluct_mul_diag_le
    (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)) *
      kssSlope (kssFun11 dt) (kssNode pbar qbar (waveFreq M i)) : ℝ) : ℂ))
    (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)⁻¹))
    (RL := |dt|) (RR := (Real.sqrt qbar)⁻¹)
    (abs_nonneg dt) (inv_nonneg.mpr hsq_nn)
    (fun i ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_sqrt_mul_kssSlope11_le hpbar hq_pos dt (waveFreq M i))
    (fun i ↦ by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, ← abs_inv]
      exact abs_inv_sqrt_kssNode_le hpbar hq_pos (waveFreq M i))
    hF_nn Qfluct hQfluct_le
  have hP12 := norm_diag_mul_fluct_mul_diag_le
    (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)) *
      kssSlope (kssFun12 dt) (kssNode pbar qbar (waveFreq M i)) : ℝ) : ℂ))
    (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ))
    (RL := 2 * |dt| / Real.sqrt qbar) (RR := 1)
    (by positivity) zero_le_one
    (fun i ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_sqrt_mul_kssSlope12_le hpbar hq_pos dt (waveFreq M i))
    (fun _ ↦ by norm_num)
    hF_nn Qfluct hQfluct_le
  have hP21 := norm_diag_mul_fluct_mul_diag_le
    (fun i ↦ ((kssSlope (kssFun21 dt) (kssNode pbar qbar (waveFreq M i)) : ℝ) : ℂ))
    (fun i ↦ ((Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)⁻¹))
    (RL := |dt|) (RR := (Real.sqrt qbar)⁻¹)
    (abs_nonneg dt) (inv_nonneg.mpr hsq_nn)
    (fun i ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_kssSlope_kssFun21_le (kssNode_pos hpbar hq_pos _))
    (fun i ↦ by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, ← abs_inv]
      exact abs_inv_sqrt_kssNode_le hpbar hq_pos (waveFreq M i))
    hF_nn Qfluct hQfluct_le
  have hP22 := norm_diag_mul_fluct_mul_diag_le
    (fun i ↦ ((kssSlope (kssFun22 dt) (kssNode pbar qbar (waveFreq M i)) : ℝ) : ℂ))
    (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ))
    (RL := |dt| / Real.sqrt qbar) (RR := 1)
    (by positivity) zero_le_one
    (fun i ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_kssSlope22_le hpbar hq_pos dt (waveFreq M i))
    (fun _ ↦ by norm_num)
    hF_nn Qfluct hQfluct_le
  have hsplit := kssConjFourier_constP_split hpbar q hq_pos M dt
  rw [cDiscOpNorm_eq_norm_kssConjFourier, hsplit, Matrix.cstar_norm_def]
  have hrhs_nn : 0 ≤ 1 + (5 / Real.sqrt qbar) * fluctSupNorm q * |dt| := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hrhs_nn fun v ↦ ?_
  rw [map_add]
  have hfree := norm_freeBlock_le (pbar := pbar) (qbar := qbar) M dt v
  have hpert := norm_fromBlocks_mul_le _ _ _ _
    (by positivity) (by positivity) (by positivity) (by positivity)
    hP11 hP12 hP21 hP22 v
  calc ‖Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) _ v +
          Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) _ v‖
      ≤ ‖Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) _ v‖ +
          ‖Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) _ v‖ := norm_add_le _ _
    _ ≤ 1 * ‖v‖ +
          (|dt| * (Real.sqrt qbar)⁻¹ * fluctSupNorm q +
            (2 * |dt| / Real.sqrt qbar) * 1 * fluctSupNorm q +
            |dt| * (Real.sqrt qbar)⁻¹ * fluctSupNorm q +
            (|dt| / Real.sqrt qbar) * 1 * fluctSupNorm q) * ‖v‖ := by
        rw [one_mul]; exact add_le_add hfree hpert
    _ = (1 + (5 / Real.sqrt qbar) * fluctSupNorm q * |dt|) * ‖v‖ := by
        rw [div_eq_mul_inv]; ring

/-- Unconditional $C_N$-stability of the KSS method for constant leading coefficient
$p \equiv \bar{p} > 0$ and any bounded $2\pi$-periodic potential $q$ with $\bar{q} > 0$. -/
theorem thm33new {pbar : ℝ} (hpbar : 0 < pbar) {q : AddCircle (2 * π) → ℝ}
    (hq_bdd : ∃ B : ℝ, ∀ x, |q x| ≤ B) (hq_pos : 0 < meanCoeff q) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧
      ∀ (M : ℕ) [NeZero M] (dt : ℝ),
        cDiscOpNorm (fun _ ↦ pbar) q pbar (meanCoeff q) M dt ≤
          1 + Cq * fluctSupNorm q * |dt| :=
  ⟨5 / Real.sqrt (meanCoeff q), by positivity,
    fun M _ dt ↦ thm33new_explicit hpbar.le hq_bdd hq_pos M dt⟩

/-- Unconditional $C_N$-stability of the KSS method for constant leading coefficient
$p \equiv \bar{p} > 0$ and any continuous $2\pi$-periodic potential $q$ with $\bar{q} > 0$. -/
theorem thm33new_of_continuous {pbar : ℝ} (hpbar : 0 < pbar) {q : AddCircle (2 * π) → ℝ}
    (hq_cont : Continuous q) (hq_pos : 0 < meanCoeff q) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧
      ∀ (M : ℕ) [NeZero M] (dt : ℝ),
        cDiscOpNorm (fun _ ↦ pbar) q pbar (meanCoeff q) M dt ≤
          1 + Cq * fluctSupNorm q * |dt| := by
  obtain ⟨B, hB⟩ := (isCompact_range hq_cont.abs).bddAbove
  exact thm33new hpbar ⟨B, fun x ↦ hB ⟨x, rfl⟩⟩ hq_pos

/-- Unconditional $C_N$-stability of the KSS method for an arbitrary constant periodic function
$p$ with positive mean and any bounded $2\pi$-periodic potential $q$ with $\bar{q} > 0$. -/
theorem thm33new_of_const {p q : AddCircle (2 * π) → ℝ}
    (hp_const : ∀ x y, p x = p y) (hp_pos : 0 < meanCoeff p)
    (hq_bdd : ∃ B : ℝ, ∀ x, |q x| ≤ B) (hq_pos : 0 < meanCoeff q) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧
      ∀ (M : ℕ) [NeZero M] (dt : ℝ),
        cDiscOpNorm p q (meanCoeff p) (meanCoeff q) M dt ≤
          1 + Cq * fluctSupNorm q * |dt| := by
  have hp_eq : p = fun _ ↦ p 0 := funext fun x ↦ hp_const x 0
  have hp_mean : meanCoeff p = p 0 := by rw [hp_eq, meanCoeff_const]
  have hp0 : 0 < p 0 := by rw [← hp_mean]; exact hp_pos
  obtain ⟨Cq, hCq, hstab⟩ := thm33new hp0 hq_bdd hq_pos
  refine ⟨Cq, hCq, fun M _ dt ↦ ?_⟩
  rw [hp_mean, hp_eq]
  exact hstab M dt

end DirectStability

/-! ### 3. Non-Bandlimited Section 4.4 Benchmark Witnesses -/

section NonBandlimitedWitnesses

/-- Continuous non-differentiable Section 4.4 benchmark potential (`eqnumexpQ1`):
$q(x) = 1 + \frac{1}{2}\sin x$ on $[0, \pi)$ and $1 - \frac{1}{2}\sin(2x)$ on $[\pi, 2\pi)$. -/
def exampleQ1 (x : AddCircle (2 * π)) : ℝ :=
  1 + if 0 ≤ (fourier (T := 2 * π) 1 x).im then
      (1 / 2 : ℝ) * (fourier (T := 2 * π) 1 x).im
    else -(1 / 2 : ℝ) * (fourier (T := 2 * π) 2 x).im

/-- Piecewise constant Section 4.4 benchmark potential (`eqnumexpQ0`):
$q(x) = 3/2$ on $[0, \pi]$ and $1/2$ on $(\pi, 2\pi)$ (agreeing with `eqnumexpQ0` a.e.). -/
def exampleQ0 (x : AddCircle (2 * π)) : ℝ :=
  if 0 ≤ (fourier (T := 2 * π) 1 x).im then (3 / 2 : ℝ) else (1 / 2 : ℝ)

private lemma fourier_coe_real_im (k : ℤ) (t : ℝ) :
    (fourier (T := 2 * π) k (t : AddCircle (2 * π))).im = Real.sin ((k : ℝ) * t) := by
  rw [fourier_coe_apply]
  have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have harg : 2 * ↑π * Complex.I * ↑k * ↑t / ↑(2 * π) =
      (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    calc 2 * (π : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) / ((2 * π : ℝ) : ℂ)
        = ((k : ℝ) : ℂ) * (t : ℂ) * Complex.I := by
          rw [Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat]
          field_simp [hpi]
      _ = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by rw [← Complex.ofReal_mul]
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

private lemma fourier_im_at_pi_div_two :
    (fourier (T := 2 * π) 1 ((π / 2 : ℝ) : AddCircle (2 * π))).im = 1 := by
  rw [fourier_coe_real_im, Int.cast_one, one_mul, Real.sin_pi_div_two]

private lemma fourier_im_at_three_pi_div_two :
    (fourier (T := 2 * π) 1 ((3 * π / 2 : ℝ) : AddCircle (2 * π))).im = -1 := by
  rw [fourier_coe_real_im, Int.cast_one, one_mul,
    show (3 * π / 2 : ℝ) = π + π / 2 by ring, Real.sin_add]
  simp

private lemma exampleQ1_continuous : Continuous exampleQ1 := by
  have hc1 : Continuous (fun x : AddCircle (2 * π) ↦ (fourier (T := 2 * π) 1 x).im) :=
    Complex.continuous_im.comp (fourier 1).continuous
  have hc2 : Continuous (fun x : AddCircle (2 * π) ↦ (fourier (T := 2 * π) 2 x).im) :=
    Complex.continuous_im.comp (fourier 2).continuous
  refine continuous_const.add (Continuous.if (fun a ha ↦ ?_) (continuous_const.mul hc1)
    (continuous_const.mul hc2))
  have hclosed1 : IsClosed {x : AddCircle (2 * π) | 0 ≤ (fourier (T := 2 * π) 1 x).im} :=
    isClosed_le continuous_const hc1
  have hclosed2 : IsClosed {x : AddCircle (2 * π) | (fourier (T := 2 * π) 1 x).im ≤ 0} :=
    isClosed_le hc1 continuous_const
  have ha2 : a ∈ closure ({x : AddCircle (2 * π) | 0 ≤ (fourier (T := 2 * π) 1 x).im}ᶜ) := by
    rw [closure_compl]; exact ha.2
  have hsub : {x : AddCircle (2 * π) | 0 ≤ (fourier (T := 2 * π) 1 x).im}ᶜ ⊆
      {x : AddCircle (2 * π) | (fourier (T := 2 * π) 1 x).im ≤ 0} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    exact hx.le
  have hge : 0 ≤ (fourier (T := 2 * π) 1 a).im := hclosed1.closure_subset ha.1
  have hle : (fourier (T := 2 * π) 1 a).im ≤ 0 := (closure_minimal hsub hclosed2) ha2
  have him1 : (fourier (T := 2 * π) 1 a).im = 0 := le_antisymm hle hge
  have him2 : (fourier (T := 2 * π) 2 a).im = 0 := by
    have h2 : fourier (T := 2 * π) 2 a = fourier (T := 2 * π) 1 a * fourier (T := 2 * π) 1 a := by
      rw [← fourier_add]; norm_num
    rw [h2, Complex.mul_im, him1]; ring
  rw [him1, him2, mul_zero, mul_zero]

/-- Non-bandlimited witness for `exampleQ1`: continuous, positive mean potential, positive
fluctuation norm, and unconditional $C_N$-stability via `thm33new_of_continuous`. -/
theorem exampleQ1_witness :
    Continuous exampleQ1 ∧ 0 < meanCoeff exampleQ1 ∧ 0 < fluctSupNorm exampleQ1 ∧
      ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ (M : ℕ) [NeZero M] (dt : ℝ),
        cDiscOpNorm (fun _ ↦ (1 : ℝ)) exampleQ1 1 (meanCoeff exampleQ1) M dt ≤
          1 + Cq * fluctSupNorm exampleQ1 * |dt| := by
  have hcont := exampleQ1_continuous
  have hlo : ∀ x, (1 / 2 : ℝ) ≤ exampleQ1 x := fun x ↦ by
    have h1 : |(fourier (T := 2 * π) 1 x).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans_eq (by simp)
    have h2 : |(fourier (T := 2 * π) 2 x).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans_eq (by simp)
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    dsimp only [exampleQ1]
    split_ifs <;> linarith
  have hmean : 0 < meanCoeff exampleQ1 :=
    meanCoeff_pos_of_nonneg hcont (fun x ↦ by linarith [hlo x]) ⟨0, by linarith [hlo 0]⟩
  have hfluct : 0 < fluctSupNorm exampleQ1 := by
    have hx1 : exampleQ1 ((π / 2 : ℝ) : AddCircle (2 * π)) = 3 / 2 := by
      dsimp only [exampleQ1]
      rw [fourier_im_at_pi_div_two]
      norm_num
    have hx0 : exampleQ1 0 = 1 := by
      dsimp only [exampleQ1]
      simp [fourier_apply]
    have h1 := abs_fluctPart_le_fluctSupNorm hcont ((π / 2 : ℝ) : AddCircle (2 * π))
    have h0 := abs_fluctPart_le_fluctSupNorm hcont 0
    have hsub : fluctPart exampleQ1 ((π / 2 : ℝ) : AddCircle (2 * π)) - fluctPart exampleQ1 0 =
        1 / 2 := by
      simp only [fluctPart_apply, hx1, hx0]; ring
    have htri := abs_sub (fluctPart exampleQ1 ((π / 2 : ℝ) : AddCircle (2 * π)))
      (fluctPart exampleQ1 0)
    rw [hsub, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    linarith
  exact ⟨hcont, hmean, hfluct, thm33new_of_continuous zero_lt_one hcont hmean⟩

/-- Non-bandlimited witness for `exampleQ0`: bounded, positive mean potential, positive
fluctuation norm, and unconditional $C_N$-stability via `thm33new`. -/
theorem exampleQ0_witness :
    (∀ x, |exampleQ0 x| ≤ 3 / 2) ∧ 0 < meanCoeff exampleQ0 ∧ 0 < fluctSupNorm exampleQ0 ∧
      ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ (M : ℕ) [NeZero M] (dt : ℝ),
        cDiscOpNorm (fun _ ↦ (1 : ℝ)) exampleQ0 1 (meanCoeff exampleQ0) M dt ≤
          1 + Cq * fluctSupNorm exampleQ0 * |dt| := by
  have hbounds : ∀ x, 1 / 2 ≤ exampleQ0 x ∧ exampleQ0 x ≤ 3 / 2 := fun x ↦ by
    dsimp only [exampleQ0]; split_ifs <;> norm_num
  have hbdd : ∀ x, |exampleQ0 x| ≤ 3 / 2 := fun x ↦
    abs_le.mpr ⟨by linarith [(hbounds x).1], (hbounds x).2⟩
  have hmeas : Measurable exampleQ0 := by
    have hset : MeasurableSet {x : AddCircle (2 * π) | 0 ≤ (fourier (T := 2 * π) 1 x).im} :=
      measurableSet_le measurable_const
        (Complex.continuous_im.comp (fourier 1).continuous).measurable
    exact measurable_const.ite hset measurable_const
  have hint : MeasureTheory.Integrable exampleQ0 AddCircle.haarAddCircle :=
    MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (3 / 2)
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbdd x)
  have hmean_eq :
      meanCoeff exampleQ0 = ∫ x : AddCircle (2 * π), exampleQ0 x ∂AddCircle.haarAddCircle := by
    have h1 := ofReal_meanCoeff_eq_fourierCoeff_zero exampleQ0 hint
    have h0 : fourierCoeff (fun x : AddCircle (2 * π) ↦ (exampleQ0 x : ℂ)) 0 =
        ((∫ x : AddCircle (2 * π), exampleQ0 x ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
      simpa [fourierCoeff] using Complex.ofRealCLM.integral_comp_comm hint
    rw [h0] at h1
    exact Complex.ofReal_injective h1
  have hmean : 0 < meanCoeff exampleQ0 := by
    have hint_c : MeasureTheory.Integrable (fun _ : AddCircle (2 * π) ↦ (1 / 2 : ℝ))
        AddCircle.haarAddCircle :=
      continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle : (1 / 2 : ℝ) ≤ ∫ x : AddCircle (2 * π), exampleQ0 x ∂AddCircle.haarAddCircle := by
      calc (1 / 2 : ℝ)
          = ∫ _ : AddCircle (2 * π), (1 / 2 : ℝ) ∂AddCircle.haarAddCircle := by
            rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul]
        _ ≤ ∫ x : AddCircle (2 * π), exampleQ0 x ∂AddCircle.haarAddCircle :=
            MeasureTheory.integral_mono hint_c hint (fun x ↦ (hbounds x).1)
    linarith
  have hfluct : 0 < fluctSupNorm exampleQ0 := by
    have hbdd_f := bddAbove_fluctPart_abs ⟨3 / 2, hbdd⟩
    have hx1 : exampleQ0 ((π / 2 : ℝ) : AddCircle (2 * π)) = 3 / 2 := by
      dsimp only [exampleQ0]; rw [fourier_im_at_pi_div_two]; norm_num
    have hx2 : exampleQ0 ((3 * π / 2 : ℝ) : AddCircle (2 * π)) = 1 / 2 := by
      dsimp only [exampleQ0]; rw [fourier_im_at_three_pi_div_two]; norm_num
    have h1 := le_csSup hbdd_f ⟨((π / 2 : ℝ) : AddCircle (2 * π)), rfl⟩
    have h2 := le_csSup hbdd_f ⟨((3 * π / 2 : ℝ) : AddCircle (2 * π)), rfl⟩
    have hsub : fluctPart exampleQ0 ((π / 2 : ℝ) : AddCircle (2 * π)) -
        fluctPart exampleQ0 ((3 * π / 2 : ℝ) : AddCircle (2 * π)) = 1 := by
      simp only [fluctPart_apply, hx1, hx2]; ring
    have htri := abs_sub (fluctPart exampleQ0 ((π / 2 : ℝ) : AddCircle (2 * π)))
      (fluctPart exampleQ0 ((3 * π / 2 : ℝ) : AddCircle (2 * π)))
    rw [hsub, abs_of_pos (by norm_num : (0 : ℝ) < 1)] at htri
    rw [← fluctSupNorm_def] at h1 h2
    linarith
  exact ⟨hbdd, hmean, hfluct, thm33new zero_lt_one ⟨3 / 2, hbdd⟩ hmean⟩

end NonBandlimitedWitnesses

end Papers.arxiv_2301_08316
