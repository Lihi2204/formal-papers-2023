module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.LearnStabilizerDef

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Majorization
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Golden–Thompson and Ahlswede–Winter Matrix Bernstein (`arXiv:2308.07014`)

This module proves:
1. The matrix Lie–Trotter product formula $(e^{A/m} e^{B/m})^m \to e^{A+B}$.
2. Weyl's power-trace inequality
   $\mathrm{Re}\,\mathrm{tr}((XY)^{2m}) \le \mathrm{Re}\,\mathrm{tr}((X^2 Y^2)^m)$
   for exponentials of Hermitian matrices via subspace compression, Cauchy interlacing
   (`LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry`), and log-majorization
   (`TauCeti.mem_of_prefixSum_le_of_sum_eq`).
3. The **Golden–Thompson inequality**
   $\mathrm{Re}\,\mathrm{tr}(e^{A+B}) \le \mathrm{Re}\,\mathrm{tr}(e^A e^B)$.
4. The **Ahlswede–Winter Matrix Bernstein inequality** for i.i.d. finite-PMF mean-zero Hermitian
   random matrices in Euclidean operator norm.

## Main results

* `Papers.arxiv_2308_07014.golden_thompson`: Golden–Thompson inequality for Hermitian matrices.
* `Papers.arxiv_2308_07014.matrix_bernstein_pmf`: Ahlswede–Winter Matrix Bernstein tail bound
  in Euclidean operator norm for i.i.d. mean-zero Hermitian matrices.
-/

namespace Papers.arxiv_2308_07014

open Matrix Filter Topology
open scoped BigOperators Matrix Matrix.Norms.Operator InnerProductSpace MatrixOrder ComplexOrder

public section

/-! ### 1. Matrix Lie–Trotter product formula -/

private lemma matrix_linftyOpNorm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have hle : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖(1 : Matrix ι ι ℂ) i j‖₊) ≤ 1 := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Matrix.one_apply_ne' hj]
    · intro h; exact (h (Finset.mem_univ i)).elim
  exact_mod_cast hle

private lemma norm_entry_le_linftyOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (i j : ι) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖M i j‖₊ ≤ ∑ l : ι, ‖M i l‖₊ :=
    Finset.single_le_sum (f := fun l : ι ↦ ‖M i l‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ j)
  have h2 : (∑ l : ι, ‖M i l‖₊) ≤ Finset.univ.sup fun r : ι ↦ ∑ l : ι, ‖M r l‖₊ :=
    Finset.le_sup (f := fun r : ι ↦ ∑ l : ι, ‖M r l‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

private lemma toEuclideanLin_apply' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := by
  rfl

private lemma toEuclideanLin_mul' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun ι ℂ).toBasis)]

private lemma toEuclideanLin_one' {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).toEuclideanLin = LinearMap.id := by
  ext x i
  simp

private lemma toEuclideanLin_neg' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (-A).toEuclideanLin = -A.toEuclideanLin :=
  map_neg Matrix.toEuclideanLin A

private lemma isHermitian_finset_sum {ι κ : Type*}
    {s : Finset κ} {f : κ → Matrix ι ι ℂ} (hf : ∀ k ∈ s, (f k).IsHermitian) :
    (∑ k ∈ s, f k).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun k hk ↦ (hf k hk).eq

private lemma posSemidef_finset_sum {ι κ : Type*}
    {s : Finset κ} {f : κ → Matrix ι ι ℂ} (hf : ∀ k ∈ s, (f k).PosSemidef) :
    (∑ k ∈ s, f k).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma exp_pi_ofReal {ι : Type*} (r : ι → ℝ) :
    NormedSpace.exp (fun i : ι ↦ (r i : ℂ)) = fun i ↦ (Real.exp (r i) : ℂ) := by
  have hpi : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • ((fun j : ι ↦ (r j : ℂ)) ^ n))
      (fun j ↦ ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • ((r j : ℂ) ^ n)) := by
    rw [HasSum, tendsto_pi_nhds]
    intro j
    simpa [HasSum, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (r j : ℂ)).hasSum
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [hpi.tsum_eq]
  funext i
  rw [Complex.ofReal_exp, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]

private lemma smul_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (U : Matrix ι ι ℂ) (d : ι → ℂ) :
    c • (U * Matrix.diagonal d * Uᴴ) = U * Matrix.diagonal (fun i ↦ c * d i) * Uᴴ := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  rfl

private lemma norm_pow_le_of_one_le {A : Type*} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1)
    {X : A} {M : ℝ} (hM0 : 0 ≤ M) (hX : ‖X‖ ≤ M) (m : ℕ) :
    ‖X ^ m‖ ≤ M ^ m := by
  induction m with
  | zero => simpa using h1
  | succ m ih =>
      rw [pow_succ', pow_succ']
      exact (norm_mul_le X (X ^ m)).trans (mul_le_mul hX ih (norm_nonneg _) hM0)

private lemma norm_pow_sub_pow_le {A : Type*} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1)
    {X Y : A} {M : ℝ} (hM1 : 1 ≤ M) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) (m : ℕ) :
    ‖X ^ m - Y ^ m‖ ≤ (m : ℝ) * M ^ m * ‖X - Y‖ := by
  have hM0 : 0 ≤ M := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
      have hdecomp : X ^ (m + 1) - Y ^ (m + 1) =
          X * (X ^ m - Y ^ m) + (X - Y) * Y ^ m := by
        rw [pow_succ', pow_succ']
        calc X * X ^ m - Y * Y ^ m
            = X * X ^ m - X * Y ^ m + (X * Y ^ m - Y * Y ^ m) := by abel
          _ = X * (X ^ m - Y ^ m) + (X - Y) * Y ^ m := by rw [mul_sub, sub_mul]
      have h1' : ‖X * (X ^ m - Y ^ m)‖ ≤ M * ((m : ℝ) * M ^ m * ‖X - Y‖) :=
        (norm_mul_le _ _).trans (mul_le_mul hX ih (norm_nonneg _) hM0)
      have h2' : ‖(X - Y) * Y ^ m‖ ≤ ‖X - Y‖ * M ^ m :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_pow_le_of_one_le h1 hM0 hY m) (norm_nonneg _))
      have hMm : M ^ m ≤ M ^ (m + 1) := by
        rw [pow_succ']
        exact le_mul_of_one_le_left (pow_nonneg hM0 m) hM1
      calc ‖X ^ (m + 1) - Y ^ (m + 1)‖
          ≤ ‖X * (X ^ m - Y ^ m)‖ + ‖(X - Y) * Y ^ m‖ := hdecomp ▸ norm_add_le _ _
        _ ≤ M * ((m : ℝ) * M ^ m * ‖X - Y‖) + ‖X - Y‖ * M ^ m := add_le_add h1' h2'
        _ ≤ (m : ℝ) * M ^ (m + 1) * ‖X - Y‖ + M ^ (m + 1) * ‖X - Y‖ := by
            have heq : M * ((m : ℝ) * M ^ m * ‖X - Y‖) = (m : ℝ) * M ^ (m + 1) * ‖X - Y‖ := by
              rw [pow_succ']; ring
            have hle2 : ‖X - Y‖ * M ^ m ≤ M ^ (m + 1) * ‖X - Y‖ := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right hMm (norm_nonneg _)
            linarith
        _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖X - Y‖ := by push_cast; ring

private lemma norm_exp_sub_one_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∃ C > 0, ∃ r > 0, ∀ U : Matrix ι ι ℂ, ‖U‖ ≤ r →
      ‖NormedSpace.exp U - (1 + U)‖ ≤ C * ‖U‖ ^ 2 := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := Matrix.linftyOpCompleteSpace
  have hO := (NormedSpace.isBigO_exp_sub_quadratic (𝕂 := ℝ) (A := Matrix ι ι ℂ)).bound
  rcases hO with ⟨C0, hC0⟩
  rw [Filter.eventually_iff, Metric.mem_nhds_iff] at hC0
  rcases hC0 with ⟨r0, hr0, hball⟩
  refine ⟨max C0 0 + 1, by positivity, min (r0 / 2) 1, by positivity, fun U hU ↦ ?_⟩
  have hUr0 : U ∈ Metric.ball (0 : Matrix ι ι ℂ) r0 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖U‖ ≤ r0 / 2 := hU.trans (min_le_left _ _)
    linarith
  have hU1 : ‖U‖ ≤ 1 := hU.trans (min_le_right _ _)
  have h3 : ‖NormedSpace.exp U - (1 + U + (2⁻¹ : ℝ) • U ^ 2)‖ ≤ C0 * ‖‖U‖ ^ 3‖ := hball hUr0
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg U) 3)] at h3
  have hdecomp : NormedSpace.exp U - (1 + U) =
      (NormedSpace.exp U - (1 + U + (2⁻¹ : ℝ) • U ^ 2)) + (2⁻¹ : ℝ) • U ^ 2 := by abel
  have hsq : ‖(2⁻¹ : ℝ) • U ^ 2‖ ≤ (1 / 2 : ℝ) * ‖U‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hpow : ‖U ^ 2‖ ≤ ‖U‖ ^ 2 := by
      rw [sq, sq]; exact norm_mul_le U U
    linarith
  have hcube : ‖U‖ ^ 3 ≤ ‖U‖ ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hU1
  have hC0_le : C0 * ‖U‖ ^ 3 ≤ max C0 0 * ‖U‖ ^ 2 :=
    calc C0 * ‖U‖ ^ 3 ≤ max C0 0 * ‖U‖ ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) 3)
      _ ≤ max C0 0 * ‖U‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hcube (le_max_right _ _)
  calc ‖NormedSpace.exp U - (1 + U)‖
      ≤ ‖NormedSpace.exp U - (1 + U + (2⁻¹ : ℝ) • U ^ 2)‖ + ‖(2⁻¹ : ℝ) • U ^ 2‖ :=
        hdecomp ▸ norm_add_le _ _
    _ ≤ C0 * ‖U‖ ^ 3 + (1 / 2 : ℝ) * ‖U‖ ^ 2 := add_le_add h3 hsq
    _ ≤ max C0 0 * ‖U‖ ^ 2 + (1 / 2 : ℝ) * ‖U‖ ^ 2 := add_le_add hC0_le le_rfl
    _ ≤ (max C0 0 + 1) * ‖U‖ ^ 2 := by nlinarith [sq_nonneg ‖U‖]

/-- Matrix Lie–Trotter product formula for real parts of traces along powers of `2`. -/
private lemma tendsto_re_trace_exp_div_mul_exp_div_pow_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    Tendsto (fun k : ℕ ↦
      (((NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
          NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k)).trace).re)
      atTop (𝓝 ((NormedSpace.exp (A + B)).trace).re) := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := Matrix.linftyOpCompleteSpace
  obtain ⟨C, hC, r, hr, hexp⟩ := norm_exp_sub_one_sub_le (ι := ι)
  set K := max (‖A‖ + ‖B‖) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKA : ‖A‖ ≤ K := (le_add_of_nonneg_right (norm_nonneg B)).trans (le_max_left _ _)
  have hKB : ‖B‖ ≤ K := (le_add_of_nonneg_left (norm_nonneg A)).trans (le_max_left _ _)
  have hKAB : ‖A + B‖ ≤ K := (norm_add_le A B).trans (le_max_left _ _)
  set Ctot := (K ^ 2 + 2 * (1 + K) * (C * K ^ 2) + (C * K ^ 2) ^ 2 + C * K ^ 2) * Real.exp K
  have hbound : ∀ᶠ k : ℕ in atTop,
      ‖(NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
          NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k) -
        NormedSpace.exp (A + B)‖ ≤ Ctot * ((2 : ℝ) ^ k)⁻¹ := by
    have hlarge : ∀ᶠ k : ℕ in atTop, K * ((2 : ℝ) ^ k)⁻¹ ≤ min r 1 := by
      have htend : Tendsto (fun k : ℕ ↦ K * ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 (K * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
      rw [mul_zero] at htend
      exact htend.eventually (Iic_mem_nhds (lt_min hr one_pos))
    filter_upwards [hlarge] with k hk
    set t : ℝ := ((2 : ℝ) ^ k)⁻¹
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    have hKt_r : K * t ≤ r := hk.trans (min_le_left _ _)
    have hKt_1 : K * t ≤ 1 := hk.trans (min_le_right _ _)
    have ht1 : t ≤ 1 := by nlinarith
    set U := t • A
    set V := t • B
    have hU : ‖U‖ ≤ K * t := by
      rw [norm_smul, Real.norm_of_nonneg ht0, mul_comm]
      exact mul_le_mul_of_nonneg_right hKA ht0
    have hV : ‖V‖ ≤ K * t := by
      rw [norm_smul, Real.norm_of_nonneg ht0, mul_comm]
      exact mul_le_mul_of_nonneg_right hKB ht0
    have hUV : ‖U + V‖ ≤ K * t := by
      rw [← smul_add, norm_smul, Real.norm_of_nonneg ht0, mul_comm]
      exact mul_le_mul_of_nonneg_right hKAB ht0
    set R₁ := NormedSpace.exp U - (1 + U)
    set R₂ := NormedSpace.exp V - (1 + V)
    set R₃ := NormedSpace.exp (U + V) - (1 + (U + V))
    have hR₁ : ‖R₁‖ ≤ C * K ^ 2 * t ^ 2 := by
      refine (hexp U (hU.trans hKt_r)).trans ?_
      have hsq := pow_le_pow_left₀ (norm_nonneg U) hU 2
      have heq : C * (K * t) ^ 2 = C * K ^ 2 * t ^ 2 := by ring
      nlinarith
    have hR₂ : ‖R₂‖ ≤ C * K ^ 2 * t ^ 2 := by
      refine (hexp V (hV.trans hKt_r)).trans ?_
      have hsq := pow_le_pow_left₀ (norm_nonneg V) hV 2
      have heq : C * (K * t) ^ 2 = C * K ^ 2 * t ^ 2 := by ring
      nlinarith
    have hR₃ : ‖R₃‖ ≤ C * K ^ 2 * t ^ 2 := by
      refine (hexp (U + V) (hUV.trans hKt_r)).trans ?_
      have hsq := pow_le_pow_left₀ (norm_nonneg (U + V)) hUV 2
      have heq : C * (K * t) ^ 2 = C * K ^ 2 * t ^ 2 := by ring
      nlinarith
    have hdiff_eq : NormedSpace.exp U * NormedSpace.exp V - NormedSpace.exp (U + V) =
        U * V + (1 + U) * R₂ + R₁ * (1 + V) + R₁ * R₂ - R₃ := by
      have h1 : NormedSpace.exp U = 1 + U + R₁ := by simp [R₁]
      have h2 : NormedSpace.exp V = 1 + V + R₂ := by simp [R₂]
      have h3 : NormedSpace.exp (U + V) = 1 + (U + V) + R₃ := by simp [R₃]
      rw [h1, h2, h3]
      simp only [add_mul, mul_add, one_mul, mul_one]
      abel
    have h1U : ‖1 + U‖ ≤ 1 + K := by
      calc ‖1 + U‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖U‖ := norm_add_le _ _
        _ ≤ 1 + K * t := add_le_add matrix_linftyOpNorm_one_le hU
        _ ≤ 1 + K := by nlinarith
    have h1V : ‖1 + V‖ ≤ 1 + K := by
      calc ‖1 + V‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖V‖ := norm_add_le _ _
        _ ≤ 1 + K * t := add_le_add matrix_linftyOpNorm_one_le hV
        _ ≤ 1 + K := by nlinarith
    have hstep_diff : ‖NormedSpace.exp U * NormedSpace.exp V - NormedSpace.exp (U + V)‖ ≤
        (K ^ 2 + 2 * (1 + K) * (C * K ^ 2) + (C * K ^ 2) ^ 2 + C * K ^ 2) * t ^ 2 := by
      rw [hdiff_eq]
      have t1 : ‖U * V‖ ≤ K ^ 2 * t ^ 2 := by
        refine (norm_mul_le U V).trans ?_
        have := mul_le_mul hU hV (norm_nonneg V) (by positivity)
        linarith
      have t2 : ‖(1 + U) * R₂‖ ≤ (1 + K) * (C * K ^ 2) * t ^ 2 := by
        refine (norm_mul_le _ _).trans ?_
        have := mul_le_mul h1U hR₂ (norm_nonneg R₂) (by positivity)
        linarith
      have t3 : ‖R₁ * (1 + V)‖ ≤ (1 + K) * (C * K ^ 2) * t ^ 2 := by
        refine (norm_mul_le _ _).trans ?_
        have := mul_le_mul hR₁ h1V (norm_nonneg _) (by positivity)
        linarith
      have t4 : ‖R₁ * R₂‖ ≤ (C * K ^ 2) ^ 2 * t ^ 2 := by
        refine (norm_mul_le _ _).trans ?_
        have hmul := mul_le_mul hR₁ hR₂ (norm_nonneg _) (by positivity)
        have ht4 : t ^ 2 * t ^ 2 ≤ t ^ 2 := by
          have ht2 : t ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg t]
        have heq : (C * K ^ 2 * t ^ 2) * (C * K ^ 2 * t ^ 2) =
            (C * K ^ 2) ^ 2 * (t ^ 2 * t ^ 2) := by ring
        nlinarith [sq_nonneg (C * K ^ 2)]
      have htri : ‖U * V + (1 + U) * R₂ + R₁ * (1 + V) + R₁ * R₂ - R₃‖ ≤
          ‖U * V‖ + ‖(1 + U) * R₂‖ + ‖R₁ * (1 + V)‖ + ‖R₁ * R₂‖ + ‖R₃‖ := by
        have h1 := norm_sub_le (U * V + (1 + U) * R₂ + R₁ * (1 + V) + R₁ * R₂) R₃
        have h2 := norm_add_le (U * V + (1 + U) * R₂ + R₁ * (1 + V)) (R₁ * R₂)
        have h3 := norm_add_le (U * V + (1 + U) * R₂) (R₁ * (1 + V))
        have h4 := norm_add_le (U * V) ((1 + U) * R₂)
        linarith
      linarith
    have hY_pow : (NormedSpace.exp (U + V)) ^ (2 ^ k) = NormedSpace.exp (A + B) := by
      rw [← Matrix.exp_nsmul (2 ^ k) (U + V), ← Nat.cast_smul_eq_nsmul ℝ (2 ^ k),
        ← smul_add, smul_smul]
      have hmul1 : ((2 ^ k : ℕ) : ℝ) * t = 1 := by
        dsimp only [t]; push_cast; exact mul_inv_cancel₀ (by positivity)
      rw [hmul1, one_smul]
    set M := Real.exp (K * t)
    have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
    have hX_le : ‖NormedSpace.exp U * NormedSpace.exp V‖ ≤ M := by
      calc ‖NormedSpace.exp U * NormedSpace.exp V‖
          ≤ ‖NormedSpace.exp U‖ * ‖NormedSpace.exp V‖ := norm_mul_le _ _
        _ ≤ Real.exp ‖U‖ * Real.exp ‖V‖ :=
            mul_le_mul (TauCeti.norm_exp_le_exp_norm matrix_linftyOpNorm_one_le U)
              (TauCeti.norm_exp_le_exp_norm matrix_linftyOpNorm_one_le V)
              (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (‖U‖ + ‖V‖) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (K * t) := Real.exp_le_exp.mpr (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, ← mul_add, mul_comm]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) ht0)
    have hY_le : ‖NormedSpace.exp (U + V)‖ ≤ M :=
      (TauCeti.norm_exp_le_exp_norm matrix_linftyOpNorm_one_le (U + V)).trans
        (Real.exp_le_exp.mpr hUV)
    have hM_pow : M ^ (2 ^ k) = Real.exp K := by
      dsimp only [M, t]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hpos]
    rw [← hY_pow]
    refine (norm_pow_sub_pow_le matrix_linftyOpNorm_one_le hM1 hX_le hY_le (2 ^ k)).trans ?_
    rw [hM_pow]
    have hmul := mul_le_mul_of_nonneg_left hstep_diff
      (show (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * Real.exp K by positivity)
    have hcancel : ((2 ^ k : ℕ) : ℝ) * Real.exp K *
        ((K ^ 2 + 2 * (1 + K) * (C * K ^ 2) + (C * K ^ 2) ^ 2 + C * K ^ 2) * t ^ 2) =
        Ctot * t := by
      dsimp only [Ctot, t]
      push_cast
      have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hpos]
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htr_bound : ∀ᶠ k : ℕ in atTop,
      ‖((((NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
          NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k)).trace).re -
        ((NormedSpace.exp (A + B)).trace).re)‖ ≤
        (Fintype.card ι : ℝ) * Ctot * ((2 : ℝ) ^ k)⁻¹ := by
    filter_upwards [hbound] with k hk
    set D := (NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
        NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k) - NormedSpace.exp (A + B)
    have hsub : (((NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
          NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k)).trace).re -
        ((NormedSpace.exp (A + B)).trace).re = (D.trace).re := by
      rw [← Complex.sub_re, ← Matrix.trace_sub]
    rw [hsub, Real.norm_eq_abs]
    calc |(D.trace).re| ≤ ‖D.trace‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i : ι, ‖D i i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ι, ‖D‖ := Finset.sum_le_sum fun i _ ↦ norm_entry_le_linftyOpNorm D i i
      _ = (Fintype.card ι : ℝ) * ‖D‖ := by simp
      _ ≤ (Fintype.card ι : ℝ) * (Ctot * ((2 : ℝ) ^ k)⁻¹) :=
          mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
      _ = (Fintype.card ι : ℝ) * Ctot * ((2 : ℝ) ^ k)⁻¹ := by ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) htr_bound ?_
  have htend : Tendsto (fun k : ℕ ↦ ((Fintype.card ι : ℝ) * Ctot) * ((2 : ℝ) ^ k)⁻¹)
      atTop (𝓝 (((Fintype.card ι : ℝ) * Ctot) * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  simpa using htend

/-! ### 2. Weyl power-trace inequality and Golden–Thompson -/

private lemma trace_pow_eq_sum_isSymmetric_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (m : ℕ) :
    let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    let hd : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
    (H ^ m).trace = ∑ i : Fin (Fintype.card ι), (hS.eigenvalues hd i : ℂ) ^ m := by
  intro hS hd
  let u := hS.eigenvectorBasis hd
  have hpow_lin : (H ^ m).toEuclideanLin = H.toEuclideanLin ^ m := by
    induction m with
    | zero => exact toEuclideanLin_one'
    | succ m ih =>
        rw [pow_succ, pow_succ, toEuclideanLin_mul', ih]
        rfl
  have htr_lin : (H ^ m).trace = LinearMap.trace ℂ (EuclideanSpace ℂ ι) (H ^ m).toEuclideanLin := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun ι ℂ).toBasis,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  rw [htr_lin, hpow_lin, LinearMap.trace_eq_matrix_trace ℂ u.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heig : ∀ k : ℕ, (H.toEuclideanLin ^ k) (u i) = ((hS.eigenvalues hd i : ℂ) ^ k) • u i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
        have h1 : H.toEuclideanLin (u i) = (hS.eigenvalues hd i : ℂ) • u i :=
          hS.apply_eigenvectorBasis hd i
        rw [h1, smul_smul, pow_succ']
        ring_nf
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, heig m,
    map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hrep : u.toBasis.repr (u i) = Finsupp.single i 1 := by
    simpa [OrthonormalBasis.coe_toBasis] using u.toBasis.repr_self i
  rw [hrep, Finsupp.single_eq_same, mul_one]

private lemma weyl_exp_trace_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (m : ℕ) :
    (((NormedSpace.exp A * NormedSpace.exp B) ^ (2 * m)).trace).re ≤
      ((((NormedSpace.exp A) ^ 2 * (NormedSpace.exp B) ^ 2) ^ m).trace).re := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := Matrix.linftyOpCompleteSpace
  set d := Fintype.card ι
  by_cases hd0 : d = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hd0
    simp [Matrix.trace]
  set X := NormedSpace.exp A
  set Y := NormedSpace.exp B
  set Xh := NormedSpace.exp ((1 / 2 : ℝ) • A)
  set Xhi := NormedSpace.exp (-((1 / 2 : ℝ) • A))
  set Yh := NormedSpace.exp ((1 / 2 : ℝ) • B)
  set Yi := NormedSpace.exp (-B)
  have hXh_herm : Xh.IsHermitian := (hA.smul (IsSelfAdjoint.all (1 / 2 : ℝ))).exp
  have hYh_herm : Yh.IsHermitian := (hB.smul (IsSelfAdjoint.all (1 / 2 : ℝ))).exp
  have hX_herm : X.IsHermitian := hA.exp
  have hY_herm : Y.IsHermitian := hB.exp
  have hX_sq : X = Xh * Xh := Matrix.exp_eq_mul_exp_half A
  have hY_sq : Y = Yh * Yh := Matrix.exp_eq_mul_exp_half B
  have hXh_inv : Xh * Xhi = 1 := Matrix.exp_mul_exp_neg _
  have hXhi_Xh : Xhi * Xh = 1 := Matrix.exp_neg_mul_exp _
  have hY_inv : Y * Yi = 1 := Matrix.exp_mul_exp_neg B
  have hYi_Y : Yi * Y = 1 := Matrix.exp_neg_mul_exp B
  set H := Xh * Y * Xh
  set M := X * Y
  set N := Mᴴ * M
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hXh_herm.eq,
      hY_herm.eq, ← Matrix.mul_assoc]
  have hH_pd : H.PosDef := by
    have hH_eq : H = (Yh * Xh)ᴴ * (Yh * Xh) := by
      rw [Matrix.conjTranspose_mul, hXh_herm.eq, hYh_herm.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc Yh Yh Xh, ← hY_sq, ← Matrix.mul_assoc]
    rw [hH_eq]
    refine Matrix.PosDef.conjTranspose_mul_self (Yh * Xh) ?_
    rw [Matrix.mulVec_injective_iff_isUnit]
    exact (Matrix.isUnit_exp _).mul (Matrix.isUnit_exp _)
  have hN_herm : N.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  have hN_pd : N.PosDef := by
    refine Matrix.PosDef.conjTranspose_mul_self M ?_
    rw [Matrix.mulVec_injective_iff_isUnit]
    exact (Matrix.isUnit_exp A).mul (Matrix.isUnit_exp B)
  -- Express `((X * Y) ^ (2 * m)).trace` via `H`, and `((X^2 * Y^2)^m).trace` via `N`.
  have hM_sim : M = Xh * H * Xhi := by
    dsimp only [M, H]
    rw [hX_sq]
    calc Xh * Xh * Y = Xh * Xh * Y * 1 := (Matrix.mul_one _).symm
      _ = Xh * Xh * Y * (Xh * Xhi) := by rw [hXh_inv]
      _ = Xh * (Xh * Y * Xh) * Xhi := by simp only [Matrix.mul_assoc]
  have hpow_conj : ∀ (P Q Qi : Matrix ι ι ℂ), Q * Qi = 1 → Qi * Q = 1 →
      ∀ k : ℕ, (Q * P * Qi) ^ k = Q * P ^ k * Qi := by
    intro P Q Qi h1 h2 k
    induction k with
    | zero => simp [h1]
    | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        calc Q * P ^ k * Qi * (Q * P * Qi)
            = Q * P ^ k * (Qi * Q) * P * Qi := by simp only [Matrix.mul_assoc]
          _ = Q * (P ^ k * P) * Qi := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr_lhs : (M ^ (2 * m)).trace = (H ^ (2 * m)).trace := by
    rw [hM_sim, hpow_conj H Xh Xhi hXh_inv hXhi_Xh (2 * m), Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, hXhi_Xh, Matrix.one_mul]
  have hN_sim : N = Y * (X ^ 2 * Y ^ 2) * Yi := by
    dsimp only [N, M]
    rw [Matrix.conjTranspose_mul, hY_herm.eq, hX_herm.eq, sq, sq]
    calc Y * X * (X * Y) = Y * X * (X * Y) * 1 := (Matrix.mul_one _).symm
      _ = Y * X * (X * Y) * (Y * Yi) := by rw [hY_inv]
      _ = Y * (X * X * (Y * Y)) * Yi := by simp only [Matrix.mul_assoc]
  have htr_rhs : ((X ^ 2 * Y ^ 2) ^ m).trace = (N ^ m).trace := by
    rw [hN_sim, hpow_conj (X ^ 2 * Y ^ 2) Y Yi hY_inv hYi_Y m, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, hYi_Y, Matrix.one_mul]
  let hH_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH_herm
  let hN_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hN_herm
  have hd_fin : Module.finrank ℂ (EuclideanSpace ℂ ι) = d := finrank_euclideanSpace
  let lam : Fin d → ℝ := hH_sym.eigenvalues hd_fin
  let mu : Fin d → ℝ := hN_sym.eigenvalues hd_fin
  have hlam_pos : ∀ i : Fin d, 0 < lam i := by
    intro i
    have h1 := hH_pd.re_dotProduct_pos (x := (hH_sym.eigenvectorBasis hd_fin i).ofLp) (by
      intro h0
      have hn : ‖hH_sym.eigenvectorBasis hd_fin i‖ = 1 :=
        (hH_sym.eigenvectorBasis hd_fin).orthonormal.1 i
      have hz : hH_sym.eigenvectorBasis hd_fin i = 0 := by ext q; exact congrFun h0 q
      rw [hz, norm_zero] at hn
      norm_num at hn)
    have heig : H.toEuclideanLin (hH_sym.eigenvectorBasis hd_fin i) =
        (lam i : ℂ) • hH_sym.eigenvectorBasis hd_fin i :=
      hH_sym.apply_eigenvectorBasis hd_fin i
    have hinner : inner ℂ (hH_sym.eigenvectorBasis hd_fin i)
        (H.toEuclideanLin (hH_sym.eigenvectorBasis hd_fin i)) = (lam i : ℂ) := by
      rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K,
        (hH_sym.eigenvectorBasis hd_fin).orthonormal.1 i]
      simp
    have hdot : star (hH_sym.eigenvectorBasis hd_fin i).ofLp ⬝ᵥ
        (H *ᵥ (hH_sym.eigenvectorBasis hd_fin i).ofLp) = (lam i : ℂ) := by
      rw [← hinner]
      simp only [PiLp.inner_apply, dotProduct, mul_comm, RCLike.inner_apply, Pi.star_apply,
        Complex.star_def, toEuclideanLin_apply']
    simpa [hdot] using h1
  have hmu_pos : ∀ i : Fin d, 0 < mu i := by
    intro i
    have h1 := hN_pd.re_dotProduct_pos (x := (hN_sym.eigenvectorBasis hd_fin i).ofLp) (by
      intro h0
      have hn : ‖hN_sym.eigenvectorBasis hd_fin i‖ = 1 :=
        (hN_sym.eigenvectorBasis hd_fin).orthonormal.1 i
      have hz : hN_sym.eigenvectorBasis hd_fin i = 0 := by ext q; exact congrFun h0 q
      rw [hz, norm_zero] at hn
      norm_num at hn)
    have heig : N.toEuclideanLin (hN_sym.eigenvectorBasis hd_fin i) =
        (mu i : ℂ) • hN_sym.eigenvectorBasis hd_fin i :=
      hN_sym.apply_eigenvectorBasis hd_fin i
    have hinner : inner ℂ (hN_sym.eigenvectorBasis hd_fin i)
        (N.toEuclideanLin (hN_sym.eigenvectorBasis hd_fin i)) = (mu i : ℂ) := by
      rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K,
        (hN_sym.eigenvectorBasis hd_fin).orthonormal.1 i]
      simp
    have hdot : star (hN_sym.eigenvectorBasis hd_fin i).ofLp ⬝ᵥ
        (N *ᵥ (hN_sym.eigenvectorBasis hd_fin i).ofLp) = (mu i : ℂ) := by
      rw [← hinner]
      simp only [PiLp.inner_apply, dotProduct, mul_comm, RCLike.inner_apply, Pi.star_apply,
        Complex.star_def, toEuclideanLin_apply']
    simpa [hdot] using h1
  -- Key product inequality via compression to `M`-invariant `k`-subspace + Cauchy interlacing.
  have hprod_le : ∀ k (hk : k ≤ d),
      (∏ i : Fin k, lam (Fin.castLE hk i) ^ 2) ≤ ∏ i : Fin k, mu (Fin.castLE hk i) := by
    intro k hk
    let u := hH_sym.eigenvectorBasis hd_fin
    let v : Fin k → EuclideanSpace ℂ ι := fun i ↦ Xh.toEuclideanLin (u (Fin.castLE hk i))
    have hv_eig : ∀ i : Fin k, M.toEuclideanLin (v i) = (lam (Fin.castLE hk i) : ℂ) • v i := by
      intro i
      dsimp only [v]
      have hMH : M * Xh = Xh * H := by
        rw [hM_sim, Matrix.mul_assoc, hXhi_Xh, Matrix.mul_one]
      have h1 : M.toEuclideanLin (Xh.toEuclideanLin (u (Fin.castLE hk i))) =
          Xh.toEuclideanLin (H.toEuclideanLin (u (Fin.castLE hk i))) := by
        change (M.toEuclideanLin.comp Xh.toEuclideanLin) _ =
          (Xh.toEuclideanLin.comp H.toEuclideanLin) _
        rw [← toEuclideanLin_mul', ← toEuclideanLin_mul', hMH]
      rw [h1, hH_sym.apply_eigenvectorBasis hd_fin (Fin.castLE hk i), map_smul]
      rfl
    have hXh_inj : Function.Injective Xh.toEuclideanLin := by
      intro x y hxy
      have h1 := congrArg Xhi.toEuclideanLin hxy
      have hcomp : Xhi.toEuclideanLin.comp Xh.toEuclideanLin = LinearMap.id := by
        rw [← toEuclideanLin_mul', hXhi_Xh, toEuclideanLin_one']
      simpa using (congrArg (fun f : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι ↦ f x = f y)
        hcomp).mp h1
    have hv_ind : LinearIndependent ℂ v :=
      (u.toBasis.linearIndependent.comp (Fin.castLE hk) (Fin.castLE_injective hk)).map'
        Xh.toEuclideanLin (LinearMap.ker_eq_bot.mpr hXh_inj)
    let W : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ (Set.range v)
    have hW_fin : Module.finrank ℂ W = k := by
      rw [finrank_span_eq_card hv_ind, Fintype.card_fin]
    have hW_inv : ∀ x ∈ W, M.toEuclideanLin x ∈ W := by
      intro x hx
      refine Submodule.span_induction (p := fun y _ ↦ M.toEuclideanLin y ∈ W) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        rw [hv_eig i]
        exact W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [map_zero]; exact W.zero_mem
      · intro a b _ _ ha hb; rw [map_add]; exact W.add_mem ha hb
      · intro c a _ ha; rw [map_smul]; exact W.smul_mem c ha
    let T : W →ₗ[ℂ] W := M.toEuclideanLin.restrict hW_inv
    let bW : Module.Basis (Fin k) ℂ W := Module.Basis.span hv_ind
    have hT_diag : LinearMap.toMatrix bW bW T =
        Matrix.diagonal (fun i : Fin k ↦ (lam (Fin.castLE hk i) : ℂ)) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      have hTj : T (bW j) = (lam (Fin.castLE hk j) : ℂ) • bW j := by
        apply Subtype.ext
        have hbWj : (bW j : EuclideanSpace ℂ ι) = v j :=
          congrArg Subtype.val (Module.Basis.span_apply hv_ind j)
        simp only [T, LinearMap.coe_restrict_apply, SetLike.val_smul, hbWj]
        exact hv_eig j
      rw [hTj, map_smul, bW.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hdetT : LinearMap.det T = ∏ i : Fin k, (lam (Fin.castLE hk i) : ℂ) := by
      rw [← LinearMap.det_toMatrix bW T, hT_diag, Matrix.det_diagonal]
    let S : W →ₗ[ℂ] W := LinearMap.adjoint T ∘ₗ T
    have hS_sym : S.IsSymmetric := T.isSymmetric_adjoint_comp_self
    have hdetS : LinearMap.det S = ∏ i : Fin k, ((lam (Fin.castLE hk i) ^ 2 : ℝ) : ℂ) := by
      dsimp only [S]
      rw [LinearMap.det_comp, LinearMap.det_adjoint, hdetT, star_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [sq]
    have hRay : ∀ x : W, ⟪S x, x⟫_ℂ = ⟪N.toEuclideanLin (W.subtypeₗᵢ x), W.subtypeₗᵢ x⟫_ℂ := by
      intro x
      dsimp only [S]
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
      change ⟪M.toEuclideanLin (W.subtypeₗᵢ x), M.toEuclideanLin (W.subtypeₗᵢ x)⟫_ℂ = _
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      change ⟪(Mᴴ.toEuclideanLin.comp M.toEuclideanLin) (W.subtypeₗᵢ x), W.subtypeₗᵢ x⟫_ℂ = _
      rw [← toEuclideanLin_mul']
    have hinterlace : ∀ i : Fin k,
        hS_sym.eigenvalues hW_fin i ≤ mu (Fin.castLE hk i) := fun i ↦
      LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry
        hN_sym hS_sym hd_fin hW_fin W.subtypeₗᵢ hRay hk i
    have hS_nn : ∀ i : Fin k, 0 ≤ hS_sym.eigenvalues hW_fin i := by
      intro i
      let w := hS_sym.eigenvectorBasis hW_fin i
      have hw : ⟪S w, w⟫_ℂ = (hS_sym.eigenvalues hW_fin i : ℂ) := by
        rw [hS_sym.apply_eigenvectorBasis hW_fin i, inner_smul_left, inner_self_eq_norm_sq_to_K,
          (hS_sym.eigenvectorBasis hW_fin).orthonormal.1 i]
        simp
      have hsq_nn : 0 ≤ (⟪S w, w⟫_ℂ).re := by
        dsimp only [S]
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
        simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
        exact sq_nonneg _
      simpa [hw] using hsq_nn
    have hprod_S : ∏ i : Fin k, hS_sym.eigenvalues hW_fin i =
        ∏ i : Fin k, lam (Fin.castLE hk i) ^ 2 := by
      have hdet_eq := (hS_sym.det_eq_prod_eigenvalues hW_fin).symm.trans hdetS
      have hre := congrArg Complex.re hdet_eq
      have hcast1 : (∏ i : Fin k, (hS_sym.eigenvalues hW_fin i : ℂ)).re =
          ∏ i : Fin k, hS_sym.eigenvalues hW_fin i := by
        rw [← Complex.ofReal_prod, Complex.ofReal_re]
      have hcast2 : (∏ i : Fin k, ((lam (Fin.castLE hk i) ^ 2 : ℝ) : ℂ)).re =
          ∏ i : Fin k, lam (Fin.castLE hk i) ^ 2 := by
        rw [← Complex.ofReal_prod, Complex.ofReal_re]
      calc ∏ i : Fin k, hS_sym.eigenvalues hW_fin i
          = (∏ i : Fin k, (hS_sym.eigenvalues hW_fin i : ℂ)).re := hcast1.symm
        _ = (∏ i : Fin k, ((lam (Fin.castLE hk i) ^ 2 : ℝ) : ℂ)).re := hre
        _ = ∏ i : Fin k, lam (Fin.castLE hk i) ^ 2 := hcast2
    rw [← hprod_S]
    exact Finset.prod_le_prod₀ (fun i _ ↦ hS_nn i) (fun i _ ↦ hinterlace i)
  -- Equality of full products at `k = d`.
  have hprod_eq : (∏ i : Fin d, lam i ^ 2) = ∏ i : Fin d, mu i := by
    have hHdet : H.det = ∏ i : Fin d, (lam i : ℂ) := by
      have h1 : H.det = LinearMap.det H.toEuclideanLin := by
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
      rw [h1, hH_sym.det_eq_prod_eigenvalues hd_fin]
      rfl
    have hNdet : N.det = ∏ i : Fin d, (mu i : ℂ) := by
      have h1 : N.det = LinearMap.det N.toEuclideanLin := by
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
      rw [h1, hN_sym.det_eq_prod_eigenvalues hd_fin]
      rfl
    have hdet_rel : H.det ^ 2 = N.det := by
      dsimp only [H, N, M]
      rw [Matrix.conjTranspose_mul, hY_herm.eq, hX_herm.eq, hX_sq]
      simp only [Matrix.det_mul, sq]
      ring
    have h1 : (∏ i : Fin d, ((lam i : ℂ) ^ 2)) = ((∏ i : Fin d, lam i ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ ↦ by simp
    have h2 : (∏ i : Fin d, (lam i : ℂ)) ^ 2 = ((∏ i : Fin d, lam i ^ 2 : ℝ) : ℂ) := by
      rw [← Finset.prod_pow, h1]
    have hdet_prod : ((∏ i : Fin d, lam i ^ 2 : ℝ) : ℂ) = ((∏ i : Fin d, mu i : ℝ) : ℂ) := by
      rw [← h2, ← hHdet, hdet_rel, hNdet, Complex.ofReal_prod]
    exact Complex.ofReal_injective hdet_prod
  -- Apply majorization (`TauCeti.mem_of_prefixSum_le_of_sum_eq`) to `log(lam_i^2)` and `log(mu_i)`.
  let a : Fin d → ℝ := fun i ↦ Real.log (lam i ^ 2)
  let b : Fin d → ℝ := fun i ↦ Real.log (mu i)
  have ha_anti : Antitone a := fun i j hij ↦
    Real.log_le_log (sq_pos_of_pos (hlam_pos j))
      (pow_le_pow_left₀ (hlam_pos j).le (hH_sym.eigenvalues_antitone hd_fin hij) 2)
  have hprefix : ∀ k : ℕ, TauCeti.prefixSum k a ≤ TauCeti.prefixSum k b := by
    intro k
    by_cases hk : k ≤ d
    · have hsum_a : TauCeti.prefixSum k a = Real.log (∏ i : Fin k, lam (Fin.castLE hk i) ^ 2) := by
        rw [TauCeti.prefixSum_def, Real.log_prod fun i _ ↦ (sq_pos_of_pos (hlam_pos _)).ne']
        refine (Finset.sum_nbij (Fin.castLE hk) ?_ ?_ ?_ ?_).symm
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
        · intro _ _ _ _ h; exact Fin.castLE_injective hk h
        · intro i hi
          exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro j _; rfl
      have hsum_b : TauCeti.prefixSum k b = Real.log (∏ i : Fin k, mu (Fin.castLE hk i)) := by
        rw [TauCeti.prefixSum_def, Real.log_prod fun i _ ↦ (hmu_pos _).ne']
        refine (Finset.sum_nbij (Fin.castLE hk) ?_ ?_ ?_ ?_).symm
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
        · intro _ _ _ _ h; exact Fin.castLE_injective hk h
        · intro i hi
          exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro j _; rfl
      rw [hsum_a, hsum_b]
      exact Real.log_le_log (Finset.prod_pos fun i _ ↦ sq_pos_of_pos (hlam_pos _)) (hprod_le k hk)
    · have hall : ∀ f : Fin d → ℝ, TauCeti.prefixSum k f = ∑ i : Fin d, f i := fun f ↦ by
        rw [TauCeti.prefixSum_def]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hi := i.2; omega
      rw [hall a, hall b, ← Real.log_prod fun i _ ↦ (sq_pos_of_pos (hlam_pos i)).ne',
        ← Real.log_prod fun i _ ↦ (hmu_pos i).ne', hprod_eq]
  have hsum_eq : ∑ i : Fin d, a i = ∑ i : Fin d, b i := by
    rw [← Real.log_prod fun i _ ↦ (sq_pos_of_pos (hlam_pos i)).ne',
      ← Real.log_prod fun i _ ↦ (hmu_pos i).ne', hprod_eq]
  let K : Set (Fin d → ℝ) := {x | ∑ i : Fin d, Real.exp ((m : ℝ) * x i) ≤
    ∑ i : Fin d, Real.exp ((m : ℝ) * b i)}
  have hK_conv : Convex ℝ K := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum1
    change ∑ i : Fin d, Real.exp ((m : ℝ) * (c₁ * x i + c₂ * y i)) ≤ _
    have hterm : ∀ i : Fin d,
        Real.exp ((m : ℝ) * (c₁ * x i + c₂ * y i)) ≤
          c₁ * Real.exp ((m : ℝ) * x i) + c₂ * Real.exp ((m : ℝ) * y i) := fun i ↦ by
      have hlin : (m : ℝ) * (c₁ * x i + c₂ * y i) = c₁ * ((m : ℝ) * x i) + c₂ * ((m : ℝ) * y i) :=
        by ring
      rw [hlin]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hc₁ hc₂ hsum1
    calc ∑ i : Fin d, Real.exp ((m : ℝ) * (c₁ * x i + c₂ * y i))
        ≤ ∑ i : Fin d, (c₁ * Real.exp ((m : ℝ) * x i) + c₂ * Real.exp ((m : ℝ) * y i)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = c₁ * (∑ i : Fin d, Real.exp ((m : ℝ) * x i)) +
            c₂ * (∑ i : Fin d, Real.exp ((m : ℝ) * y i)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ c₁ * (∑ i : Fin d, Real.exp ((m : ℝ) * b i)) +
            c₂ * (∑ i : Fin d, Real.exp ((m : ℝ) * b i)) :=
          add_le_add (mul_le_mul_of_nonneg_left hx hc₁) (mul_le_mul_of_nonneg_left hy hc₂)
      _ = ∑ i : Fin d, Real.exp ((m : ℝ) * b i) := by rw [← add_mul, hsum1, one_mul]
  have hb_mem : b ∈ K := show ∑ i : Fin d, Real.exp ((m : ℝ) * b i) ≤
      ∑ i : Fin d, Real.exp ((m : ℝ) * b i) from le_rfl
  have ha_mem : a ∈ K := by
    refine TauCeti.mem_of_prefixSum_le_of_sum_eq (K := K) (y := b) (d := a) ?_ hb_mem ha_anti
      hprefix hsum_eq
    intro x hx i j δ hδ hδ'
    refine Convex.robinHood_mem hK_conv hx ?_ hδ hδ'
    change ∑ k : Fin d, Real.exp ((m : ℝ) * x (Equiv.swap i j k)) ≤ _
    rw [Fintype.sum_equiv (Equiv.swap i j) _ (fun k ↦ Real.exp ((m : ℝ) * x k)) fun _ ↦ rfl]
    exact hx
  have hsum_pow : (∑ i : Fin d, lam i ^ (2 * m)) ≤ ∑ i : Fin d, mu i ^ m := by
    have hL : (∑ i : Fin d, Real.exp ((m : ℝ) * a i)) = ∑ i : Fin d, lam i ^ (2 * m) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [a]
      rw [Real.exp_nat_mul, Real.exp_log (sq_pos_of_pos (hlam_pos i)), ← pow_mul]
    have hR : (∑ i : Fin d, Real.exp ((m : ℝ) * b i)) = ∑ i : Fin d, mu i ^ m := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [b]
      rw [Real.exp_nat_mul, Real.exp_log (hmu_pos i)]
    rwa [← hL, ← hR]
  rw [htr_lhs, htr_rhs, trace_pow_eq_sum_isSymmetric_eigenvalues hH_herm (2 * m),
    trace_pow_eq_sum_isSymmetric_eigenvalues hN_herm m]
  have hre_L : (∑ i : Fin d, (lam i : ℂ) ^ (2 * m)).re = ∑ i : Fin d, lam i ^ (2 * m) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hre_R : (∑ i : Fin d, (mu i : ℂ) ^ m).re = ∑ i : Fin d, mu i ^ m := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre_L, hre_R]
  exact hsum_pow

private lemma golden_thompson_dyadic {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ∀ {A B : Matrix ι ι ℂ}, A.IsHermitian → B.IsHermitian →
      (((NormedSpace.exp A * NormedSpace.exp B) ^ (2 ^ k)).trace).re ≤
        ((NormedSpace.exp ((2 ^ k : ℝ) • A) * NormedSpace.exp ((2 ^ k : ℝ) • B)).trace).re := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := Matrix.linftyOpCompleteSpace
  induction k with
  | zero => intro A B _ _; simp
  | succ k ih =>
      intro A B hA hB
      have hpow_eq : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      rw [hpow_eq]
      refine (weyl_exp_trace_pow_le hA hB (2 ^ k)).trans ?_
      have hsqA : (NormedSpace.exp A) ^ 2 = NormedSpace.exp ((2 : ℝ) • A) := by
        rw [← Matrix.exp_nsmul 2 A, ← Nat.cast_smul_eq_nsmul ℝ 2]; norm_num
      have hsqB : (NormedSpace.exp B) ^ 2 = NormedSpace.exp ((2 : ℝ) • B) := by
        rw [← Matrix.exp_nsmul 2 B, ← Nat.cast_smul_eq_nsmul ℝ 2]; norm_num
      rw [hsqA, hsqB]
      have h2A : ((2 : ℝ) • A).IsHermitian := hA.smul (IsSelfAdjoint.all (2 : ℝ))
      have h2B : ((2 : ℝ) • B).IsHermitian := hB.smul (IsSelfAdjoint.all (2 : ℝ))
      refine (ih h2A h2B).trans_eq ?_
      rw [smul_smul, smul_smul, pow_succ]

/-- **Golden–Thompson inequality**: for any two Hermitian matrices $A, B \in M_\iota(\mathbb{C})$,
$\mathrm{Re}\,\mathrm{tr}(e^{A+B}) \le \mathrm{Re}\,\mathrm{tr}(e^A e^B)$. -/
theorem golden_thompson {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((NormedSpace.exp (A + B)).trace).re ≤
      ((NormedSpace.exp A * NormedSpace.exp B).trace).re := by
  have hle : ∀ k : ℕ,
      (((NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • A) *
          NormedSpace.exp (((2 : ℝ) ^ k)⁻¹ • B)) ^ (2 ^ k)).trace).re ≤
        ((NormedSpace.exp A * NormedSpace.exp B).trace).re := by
    intro k
    have hAk : (((2 : ℝ) ^ k)⁻¹ • A).IsHermitian := hA.smul (IsSelfAdjoint.all _)
    have hBk : (((2 : ℝ) ^ k)⁻¹ • B).IsHermitian := hB.smul (IsSelfAdjoint.all _)
    have h := golden_thompson_dyadic k hAk hBk
    rw [smul_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, one_smul] at h
    exact h
  exact le_of_tendsto (tendsto_re_trace_exp_div_mul_exp_div_pow_two A B)
    (Eventually.of_forall hle)

/-! ### 3. Ahlswede–Winter Matrix Bernstein inequality -/

private lemma hermitian_eigenvalues_le_of_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) {R : ℝ}
    (hR : ∀ x : EuclideanSpace ℂ ι, ‖Z.toEuclideanLin x‖ ≤ R * ‖x‖) (i : ι) :
    |hZ.eigenvalues i| ≤ R := by
  let v := hZ.eigenvectorBasis i
  have hv1 : ‖v‖ = 1 := hZ.eigenvectorBasis.orthonormal.1 i
  have heig : Z.toEuclideanLin v = (hZ.eigenvalues i : ℂ) • v :=
    hZ.toEuclideanLin_eigenvectorBasis i
  have hnorm : ‖Z.toEuclideanLin v‖ = |hZ.eigenvalues i| := by
    rw [heig, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv1, mul_one]
  simpa [hnorm, hv1] using hR v

private lemma exists_eigenvalue_ge_of_opNorm_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℂ} (hS : S.IsHermitian) {η : ℝ} (hη : 0 ≤ η)
    {x : EuclideanSpace ℂ ι} (hx1 : ‖x‖ = 1) (hge : η ≤ ‖S.toEuclideanLin x‖) :
    ∃ i : ι, η ≤ |hS.eigenvalues i| := by
  by_contra hall
  push Not at hall
  have hsq : ‖S.toEuclideanLin x‖ ^ 2 < η ^ 2 := by
    have hsum1 : ∑ i : ι, ‖hS.eigenvectorBasis.repr x i‖ ^ 2 = 1 := by
      have h1 := hS.eigenvectorBasis.repr.norm_map x
      rw [hx1, EuclideanSpace.norm_eq] at h1
      have hsq1 := congrArg (· ^ 2) h1
      simpa [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] using hsq1
    have hnorm_sq : ‖S.toEuclideanLin x‖ ^ 2 =
        ∑ i : ι, hS.eigenvalues i ^ 2 * ‖hS.eigenvectorBasis.repr x i‖ ^ 2 := by
      have hrepr : x = ∑ i : ι, hS.eigenvectorBasis.repr x i • hS.eigenvectorBasis i :=
        (hS.eigenvectorBasis.sum_repr x).symm
      have hSx : S.toEuclideanLin x = ∑ i : ι,
          (hS.eigenvectorBasis.repr x i * (hS.eigenvalues i : ℂ)) • hS.eigenvectorBasis i := by
        conv_lhs => rw [hrepr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hS.toEuclideanLin_eigenvectorBasis i, smul_smul]
        rfl
      rw [← hS.eigenvectorBasis.repr.norm_map, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : hS.eigenvectorBasis.repr (S.toEuclideanLin x) i =
          hS.eigenvectorBasis.repr x i * (hS.eigenvalues i : ℂ) := by
        rw [OrthonormalBasis.repr_apply_apply, hSx, inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hS.eigenvectorBasis.orthonormal.1 i]
          simp
        · intro j _ hji
          rw [inner_smul_right, hS.eigenvectorBasis.orthonormal.2 (Ne.symm hji), mul_zero]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hcoord, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    rw [hnorm_sq]
    have hlt_one : ∃ i : ι, 0 < ‖hS.eigenvectorBasis.repr x i‖ ^ 2 := by
      by_contra h0
      push Not at h0
      have hzero : ∑ i : ι, ‖hS.eigenvectorBasis.repr x i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (h0 i) (sq_nonneg _)
      linarith
    rcases hlt_one with ⟨i₀, hi₀⟩
    have hη_pos : 0 < η := lt_of_le_of_lt (abs_nonneg _) (hall i₀)
    have hterm_le : ∀ i : ι,
        hS.eigenvalues i ^ 2 * ‖hS.eigenvectorBasis.repr x i‖ ^ 2 ≤
          η ^ 2 * ‖hS.eigenvectorBasis.repr x i‖ ^ 2 := fun i ↦ by
      have hle : hS.eigenvalues i ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hall i).le 2
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hterm_lt : hS.eigenvalues i₀ ^ 2 * ‖hS.eigenvectorBasis.repr x i₀‖ ^ 2 <
        η ^ 2 * ‖hS.eigenvectorBasis.repr x i₀‖ ^ 2 := by
      have hlt : hS.eigenvalues i₀ ^ 2 < η ^ 2 := by
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (hS.eigenvalues i₀)]) (hall i₀)
      exact mul_lt_mul_of_pos_right hlt hi₀
    calc ∑ i : ι, hS.eigenvalues i ^ 2 * ‖hS.eigenvectorBasis.repr x i‖ ^ 2
        < ∑ i : ι, η ^ 2 * ‖hS.eigenvectorBasis.repr x i‖ ^ 2 :=
          Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨i₀, Finset.mem_univ _, hterm_lt⟩
      _ = η ^ 2 := by rw [← Finset.mul_sum, hsum1, mul_one]
  have hge_sq : η ^ 2 ≤ ‖S.toEuclideanLin x‖ ^ 2 := pow_le_pow_left₀ hη hge 2
  linarith

private lemma exp_hermitian_eq_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) :
    let U : Matrix ι ι ℂ := (hZ.eigenvectorUnitary : Matrix ι ι ℂ)
    NormedSpace.exp Z = U * Matrix.diagonal (fun i ↦ (Real.exp (hZ.eigenvalues i) : ℂ)) * Uᴴ := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := Matrix.linftyOpCompleteSpace
  intro U
  have hunit : IsUnit U := by
    have hL : U * Uᴴ = 1 := by
      simpa only [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff).mp hZ.eigenvectorUnitary.2
    have hR : Uᴴ * U = 1 := by
      simpa only [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp hZ.eigenvectorUnitary.2
    exact ⟨⟨U, Uᴴ, hL, hR⟩, rfl⟩
  have hinv : U⁻¹ = Uᴴ := by
    have hL : U * Uᴴ = 1 := by
      simpa only [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff).mp hZ.eigenvectorUnitary.2
    exact Matrix.inv_eq_right_inv hL
  have hspec : Z = U * Matrix.diagonal (fun i ↦ (hZ.eigenvalues i : ℂ)) * U⁻¹ := by
    rw [hinv]
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hZ.spectral_theorem
  conv_lhs => rw [hspec]
  rw [Matrix.exp_conj U _ hunit, Matrix.exp_diagonal, exp_pi_ofReal, hinv]

private lemma re_trace_exp_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) :
    ((NormedSpace.exp Z).trace).re = ∑ i : ι, Real.exp (hZ.eigenvalues i) := by
  rw [exp_hermitian_eq_conj_diagonal hZ, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hR :
      (hZ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hZ.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hZ.eigenvectorUnitary.2
  rw [hR, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

private lemma exp_smul_hermitian_le_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) {θ R : ℝ} (hθ : 0 ≤ θ) (hθR : θ * R ≤ 1)
    (hR : ∀ i : ι, |hZ.eigenvalues i| ≤ R) :
    (1 + (θ : ℂ) • Z + ((θ ^ 2 : ℝ) : ℂ) • (Z * Z) -
      NormedSpace.exp ((θ : ℂ) • Z)).PosSemidef := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := Matrix.linftyOpCompleteSpace
  let U : Matrix ι ι ℂ := (hZ.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUL : U * Uᴴ = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff).mp hZ.eigenvectorUnitary.2
  have hUR : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hZ.eigenvectorUnitary.2
  have hspec : Z = U * Matrix.diagonal (fun i ↦ (hZ.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hZ.spectral_theorem
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, hUL, hUR⟩, rfl⟩
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUL
  have hZ2 : Z * Z = U * Matrix.diagonal (fun i ↦ ((hZ.eigenvalues i : ℂ) ^ 2)) * Uᴴ := by
    conv_lhs => rw [hspec]
    calc U * diagonal (fun i ↦ (hZ.eigenvalues i : ℂ)) * Uᴴ *
            (U * diagonal (fun i ↦ (hZ.eigenvalues i : ℂ)) * Uᴴ)
        = U * diagonal (fun i ↦ (hZ.eigenvalues i : ℂ)) * (Uᴴ * U) *
            diagonal (fun i ↦ (hZ.eigenvalues i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i ↦ (hZ.eigenvalues i : ℂ)) *
            diagonal (fun i ↦ (hZ.eigenvalues i : ℂ))) * Uᴴ := by
            rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ (hZ.eigenvalues i : ℂ) ^ 2) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; congr 1; ext i; simp [sq]
  have hθZ : (θ : ℂ) • Z =
      U * Matrix.diagonal (fun i ↦ ((θ * hZ.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [smul_conj_diagonal]
    congr 2; ext i; simp
  have hexpZ : NormedSpace.exp ((θ : ℂ) • Z) =
      U * Matrix.diagonal (fun i ↦ (Real.exp (θ * hZ.eigenvalues i) : ℂ)) * Uᴴ := by
    have hθZ' : (θ : ℂ) • Z =
        U * Matrix.diagonal (fun i ↦ ((θ * hZ.eigenvalues i : ℝ) : ℂ)) * U⁻¹ := by
      rwa [hinv]
    rw [hθZ', Matrix.exp_conj U _ hunit, Matrix.exp_diagonal, exp_pi_ofReal, hinv]
  have h1 : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι ↦ (1 : ℂ)) * Uᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hUL]
  have hθ2Z2 : ((θ ^ 2 : ℝ) : ℂ) • (Z * Z) =
      U * Matrix.diagonal (fun i ↦ ((θ ^ 2 : ℝ) : ℂ) * (hZ.eigenvalues i : ℂ) ^ 2) * Uᴴ := by
    rw [hZ2, smul_conj_diagonal]
  let dvec : ι → ℂ := fun i ↦
    ((1 + θ * hZ.eigenvalues i + (θ * hZ.eigenvalues i) ^ 2 -
      Real.exp (θ * hZ.eigenvalues i) : ℝ) : ℂ)
  have heq : 1 + (θ : ℂ) • Z + ((θ ^ 2 : ℝ) : ℂ) • (Z * Z) - NormedSpace.exp ((θ : ℂ) • Z) =
      U * Matrix.diagonal dvec * Uᴴ := by
    conv_lhs => rw [h1, hexpZ, hθ2Z2, hθZ]
    simp only [← Matrix.add_mul, ← Matrix.sub_mul, ← Matrix.mul_add, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, dvec]
    split_ifs
    · push_cast; ring
    · simp
  rw [heq]
  have hdiag : (Matrix.diagonal dvec).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    dsimp only [dvec]
    rw [Complex.le_def]
    refine ⟨?_, by rw [Complex.zero_im, Complex.ofReal_im]⟩
    rw [Complex.zero_re, Complex.ofReal_re]
    have habs : |θ * hZ.eigenvalues i| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hθ]
      exact (mul_le_mul_of_nonneg_left (hR i) hθ).trans hθR
    have hbd := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
    linarith
  exact hdiag.mul_mul_conjTranspose_same U

private lemma re_trace_exp_mul_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K A B : Matrix ι ι ℂ} (hK : K.IsHermitian) (hAB : (B - A).PosSemidef) :
    ((NormedSpace.exp K * A).trace).re ≤ ((NormedSpace.exp K * B).trace).re := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := Matrix.linftyOpCompleteSpace
  have hnn : (0 : ℂ) ≤ (NormedSpace.exp K * (B - A)).trace :=
    Matrix.IsHermitian.trace_exp_mul_nonneg hK (Matrix.nonneg_iff_posSemidef.mpr hAB)
  have hre : 0 ≤ ((NormedSpace.exp K * (B - A)).trace).re := (Complex.le_def.mp hnn).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hre
  linarith

/-- One-sided Ahlswede–Winter MGF bound: for i.i.d. mean-zero Hermitian matrices with variance
bound `v • 1` and eigenvalue bound `R`, `𝔼[Re tr(exp(θ ∑_{i=1}^M Z_i))] ≤ d * exp(M θ^2 v)`. -/
private lemma mgf_sum_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p : PMF Ω) (Z : Ω → Matrix ι ι ℂ) (hZ : ∀ ω, (Z ω).IsHermitian)
    {R v θ : ℝ} (hθ : 0 ≤ θ) (hθR : θ * R ≤ 1)
    (hR : ∀ ω i, |(hZ ω).eigenvalues i| ≤ R)
    (hmean : ∑ ω : Ω, ((p ω).toReal : ℂ) • Z ω = 0)
    (hvar : (((v : ℂ) • (1 : Matrix ι ι ℂ)) -
      ∑ ω : Ω, ((p ω).toReal : ℂ) • (Z ω * Z ω)).PosSemidef) (M : ℕ) :
    (∑ f : Fin M → Ω, (∏ i : Fin M, (p (f i)).toReal) *
        ((NormedSpace.exp ((θ : ℂ) • ∑ i : Fin M, Z (f i))).trace).re) ≤
      (Fintype.card ι : ℝ) * Real.exp ((M : ℝ) * θ ^ 2 * v) := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := Matrix.linftyOpCompleteSpace
  have hsum_p : ∑ ω : Ω, (p ω).toReal = 1 := by
    have h1 := p.tsum_coe
    rw [tsum_fintype] at h1
    have hfin : ∀ ω : Ω, p ω ≠ ⊤ := fun ω ↦ p.apply_ne_top ω
    have h := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_sum (fun ω _ ↦ hfin ω), ENNReal.toReal_one] at h
  -- Single-step Loewner bound: `𝔼[exp(θ Z)] ⪯ exp(θ^2 v) • 1`.
  have hE_exp : (((Real.exp (θ ^ 2 * v) : ℂ) • (1 : Matrix ι ι ℂ)) -
      ∑ ω : Ω, ((p ω).toReal : ℂ) • NormedSpace.exp ((θ : ℂ) • Z ω)).PosSemidef := by
    have h1 : (((1 + θ ^ 2 * v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
        ∑ ω : Ω, ((p ω).toReal : ℂ) • NormedSpace.exp ((θ : ℂ) • Z ω)).PosSemidef := by
      have hquad : (∑ ω : Ω, ((p ω).toReal : ℂ) •
          (1 + (θ : ℂ) • Z ω + ((θ ^ 2 : ℝ) : ℂ) • (Z ω * Z ω) -
            NormedSpace.exp ((θ : ℂ) • Z ω))).PosSemidef := by
        classical
        refine posSemidef_finset_sum fun ω _ ↦ ?_
        have hpsd := exp_smul_hermitian_le_quadratic (hZ ω) hθ hθR (hR ω)
        have hnn : (0 : ℂ) ≤ ((p ω).toReal : ℂ) := by
          rw [Complex.le_def]; exact ⟨by simp [ENNReal.toReal_nonneg], by simp⟩
        exact hpsd.smul hnn
      have hvar_scaled : (((θ ^ 2 : ℝ) : ℂ) • (((v : ℂ) • (1 : Matrix ι ι ℂ)) -
          ∑ ω : Ω, ((p ω).toReal : ℂ) • (Z ω * Z ω))).PosSemidef := by
        have hnn : (0 : ℂ) ≤ ((θ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.le_def]
          exact ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact sq_nonneg _,
            by rw [Complex.zero_im, Complex.ofReal_im]⟩
        exact hvar.smul hnn
      have hadd := hquad.add hvar_scaled
      have heq : (∑ ω : Ω, ((p ω).toReal : ℂ) •
            (1 + (θ : ℂ) • Z ω + ((θ ^ 2 : ℝ) : ℂ) • (Z ω * Z ω) -
              NormedSpace.exp ((θ : ℂ) • Z ω))) +
          ((θ ^ 2 : ℝ) : ℂ) • (((v : ℂ) • (1 : Matrix ι ι ℂ)) -
            ∑ ω : Ω, ((p ω).toReal : ℂ) • (Z ω * Z ω)) =
          ((1 + θ ^ 2 * v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
            ∑ ω : Ω, ((p ω).toReal : ℂ) • NormedSpace.exp ((θ : ℂ) • Z ω) := by
        simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hsum1 : ∑ ω : Ω, ((p ω).toReal : ℂ) • (1 : Matrix ι ι ℂ) = 1 := by
          rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum_p, Complex.ofReal_one, one_smul]
        have hsumZ : ∑ ω : Ω, ((p ω).toReal : ℂ) • ((θ : ℂ) • Z ω) = 0 := by
          simp_rw [smul_comm ((p _).toReal : ℂ) (θ : ℂ)]
          rw [← Finset.smul_sum, hmean, smul_zero]
        have hsumZ2 : ∑ ω : Ω, ((p ω).toReal : ℂ) • (((θ ^ 2 : ℝ) : ℂ) • (Z ω * Z ω)) =
            ((θ ^ 2 : ℝ) : ℂ) • ∑ ω : Ω, ((p ω).toReal : ℂ) • (Z ω * Z ω) := by
          simp_rw [smul_comm ((p _).toReal : ℂ) ((θ ^ 2 : ℝ) : ℂ), ← Finset.smul_sum]
        rw [hsum1, hsumZ, hsumZ2, add_zero, smul_smul]
        have hsc : ((1 + θ ^ 2 * v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
            (1 : Matrix ι ι ℂ) + (((θ ^ 2 : ℝ) : ℂ) * (v : ℂ)) • (1 : Matrix ι ι ℂ) := by
          push_cast; rw [add_smul, one_smul]
        rw [hsc]
        abel
      rwa [heq] at hadd
    have h2 : (((Real.exp (θ ^ 2 * v) - (1 + θ ^ 2 * v) : ℝ) : ℂ) •
        (1 : Matrix ι ι ℂ)).PosSemidef := by
      have hge : 0 ≤ Real.exp (θ ^ 2 * v) - (1 + θ ^ 2 * v) := by
        linarith [Real.add_one_le_exp (θ ^ 2 * v)]
      have hnn : (0 : ℂ) ≤ ((Real.exp (θ ^ 2 * v) - (1 + θ ^ 2 * v) : ℝ) : ℂ) := by
        rw [Complex.le_def]
        exact ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact hge,
          by rw [Complex.zero_im, Complex.ofReal_im]⟩
      exact Matrix.PosSemidef.one.smul hnn
    have htot := h1.add h2
    have heq : (((1 + θ ^ 2 * v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
          ∑ ω : Ω, ((p ω).toReal : ℂ) • NormedSpace.exp ((θ : ℂ) • Z ω)) +
        (((Real.exp (θ ^ 2 * v) - (1 + θ ^ 2 * v) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
        ((Real.exp (θ ^ 2 * v) : ℂ) • (1 : Matrix ι ι ℂ)) -
          ∑ ω : Ω, ((p ω).toReal : ℂ) • NormedSpace.exp ((θ : ℂ) • Z ω) := by
      have hsc : ((1 + θ ^ 2 * v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
          ((Real.exp (θ ^ 2 * v) - (1 + θ ^ 2 * v) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
          (Real.exp (θ ^ 2 * v) : ℂ) • (1 : Matrix ι ι ℂ) := by
        rw [← add_smul, ← Complex.ofReal_add, add_sub_cancel]
      calc _ = (((1 + θ ^ 2 * v : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
              ((Real.exp (θ ^ 2 * v) - (1 + θ ^ 2 * v) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) -
              ∑ ω : Ω, ((p ω).toReal : ℂ) • NormedSpace.exp ((θ : ℂ) • Z ω) := by abel
        _ = _ := by rw [hsc]
    rwa [heq] at htot
  -- Induction on `M` via Golden–Thompson.
  induction M with
  | zero =>
      simp [Matrix.trace]
  | succ M ih =>
      let e : (Fin (M + 1) → Ω) ≃ (Fin M → Ω) × Ω :=
        { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last M))
          invFun := fun pr ↦ Fin.snoc pr.1 pr.2
          left_inv := fun f ↦ by
            funext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
          right_inv := fun ⟨g, ω⟩ ↦ Prod.ext (funext fun j ↦ by simp) (by simp) }
      rw [Fintype.sum_equiv e _ (fun pr ↦
        ((∏ i : Fin M, (p (pr.1 i)).toReal) * (p pr.2).toReal) *
          ((NormedSpace.exp ((θ : ℂ) • ((∑ i : Fin M, Z (pr.1 i)) + Z pr.2))).trace).re) fun f ↦ by
        simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]]
      rw [Fintype.sum_prod_type]
      have hstep : ∀ g : Fin M → Ω,
          (∑ ω : Ω, ((∏ i : Fin M, (p (g i)).toReal) * (p ω).toReal) *
              ((NormedSpace.exp ((θ : ℂ) • ((∑ i : Fin M, Z (g i)) + Z ω))).trace).re) ≤
            (∏ i : Fin M, (p (g i)).toReal) * Real.exp (θ ^ 2 * v) *
              ((NormedSpace.exp ((θ : ℂ) • ∑ i : Fin M, Z (g i))).trace).re := by
        intro g
        set K := (θ : ℂ) • ∑ i : Fin M, Z (g i)
        have hK : K.IsHermitian := by
          have hsumH : (∑ i : Fin M, Z (g i)).IsHermitian := by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (hZ (g i)).eq
          have hsc : IsSelfAdjoint (θ : ℂ) := by simp [IsSelfAdjoint]
          exact hsumH.smul hsc
        have hprod_nn : 0 ≤ ∏ i : Fin M, (p (g i)).toReal :=
          Finset.prod_nonneg fun i _ ↦ ENNReal.toReal_nonneg
        have hinner : (∑ ω : Ω, (p ω).toReal *
              ((NormedSpace.exp (K + (θ : ℂ) • Z ω)).trace).re) ≤
            Real.exp (θ ^ 2 * v) * ((NormedSpace.exp K).trace).re := by
          have hgt : ∀ ω : Ω,
              ((NormedSpace.exp (K + (θ : ℂ) • Z ω)).trace).re ≤
                ((NormedSpace.exp K * NormedSpace.exp ((θ : ℂ) • Z ω)).trace).re := fun ω ↦
            golden_thompson hK ((hZ ω).smul (by simp [IsSelfAdjoint]))
          calc ∑ ω : Ω, (p ω).toReal * ((NormedSpace.exp (K + (θ : ℂ) • Z ω)).trace).re
              ≤ ∑ ω : Ω, (p ω).toReal *
                  ((NormedSpace.exp K * NormedSpace.exp ((θ : ℂ) • Z ω)).trace).re :=
                Finset.sum_le_sum fun ω _ ↦
                  mul_le_mul_of_nonneg_left (hgt ω) ENNReal.toReal_nonneg
            _ = ((NormedSpace.exp K *
                  ∑ ω : Ω, ((p ω).toReal : ℂ) • NormedSpace.exp ((θ : ℂ) • Z ω)).trace).re := by
                rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
                refine Finset.sum_congr rfl fun ω _ ↦ ?_
                rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
                  Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            _ ≤ ((NormedSpace.exp K *
                  ((Real.exp (θ ^ 2 * v) : ℂ) • (1 : Matrix ι ι ℂ))).trace).re :=
                re_trace_exp_mul_le_of_posSemidef hK hE_exp
            _ = Real.exp (θ ^ 2 * v) * ((NormedSpace.exp K).trace).re := by
                rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
                  Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        calc ∑ ω : Ω, ((∏ i : Fin M, (p (g i)).toReal) * (p ω).toReal) *
                ((NormedSpace.exp ((θ : ℂ) • ((∑ i : Fin M, Z (g i)) + Z ω))).trace).re
            = (∏ i : Fin M, (p (g i)).toReal) *
                ∑ ω : Ω, (p ω).toReal * ((NormedSpace.exp (K + (θ : ℂ) • Z ω)).trace).re := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              rw [smul_add, mul_assoc]
          _ ≤ (∏ i : Fin M, (p (g i)).toReal) *
                (Real.exp (θ ^ 2 * v) * ((NormedSpace.exp K).trace).re) :=
              mul_le_mul_of_nonneg_left hinner hprod_nn
          _ = (∏ i : Fin M, (p (g i)).toReal) * Real.exp (θ ^ 2 * v) *
                ((NormedSpace.exp K).trace).re := by ring
      calc ∑ g : Fin M → Ω, ∑ ω : Ω, _
          ≤ ∑ g : Fin M → Ω, (∏ i : Fin M, (p (g i)).toReal) * Real.exp (θ ^ 2 * v) *
              ((NormedSpace.exp ((θ : ℂ) • ∑ i : Fin M, Z (g i))).trace).re :=
            Finset.sum_le_sum fun g _ ↦ hstep g
        _ = Real.exp (θ ^ 2 * v) * ∑ g : Fin M → Ω, (∏ i : Fin M, (p (g i)).toReal) *
              ((NormedSpace.exp ((θ : ℂ) • ∑ i : Fin M, Z (g i))).trace).re := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ ↦ by ring
        _ ≤ Real.exp (θ ^ 2 * v) * ((Fintype.card ι : ℝ) * Real.exp ((M : ℝ) * θ ^ 2 * v)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = (Fintype.card ι : ℝ) * Real.exp (((M + 1 : ℕ) : ℝ) * θ ^ 2 * v) := by
            rw [Nat.cast_add, Nat.cast_one]
            have hexp : Real.exp (θ ^ 2 * v) * Real.exp ((M : ℝ) * θ ^ 2 * v) =
                Real.exp (((M : ℝ) + 1) * θ ^ 2 * v) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [← hexp]; ring

/-- One-sided eigenvalue tail bound from `mgf_sum_le`. -/
private lemma matrix_bernstein_one_sided {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {M : ℕ} (p : PMF Ω) (pM : PMF (Fin M → Ω))
    (hpM : ∀ f : Fin M → Ω, pM f = ∏ i : Fin M, p (f i))
    (Z : Ω → Matrix ι ι ℂ) (hZ : ∀ ω, (Z ω).IsHermitian)
    {R v η : ℝ} (hRpos : 0 < R) (hvpos : 0 < v) (hη : 0 < η)
    (hR : ∀ ω i, |(hZ ω).eigenvalues i| ≤ R)
    (hmean : ∑ ω : Ω, ((p ω).toReal : ℂ) • Z ω = 0)
    (hvar : (((v : ℂ) • (1 : Matrix ι ι ℂ)) -
      ∑ ω : Ω, ((p ω).toReal : ℂ) • (Z ω * Z ω)).PosSemidef) :
    (pM.toOuterMeasure {f : Fin M → Ω |
      ∃ i : ι, (M : ℝ) * η ≤ (isHermitian_finset_sum (s := Finset.univ)
        (fun j _ ↦ hZ (f j))).eigenvalues i}).toReal ≤
      (Fintype.card ι : ℝ) * Real.exp (-(M : ℝ) * min (η ^ 2 / (4 * v)) (η / (2 * R))) := by
  classical
  let _ : CompleteSpace (Matrix ι ι ℂ) := Matrix.linftyOpCompleteSpace
  let θ : ℝ := min (η / (2 * v)) (1 / R)
  have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
  have hθR : θ * R ≤ 1 := by
    calc θ * R ≤ (1 / R) * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hRpos.le
      _ = 1 := one_div_mul_cancel hRpos.ne'
  have hmgf := mgf_sum_le p Z hZ hθ_pos.le hθR hR hmean hvar M
  let E : Set (Fin M → Ω) := {f | ∃ i : ι, (M : ℝ) * η ≤
    (isHermitian_finset_sum (s := Finset.univ) (fun j _ ↦ hZ (f j))).eigenvalues i}
  have hpM_toReal : ∀ f : Fin M → Ω, (pM f).toReal = ∏ i : Fin M, (p (f i)).toReal := fun f ↦ by
    rw [hpM f, ENNReal.toReal_prod]
  have hprob_eq : (pM.toOuterMeasure E).toReal =
      ∑ f : Fin M → Ω, if f ∈ E then (pM f).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun f _ ↦ by
        by_cases hf : f ∈ E
        · rw [Set.indicator_of_mem hf]; exact pM.apply_ne_top f
        · rw [Set.indicator_of_notMem hf]; exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : f ∈ E
    · rw [Set.indicator_of_mem hf, ite_eq_left hf]
    · rw [Set.indicator_of_notMem hf, ite_eq_right hf, ENNReal.toReal_zero]
  have hmarkov : Real.exp (θ * (M : ℝ) * η) * (pM.toOuterMeasure E).toReal ≤
      ∑ f : Fin M → Ω, (∏ i : Fin M, (p (f i)).toReal) *
        ((NormedSpace.exp ((θ : ℂ) • ∑ i : Fin M, Z (f i))).trace).re := by
    rw [hprob_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    rw [hpM_toReal f]
    set S := ∑ i : Fin M, Z (f i)
    have hS : S.IsHermitian := isHermitian_finset_sum (s := Finset.univ) (fun j _ ↦ hZ (f j))
    have htr_eq : ((NormedSpace.exp ((θ : ℂ) • S)).trace).re =
        ∑ i : ι, Real.exp (θ * hS.eigenvalues i) := by
      let U : Matrix ι ι ℂ := (hS.eigenvectorUnitary : Matrix ι ι ℂ)
      have hUL : U * Uᴴ = 1 := by
        simpa only [U, Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff).mp hS.eigenvectorUnitary.2
      have hUR : Uᴴ * U = 1 := by
        simpa only [U, Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff').mp hS.eigenvectorUnitary.2
      have hunit : IsUnit U := ⟨⟨U, Uᴴ, hUL, hUR⟩, rfl⟩
      have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUL
      have hspec : (θ : ℂ) • S =
          U * Matrix.diagonal (fun i ↦ ((θ * hS.eigenvalues i : ℝ) : ℂ)) * U⁻¹ := by
        have hSspec : S = U * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : ℂ)) * Uᴴ := by
          simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Function.comp_def] using hS.spectral_theorem
        conv_lhs => rw [hSspec]
        rw [hinv, smul_conj_diagonal]
        congr 2; ext i; simp
      rw [hspec, Matrix.exp_conj U _ hunit, Matrix.exp_diagonal, exp_pi_ofReal, hinv,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUR, Matrix.one_mul, Matrix.trace_diagonal,
        Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
    rw [htr_eq]
    by_cases hf : f ∈ E
    · rw [ite_eq_left hf]
      rcases hf with ⟨i₀, hi₀⟩
      have hle_sum : Real.exp (θ * (M : ℝ) * η) ≤ ∑ i : ι, Real.exp (θ * hS.eigenvalues i) := by
        calc Real.exp (θ * (M : ℝ) * η)
            ≤ Real.exp (θ * hS.eigenvalues i₀) :=
              Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hi₀ hθ_pos.le)
          _ ≤ ∑ i : ι, Real.exp (θ * hS.eigenvalues i) :=
              Finset.single_le_sum (f := fun i : ι ↦ Real.exp (θ * hS.eigenvalues i))
                (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left hle_sum (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    · rw [ite_eq_right hf, mul_zero]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hdiv : (pM.toOuterMeasure E).toReal ≤
      (Fintype.card ι : ℝ) * Real.exp ((M : ℝ) * θ ^ 2 * v - θ * (M : ℝ) * η) := by
    have hle := hmarkov.trans hmgf
    have hpos := Real.exp_pos (θ * (M : ℝ) * η)
    rw [Real.exp_sub, mul_div_assoc', le_div_iff₀' hpos]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hle
  refine hdiv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hexp_bound : θ ^ 2 * v - θ * η ≤ -min (η ^ 2 / (4 * v)) (η / (2 * R)) := by
    by_cases hcase : η / (2 * v) ≤ 1 / R
    · have hθ_eq : θ = η / (2 * v) := min_eq_left hcase
      rw [hθ_eq]
      have h1 : (η / (2 * v)) ^ 2 * v - η / (2 * v) * η = -(η ^ 2 / (4 * v)) := by
        field_simp [hvpos.ne']; ring
      rw [h1]
      linarith [min_le_left (η ^ 2 / (4 * v)) (η / (2 * R))]
    · push Not at hcase
      have hθ_eq : θ = 1 / R := min_eq_right hcase.le
      rw [hθ_eq]
      have hv_lt : v / R ≤ η / 2 := by
        rw [div_lt_div_iff₀ hRpos (by positivity)] at hcase
        rw [div_le_div_iff₀ hRpos (by norm_num)]
        linarith
      have h1 : (1 / R) ^ 2 * v - 1 / R * η ≤ -(η / (2 * R)) := by
        have hmul := mul_le_mul_of_nonneg_left hv_lt (show (0 : ℝ) ≤ 1 / R by positivity)
        have hrew1 : (1 / R) * (v / R) = (1 / R) ^ 2 * v := by ring
        have hrew2 : (1 / R) * (η / 2) = η / (2 * R) := by ring
        have hrew3 : 1 / R * η = 2 * (η / (2 * R)) := by ring
        linarith
      linarith [min_le_right (η ^ 2 / (4 * v)) (η / (2 * R))]
  have hmul := mul_le_mul_of_nonneg_left hexp_bound hM_nn
  linarith

/-- **Ahlswede–Winter Matrix Bernstein inequality** (`PMF` form):
For `M > 0` independent draws from `p : PMF Ω` and mean-zero Hermitian matrices
`Z : Ω → Matrix ι ι ℂ` with Euclidean operator norm `≤ R` and second moment `𝔼[Z^2] ⪯ v I`,
$$\Pr\left[\left\|\frac{1}{M}\sum_{i=1}^M Z_i\right\|_{\mathrm{op}} \ge \eta\right] \le
2 |\iota| \exp\!\left(-M \min\!\left(\frac{\eta^2}{4v}, \frac{\eta}{2R}\right)\right).$$ -/
theorem matrix_bernstein_pmf {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {M : ℕ} (hM : 0 < M) (p : PMF Ω) (pM : PMF (Fin M → Ω))
    (hpM : ∀ f : Fin M → Ω, pM f = ∏ i : Fin M, p (f i))
    (Z : Ω → Matrix ι ι ℂ) (hZ : ∀ ω, (Z ω).IsHermitian)
    {R v η : ℝ} (hRpos : 0 < R) (hvpos : 0 < v) (hη : 0 < η)
    (hR : ∀ ω (x : EuclideanSpace ℂ ι), ‖(Z ω).toEuclideanLin x‖ ≤ R * ‖x‖)
    (hmean : ∑ ω : Ω, ((p ω).toReal : ℂ) • Z ω = 0)
    (hvar : (((v : ℂ) • (1 : Matrix ι ι ℂ)) -
      ∑ ω : Ω, ((p ω).toReal : ℂ) • (Z ω * Z ω)).PosSemidef) :
    (pM.toOuterMeasure {f : Fin M → Ω |
      ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧
        η ≤ ‖(((M : ℂ)⁻¹ • ∑ i : Fin M, Z (f i))).toEuclideanLin x‖}).toReal ≤
      2 * (Fintype.card ι : ℝ) *
        Real.exp (-(M : ℝ) * min (η ^ 2 / (4 * v)) (η / (2 * R))) := by
  classical
  have hReig : ∀ ω i, |(hZ ω).eigenvalues i| ≤ R := fun ω i ↦
    hermitian_eigenvalues_le_of_opNorm (hZ ω) (hR ω) i
  have hnegZ : ∀ ω, (-Z ω).IsHermitian := fun ω ↦ (hZ ω).neg
  have hnegR : ∀ ω i, |(hnegZ ω).eigenvalues i| ≤ R := fun ω i ↦
    hermitian_eigenvalues_le_of_opNorm (hnegZ ω) (fun x ↦ by
      rw [toEuclideanLin_neg', LinearMap.neg_apply, norm_neg]; exact hR ω x) i
  have hneg_mean : ∑ ω : Ω, ((p ω).toReal : ℂ) • (-Z ω) = 0 := by
    simp only [smul_neg, Finset.sum_neg_distrib, hmean, neg_zero]
  have hneg_var : (((v : ℂ) • (1 : Matrix ι ι ℂ)) -
      ∑ ω : Ω, ((p ω).toReal : ℂ) • ((-Z ω) * (-Z ω))).PosSemidef := by
    simpa [neg_mul_neg] using hvar
  let E_pos : Set (Fin M → Ω) := {f | ∃ i : ι, (M : ℝ) * η ≤
    (isHermitian_finset_sum (s := Finset.univ) (fun j _ ↦ hZ (f j))).eigenvalues i}
  let E_neg : Set (Fin M → Ω) := {f | ∃ i : ι, (M : ℝ) * η ≤
    (isHermitian_finset_sum (s := Finset.univ) (fun j _ ↦ hnegZ (f j))).eigenvalues i}
  have hsub : {f : Fin M → Ω | ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧
      η ≤ ‖(((M : ℂ)⁻¹ • ∑ i : Fin M, Z (f i))).toEuclideanLin x‖} ⊆ E_pos ∪ E_neg := by
    intro f ⟨x, hx1, hge⟩
    set S := ∑ i : Fin M, Z (f i)
    have hS : S.IsHermitian := isHermitian_finset_sum (s := Finset.univ) (fun j _ ↦ hZ (f j))
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hS_ge : (M : ℝ) * η ≤ ‖S.toEuclideanLin x‖ := by
      have h1 : ‖(((M : ℂ)⁻¹ • S)).toEuclideanLin x‖ = (M : ℝ)⁻¹ * ‖S.toEuclideanLin x‖ := by
        rw [map_smul, LinearMap.smul_apply, norm_smul, norm_inv, Complex.norm_natCast]
      rw [h1] at hge
      have hmul := mul_le_mul_of_nonneg_left hge hMpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at hmul
    obtain ⟨i, hi⟩ := exists_eigenvalue_ge_of_opNorm_ge hS (by positivity) hx1 hS_ge
    rcases le_or_gt 0 (hS.eigenvalues i) with hnn | hneg
    · left
      rw [abs_of_nonneg hnn] at hi
      exact ⟨i, hi⟩
    · right
      rw [abs_of_neg hneg] at hi
      -- `-hS.eigenvalues i` is an eigenvalue of `-S = ∑ j, (-Z (f j))`.
      set Sn := ∑ j : Fin M, (-Z (f j))
      have hSn_eq : Sn = -S := by simp [Sn, S]
      have hSn : Sn.IsHermitian :=
        isHermitian_finset_sum (s := Finset.univ) (fun j _ ↦ hnegZ (f j))
      -- Rayleigh quotient of `Sn` at `v := hS.eigenvectorBasis i` is `-hS.eigenvalues i ≥ M * η`.
      let v := hS.eigenvectorBasis i
      have hv1 : ‖v‖ = 1 := hS.eigenvectorBasis.orthonormal.1 i
      have hRay : (M : ℝ) * η ≤ (inner ℂ v (Sn.toEuclideanLin v)).re := by
        rw [hSn_eq, toEuclideanLin_neg', LinearMap.neg_apply, inner_neg_right,
          hS.toEuclideanLin_eigenvectorBasis i, inner_smul_right, inner_self_eq_norm_sq_to_K,
          hS.eigenvectorBasis.orthonormal.1 i]
        simpa using hi
      -- Express `Re ⟪v, Sn v⟫ = ∑ j, hSn.eigenvalues j * ‖repr v j‖^2` and extract a max index.
      have hsum_ray : (inner ℂ v (Sn.toEuclideanLin v)).re =
          ∑ j : ι, hSn.eigenvalues j * ‖hSn.eigenvectorBasis.repr v j‖ ^ 2 := by
        have hv_repr : v = ∑ j : ι, hSn.eigenvectorBasis.repr v j • hSn.eigenvectorBasis j :=
          (hSn.eigenvectorBasis.sum_repr v).symm
        have hSnv : Sn.toEuclideanLin v = ∑ j : ι,
            (hSn.eigenvectorBasis.repr v j * (hSn.eigenvalues j : ℂ)) • hSn.eigenvectorBasis j := by
          conv_lhs => rw [hv_repr]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, hSn.toEuclideanLin_eigenvectorBasis j, smul_smul]
          rfl
        have hinner_eq : inner ℂ v (Sn.toEuclideanLin v) =
            inner ℂ (∑ j : ι, hSn.eigenvectorBasis.repr v j • hSn.eigenvectorBasis j)
              (∑ j : ι, (hSn.eigenvectorBasis.repr v j * (hSn.eigenvalues j : ℂ)) •
                hSn.eigenvectorBasis j) := by
          rw [← hv_repr, ← hSnv]
        rw [hinner_eq, sum_inner, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single j]
        · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
            hSn.eigenvectorBasis.orthonormal.1 j]
          simp only [RCLike.ofReal_one, one_pow, mul_one]
          have h1 : (starRingEnd ℂ) (hSn.eigenvectorBasis.repr v j) *
              (hSn.eigenvectorBasis.repr v j * (hSn.eigenvalues j : ℂ)) =
              ((hSn.eigenvalues j * ‖hSn.eigenvectorBasis.repr v j‖ ^ 2 : ℝ) : ℂ) := by
            rw [← mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
          rw [h1, Complex.ofReal_re]
        · intro l _ hlj
          rw [inner_smul_left, inner_smul_right,
            hSn.eigenvectorBasis.orthonormal.2 (Ne.symm hlj), mul_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hsum1 : ∑ j : ι, ‖hSn.eigenvectorBasis.repr v j‖ ^ 2 = 1 := by
        have h1 := hSn.eigenvectorBasis.repr.norm_map v
        rw [hv1, EuclideanSpace.norm_eq] at h1
        have hsq1 := congrArg (· ^ 2) h1
        simpa [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)] using hsq1
      by_contra hno
      change ¬ ∃ j : ι, (M : ℝ) * η ≤ hSn.eigenvalues j at hno
      push Not at hno
      have hlt :
          ∑ j : ι, hSn.eigenvalues j * ‖hSn.eigenvectorBasis.repr v j‖ ^ 2 < (M : ℝ) * η := by
        have hpos_j : ∃ j₀ : ι, 0 < ‖hSn.eigenvectorBasis.repr v j₀‖ ^ 2 := by
          by_contra h0
          push Not at h0
          have hz : ∑ j : ι, ‖hSn.eigenvectorBasis.repr v j‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun j _ ↦ le_antisymm (h0 j) (sq_nonneg _)
          linarith
        rcases hpos_j with ⟨j₀, hj₀⟩
        calc ∑ j : ι, hSn.eigenvalues j * ‖hSn.eigenvectorBasis.repr v j‖ ^ 2
            < ∑ j : ι, ((M : ℝ) * η) * ‖hSn.eigenvectorBasis.repr v j‖ ^ 2 :=
              Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hno j).le (sq_nonneg _))
                ⟨j₀, Finset.mem_univ _, mul_lt_mul_of_pos_right (hno j₀) hj₀⟩
          _ = (M : ℝ) * η := by rw [← Finset.mul_sum, hsum1, mul_one]
      linarith
  have h1 := matrix_bernstein_one_sided p pM hpM Z hZ hRpos hvpos hη hReig hmean hvar
  have h2 := matrix_bernstein_one_sided p pM hpM (fun ω ↦ -Z ω) hnegZ hRpos hvpos hη
    hnegR hneg_mean hneg_var
  have hfin1 : pM.toOuterMeasure E_pos ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pM E_pos)
  have hfin2 : pM.toOuterMeasure E_neg ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pM E_neg)
  have hunion : (pM.toOuterMeasure {f : Fin M → Ω | ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧
        η ≤ ‖(((M : ℂ)⁻¹ • ∑ i : Fin M, Z (f i))).toEuclideanLin x‖}).toReal ≤
      (pM.toOuterMeasure E_pos).toReal + (pM.toOuterMeasure E_neg).toReal := by
    rw [← ENNReal.toReal_add hfin1 hfin2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
      ((pM.toOuterMeasure.mono hsub).trans
        (MeasureTheory.measure_union_le (μ := pM.toOuterMeasure) E_pos E_neg))
  linarith

end

end Papers.arxiv_2308_07014
