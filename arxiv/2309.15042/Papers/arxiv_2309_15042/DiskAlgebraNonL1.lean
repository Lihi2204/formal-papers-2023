module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Pandis, "Some results of topological
   genericity", arXiv:2309.15042v2, https://arxiv.org/abs/2309.15042v2, DOI:
   https://doi.org/10.1007/s00025-024-02200-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskAlgebra
public import PaperLib.Analysis.Complex.DiskSpace.SubOneDensity

import PaperLib.Topology.Baire.SiskakiUnbounded
import Mathlib.Analysis.PSeries

/-!
# Generic Non-$\ell^1$ Taylor Series in the Disc Algebra $A(\mathbb{D})$

This module formalizes the topological genericity results for Taylor series of functions and
higher derivatives in the complex disc algebra `Complex.DiskAlgebra` ($A(\mathbb{D})$) from
C. Pandis, *Some results of topological genericity* (`main.tex`,
`arXiv:2309.15042v2`). All results are proved unconditionally under standard Lean axioms:

1. **Taylor coefficient functionals and derivative convergence on $A(\mathbb{D})$**:
   - `diskAlgebraToHardy` embeds `Complex.DiskAlgebra` contractively into
     `Complex.DiskHardyFSpace 1`.
   - `diskAlgebraTaylorCoeffCLM k : DiskAlgebra →L[ℂ] ℂ` extracts the $k$-th Taylor coefficient
     $(k!)^{-1} f^{(k)}(0)$, agrees with polynomial coefficients on
     `Complex.polynomialToDiskAlgebra`, satisfies the higher-derivative factorial shift
     `diskAlgebraTaylorCoeff_iteratedDeriv`, and preserves convergence via Weierstrass locally
     uniform convergence (`tendstoLocallyUniformlyOn_iteratedDeriv_of_tendsto_diskAlgebra`,
     `tendsto_iteratedDeriv_taylorCoeff_of_tendsto_diskAlgebra`).
2. **Explicit Rudin–Shapiro witness in $A(\mathbb{D}) \setminus \ell^1$**:
   - The coupled Rudin–Shapiro polynomials `rudinShapiroPolyP` and `rudinShapiroPolyQ` satisfy
     degree support vanishing (`m ≥ 2 ^ k`), unit-modulus coefficients (`m < 2 ^ k`), and the
     parallelogram bound `‖P_k(z)‖ ^ 2 + ‖Q_k(z)‖ ^ 2 ≤ 2 ^ (k + 1)` on `‖z‖ ≤ 1`.
   - Summing shifted weighted blocks yields the norm-convergent disc-algebra element
     `rudinShapiroWitness` whose Taylor coefficients are explicitly computed on dyadic blocks and
     proved not to lie in $\ell^1(\mathbb{N})$.
3. **Topological genericity of $\mathcal{E}$ and $\mathcal{R}_n$**:
   - `diskAlgebraNonL1Set` ($\{f \in A(\mathbb{D}) : \beta(f) \notin \ell^1\}$) is $G_\delta$ and
     dense in $A(\mathbb{D})$ (`isGδ_and_dense_diskAlgebraNonL1Set`).
   - `diskAlgebraDerivNonL1Set n` ($\{f \in A(\mathbb{D}) : \beta(f^{(n)}) \notin \ell^1\}$) is
     $G_\delta$ and dense in $A(\mathbb{D})$ for all $n \in \mathbb{N}$
     (`isGδ_and_dense_diskAlgebraDerivNonL1Set`, strictly generalizing $n > 1$), and by Baire's
     category theorem their countable intersection $\bigcap_{n \in \mathbb{N}} \mathcal{R}_n$ is
     dense and nonempty in $A(\mathbb{D})$ (`dense_iInter_diskAlgebraDerivNonL1Set`,
     `nonempty_iInter_diskAlgebraDerivNonL1Set`).

## Main declarations

* `diskAlgebraToHardy`, `diskAlgebraTaylorCoeffCLM`, `diskAlgebraTaylorCoeffCLM_def`,
  `diskAlgebraTaylorCoeffCLM_polynomialToDiskAlgebra`, `hasSum_diskAlgebraTaylorCoeffCLM_mul_pow`,
  `diskAlgebraTaylorCoeff_iteratedDeriv`, `diskAlgebraTaylorCoeff_iteratedDeriv_eq_prod`,
  `tendstoLocallyUniformlyOn_iteratedDeriv_of_tendsto_diskAlgebra`,
  `tendsto_iteratedDeriv_taylorCoeff_of_tendsto_diskAlgebra`.
* `rudinShapiroPolyPair`, `rudinShapiroPolyP`, `rudinShapiroPolyQ`,
  `rudinShapiroPolyP_coeff_eq_zero_of_le`, `rudinShapiroPolyQ_coeff_eq_zero_of_le`,
  `norm_rudinShapiroPolyP_coeff_of_lt`, `norm_rudinShapiroPolyQ_coeff_of_lt`,
  `rudinShapiroPoly_sq_norm_add_le`, `norm_rudinShapiroPolyP_eval_le`.
* `rudinShapiroTerm`, `summable_rudinShapiroTerm`, `rudinShapiroWitness`,
  `diskAlgebraTaylorCoeffCLM_rudinShapiroWitness`,
  `not_summable_norm_diskAlgebraTaylorCoeffCLM_rudinShapiroWitness`.
* `diskAlgebraNonL1Set`, `rudinShapiroWitness_mem_diskAlgebraNonL1Set`,
  `isGδ_diskAlgebraNonL1Set`, `dense_diskAlgebraNonL1Set`, `isGδ_and_dense_diskAlgebraNonL1Set`.
* `diskAlgebraDerivNonL1Set`, `diskAlgebraDerivNonL1Set_zero`,
  `diskAlgebraNonL1Set_subset_diskAlgebraDerivNonL1Set`, `isGδ_diskAlgebraDerivNonL1Set`,
  `dense_diskAlgebraDerivNonL1Set`, `isGδ_and_dense_diskAlgebraDerivNonL1Set`,
  `isGδ_iInter_diskAlgebraDerivNonL1Set`, `dense_iInter_diskAlgebraDerivNonL1Set`,
  `nonempty_iInter_diskAlgebraDerivNonL1Set`.

## Source correspondence

* `main.tex` (`arXiv:2309.15042v2`):
  - Lines 402–403: disc algebra carrier `Complex.DiskAlgebra`, convergence in $A(\mathbb{D})$
    implying locally uniform convergence on $\mathbb{D}$
    (`tendstoLocallyUniformlyOn_iteratedDeriv_of_tendsto_diskAlgebra`).
  - Lines 588–613: `diskAlgebraNonL1Set`, `isGδ_and_dense_diskAlgebraNonL1Set` (with explicit
    unconditional non-$\ell^1$ witness `rudinShapiroWitness`).
  - Lines 615–636: `diskAlgebraDerivNonL1Set`, `isGδ_and_dense_diskAlgebraDerivNonL1Set` (proved
    for all $n \in \mathbb{N}$, strictly generalizing the paper's $n > 1$ restriction with zero
    unused hypotheses; $n = 0$ recovers `diskAlgebraNonL1Set` via `diskAlgebraDerivNonL1Set_zero`),
    `dense_iInter_diskAlgebraDerivNonL1Set`, `nonempty_iInter_diskAlgebraDerivNonL1Set`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_15042

open Complex Filter Metric Set TopologicalSpace Topology

section TaylorCoefficients

/-- Canonical contractive continuous $\mathbb{C}$-linear embedding $A(\mathbb{D}) \hookrightarrow
H^1(\mathbb{D})$ via $H^\infty_b(B(0, 1))$. -/
noncomputable def diskAlgebraToHardy : DiskAlgebra →L[ℂ] DiskHardyFSpace 1 :=
  (@DiskHardyFSpace.ofHInfty 1 ⟨zero_lt_one⟩).comp
    (diskAlgebraToHInfty.toLinearMap.mkContinuous 1 fun f ↦ by
      rw [one_mul]
      exact (norm_diskAlgebraToHInfty f).le)

/-- Explicit formula for `diskAlgebraToHardy`. -/
lemma diskAlgebraToHardy_def (f : DiskAlgebra) :
    diskAlgebraToHardy f =
      @DiskHardyFSpace.ofHInfty 1 ⟨zero_lt_one⟩ (diskAlgebraToHInfty f) := by rfl

@[simp, grind =]
lemma diskAlgebraToHardy_apply_of_mem (f : DiskAlgebra) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskAlgebraToHardy f z = f.1 ⟨z, ball_subset_closedBall hz⟩ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [diskAlgebraToHardy_def, DiskHardyFSpace.ofHInfty_apply_of_mem 1 (diskAlgebraToHInfty f) hz,
    coe_diskAlgebraToHInfty_apply]

@[simp, grind =]
lemma diskAlgebraToHardy_apply_of_notMem (f : DiskAlgebra) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    diskAlgebraToHardy f z = 0 :=
  (diskAlgebraToHardy f).eq_zero_of_notMem hz

/-- `diskAlgebraToHardy` is contractive: $\|f\|_{H^1} \le \|f\|_{A(\mathbb{D})}$. -/
theorem norm_diskAlgebraToHardy_le (f : DiskAlgebra) :
    ‖diskAlgebraToHardy f‖ ≤ ‖f‖ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [diskAlgebraToHardy_def]
  exact (DiskHardyFSpace.norm_ofHInfty_le 1 (diskAlgebraToHInfty f)).trans_eq
    (norm_diskAlgebraToHInfty f)

private lemma diskZeroExtend_eqOn_diskAlgebraToHardy (f : DiskAlgebra) :
    EqOn (diskZeroExtend f.1) (diskAlgebraToHardy f) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [diskZeroExtend_of_mem f.1 (ball_subset_closedBall hz), diskAlgebraToHardy_apply_of_mem f hz]

private lemma diskZeroExtend_eventuallyEq_diskAlgebraToHardy (f : DiskAlgebra) :
    diskZeroExtend f.1 =ᶠ[𝓝 (0 : ℂ)] (diskAlgebraToHardy f : ℂ → ℂ) :=
  eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    (diskZeroExtend_eqOn_diskAlgebraToHardy f)

/-- Continuous $\mathbb{C}$-linear functional evaluating the $k$-th Taylor coefficient
$(k!)^{-1} f^{(k)}(0)$ of $f \in A(\mathbb{D})$. -/
noncomputable def diskAlgebraTaylorCoeffCLM (k : ℕ) : DiskAlgebra →L[ℂ] ℂ :=
  (@DiskHardyFSpace.taylorCoeffCLM 1 ⟨zero_lt_one⟩ k).comp diskAlgebraToHardy

/-- Explicit formula for `diskAlgebraTaylorCoeffCLM` as
$(k!)^{-1} (\mathrm{diskZeroExtend}\, f.1)^{(k)}(0)$. -/
lemma diskAlgebraTaylorCoeffCLM_def (k : ℕ) (f : DiskAlgebra) :
    diskAlgebraTaylorCoeffCLM k f =
      ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (diskZeroExtend f.1) 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change DiskHardyFSpace.taylorCoeffCLM 1 k (diskAlgebraToHardy f) = _
  rw [DiskHardyFSpace.taylorCoeffCLM_eq_iteratedDeriv,
    (diskZeroExtend_eventuallyEq_diskAlgebraToHardy f).iteratedDeriv_eq k]

@[simp, grind =]
theorem diskAlgebraTaylorCoeffCLM_polynomialToDiskAlgebra (k : ℕ) (p : Polynomial ℂ) :
    diskAlgebraTaylorCoeffCLM k (polynomialToDiskAlgebra p) = p.coeff k := by
  rw [diskAlgebraTaylorCoeffCLM_def]
  have hev : diskZeroExtend (polynomialToDiskAlgebra p).1 =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ ∑ m ∈ p.support, p.coeff m * z ^ m := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    rw [diskZeroExtend_of_mem _ (ball_subset_closedBall hz), coe_polynomialToDiskAlgebra_apply,
      Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_fun_sum (fun m _ ↦ by fun_prop)]
  have hsum : ∑ m ∈ p.support, iteratedDeriv k (fun z : ℂ ↦ p.coeff m * z ^ m) 0 =
      p.coeff k * (k.factorial : ℂ) := by
    have hterm : ∀ m ∈ p.support, iteratedDeriv k (fun z : ℂ ↦ p.coeff m * z ^ m) 0 =
        if m = k then p.coeff k * (k.factorial : ℂ) else 0 := fun m _ ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      by_cases hmk : m = k
      · subst hmk; simp
      · simp [hmk, Ne.symm hmk]
    rw [Finset.sum_congr rfl hterm]
    by_cases hk : k ∈ p.support
    · simp [hk]
    · have h0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [h0]
  rw [hsum]
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk0]

/-- Power-series representation on $B(0, 1)$ for any $f \in A(\mathbb{D})$. -/
theorem hasSum_diskAlgebraTaylorCoeffCLM_mul_pow (f : DiskAlgebra) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ diskAlgebraTaylorCoeffCLM k f * z ^ k)
      (f.1 ⟨z, ball_subset_closedBall hz⟩) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h := DiskHardyFSpace.hasSum_taylorCoeffCLM_mul_pow (diskAlgebraToHardy f) hz
  rw [diskAlgebraToHardy_apply_of_mem f hz] at h
  exact h

private lemma iteratedDeriv_diskZeroExtend_eventuallyEq_diskAlgebraToHardy
    (f : DiskAlgebra) (n : ℕ) :
    iteratedDeriv n (diskZeroExtend f.1) =ᶠ[𝓝 (0 : ℂ)]
      iteratedDeriv n (diskAlgebraToHardy f) :=
  eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    ((diskZeroExtend_eqOn_diskAlgebraToHardy f).iteratedDeriv_of_isOpen isOpen_ball n)

/-- Shift identity for the Taylor coefficients of the $n$-th derivative of $f \in A(\mathbb{D})$:
$(k!)^{-1} (f^{(n)})^{(k)}(0) = ((k + n) \text{ descFactorial } n) \cdot \beta_{k+n}(f)$. -/
theorem diskAlgebraTaylorCoeff_iteratedDeriv (f : DiskAlgebra) (k n : ℕ) :
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (diskZeroExtend f.1)) 0 =
      (((k + n).descFactorial n : ℕ) : ℂ) * diskAlgebraTaylorCoeffCLM (k + n) f := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [(iteratedDeriv_diskZeroExtend_eventuallyEq_diskAlgebraToHardy f n).iteratedDeriv_eq k]
  exact DiskHardyFSpace.iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM
    (diskAlgebraToHardy f) k n

/-- Product form of the Taylor-coefficient shift for $f^{(n)}$:
$(k!)^{-1} (f^{(n)})^{(k)}(0) = \bigl(\prod_{j=0}^{n-1} (k + 1 + j)\bigr) \beta_{k+n}(f)$. -/
theorem diskAlgebraTaylorCoeff_iteratedDeriv_eq_prod (f : DiskAlgebra) (k n : ℕ) :
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (diskZeroExtend f.1)) 0 =
      (∏ j ∈ Finset.range n, ((k + 1 + j : ℕ) : ℂ)) * diskAlgebraTaylorCoeffCLM (k + n) f := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [(iteratedDeriv_diskZeroExtend_eventuallyEq_diskAlgebraToHardy f n).iteratedDeriv_eq k]
  exact DiskHardyFSpace.iteratedDeriv_iteratedDeriv_eq_prod_taylorCoeffCLM
    (diskAlgebraToHardy f) k n

/-- **Weierstrass locally uniform convergence of derivatives in $A(\mathbb{D})$**: convergence
$F_i \to f$ in $A(\mathbb{D})$ implies locally uniform convergence $F_i^{(n)} \to f^{(n)}$ on
$B(0, 1)$ for every $n \in \mathbb{N}$. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv_of_tendsto_diskAlgebra
    {ι : Type*} {l : Filter ι} {F : ι → DiskAlgebra} {f : DiskAlgebra}
    (hF : Tendsto F l (𝓝 f)) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i z ↦ iteratedDeriv n (diskZeroExtend (F i).1) z)
      (iteratedDeriv n (diskZeroExtend f.1)) l (ball (0 : ℂ) 1) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hF' : Tendsto (fun i ↦ diskAlgebraToHardy (F i)) l (𝓝 (diskAlgebraToHardy f)) :=
    (diskAlgebraToHardy.continuous.tendsto f).comp hF
  have htend := DiskHardyFSpace.tendsto_iteratedDeriv_of_tendsto hF' n
  refine (htend.congr fun i z hz ↦ ?_).congr_right fun z hz ↦ ?_
  · exact ((diskZeroExtend_eqOn_diskAlgebraToHardy (F i)).iteratedDeriv_of_isOpen
      isOpen_ball n hz).symm
  · exact ((diskZeroExtend_eqOn_diskAlgebraToHardy f).iteratedDeriv_of_isOpen
      isOpen_ball n hz).symm

/-- Convergence $F_i \to f$ in $A(\mathbb{D})$ implies $\beta_k(F_i^{(n)}) \to \beta_k(f^{(n)})$
for all $k, n \in \mathbb{N}$. -/
theorem tendsto_iteratedDeriv_taylorCoeff_of_tendsto_diskAlgebra
    {ι : Type*} {l : Filter ι} {F : ι → DiskAlgebra} {f : DiskAlgebra}
    (hF : Tendsto F l (𝓝 f)) (k n : ℕ) :
    Tendsto (fun i ↦ ((k.factorial : ℂ)⁻¹) *
        iteratedDeriv k (iteratedDeriv n (diskZeroExtend (F i).1)) 0) l
      (𝓝 (((k.factorial : ℂ)⁻¹) *
        iteratedDeriv k (iteratedDeriv n (diskZeroExtend f.1)) 0)) := by
  simp_rw [diskAlgebraTaylorCoeff_iteratedDeriv]
  exact tendsto_const_nhds.mul
    (((diskAlgebraTaylorCoeffCLM (k + n)).continuous.tendsto f).comp hF)

end TaylorCoefficients

section RudinShapiroWitness

/-- Coupled pair of Rudin–Shapiro polynomials `(P_k, Q_k)` over $\mathbb{C}$, defined by
`P_0 = Q_0 = 1`, `P_{k+1} = P_k + X ^ (2 ^ k) * Q_k`, and
`Q_{k+1} = P_k - X ^ (2 ^ k) * Q_k`. -/
noncomputable def rudinShapiroPolyPair : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (1, 1)
  | k + 1 =>
    let pq := rudinShapiroPolyPair k
    (pq.1 + Polynomial.X ^ (2 ^ k) * pq.2, pq.1 - Polynomial.X ^ (2 ^ k) * pq.2)

/-- Base case `rudinShapiroPolyPair 0 = (1, 1)`. -/
@[simp, grind =]
lemma rudinShapiroPolyPair_zero : rudinShapiroPolyPair 0 = (1, 1) := by rfl

/-- Recurrence for `rudinShapiroPolyPair (k + 1)`. -/
lemma rudinShapiroPolyPair_succ (k : ℕ) :
    rudinShapiroPolyPair (k + 1) =
      let pq := rudinShapiroPolyPair k
      (pq.1 + Polynomial.X ^ (2 ^ k) * pq.2, pq.1 - Polynomial.X ^ (2 ^ k) * pq.2) := by rfl

/-- The $k$-th Rudin–Shapiro polynomial $P_k \in \mathbb{C}[X]$. -/
noncomputable def rudinShapiroPolyP (k : ℕ) : Polynomial ℂ :=
  (rudinShapiroPolyPair k).1

/-- Explicit first-projection formula for `rudinShapiroPolyP`. -/
lemma rudinShapiroPolyP_def (k : ℕ) : rudinShapiroPolyP k = (rudinShapiroPolyPair k).1 := by rfl

/-- The $k$-th companion Rudin–Shapiro polynomial $Q_k \in \mathbb{C}[X]$. -/
noncomputable def rudinShapiroPolyQ (k : ℕ) : Polynomial ℂ :=
  (rudinShapiroPolyPair k).2

/-- Explicit second-projection formula for `rudinShapiroPolyQ`. -/
lemma rudinShapiroPolyQ_def (k : ℕ) : rudinShapiroPolyQ k = (rudinShapiroPolyPair k).2 := by rfl

/-- Base case `rudinShapiroPolyP 0 = 1`. -/
@[simp, grind =]
lemma rudinShapiroPolyP_zero : rudinShapiroPolyP 0 = 1 := by rfl

/-- Base case `rudinShapiroPolyQ 0 = 1`. -/
@[simp, grind =]
lemma rudinShapiroPolyQ_zero : rudinShapiroPolyQ 0 = 1 := by rfl

/-- Recurrence `P_{k+1} = P_k + X ^ (2 ^ k) * Q_k`. -/
lemma rudinShapiroPolyP_succ (k : ℕ) :
    rudinShapiroPolyP (k + 1) =
      rudinShapiroPolyP k + Polynomial.X ^ (2 ^ k) * rudinShapiroPolyQ k := by rfl

/-- Recurrence `Q_{k+1} = P_k - X ^ (2 ^ k) * Q_k`. -/
lemma rudinShapiroPolyQ_succ (k : ℕ) :
    rudinShapiroPolyQ (k + 1) =
      rudinShapiroPolyP k - Polynomial.X ^ (2 ^ k) * rudinShapiroPolyQ k := by rfl

private lemma rudinShapiroPoly_coeff_eq_zero_of_le (k : ℕ) :
    ∀ m : ℕ, 2 ^ k ≤ m →
      (rudinShapiroPolyP k).coeff m = 0 ∧ (rudinShapiroPolyQ k).coeff m = 0 := by
  induction k with
  | zero =>
    intro m hm
    rw [pow_zero] at hm
    have hm0 : m ≠ 0 := by omega
    simp [Polynomial.coeff_one, hm0]
  | succ k ih =>
    intro m hm
    have hk_le : 2 ^ k ≤ m := (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)).trans hm
    have hk_sub : 2 ^ k ≤ m - 2 ^ k := by rw [pow_succ'] at hm; omega
    have hP := (ih m hk_le).1
    have hQ := (ih (m - 2 ^ k) hk_sub).2
    rw [rudinShapiroPolyP_succ, rudinShapiroPolyQ_succ, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_left hk_le, hP, hQ]
    simp

/-- Vanishing of coefficients of `rudinShapiroPolyP k` at degree $m \ge 2^k$. -/
theorem rudinShapiroPolyP_coeff_eq_zero_of_le (k m : ℕ) (hm : 2 ^ k ≤ m) :
    (rudinShapiroPolyP k).coeff m = 0 :=
  (rudinShapiroPoly_coeff_eq_zero_of_le k m hm).1

/-- Vanishing of coefficients of `rudinShapiroPolyQ k` at degree $m \ge 2^k$. -/
theorem rudinShapiroPolyQ_coeff_eq_zero_of_le (k m : ℕ) (hm : 2 ^ k ≤ m) :
    (rudinShapiroPolyQ k).coeff m = 0 :=
  (rudinShapiroPoly_coeff_eq_zero_of_le k m hm).2

private lemma norm_rudinShapiroPoly_coeff_of_lt (k : ℕ) :
    ∀ m : ℕ, m < 2 ^ k →
      ‖(rudinShapiroPolyP k).coeff m‖ = 1 ∧ ‖(rudinShapiroPolyQ k).coeff m‖ = 1 := by
  induction k with
  | zero =>
    intro m hm
    rw [pow_zero] at hm
    obtain rfl : m = 0 := by omega
    simp
  | succ k ih =>
    intro m hm
    rw [rudinShapiroPolyP_succ, rudinShapiroPolyQ_succ, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
    by_cases hmk : m < 2 ^ k
    · have hnot : ¬ 2 ^ k ≤ m := not_le.mpr hmk
      rw [ite_eq_right hnot, add_zero, sub_zero]
      exact ⟨(ih m hmk).1, (ih m hmk).1⟩
    · have hk_le : 2 ^ k ≤ m := not_lt.mp hmk
      have hsub : m - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hm; omega
      rw [ite_eq_left hk_le, rudinShapiroPolyP_coeff_eq_zero_of_le k m hk_le, zero_add, zero_sub,
        norm_neg]
      exact ⟨(ih (m - 2 ^ k) hsub).2, (ih (m - 2 ^ k) hsub).2⟩

/-- Every coefficient of `rudinShapiroPolyP k` of degree $m < 2^k$ has modulus $1$. -/
theorem norm_rudinShapiroPolyP_coeff_of_lt (k m : ℕ) (hm : m < 2 ^ k) :
    ‖(rudinShapiroPolyP k).coeff m‖ = 1 :=
  (norm_rudinShapiroPoly_coeff_of_lt k m hm).1

/-- Every coefficient of `rudinShapiroPolyQ k` of degree $m < 2^k$ has modulus $1$. -/
theorem norm_rudinShapiroPolyQ_coeff_of_lt (k m : ℕ) (hm : m < 2 ^ k) :
    ‖(rudinShapiroPolyQ k).coeff m‖ = 1 :=
  (norm_rudinShapiroPoly_coeff_of_lt k m hm).2

private lemma complex_parallelogram_law (u v : ℂ) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- **Rudin–Shapiro parallelogram bound**: for every $z \in \mathbb{C}$ with $\|z\| \le 1$ and
$k \in \mathbb{N}$, $\|P_k(z)\|^2 + \|Q_k(z)\|^2 \le 2^{k+1}$. -/
theorem rudinShapiroPoly_sq_norm_add_le (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(rudinShapiroPolyP k).eval z‖ ^ 2 + ‖(rudinShapiroPolyQ k).eval z‖ ^ 2 ≤
      (2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [rudinShapiroPolyP_zero, rudinShapiroPolyQ_zero, Polynomial.eval_one, norm_one,
      one_pow, zero_add, pow_one]
    norm_num
  | succ k ih =>
    rw [rudinShapiroPolyP_succ, rudinShapiroPolyQ_succ, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      complex_parallelogram_law]
    have hpow : ‖z ^ 2 ^ k * (rudinShapiroPolyQ k).eval z‖ ^ 2 ≤
        ‖(rudinShapiroPolyQ k).eval z‖ ^ 2 := by
      rw [norm_mul, mul_pow, norm_pow]
      have hzpow : (‖z‖ ^ 2 ^ k) ^ 2 ≤ 1 :=
        pow_le_one₀ (pow_nonneg (norm_nonneg z) _)
          (pow_le_one₀ (norm_nonneg z) hz)
      exact mul_le_of_le_one_left (sq_nonneg _) hzpow
    calc 2 * (‖(rudinShapiroPolyP k).eval z‖ ^ 2 +
          ‖z ^ 2 ^ k * (rudinShapiroPolyQ k).eval z‖ ^ 2)
        ≤ 2 * (‖(rudinShapiroPolyP k).eval z‖ ^ 2 + ‖(rudinShapiroPolyQ k).eval z‖ ^ 2) := by
          linarith
      _ ≤ 2 * (2 : ℝ) ^ (k + 1) := by linarith
      _ = (2 : ℝ) ^ (k + 2) := by rw [pow_succ' _ (k + 1)]

/-- Uniform disc bound on `rudinShapiroPolyP`: for $\|z\| \le 1$, $\|P_k(z)\| \le 2^{(k + 1)/2}$. -/
theorem norm_rudinShapiroPolyP_eval_le (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(rudinShapiroPolyP k).eval z‖ ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
  have hsq : ‖(rudinShapiroPolyP k).eval z‖ ^ 2 ≤ (2 : ℝ) ^ (k + 1) :=
    (le_add_of_nonneg_right (sq_nonneg ‖(rudinShapiroPolyQ k).eval z‖)).trans
      (rudinShapiroPoly_sq_norm_add_le k hz)
  have hpow2 : ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) 2,
      ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      Real.rpow_natCast]
  rw [← hpow2] at hsq
  exact le_of_sq_le_sq hsq (Real.rpow_nonneg zero_le_two _)

/-- The $k$-th summand of the Rudin–Shapiro disc-algebra witness, scaling
$X^{2^{k+1}} P_{k+1}$ by $(k+1)^{-2} \cdot 2^{-(k+1)/2}$. -/
noncomputable def rudinShapiroTerm (k : ℕ) : DiskAlgebra :=
  (((k + 1 : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) •
    polynomialToDiskAlgebra (Polynomial.X ^ (2 ^ (k + 1)) * rudinShapiroPolyP (k + 1))

/-- Explicit definition of `rudinShapiroTerm`. -/
lemma rudinShapiroTerm_def (k : ℕ) :
    rudinShapiroTerm k =
      (((k + 1 : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) •
        polynomialToDiskAlgebra (Polynomial.X ^ (2 ^ (k + 1)) * rudinShapiroPolyP (k + 1)) :=
  by rfl

private lemma rudinShapiroScale_nonneg (k : ℕ) :
    0 ≤ (k + 1 : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) :=
  mul_nonneg (zpow_nonneg (by positivity) _) (Real.rpow_nonneg zero_le_two _)

/-- Norm bound `‖rudinShapiroTerm k‖ ≤ Real.sqrt 2 * ((k + 1 : ℝ) ^ 2)⁻¹` in `DiskAlgebra`. -/
theorem norm_rudinShapiroTerm_le (k : ℕ) :
    ‖rudinShapiroTerm k‖ ≤ Real.sqrt 2 * ((k + 1 : ℝ) ^ 2)⁻¹ := by
  let c : ℝ := (k + 1 : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2))
  have hc0 : 0 ≤ c := rudinShapiroScale_nonneg k
  have hrhs0 : 0 ≤ Real.sqrt 2 * ((k + 1 : ℝ) ^ 2)⁻¹ := by positivity
  refine (ContinuousMap.norm_le _ hrhs0).mpr fun z ↦ ?_
  have hz1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  change ‖(rudinShapiroTerm k).1 z‖ ≤ Real.sqrt 2 * ((k + 1 : ℝ) ^ 2)⁻¹
  rw [rudinShapiroTerm_def]
  change ‖(c : ℂ) * (polynomialToDiskAlgebra
    (Polynomial.X ^ (2 ^ (k + 1)) * rudinShapiroPolyP (k + 1))).1 z‖ ≤ _
  rw [coe_polynomialToDiskAlgebra_apply, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0, norm_pow]
  have hzpow : ‖z.1‖ ^ (2 ^ (k + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
  have hP : ‖(rudinShapiroPolyP (k + 1)).eval z.1‖ ≤ (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) :=
    norm_rudinShapiroPolyP_eval_le (k + 1) hz1
  have hmul_P : ‖z.1‖ ^ (2 ^ (k + 1)) * ‖(rudinShapiroPolyP (k + 1)).eval z.1‖ ≤
      (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_right hzpow (norm_nonneg _)).trans (by simpa only [one_mul] using hP)
  have hexp : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) =
      Real.sqrt 2 := by
    rw [← Real.rpow_add zero_lt_two, Real.sqrt_eq_rpow]
    congr 1
    push_cast
    ring
  have hcz : (k + 1 : ℝ) ^ (-2 : ℤ) = ((k + 1 : ℝ) ^ 2)⁻¹ := by
    rw [zpow_neg]
    rfl
  calc c * (‖z.1‖ ^ (2 ^ (k + 1)) * ‖(rudinShapiroPolyP (k + 1)).eval z.1‖)
      ≤ c * (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2) := mul_le_mul_of_nonneg_left hmul_P hc0
    _ = ((k + 1 : ℝ) ^ (-2 : ℤ)) *
          ((2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 2)) := by
          dsimp only [c]; ring
    _ = Real.sqrt 2 * ((k + 1 : ℝ) ^ 2)⁻¹ := by rw [hexp, hcz, mul_comm]

/-- Absolute summability of `rudinShapiroTerm` in `Complex.DiskAlgebra`. -/
theorem summable_rudinShapiroTerm : Summable rudinShapiroTerm := by
  have hp : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹ := by
    have h0 : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  have hdom : Summable fun k : ℕ ↦ Real.sqrt 2 * ((k + 1 : ℝ) ^ 2)⁻¹ := hp.mul_left (Real.sqrt 2)
  exact Summable.of_norm (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) norm_rudinShapiroTerm_le)

/-- Explicit Rudin–Shapiro element $g \in A(\mathbb{D})$ given by the norm-convergent series
$\sum_{k=0}^\infty (k+1)^{-2} 2^{-(k+1)/2} z^{2^{k+1}} P_{k+1}(z)$. -/
noncomputable def rudinShapiroWitness : DiskAlgebra :=
  ∑' k : ℕ, rudinShapiroTerm k

/-- Explicit series definition of `rudinShapiroWitness`. -/
lemma rudinShapiroWitness_def : rudinShapiroWitness = ∑' k : ℕ, rudinShapiroTerm k := by rfl

private lemma diskAlgebraTaylorCoeffCLM_rudinShapiroTerm (m k : ℕ) :
    diskAlgebraTaylorCoeffCLM m (rudinShapiroTerm k) =
      if 2 ^ (k + 1) ≤ m ∧ m < 2 ^ (k + 2) then
        (((k + 1 : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
          (rudinShapiroPolyP (k + 1)).coeff (m - 2 ^ (k + 1))
      else 0 := by
  rw [rudinShapiroTerm_def, map_smul, diskAlgebraTaylorCoeffCLM_polynomialToDiskAlgebra,
    Polynomial.coeff_X_pow_mul', smul_eq_mul]
  by_cases hlo : 2 ^ (k + 1) ≤ m
  · by_cases hhi : m < 2 ^ (k + 2)
    · simp [hlo, hhi]
    · have hge : 2 ^ (k + 1) ≤ m - 2 ^ (k + 1) := by rw [pow_succ'] at hhi; omega
      simp [hlo, hhi, rudinShapiroPolyP_coeff_eq_zero_of_le (k + 1) (m - 2 ^ (k + 1)) hge]
  · simp [hlo]

/-- The Taylor coefficients of `rudinShapiroWitness` of degree $m < 2$ vanish. -/
theorem diskAlgebraTaylorCoeffCLM_rudinShapiroWitness_of_lt_two {m : ℕ} (hm : m < 2) :
    diskAlgebraTaylorCoeffCLM m rudinShapiroWitness = 0 := by
  rw [rudinShapiroWitness_def, (diskAlgebraTaylorCoeffCLM m).map_tsum summable_rudinShapiroTerm]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  rw [diskAlgebraTaylorCoeffCLM_rudinShapiroTerm]
  have h2 : 2 ≤ 2 ^ (k + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 1 k)
  have hnot : ¬ (2 ^ (k + 1) ≤ m ∧ m < 2 ^ (k + 2)) := fun h ↦ by omega
  simp [hnot]

/-- Exact block formula for the $m$-th Taylor coefficient of `rudinShapiroWitness` when
$2^{k+1} \le m < 2^{k+2}$. -/
theorem diskAlgebraTaylorCoeffCLM_rudinShapiroWitness_of_mem_Ico {k m : ℕ}
    (hlo : 2 ^ (k + 1) ≤ m) (hhi : m < 2 ^ (k + 2)) :
    diskAlgebraTaylorCoeffCLM m rudinShapiroWitness =
      (((k + 1 : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
        (rudinShapiroPolyP (k + 1)).coeff (m - 2 ^ (k + 1)) := by
  rw [rudinShapiroWitness_def, (diskAlgebraTaylorCoeffCLM m).map_tsum summable_rudinShapiroTerm]
  have hsingle : ∀ j : ℕ, j ≠ k → diskAlgebraTaylorCoeffCLM m (rudinShapiroTerm j) = 0 := by
    intro j hj
    rw [diskAlgebraTaylorCoeffCLM_rudinShapiroTerm]
    have hnot : ¬ (2 ^ (j + 1) ≤ m ∧ m < 2 ^ (j + 2)) := by
      rintro ⟨hj_lo, hj_hi⟩
      rcases lt_or_gt_of_ne hj with hjk | hkj
      · have hle : 2 ^ (j + 2) ≤ 2 ^ (k + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have hle : 2 ^ (k + 2) ≤ 2 ^ (j + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    simp [hnot]
  rw [tsum_eq_single k hsingle, diskAlgebraTaylorCoeffCLM_rudinShapiroTerm,
    ite_eq_left ⟨hlo, hhi⟩]

/-- Complete formula for the $m$-th Taylor coefficient of `rudinShapiroWitness`. -/
theorem diskAlgebraTaylorCoeffCLM_rudinShapiroWitness (m : ℕ) :
    diskAlgebraTaylorCoeffCLM m rudinShapiroWitness =
      if m < 2 then 0
      else
        let k := Nat.log 2 m - 1
        (((k + 1 : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) *
          (rudinShapiroPolyP (k + 1)).coeff (m - 2 ^ (k + 1)) := by
  split_ifs with hm
  · exact diskAlgebraTaylorCoeffCLM_rudinShapiroWitness_of_lt_two hm
  · have hm2 : 2 ≤ m := not_lt.mp hm
    have hm0 : m ≠ 0 := by omega
    have hlog1 : 1 ≤ Nat.log 2 m := by
      rw [Nat.le_log_iff_pow_le (by norm_num) hm0]
      simpa using hm2
    have hlo : 2 ^ (Nat.log 2 m - 1 + 1) ≤ m := by
      rw [Nat.sub_add_cancel hlog1]
      exact Nat.pow_log_le_self 2 hm0
    have hhi : m < 2 ^ (Nat.log 2 m - 1 + 2) := by
      rw [show Nat.log 2 m - 1 + 2 = Nat.log 2 m + 1 by omega]
      exact Nat.lt_pow_succ_log_self (by norm_num) m
    exact diskAlgebraTaylorCoeffCLM_rudinShapiroWitness_of_mem_Ico hlo hhi

/-- On each dyadic block $2^{k+1} \le m < 2^{k+2}$, the $m$-th Taylor coefficient of
`rudinShapiroWitness` has modulus $(k+1)^{-2} \cdot 2^{-(k+1)/2}$. -/
theorem norm_diskAlgebraTaylorCoeffCLM_rudinShapiroWitness_of_mem_Ico {k m : ℕ}
    (hlo : 2 ^ (k + 1) ≤ m) (hhi : m < 2 ^ (k + 2)) :
    ‖diskAlgebraTaylorCoeffCLM m rudinShapiroWitness‖ =
      (k + 1 : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := by
  rw [diskAlgebraTaylorCoeffCLM_rudinShapiroWitness_of_mem_Ico hlo hhi, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (rudinShapiroScale_nonneg k)]
  have hsub : m - 2 ^ (k + 1) < 2 ^ (k + 1) := by rw [pow_succ'] at hhi; omega
  rw [norm_rudinShapiroPolyP_coeff_of_lt (k + 1) (m - 2 ^ (k + 1)) hsub, mul_one]

private lemma nat_cube_lt_two_pow : ∀ m : ℕ, 10 ≤ m → m ^ 3 < 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpoly : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by
      nlinarith
    have hcube : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
      calc (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
        _ ≤ m ^ 3 + m ^ 3 := Nat.add_le_add_left hpoly _
        _ = 2 * m ^ 3 := by ring
    calc (m + 1) ^ 3 ≤ 2 * m ^ 3 := hcube
      _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm

/-- **Non-$\ell^1$ Taylor series witness**: the Taylor coefficients of `rudinShapiroWitness` are
not absolutely summable. -/
theorem not_summable_norm_diskAlgebraTaylorCoeffCLM_rudinShapiroWitness :
    ¬ Summable fun m : ℕ ↦ ‖diskAlgebraTaylorCoeffCLM m rudinShapiroWitness‖ := by
  intro hsum
  set S : ℝ := ∑' m : ℕ, ‖diskAlgebraTaylorCoeffCLM m rudinShapiroWitness‖
  have hblock : ∀ k : ℕ,
      (2 : ℝ) ^ (k + 1) * ((k + 1 : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2))) ≤
        S := fun k ↦ by
    have hsum_le := hsum.sum_le_tsum (Finset.Ico (2 ^ (k + 1)) (2 ^ (k + 2)))
      (fun _ _ ↦ norm_nonneg _)
    have hcongr : ∑ m ∈ Finset.Ico (2 ^ (k + 1)) (2 ^ (k + 2)),
          ‖diskAlgebraTaylorCoeffCLM m rudinShapiroWitness‖ =
        (2 : ℝ) ^ (k + 1) *
          ((k + 1 : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2))) := by
      have hconst : ∀ m ∈ Finset.Ico (2 ^ (k + 1)) (2 ^ (k + 2)),
          ‖diskAlgebraTaylorCoeffCLM m rudinShapiroWitness‖ =
            (k + 1 : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) := fun m hm ↦ by
        rw [Finset.mem_Ico] at hm
        exact norm_diskAlgebraTaylorCoeffCLM_rudinShapiroWitness_of_mem_Ico hm.1 hm.2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico,
        show 2 ^ (k + 2) - 2 ^ (k + 1) = 2 ^ (k + 1) by rw [pow_succ']; omega,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact hcongr ▸ hsum_le
  let m : ℕ := max 10 (Nat.ceil (4 * S) + 1)
  have hm10 : 10 ≤ m := le_max_left _ _
  have hm_gt : S < (m : ℝ) / 4 := by
    have hceil : 4 * S ≤ (Nat.ceil (4 * S) : ℝ) := Nat.le_ceil (4 * S)
    have hm_ge : (Nat.ceil (4 * S) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast le_max_right 10 (Nat.ceil (4 * S) + 1)
    linarith
  let k : ℕ := 2 * m - 1
  have hk_succ : k + 1 = 2 * m := by dsimp [k]; omega
  have hk_bd := hblock k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2m_cast : ((k + 1 : ℕ) : ℝ) = 2 * (m : ℝ) := by rw [hk_succ]; push_cast; ring
  have hrpow1 : (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2)) = ((2 : ℝ) ^ m)⁻¹ := by
    rw [h2m_cast, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]
  have h2pow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [hk_succ, two_mul, pow_add]
  have hpow_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hzm : ((k + 1 : ℝ) ^ (-2 : ℤ)) = (4 * (m : ℝ) ^ 2)⁻¹ := by
    rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, h2m_cast, zpow_neg]
    field_simp [hm_pos.ne']
    ring
  have heval : (2 : ℝ) ^ (k + 1) *
      ((k + 1 : ℝ) ^ (-2 : ℤ) * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) / 2))) =
      (2 : ℝ) ^ m / (4 * (m : ℝ) ^ 2) := by
    rw [h2pow, hzm, hrpow1]
    field_simp [hpow_ne, hm_pos.ne']
  have hcube : (m : ℝ) ^ 3 < (2 : ℝ) ^ m := by exact_mod_cast nat_cube_lt_two_pow m hm10
  have hlow : (m : ℝ) / 4 < (2 : ℝ) ^ m / (4 * (m : ℝ) ^ 2) := by
    have h1 : (m : ℝ) / 4 = (m : ℝ) ^ 3 / (4 * (m : ℝ) ^ 2) := by
      field_simp [hm_pos.ne']
    rw [h1]
    exact div_lt_div_of_pos_right hcube (by positivity)
  linarith

end RudinShapiroWitness

section GenericNonL1

/-- The set of disc-algebra functions whose Taylor-coefficient sequence lies outside $\ell^1$:
$\mathcal{E} = \{f \in A(\mathbb{D}) : \sum_{k=0}^\infty |\beta_k(f)| = \infty\}$. -/
def diskAlgebraNonL1Set : Set DiskAlgebra :=
  { f : DiskAlgebra | ¬ Summable fun k : ℕ ↦ ‖diskAlgebraTaylorCoeffCLM k f‖ }

/-- Explicit membership formula for `diskAlgebraNonL1Set`. -/
lemma diskAlgebraNonL1Set_def :
    diskAlgebraNonL1Set =
      { f : DiskAlgebra | ¬ Summable fun k : ℕ ↦ ‖diskAlgebraTaylorCoeffCLM k f‖ } :=
  by rfl

@[simp, grind =]
lemma mem_diskAlgebraNonL1Set_iff {f : DiskAlgebra} :
    f ∈ diskAlgebraNonL1Set ↔ ¬ Summable fun k : ℕ ↦ ‖diskAlgebraTaylorCoeffCLM k f‖ :=
  Iff.rfl

/-- `rudinShapiroWitness` belongs to `diskAlgebraNonL1Set`. -/
theorem rudinShapiroWitness_mem_diskAlgebraNonL1Set :
    rudinShapiroWitness ∈ diskAlgebraNonL1Set :=
  not_summable_norm_diskAlgebraTaylorCoeffCLM_rudinShapiroWitness

private lemma not_summable_nonneg_iff_not_bddAbove_partialSums {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) :
    ¬ Summable a ↔ ¬ BddAbove (Set.range fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, a k‖) := by
  have hnorm : ∀ N : ℕ, ‖∑ k ∈ Finset.range N, a k‖ = ∑ k ∈ Finset.range N, a k := fun N ↦
    Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ ha k)
  simp_rw [hnorm]
  constructor
  · intro hnot ⟨C, hC⟩
    exact hnot (summable_of_sum_range_le ha fun N ↦ hC (mem_range_self N))
  · intro hnot hsum
    exact hnot ⟨∑' k : ℕ, a k, fun _ ⟨N, hN⟩ ↦ hN ▸ hsum.sum_le_tsum _ fun k _ ↦ ha k⟩

private lemma diskAlgebraNonL1Set_eq_not_bddAbove :
    diskAlgebraNonL1Set =
      { f : DiskAlgebra |
        ¬ BddAbove (Set.range fun N : ℕ ↦
          ‖∑ k ∈ Finset.range N, ‖diskAlgebraTaylorCoeffCLM k f‖‖) } := by
  ext f
  exact not_summable_nonneg_iff_not_bddAbove_partialSums fun k ↦ norm_nonneg _

/-- Topological genericity of `diskAlgebraNonL1Set`: it is both $G_\delta$ and dense in
`Complex.DiskAlgebra`. -/
theorem isGδ_and_dense_diskAlgebraNonL1Set :
    IsGδ diskAlgebraNonL1Set ∧ Dense diskAlgebraNonL1Set := by
  let T : DiskAlgebra → ℕ → ℝ := fun f N ↦
    ∑ k ∈ Finset.range N, ‖diskAlgebraTaylorCoeffCLM k f‖
  have hset : diskAlgebraNonL1Set =
      { f : DiskAlgebra | ¬ BddAbove (Set.range fun N : ℕ ↦ ‖T f N‖) } :=
    diskAlgebraNonL1Set_eq_not_bddAbove
  have hdich := empty_or_isGδ_and_dense_of_smul_lower (𝕜 := ℂ) T 1 zero_le_one
    (fun N ↦ by fun_prop)
    (fun f g N ↦ by
      have hTnn : ∀ h : DiskAlgebra, 0 ≤ T h N := fun h ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      rw [one_mul, Real.norm_of_nonneg (hTnn (f - g)), Real.norm_of_nonneg (hTnn f),
        Real.norm_of_nonneg (hTnn g)]
      dsimp only [T]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [map_sub]
      exact norm_sub_le _ _)
    (fun c hc ↦ ⟨‖c‖, norm_pos_iff.mpr hc, fun f N ↦ by
      have hTnn : ∀ h : DiskAlgebra, 0 ≤ T h N := fun h ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg (hTnn f), Real.norm_of_nonneg (hTnn (c • f))]
      dsimp only [T]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, norm_mul]⟩)
  rw [← hset] at hdich
  exact hdich.resolve_left fun hemp ↦ by
    have hmem := rudinShapiroWitness_mem_diskAlgebraNonL1Set
    rw [hemp] at hmem
    exact hmem

/-- `diskAlgebraNonL1Set` is a $G_\delta$ subset of `Complex.DiskAlgebra`. -/
theorem isGδ_diskAlgebraNonL1Set : IsGδ diskAlgebraNonL1Set :=
  isGδ_and_dense_diskAlgebraNonL1Set.1

/-- `diskAlgebraNonL1Set` is dense in `Complex.DiskAlgebra`. -/
theorem dense_diskAlgebraNonL1Set : Dense diskAlgebraNonL1Set :=
  isGδ_and_dense_diskAlgebraNonL1Set.2

/-- The set of disc-algebra functions whose $n$-th derivative has non-$\ell^1$ Taylor coefficients:
$\mathcal{R}_n = \{f \in A(\mathbb{D}) : \beta(f^{(n)}) \notin \ell^1\}$. -/
def diskAlgebraDerivNonL1Set (n : ℕ) : Set DiskAlgebra :=
  { f : DiskAlgebra |
    ¬ Summable fun k : ℕ ↦
      ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (diskZeroExtend f.1)) 0‖ }

/-- Explicit membership formula for `diskAlgebraDerivNonL1Set`. -/
lemma diskAlgebraDerivNonL1Set_def (n : ℕ) :
    diskAlgebraDerivNonL1Set n =
      { f : DiskAlgebra |
        ¬ Summable fun k : ℕ ↦
          ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (diskZeroExtend f.1)) 0‖ } :=
  by rfl

@[simp, grind =]
lemma mem_diskAlgebraDerivNonL1Set_iff {n : ℕ} {f : DiskAlgebra} :
    f ∈ diskAlgebraDerivNonL1Set n ↔
      ¬ Summable fun k : ℕ ↦
        ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (diskZeroExtend f.1)) 0‖ :=
  Iff.rfl

/-- At order $n = 0$, `diskAlgebraDerivNonL1Set 0` coincides with `diskAlgebraNonL1Set`. -/
theorem diskAlgebraDerivNonL1Set_zero : diskAlgebraDerivNonL1Set 0 = diskAlgebraNonL1Set := by
  ext f
  simp [diskAlgebraTaylorCoeffCLM_def]

/-- Inclusion $\mathcal{E} \subseteq \mathcal{R}_n$ for every $n \in \mathbb{N}$. -/
theorem diskAlgebraNonL1Set_subset_diskAlgebraDerivNonL1Set (n : ℕ) :
    diskAlgebraNonL1Set ⊆ diskAlgebraDerivNonL1Set n := by
  intro f hf hsum
  apply hf
  rw [← summable_nat_add_iff n]
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [diskAlgebraTaylorCoeff_iteratedDeriv, norm_mul, Complex.norm_natCast]
  have hdesc_pos : (1 : ℝ) ≤ (((k + n).descFactorial n : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Nat.le_add_left n k)
  exact le_mul_of_one_le_left (norm_nonneg _) hdesc_pos

/-- `diskAlgebraDerivNonL1Set n` is a $G_\delta$ subset of `Complex.DiskAlgebra` for every
$n \in \mathbb{N}$. -/
theorem isGδ_diskAlgebraDerivNonL1Set (n : ℕ) : IsGδ (diskAlgebraDerivNonL1Set n) := by
  let T : DiskAlgebra → ℕ → ℝ := fun f N ↦
    ∑ k ∈ Finset.range N,
      ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (diskZeroExtend f.1)) 0‖
  have hset : diskAlgebraDerivNonL1Set n =
      { f : DiskAlgebra | ¬ BddAbove (Set.range fun N : ℕ ↦ ‖T f N‖) } := by
    ext f
    exact not_summable_nonneg_iff_not_bddAbove_partialSums fun k ↦ norm_nonneg _
  rw [hset]
  refine isGδ_setOf_not_bddAbove_norm T fun N ↦ ?_
  have hcont_coeff : ∀ k : ℕ, Continuous fun f : DiskAlgebra ↦
      ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (diskZeroExtend f.1)) 0‖ :=
    fun k ↦ Continuous.norm <| by
      rw [continuous_iff_seqContinuous]
      intro F f hF
      exact tendsto_iteratedDeriv_taylorCoeff_of_tendsto_diskAlgebra hF k n
  fun_prop

/-- `diskAlgebraDerivNonL1Set n` is dense in `Complex.DiskAlgebra` for every $n \in \mathbb{N}$. -/
theorem dense_diskAlgebraDerivNonL1Set (n : ℕ) : Dense (diskAlgebraDerivNonL1Set n) :=
  dense_diskAlgebraNonL1Set.mono (diskAlgebraNonL1Set_subset_diskAlgebraDerivNonL1Set n)

/-- For every $n \in \mathbb{N}$, `diskAlgebraDerivNonL1Set n` is both $G_\delta$ and dense in
`Complex.DiskAlgebra`. -/
theorem isGδ_and_dense_diskAlgebraDerivNonL1Set (n : ℕ) :
    IsGδ (diskAlgebraDerivNonL1Set n) ∧ Dense (diskAlgebraDerivNonL1Set n) :=
  ⟨isGδ_diskAlgebraDerivNonL1Set n, dense_diskAlgebraDerivNonL1Set n⟩

/-- The countable intersection $\bigcap_{n \in \mathbb{N}} \mathcal{R}_n$ is $G_\delta$ in
`Complex.DiskAlgebra`. -/
theorem isGδ_iInter_diskAlgebraDerivNonL1Set :
    IsGδ (⋂ n : ℕ, diskAlgebraDerivNonL1Set n) :=
  IsGδ.iInter isGδ_diskAlgebraDerivNonL1Set

/-- Simultaneous Baire-category genericity: the set $\bigcap_{n \in \mathbb{N}} \mathcal{R}_n$ of
disc-algebra functions all of whose derivatives have non-$\ell^1$ Taylor series is dense in
`Complex.DiskAlgebra`. -/
theorem dense_iInter_diskAlgebraDerivNonL1Set :
    Dense (⋂ n : ℕ, diskAlgebraDerivNonL1Set n) :=
  dense_iInter_of_Gδ isGδ_diskAlgebraDerivNonL1Set dense_diskAlgebraDerivNonL1Set

/-- The countable intersection $\bigcap_{n \in \mathbb{N}} \mathcal{R}_n$ is nonempty in
`Complex.DiskAlgebra`. -/
theorem nonempty_iInter_diskAlgebraDerivNonL1Set :
    (⋂ n : ℕ, diskAlgebraDerivNonL1Set n).Nonempty :=
  dense_iInter_diskAlgebraDerivNonL1Set.nonempty

end GenericNonL1

end Papers.arxiv_2309_15042
