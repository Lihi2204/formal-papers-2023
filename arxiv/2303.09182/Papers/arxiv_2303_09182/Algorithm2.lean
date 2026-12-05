module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Lazzaretti, Zeljko Kereta, Luca
   Calatroni, Claudio Estatico, "Stochastic gradient descent for linear inverse problems in
   variable exponent Lebesgue spaces", arXiv:2303.09182, https://arxiv.org/abs/2303.09182.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2303_09182.ModularGD

/-!
# Section 4: Stochastic Modular-Based Gradient Descent (Algorithm 2) and Partition Separability

This module formalizes the stochastic modular-based gradient descent algorithm and coordinate
partition separability from Section 4 (`Stochastic modular-based gradient-descent in
\ell^{(p_n)}(\mathbb{R})`) of Lazzaretti, Kereta, Estatico, and Calatroni (`arXiv:2303.09182v1`):

* **Banach-Space Stochastic Dual Landweber Iteration (Equation (11), `\label{eq:sgd_banach}`,
  line 521)**: `stochasticDualLandweberStep` and `stochasticDualLandweberIter` for partitioned
  forward operators `A_i : X →L[ℝ] Y_i` and data blocks `y_i ∈ Y_i`.
* **Algorithm 2 (`\label{alg_modular_sgd}`, Equation (12), `\label{eq:SGD_var}`, lines 542–579)**:
  Partitioned block sub-objectives `f_i(x) = \bar{\rho}_{(q_n^i)}(A_i x - y_i)` (`modularSubObj`),
  Gateaux block gradients `∇f_i(x) = A_i^* J_{\bar{\rho}_{(q_n^i)}}(A_i x - y_i)`
  (`modularSubGrad`), the stochastic modular-based gradient descent update
  `stochasticModularGDStep` and iterate sequence `stochasticModularGDIter` (used with the
  polynomial decay schedule `alg2StepSize` from `Defs.lean`), its componentwise coordinate formula
  (Equation (12)), and its exact characterization as the unique global minimizer of the per-step
  variational subproblem `stochasticModularGDVariationalObj`.
* **Exact Coordinate-Partition Separability (Section 4, lines 542–544)**:
  For any partition bijection `σ : Fin N_s × ℕ ≃ ℕ`, the induced block variable exponent sequences
  `blockVariableExponentSeq q σ i` and contractive restriction maps `blockRestrictCLM q σ i`
  satisfy exact finite-sum decompositions of `\bar{\rho}_{(q_n)}`, `J_{\bar{\rho}_{(q_n)}}`,
  `modularDiscrepancyObj`, and `modularDiscrepancyGrad`, together with a non-vacuity witness on
  `N_s = 2` via the even/odd partition.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09182

open Set Filter Topology BigOperators PaperLib PaperLib.MusielakOrliczSeq
open PaperLib.NormedSpace NormedSpace

/-! ### Equation (11): Banach-Space Stochastic Dual Landweber Iteration -/

section StochasticDualLandweber

variable {N_s : ℕ} {X : Type*} {Y : Fin N_s → Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  (JpX : X → StrongDual ℝ X) (JpXstar : StrongDual ℝ X → X)
  (JqY : ∀ i, Y i → StrongDual ℝ (Y i))
  (A : ∀ i, X →L[ℝ] Y i) (y : ∀ i, Y i)

/-- **Equation (11) (`\label{eq:sgd_banach}`, Section 4, line 521)**:
One step of the Banach-space stochastic dual Landweber iteration for a sampled data block
`i ∈ Fin N_s`:
`x^{k+1} = J_{X^*}^{p^*}(J_X^p(x^k) - μ_{k+1} A_{i_k}^* J_{Y_{i_k}}^q(A_{i_k} x^k - y_{i_k}))`. -/
def stochasticDualLandweberStep (i : Fin N_s) (μ : ℝ) (x : X) : X :=
  dualLandweberStep JpX JpXstar (JqY i) (A i) (y i) μ x

theorem stochasticDualLandweberStep_def (i : Fin N_s) (μ : ℝ) (x : X) :
    stochasticDualLandweberStep JpX JpXstar JqY A y i μ x =
      dualLandweberStep JpX JpXstar (JqY i) (A i) (y i) μ x := by rfl

@[simp]
theorem stochasticDualLandweberStep_apply (i : Fin N_s) (μ : ℝ) (x : X) :
    stochasticDualLandweberStep JpX JpXstar JqY A y i μ x =
      JpXstar (JpX x - μ • (JqY i (A i x - y i)).comp (A i)) := by
  rw [stochasticDualLandweberStep_def, dualLandweberStep_apply]

/-- Sequence of iterates of the Banach-space stochastic dual Landweber iteration
(Section 4, Equation (11), `\label{eq:sgd_banach}`). -/
def stochasticDualLandweberIter (iSeq : ℕ → Fin N_s) (μ : ℕ → ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 =>
      stochasticDualLandweberStep JpX JpXstar JqY A y (iSeq k) (μ (k + 1))
        (stochasticDualLandweberIter iSeq μ x₀ k)

@[simp]
theorem stochasticDualLandweberIter_zero (iSeq : ℕ → Fin N_s) (μ : ℕ → ℝ) (x₀ : X) :
    stochasticDualLandweberIter JpX JpXstar JqY A y iSeq μ x₀ 0 = x₀ := by rfl

@[simp]
theorem stochasticDualLandweberIter_succ (iSeq : ℕ → Fin N_s) (μ : ℕ → ℝ) (x₀ : X) (k : ℕ) :
    stochasticDualLandweberIter JpX JpXstar JqY A y iSeq μ x₀ (k + 1) =
      stochasticDualLandweberStep JpX JpXstar JqY A y (iSeq k) (μ (k + 1))
        (stochasticDualLandweberIter JpX JpXstar JqY A y iSeq μ x₀ k) := by rfl

end StochasticDualLandweber

/-! ### Algorithm 2: Stochastic Modular-Based Gradient Descent -/

section StochasticModularGD

variable {N_s : ℕ} (p : VariableExponentSeq) (q : Fin N_s → VariableExponentSeq)
  (A : ∀ i, VarExpSeq p →L[ℝ] VarExpSeq (q i)) (y : ∀ i, VarExpSeq (q i))

/-- The `i`-th partitioned block sub-objective
`f_i(x) := \bar{\rho}_{(q_n^i)}(A_i x - y_i)` in Section 4 (line 542). -/
def modularSubObj (i : Fin N_s) (x : VarExpSeq p) : ℝ :=
  modularDiscrepancyObj p (q i) (A i) (y i) x

theorem modularSubObj_def (i : Fin N_s) (x : VarExpSeq p) :
    modularSubObj p q A y i x = seqModularRhoBar (q i) (A i x - y i) :=
  modularDiscrepancyObj_def p (q i) (A i) (y i) x

@[simp]
theorem modularSubObj_apply (i : Fin N_s) (x : VarExpSeq p) :
    modularSubObj p q A y i x = seqModularRhoBar (q i) (A i x - y i) :=
  modularDiscrepancyObj_apply p (q i) (A i) (y i) x

/-- The `i`-th partitioned block sub-gradient
`∇f_i(x) := A_i^* J_{\bar{\rho}_{(q_n^i)}}(A_i x - y_i) ∈ (\ell^{(p_n)}(\mathbb{R}))^*`
in Section 4 (line 542). -/
def modularSubGrad (i : Fin N_s) (x : VarExpSeq p) : StrongDual ℝ (VarExpSeq p) :=
  modularDiscrepancyGrad p (q i) (A i) (y i) x

theorem modularSubGrad_def (i : Fin N_s) (x : VarExpSeq p) :
    modularSubGrad p q A y i x = (VarExpSeq.jRhoBarCLM (A i x - y i)).comp (A i) :=
  modularDiscrepancyGrad_def p (q i) (A i) (y i) x

@[simp]
theorem modularSubGrad_apply (i : Fin N_s) (x h : VarExpSeq p) :
    modularSubGrad p q A y i x h = VarExpSeq.jRhoBarCLM (A i x - y i) (A i h) :=
  modularDiscrepancyGrad_apply p (q i) (A i) (y i) x h

/-- Gateaux differentiability of the `i`-th block sub-objective `modularSubObj p q A y i` along any
direction `h ∈ \ell^{(p_n)}(\mathbb{R})`. -/
theorem hasDerivAt_modularSubObj_line (i : Fin N_s) (x h : VarExpSeq p) :
    HasDerivAt (fun t : ℝ ↦ modularSubObj p q A y i (x + t • h))
      (modularSubGrad p q A y i x h) 0 :=
  hasDerivAt_modularDiscrepancyObj_line p (q i) (A i) (y i) x h

/-- **Algorithm 2 (`\label{alg_modular_sgd}`, Equation (12), `\label{eq:SGD_var}`, lines 552–579)**:
One step of the stochastic modular-based gradient descent scheme in `\ell^{(p_n)}(\mathbb{R})` for
a sampled block index `i_k ∈ Fin N_s` and step-size `μ` (such as `alg2StepSize μ₀ η N_s γ k` from
`Defs.lean`):
`x^{k+1} = (J_{\bar{\rho}_{(p_n)}})^{-1}(J_{\bar{\rho}_{(p_n)}}(x^k) - μ_k ∇f_{i_k}(x^k))`. -/
def stochasticModularGDStep (i : Fin N_s) (μ : ℝ) (x : VarExpSeq p) : VarExpSeq p :=
  modularGDStep p (modularSubGrad p q A y i) μ x

theorem stochasticModularGDStep_def (i : Fin N_s) (μ : ℝ) (x : VarExpSeq p) :
    stochasticModularGDStep p q A y i μ x =
      modularGDStep p (modularSubGrad p q A y i) μ x := by rfl

@[simp]
theorem stochasticModularGDStep_apply (i : Fin N_s) (μ : ℝ) (x : VarExpSeq p) :
    stochasticModularGDStep p q A y i μ x =
      VarExpSeq.jRhoBarInv (VarExpSeq.jRhoBarCLM x - μ • modularSubGrad p q A y i x) := by
  rw [stochasticModularGDStep_def, modularGDStep_apply]

/-- The sequence of iterates `(x^k)_{k ∈ ℕ}` generated by Algorithm 2
(`\label{alg_modular_sgd}`, lines 552–579) for a sequence of sampled block indices
`iSeq : ℕ → Fin N_s` and step-sizes `μ : ℕ → ℝ` (for instance `alg2StepSize μ₀ η N_s γ`). -/
def stochasticModularGDIter (iSeq : ℕ → Fin N_s) (μ : ℕ → ℝ) (x₀ : VarExpSeq p) :
    ℕ → VarExpSeq p
  | 0 => x₀
  | k + 1 =>
      stochasticModularGDStep p q A y (iSeq k) (μ k)
        (stochasticModularGDIter iSeq μ x₀ k)

@[simp]
theorem stochasticModularGDIter_zero (iSeq : ℕ → Fin N_s) (μ : ℕ → ℝ) (x₀ : VarExpSeq p) :
    stochasticModularGDIter p q A y iSeq μ x₀ 0 = x₀ := by rfl

@[simp]
theorem stochasticModularGDIter_succ (iSeq : ℕ → Fin N_s) (μ : ℕ → ℝ) (x₀ : VarExpSeq p) (k : ℕ) :
    stochasticModularGDIter p q A y iSeq μ x₀ (k + 1) =
      stochasticModularGDStep p q A y (iSeq k) (μ k)
        (stochasticModularGDIter p q A y iSeq μ x₀ k) := by rfl

/-- **Equation (12) (`\label{eq:SGD_var}`, Section 4, line 566)**:
Componentwise coordinate formula for the stochastic modular-based gradient descent update of
Algorithm 2. -/
theorem stochasticModularGDStep_coord (i : Fin N_s) (μ : ℝ) (x : VarExpSeq p) (n : ℕ) :
    stochasticModularGDStep p q A y i μ x n =
      |signedRpow (p n - 1) (x n) -
          μ * modularSubGrad p q A y i x (VarExpSeq.single n 1)| ^ (1 / (p n - 1)) *
        realSign (signedRpow (p n - 1) (x n) -
          μ * modularSubGrad p q A y i x (VarExpSeq.single n 1)) :=
  modularGDStep_coord_abs_mul_realSign p (modularSubGrad p q A y i) μ x n

/-- **Section 4 Variational Subproblem Objective (line 546)**:
`u ↦ \bar{\rho}_{(p_n)}(u) - \langle J_{\bar{\rho}_{(p_n)}}(x^k), u \rangle`
`+ μ_k \langle ∇f_{i_k}(x^k), u \rangle`. -/
def stochasticModularGDVariationalObj (i : Fin N_s) (μ : ℝ) (x u : VarExpSeq p) : ℝ :=
  modularGDVariationalObj p (modularSubGrad p q A y i) μ x u

@[simp]
theorem stochasticModularGDVariationalObj_apply (i : Fin N_s) (μ : ℝ) (x u : VarExpSeq p) :
    stochasticModularGDVariationalObj p q A y i μ x u =
      seqModularRhoBar p u - VarExpSeq.jRhoBarCLM x u + μ * modularSubGrad p q A y i x u :=
  modularGDVariationalObj_apply p (modularSubGrad p q A y i) μ x u

/-- **Variational Characterization of Algorithm 2 (Section 4, line 546)**:
The stochastic modular-based gradient descent update `stochasticModularGDStep p q A y i μ x` is the
unique global minimizer of `stochasticModularGDVariationalObj p q A y i μ x`. -/
theorem stochasticModularGDVariationalObj_le (i : Fin N_s) (μ : ℝ) (x u : VarExpSeq p) :
    stochasticModularGDVariationalObj p q A y i μ x (stochasticModularGDStep p q A y i μ x) ≤
      stochasticModularGDVariationalObj p q A y i μ x u :=
  modularGDVariationalObj_le p (modularSubGrad p q A y i) μ x u

theorem stochasticModularGDVariationalObj_eq_iff (i : Fin N_s) (μ : ℝ) (x u : VarExpSeq p) :
    stochasticModularGDVariationalObj p q A y i μ x u =
        stochasticModularGDVariationalObj p q A y i μ x (stochasticModularGDStep p q A y i μ x) ↔
      u = stochasticModularGDStep p q A y i μ x :=
  modularGDVariationalObj_eq_iff p (modularSubGrad p q A y i) μ x u

end StochasticModularGD

/-! ### Exact Coordinate-Partition Separability (Section 4, lines 542–544) -/

section CoordinatePartition

variable {N_s : ℕ}

/-- Injectivity of the block coordinate embedding `n ↦ σ (i, n)` for each block `i : Fin N_s`. -/
private lemma blockIndex_injective (σ : Fin N_s × ℕ ≃ ℕ) (i : Fin N_s) :
    Function.Injective (fun n : ℕ ↦ σ (i, n)) :=
  fun _ _ h ↦ congr_arg Prod.snd (σ.injective h)

/-- The `i`-th partitioned block variable exponent sequence `q^i_n := q_{\sigma(i, n)}`
associated to a coordinate partition bijection `\sigma : \mathrm{Fin}\, N_s \times \mathbb{N}`
`\simeq \mathbb{N}` (Section 4, lines 542–544). -/
def blockVariableExponentSeq (q : VariableExponentSeq) (σ : Fin N_s × ℕ ≃ ℕ)
    (i : Fin N_s) : VariableExponentSeq where
  exp := fun n ↦ q (σ (i, n))
  isVarExp := (isVariableExponentSeq_iff _).2
    ⟨lt_of_lt_of_le q.one_lt_pMin (le_ciInf fun n ↦ q.pMin_le (σ (i, n))),
      ⟨q.pMax, fun _ ⟨n, hn⟩ ↦ hn ▸ q.le_pMax (σ (i, n))⟩⟩

@[simp]
theorem blockVariableExponentSeq_apply (q : VariableExponentSeq) (σ : Fin N_s × ℕ ≃ ℕ)
    (i : Fin N_s) (n : ℕ) :
    blockVariableExponentSeq q σ i n = q (σ (i, n)) := by rfl

/-- Summability of the restricted `q^i_n`-powers for any `z ∈ \ell^{(q_n)}(\mathbb{R})`. -/
private lemma summable_block_rpow (q : VariableExponentSeq) (σ : Fin N_s × ℕ ≃ ℕ)
    (i : Fin N_s) (z : VarExpSeq q) :
    Summable (fun n : ℕ ↦ |z (σ (i, n))| ^ blockVariableExponentSeq q σ i n) :=
  (VarExpSeq.summable_rpow z).comp_injective (blockIndex_injective σ i)

/-- Underlying linear map sending `z ∈ \ell^{(q_n)}(\mathbb{R})` to its `i`-th partitioned block
sequence `(z_{\sigma(i, n)})_{n ∈ ℕ} ∈ \ell^{(q^i_n)}(\mathbb{R})`. -/
private def blockRestrictLM (q : VariableExponentSeq) (σ : Fin N_s × ℕ ≃ ℕ) (i : Fin N_s) :
    VarExpSeq q →ₗ[ℝ] VarExpSeq (blockVariableExponentSeq q σ i) where
  toFun z := VarExpSeq.ofSummable (fun n ↦ z (σ (i, n))) (summable_block_rpow q σ i z)
  map_add' z₁ z₂ := by
    refine DFunLike.ext _ _ fun n ↦ ?_
    rw [VarExpSeq.ofSummable_apply, LargeModularSeq.coe_add, LargeModularSeq.coe_add,
      VarExpSeq.ofSummable_apply, VarExpSeq.ofSummable_apply]
  map_smul' c z := by
    refine DFunLike.ext _ _ fun n ↦ ?_
    change (VarExpSeq.ofSummable _ _) n = ((c • VarExpSeq.ofSummable _ _) : VarExpSeq _) n
    rw [VarExpSeq.ofSummable_apply, LargeModularSeq.coe_smul, LargeModularSeq.coe_smul,
      VarExpSeq.ofSummable_apply]

/-- The block restriction map is contractive: `‖blockRestrictLM q σ i z‖ ≤ ‖z‖`. -/
private lemma norm_blockRestrictLM_le (q : VariableExponentSeq) (σ : Fin N_s × ℕ ≃ ℕ)
    (i : Fin N_s) (z : VarExpSeq q) :
    ‖blockRestrictLM q σ i z‖ ≤ ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [VarExpSeq.norm_le_iff_seqModularRho_le_one hpos]
    have hsum : Summable (fun m : ℕ ↦ |z m / ‖z‖| ^ q m) := by
      have hsmul := (VarExpSeq.memLargeModularSeq_iff_summable_rpow
        ((‖z‖⁻¹ : ℝ) • (z : ℕ → ℝ))).1 (z.memLargeModularSeq.smul ‖z‖⁻¹)
      simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using hsmul
    have hcomp : seqModularRho (blockVariableExponentSeq q σ i)
        (fun n ↦ blockRestrictLM q σ i z n / ‖z‖) ≤
        seqModularRho q (fun m ↦ z m / ‖z‖) := by
      rw [seqModularRho_def, seqModularRho_def]
      have hfun : (fun n : ℕ ↦ |blockRestrictLM q σ i z n / ‖z‖| ^
            blockVariableExponentSeq q σ i n) =
          (fun m : ℕ ↦ |z m / ‖z‖| ^ q m) ∘ (fun n : ℕ ↦ σ (i, n)) := by
        ext n
        change |VarExpSeq.ofSummable (fun k ↦ z (σ (i, k))) (summable_block_rpow q σ i z) n /
            ‖z‖| ^ blockVariableExponentSeq q σ i n = _
        rw [VarExpSeq.ofSummable_apply, blockVariableExponentSeq_apply]
        rfl
      rw [hfun]
      exact tsum_comp_le_tsum_of_inj hsum
        (fun m ↦ Real.rpow_nonneg (abs_nonneg _) _) (blockIndex_injective σ i)
    exact le_trans hcomp (VarExpSeq.seqModularRho_div_norm_le_one hz)

/-- The continuous linear restriction operator
`R_i : \ell^{(q_n)}(\mathbb{R}) →L[ℝ] \ell^{(q^i_n)}(\mathbb{R})` extracting the `i`-th block
`(z_{\sigma(i, n)})_{n ∈ ℕ}` of a sequence `z ∈ \ell^{(q_n)}(\mathbb{R})`
(Section 4, lines 542–544). -/
def blockRestrictCLM (q : VariableExponentSeq) (σ : Fin N_s × ℕ ≃ ℕ) (i : Fin N_s) :
    VarExpSeq q →L[ℝ] VarExpSeq (blockVariableExponentSeq q σ i) :=
  (blockRestrictLM q σ i).mkContinuous 1 fun z ↦ by
    simpa only [one_mul] using norm_blockRestrictLM_le q σ i z

@[simp]
theorem blockRestrictCLM_apply (q : VariableExponentSeq) (σ : Fin N_s × ℕ ≃ ℕ)
    (i : Fin N_s) (z : VarExpSeq q) (n : ℕ) :
    blockRestrictCLM q σ i z n = z (σ (i, n)) := by
  rw [blockRestrictCLM, LinearMap.mkContinuous_apply]
  exact VarExpSeq.ofSummable_apply _ _ n

/-- The block restriction operator `blockRestrictCLM q σ i` is a contraction (`‖R_i‖ ≤ 1`). -/
theorem blockRestrictCLM_opNorm_le_one (q : VariableExponentSeq) (σ : Fin N_s × ℕ ≃ ℕ)
    (i : Fin N_s) :
    ‖blockRestrictCLM q σ i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Exact Coordinate-Partition Decomposition of `\bar{\rho}_{(q_n)}` (Section 4, lines 542–544)**:
For any partition bijection `σ : Fin N_s × ℕ ≃ ℕ` and `z ∈ \ell^{(q_n)}(\mathbb{R})`,
`\bar{\rho}_{(q_n)}(z) = \sum_{i ∈ \mathrm{Fin}\, N_s} \bar{\rho}_{(q_n^i)}(R_i z)`. -/
theorem seqModularRhoBar_eq_sum_block (q : VariableExponentSeq) (σ : Fin N_s × ℕ ≃ ℕ)
    (z : VarExpSeq q) :
    seqModularRhoBar q z =
      ∑ i : Fin N_s, seqModularRhoBar (blockVariableExponentSeq q σ i)
        (blockRestrictCLM q σ i z) := by
  let g : ℕ → ℝ := fun m ↦ (1 / q m) * |z m| ^ q m
  have hg : Summable g := VarExpSeq.summable_div_rpow z
  have hσ : Summable (fun p : Fin N_s × ℕ ↦ g (σ p)) := hg.comp_injective σ.injective
  rw [seqModularRhoBar_def, ← Equiv.tsum_eq σ g, hσ.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [seqModularRhoBar_def]
  congr 1; ext n
  simp [g]

/-- **Exact Coordinate-Partition Decomposition of `J_{\bar{\rho}_{(q_n)}}`
(Section 4, lines 542–544)**:
For any partition bijection `σ : Fin N_s × ℕ ≃ ℕ` and `z, h ∈ \ell^{(q_n)}(\mathbb{R})`,
`\langle J_{\bar{\rho}_{(q_n)}}(z), h \rangle =`
`\sum_{i ∈ \mathrm{Fin}\, N_s} \langle J_{\bar{\rho}_{(q_n^i)}}(R_i z), R_i h \rangle`. -/
theorem jRhoBarCLM_eq_sum_block (q : VariableExponentSeq) (σ : Fin N_s × ℕ ≃ ℕ)
    (z h : VarExpSeq q) :
    VarExpSeq.jRhoBarCLM z h =
      ∑ i : Fin N_s, VarExpSeq.jRhoBarCLM (blockRestrictCLM q σ i z)
        (blockRestrictCLM q σ i h) := by
  let g : ℕ → ℝ := fun m ↦ signedRpow (q m - 1) (z m) * h m
  have hg : Summable g := VarExpSeq.summable_signedRpow_mul z h
  have hσ : Summable (fun p : Fin N_s × ℕ ↦ g (σ p)) := hg.comp_injective σ.injective
  rw [VarExpSeq.jRhoBarCLM_apply, ← Equiv.tsum_eq σ g, hσ.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [VarExpSeq.jRhoBarCLM_apply]
  congr 1; ext n
  simp [g]

/-- **Exact Separability of the Modular Discrepancy Objective (Section 4, lines 542–544)**:
For any forward operator `A : \ell^{(p_n)}(\mathbb{R}) →L[ℝ] \ell^{(q_n)}(\mathbb{R})`, data
`y ∈ \ell^{(q_n)}(\mathbb{R})`, and partition bijection `σ : Fin N_s × ℕ ≃ ℕ`, the full modular
discrepancy objective splits exactly as `f(x) = \sum_{i=1}^{N_s} f_i(x)`. -/
theorem modularDiscrepancyObj_eq_sum_modularSubObj
    (p q : VariableExponentSeq) (σ : Fin N_s × ℕ ≃ ℕ)
    (A : VarExpSeq p →L[ℝ] VarExpSeq q) (y : VarExpSeq q) (x : VarExpSeq p) :
    modularDiscrepancyObj p q A y x =
      ∑ i : Fin N_s,
        modularSubObj p (blockVariableExponentSeq q σ)
          (fun j ↦ (blockRestrictCLM q σ j).comp A)
          (fun j ↦ blockRestrictCLM q σ j y) i x := by
  rw [modularDiscrepancyObj_apply]
  have hcoe : ((A x : ℕ → ℝ) - (y : ℕ → ℝ)) = ((A x - y : VarExpSeq q) : ℕ → ℝ) :=
    funext fun n ↦ (LargeModularSeq.coe_sub (A x) y n).symm
  rw [hcoe, seqModularRhoBar_eq_sum_block q σ (A x - y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [modularSubObj_apply, ContinuousLinearMap.comp_apply]
  congr 1
  ext n
  rw [Pi.sub_apply, ← LargeModularSeq.coe_sub, map_sub]

/-- **Exact Separability of the Modular Discrepancy Gradient (Section 4, lines 542–544)**:
For any forward operator `A : \ell^{(p_n)}(\mathbb{R}) →L[ℝ] \ell^{(q_n)}(\mathbb{R})`, data
`y ∈ \ell^{(q_n)}(\mathbb{R})`, and partition bijection `σ : Fin N_s × ℕ ≃ ℕ`, the full modular
discrepancy Gateaux gradient splits exactly as `∇f(x) = \sum_{i=1}^{N_s} ∇f_i(x)`. -/
theorem modularDiscrepancyGrad_eq_sum_modularSubGrad
    (p q : VariableExponentSeq) (σ : Fin N_s × ℕ ≃ ℕ)
    (A : VarExpSeq p →L[ℝ] VarExpSeq q) (y : VarExpSeq q) (x : VarExpSeq p) :
    modularDiscrepancyGrad p q A y x =
      ∑ i : Fin N_s,
        modularSubGrad p (blockVariableExponentSeq q σ)
          (fun j ↦ (blockRestrictCLM q σ j).comp A)
          (fun j ↦ blockRestrictCLM q σ j y) i x := by
  ext h
  rw [modularDiscrepancyGrad_apply, FunLike.coe_sum, Finset.sum_apply,
    jRhoBarCLM_eq_sum_block q σ (A x - y) (A h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [modularSubGrad_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_sub]

end CoordinatePartition

/-! ### Non-Vacuity Witness for Algorithm 2 and Coordinate-Partition Separability -/

/-- The canonical even/odd coordinate partition bijection `Fin 2 × ℕ ≃ ℕ` sending
`(i, n) ↦ 2 * n + i.1`. -/
def evenOddEquiv : Fin 2 × ℕ ≃ ℕ where
  toFun p := 2 * p.2 + p.1.1
  invFun m := (⟨m % 2, Nat.mod_lt m (by norm_num)⟩, m / 2)
  left_inv := by
    rintro ⟨⟨i, hi⟩, n⟩
    refine Prod.ext (Fin.ext ?_) ?_
    · dsimp; omega
    · dsimp; omega
  right_inv m := by dsimp; omega

@[simp]
theorem evenOddEquiv_apply (i : Fin 2) (n : ℕ) :
    evenOddEquiv (i, n) = 2 * n + i.1 := by rfl

/-- **Non-Vacuity Witness for Section 4 (Algorithm 2 & Exact Partition Separability)**:
On `\ell^{(p_n)}(\mathbb{R})` with `(p_n) = \mathrm{const}(2)` and `N_s = 2` blocks partitioned by
`evenOddEquiv`, the objective and gradient both decompose as exact sums over `Fin 2`, and one step
of `stochasticModularGDIter` with the canonical `alg2StepSize` schedule updates the even block
coordinate `0` from `1` to `1/2` while leaving the odd block coordinate `1` at `1`, producing a
non-trivial iterate `x^1 ≠ x^0` and `x^1 ≠ 0`. -/
theorem exists_nonvacuous_algorithm2_partition :
    let p := VariableExponentSeq.const 2 one_lt_two
    let A := ContinuousLinearMap.id ℝ (VarExpSeq p)
    let y : VarExpSeq p := 0
    let qBlock := blockVariableExponentSeq p evenOddEquiv
    let ABlock : ∀ i : Fin 2, VarExpSeq p →L[ℝ] VarExpSeq (qBlock i) :=
      fun i ↦ (blockRestrictCLM p evenOddEquiv i).comp A
    let yBlock : ∀ i : Fin 2, VarExpSeq (qBlock i) :=
      fun i ↦ blockRestrictCLM p evenOddEquiv i y
    let x₀ : VarExpSeq p := VarExpSeq.single 0 1 + VarExpSeq.single 1 1
    let iSeq : ℕ → Fin 2 := fun k ↦ ⟨k % 2, Nat.mod_lt k (by norm_num)⟩
    let μ : ℕ → ℝ := alg2StepSize (1 / 2) 1 2 1
    modularDiscrepancyObj p p A y x₀ =
        ∑ i : Fin 2, modularSubObj p qBlock ABlock yBlock i x₀ ∧
      modularDiscrepancyGrad p p A y x₀ =
        ∑ i : Fin 2, modularSubGrad p qBlock ABlock yBlock i x₀ ∧
      stochasticModularGDIter p qBlock ABlock yBlock iSeq μ x₀ 1 0 = 1 / 2 ∧
      stochasticModularGDIter p qBlock ABlock yBlock iSeq μ x₀ 1 1 = 1 ∧
      stochasticModularGDIter p qBlock ABlock yBlock iSeq μ x₀ 1 ≠ x₀ ∧
      stochasticModularGDIter p qBlock ABlock yBlock iSeq μ x₀ 1 ≠ 0 := by
  intro p A y qBlock ABlock yBlock x₀ iSeq μ
  have hobj : modularDiscrepancyObj p p A y x₀ =
      ∑ i : Fin 2, modularSubObj p qBlock ABlock yBlock i x₀ :=
    modularDiscrepancyObj_eq_sum_modularSubObj p p evenOddEquiv A y x₀
  have hgrad : modularDiscrepancyGrad p p A y x₀ =
      ∑ i : Fin 2, modularSubGrad p qBlock ABlock yBlock i x₀ :=
    modularDiscrepancyGrad_eq_sum_modularSubGrad p p evenOddEquiv A y x₀
  have hμ0 : μ 0 = 1 / 2 := by
    dsimp [μ]
    rw [alg2StepSize_apply]
    norm_num
  have hi0 : iSeq 0 = 0 := Fin.ext (by simp [iSeq])
  have hx0_0 : x₀ 0 = 1 := by
    simp [x₀, LargeModularSeq.coe_add]
  have hx0_1 : x₀ 1 = 1 := by
    simp [x₀, LargeModularSeq.coe_add]
  have hR0_single0 :
      blockRestrictCLM p evenOddEquiv 0 (VarExpSeq.single 0 1) = VarExpSeq.single 0 1 := by
    refine DFunLike.ext _ _ fun n ↦ ?_
    rw [blockRestrictCLM_apply, VarExpSeq.single_apply, VarExpSeq.single_apply,
      evenOddEquiv_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hne : 2 * n ≠ 0 := by omega
      simp [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hne]
  have hR0_single1 :
      blockRestrictCLM p evenOddEquiv 0 (VarExpSeq.single 1 1) = 0 := by
    refine DFunLike.ext _ _ fun n ↦ ?_
    rw [blockRestrictCLM_apply, VarExpSeq.single_apply, evenOddEquiv_apply,
      LargeModularSeq.coe_zero]
    simp
  have hgrad0 : modularSubGrad p qBlock ABlock yBlock 0 x₀ (VarExpSeq.single 0 1) = 1 := by
    rw [modularSubGrad_apply]
    dsimp [ABlock, yBlock, A, y]
    rw [map_zero, sub_zero, hR0_single0, VarExpSeq.jRhoBarCLM_apply_single, mul_one,
      blockRestrictCLM_apply, evenOddEquiv_apply]
    have h21 : qBlock 0 0 - 1 = 1 := by simp [qBlock, p]; norm_num
    rw [h21, signedRpow_one]
    simpa using hx0_0
  have hgrad1 : modularSubGrad p qBlock ABlock yBlock 0 x₀ (VarExpSeq.single 1 1) = 0 := by
    rw [modularSubGrad_apply]
    dsimp [ABlock, yBlock, A, y]
    rw [hR0_single1, map_zero]
  have hx1_0 : stochasticModularGDIter p qBlock ABlock yBlock iSeq μ x₀ 1 0 = 1 / 2 := by
    rw [stochasticModularGDIter_succ, stochasticModularGDIter_zero, hi0, hμ0,
      stochasticModularGDStep_coord, hgrad0, hx0_0]
    have h21 : p 0 - 1 = 1 := by simp [p]; norm_num
    rw [h21, div_one, signedRpow_one, Real.rpow_one]
    have hhalf_pos : (0 : ℝ) < 1 - 1 / 2 * 1 := by norm_num
    rw [abs_of_pos hhalf_pos, realSign_of_pos hhalf_pos]
    norm_num
  have hx1_1 : stochasticModularGDIter p qBlock ABlock yBlock iSeq μ x₀ 1 1 = 1 := by
    rw [stochasticModularGDIter_succ, stochasticModularGDIter_zero, hi0, hμ0,
      stochasticModularGDStep_coord, hgrad1, hx0_1]
    have h21 : p 1 - 1 = 1 := by simp [p]; norm_num
    rw [h21, div_one, signedRpow_one, Real.rpow_one]
    have hone_pos : (0 : ℝ) < 1 - 1 / 2 * 0 := by norm_num
    rw [abs_of_pos hone_pos, realSign_of_pos hone_pos]
    norm_num
  have hne_x0 : stochasticModularGDIter p qBlock ABlock yBlock iSeq μ x₀ 1 ≠ x₀ := by
    intro h
    have h0 := congr_fun (congr_arg DFunLike.coe h) 0
    rw [hx1_0, hx0_0] at h0
    norm_num at h0
  have hne_0 : stochasticModularGDIter p qBlock ABlock yBlock iSeq μ x₀ 1 ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_arg DFunLike.coe h) 0
    rw [hx1_0, LargeModularSeq.coe_zero] at h0
    norm_num at h0
  exact ⟨hobj, hgrad, hx1_0, hx1_1, hne_x0, hne_0⟩

end Papers.arxiv_2303_09182
end
