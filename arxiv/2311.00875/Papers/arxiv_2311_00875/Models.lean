module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Ming Zhong, "Learning
   Collective Behaviors from Observation", arXiv:2311.00875 (v1),
   https://arxiv.org/abs/2311.00875. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Interacting-Agent Dynamical System Models for Collective Behavior Learning

This module formalizes the interacting-agent dynamical system right-hand sides, inner products,
norms, gradient-flow potential structures, two-agent exact kernel recovery, MPLS feature-reduction
objectives, and multi-species / stochastic / Riemannian / coupled extensions from Sections 1--3.6
of Feng and Zhong (`arXiv:2311.00875v1`).

## Main declarations

- `Papers.arxiv_2311_00875.AgentState`, `Papers.arxiv_2311_00875.SystemState`:
  agent state $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and $N$-agent system state
  $(\mathbb{R}^d)^N$.
- `Papers.arxiv_2311_00875.firstOrderRhs`: first-order radial interaction vector field
  $(\mathbf{f}_\phi(\mathbf{X}))_i =
  \frac{1}{N}\sum_{i' \neq i}
    \phi(\|\mathbf{x}_{i'} - \mathbf{x}_i\|)(\mathbf{x}_{i'} - \mathbf{x}_i)$.
- `Papers.arxiv_2311_00875.systemInner`, `Papers.arxiv_2311_00875.systemNormSq`:
  agent-averaged inner product and squared norm $\|\cdot\|_{\mathcal{S}}^2$.
- `Papers.arxiv_2311_00875.hasGradientAt_energyPotential_eq_firstOrderRhs`:
  gradient-flow characterization of the first-order radial interaction system.
- `Papers.arxiv_2311_00875.coupledSecondOrderRhs`,
  `Papers.arxiv_2311_00875.overdamped_reduction_eq_firstOrderRhs`:
  unified multi-species coupled second-order system and overdamped first-order reduction.
- `Papers.arxiv_2311_00875.multiSpeciesFirstOrderRhs`,
  `Papers.arxiv_2311_00875.multiSpeciesNormSq`,
  `Papers.arxiv_2311_00875.multiSpeciesFirstOrderRhs_single_species`:
  heterogeneous multi-species interaction model and single-species reduction.
- `Papers.arxiv_2311_00875.stochasticDriftLoss`,
  `Papers.arxiv_2311_00875.stochasticDriftLoss_isotropic`:
  Girsanov-type drift loss for state-dependent diffusion and its isotropic reduction.
- `Papers.arxiv_2311_00875.riemannianFirstOrderRhs`,
  `Papers.arxiv_2311_00875.riemannianEmpiricalLoss`:
  Riemannian manifold-constrained first-order dynamics and metric loss.
- `Papers.arxiv_2311_00875.polyFeatureDim`,
  `Papers.arxiv_2311_00875.polyFeatureDim_eq`,
  `Papers.arxiv_2311_00875.twoAgent_kernel_recovery`,
  `Papers.arxiv_2311_00875.mplsLinearObjective`,
  `Papers.arxiv_2311_00875.mplsProjectedResidual`,
  `Papers.arxiv_2311_00875.mplsCenteredResidual`,
  `Papers.arxiv_2311_00875.mplsSlopeObjective`:
  second-order polynomial feature map dimension $2d^2 + 3d$, two-agent exact kernel extraction,
  and MPLS subspace estimation steps.

## Source correspondence

Compiled source `main.tex` (`arXiv:2311.00875v1`):
- Section 1, display equations: `firstOrderRhs`.
- Section 2: `speciesCount`,
  `CoupledAgentState`, `coupledSecondOrderRhs`, `overdamped_reduction_eq_firstOrderRhs`.
- Section 3.1:
  `firstOrderRhs`, `systemInner`, `systemNormSq`, `systemNormSq_firstOrderRhs_le`,
  `energyPotential`, `hasGradientAt_energyPotential_eq_firstOrderRhs`.
- Section 3.2: `multiSpeciesFirstOrderRhs`,
  `multiSpeciesNormSq`, `multiSpeciesFirstOrderRhs_single_species`.
- Section 3.3: `stochasticDriftLoss`,
  `stochasticDriftLoss_isotropic`.
- Section 3.4: `riemannianFirstOrderRhs`, `riemannianEmpiricalLoss`.
- Section 3.5: `factorizedKernel`,
  `polyFeatureDim`, `polyFeatureDim_eq`, `twoAgent_kernel_recovery`, `mplsLinearObjective`,
  `mplsProjectedResidual`, `mplsCenteredResidual`, `mplsSlopeObjective`.
- Section 3.6:
  `coupledFirstOrderRhs`, `coupledSecondOrderPosVelRhs`.

## Formalization Notes

In Section 3.6 (`\label{eq:coupled_system_second}`, line 603), the alignment interaction term
prints $(\mathbf{x}_{i'} - \mathbf{x}_i)$ instead of $(\mathbf{v}_{i'} - \mathbf{v}_i)$,
whereas the vectorized right-hand side on line 616 and Section 2 (line 199) write
$(\mathbf{v}_{i'} - \mathbf{v}_i)$. `coupledSecondOrderPosVelRhs` uses the velocity difference
$\mathbf{v}_{i'} - \mathbf{v}_i$. See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2311_00875

/-! ### 1. First-order radial interaction systems and system norms -/

/-- State space $\mathbb{R}^d$ of a single agent in Euclidean space. -/
abbrev AgentState (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Joint configuration space $(\mathbb{R}^d)^N$ of a system of $N$ agents. -/
abbrev SystemState (N d : ℕ) := Fin N → AgentState d

/-- First-order radial interaction vector field
$(\mathbf{f}_\varphi(\mathbf{X}))_i =
  \frac{1}{N} \sum_{i' \neq i} \varphi(\|\mathbf{x}_{i'} - \mathbf{x}_i\|)
  (\mathbf{x}_{i'} - \mathbf{x}_i)$. -/
noncomputable def firstOrderRhs {N d : ℕ} (φ : ℝ → ℝ) (X : SystemState N d) : SystemState N d :=
  fun i ↦ ((N : ℝ)⁻¹) • ∑ i' ∈ Finset.univ.erase i, φ ‖X i' - X i‖ • (X i' - X i)

/-- Definitional unfolding of `firstOrderRhs`. -/
lemma firstOrderRhs_def {N d : ℕ} (φ : ℝ → ℝ) (X : SystemState N d) :
    firstOrderRhs φ X =
      fun i ↦ ((N : ℝ)⁻¹) • ∑ i' ∈ Finset.univ.erase i, φ ‖X i' - X i‖ • (X i' - X i) := rfl

/-- Componentwise evaluation of `firstOrderRhs`. -/
@[simp, grind =]
lemma firstOrderRhs_apply {N d : ℕ} (φ : ℝ → ℝ) (X : SystemState N d) (i : Fin N) :
    firstOrderRhs φ X i =
      ((N : ℝ)⁻¹) • ∑ i' ∈ Finset.univ.erase i, φ ‖X i' - X i‖ • (X i' - X i) := rfl

/-- The zero interaction kernel induces the zero vector field. -/
@[simp, grind =]
lemma firstOrderRhs_zero {N d : ℕ} (X : SystemState N d) :
    firstOrderRhs 0 X = 0 := by
  ext i
  simp

/-- Linearity of `firstOrderRhs` with respect to addition of interaction kernels. -/
lemma firstOrderRhs_add {N d : ℕ} (φ₁ φ₂ : ℝ → ℝ) (X : SystemState N d) :
    firstOrderRhs (φ₁ + φ₂) X = firstOrderRhs φ₁ X + firstOrderRhs φ₂ X := by
  ext i
  simp only [firstOrderRhs_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

/-- Linearity of `firstOrderRhs` with respect to subtraction of interaction kernels. -/
lemma firstOrderRhs_sub {N d : ℕ} (φ₁ φ₂ : ℝ → ℝ) (X : SystemState N d) :
    firstOrderRhs (φ₁ - φ₂) X = firstOrderRhs φ₁ X - firstOrderRhs φ₂ X := by
  ext i : 1
  simp only [firstOrderRhs_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, smul_sub]
  abel

/-- Homogeneity of `firstOrderRhs` with respect to scalar multiplication of the kernel. -/
lemma firstOrderRhs_smul {N d : ℕ} (c : ℝ) (φ : ℝ → ℝ) (X : SystemState N d) :
    firstOrderRhs (c • φ) X = c • firstOrderRhs φ X := by
  ext i : 1
  simp only [firstOrderRhs_apply, Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [← Finset.smul_sum, smul_comm]

/-- Uniform componentwise norm bound for `firstOrderRhs` when $\varphi$ is supported on $[0, R]$
and bounded by $B$ on $[0, R]$. -/
theorem norm_firstOrderRhs_apply_le {N d : ℕ} {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {φ : ℝ → ℝ} (hsupp : ∀ r, r ∉ Set.Icc 0 R → φ r = 0)
    (hbdd : ∀ r ∈ Set.Icc 0 R, |φ r| ≤ B) (X : SystemState N d) (i : Fin N) :
    ‖firstOrderRhs φ X i‖ ≤ R * B := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Fin.elim0 i
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [firstOrderRhs_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
  have hterm : ∀ i' ∈ Finset.univ.erase i, ‖φ ‖X i' - X i‖ • (X i' - X i)‖ ≤ R * B := by
    intro i' _
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hdist : ‖X i' - X i‖ ≤ R
    · have hmem : ‖X i' - X i‖ ∈ Set.Icc 0 R := ⟨norm_nonneg _, hdist⟩
      calc
        |φ ‖X i' - X i‖| * ‖X i' - X i‖ ≤ B * R :=
          mul_le_mul (hbdd _ hmem) hdist (norm_nonneg _) hB
        _ = R * B := mul_comm B R
    · have hnotmem : ‖X i' - X i‖ ∉ Set.Icc 0 R := fun h ↦ hdist h.2
      simp [hsupp _ hnotmem, mul_nonneg hR hB]
  have hsum : ‖∑ i' ∈ Finset.univ.erase i, φ ‖X i' - X i‖ • (X i' - X i)‖ ≤
      ((Finset.univ.erase i).card : ℝ) * (R * B) := by
    calc
      ‖∑ i' ∈ Finset.univ.erase i, φ ‖X i' - X i‖ • (X i' - X i)‖
        ≤ ∑ i' ∈ Finset.univ.erase i, ‖φ ‖X i' - X i‖ • (X i' - X i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i' ∈ Finset.univ.erase i, (R * B) := Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase i).card : ℝ) * (R * B) := by simp
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_erase_le.trans (by simp))
  calc
    (N : ℝ)⁻¹ * ‖∑ i' ∈ Finset.univ.erase i, φ ‖X i' - X i‖ • (X i' - X i)‖
      ≤ (N : ℝ)⁻¹ * (((Finset.univ.erase i).card : ℝ) * (R * B)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (R * B)) := by
        gcongr
    _ = R * B := inv_mul_cancel_left₀ hNpos.ne' (R * B)

/-- Agent-averaged inner product $\langle \mathbf{U}, \mathbf{V} \rangle_{\mathcal{S}} =
\frac{1}{N} \sum_{i=1}^N \langle \mathbf{u}_i, \mathbf{v}_i \rangle$. -/
noncomputable def systemInner {N d : ℕ} (U V : SystemState N d) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, inner ℝ (U i) (V i)

/-- Agent-averaged squared system norm
$\|\mathbf{U}\|_{\mathcal{S}}^2 = \frac{1}{N} \sum_{i=1}^N \|\mathbf{u}_i\|^2$. -/
noncomputable def systemNormSq {N d : ℕ} (U : SystemState N d) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖U i‖ ^ 2

/-- Definitional unfolding of `systemInner`. -/
lemma systemInner_def {N d : ℕ} (U V : SystemState N d) :
    systemInner U V = ((N : ℝ)⁻¹) * ∑ i : Fin N, inner ℝ (U i) (V i) := rfl

/-- Definitional unfolding of `systemNormSq`. -/
lemma systemNormSq_def {N d : ℕ} (U : SystemState N d) :
    systemNormSq U = ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖U i‖ ^ 2 := rfl

/-- Relationship between `systemNormSq` and `systemInner`. -/
lemma systemNormSq_eq_systemInner {N d : ℕ} (U : SystemState N d) :
    systemNormSq U = systemInner U U := by
  simp only [systemNormSq_def, systemInner_def, real_inner_self_eq_norm_sq]

/-- Symmetry of `systemInner`. -/
lemma systemInner_comm {N d : ℕ} (U V : SystemState N d) :
    systemInner U V = systemInner V U := by
  simp only [systemInner_def, real_inner_comm]

/-- Left additivity of `systemInner`. -/
lemma systemInner_add_left {N d : ℕ} (U₁ U₂ V : SystemState N d) :
    systemInner (U₁ + U₂) V = systemInner U₁ V + systemInner U₂ V := by
  simp only [systemInner_def, Pi.add_apply, inner_add_left, Finset.sum_add_distrib, mul_add]

/-- Right additivity of `systemInner`. -/
lemma systemInner_add_right {N d : ℕ} (U V₁ V₂ : SystemState N d) :
    systemInner U (V₁ + V₂) = systemInner U V₁ + systemInner U V₂ := by
  rw [systemInner_comm, systemInner_add_left, systemInner_comm V₁, systemInner_comm V₂]

/-- Left scalar linearity of `systemInner`. -/
lemma systemInner_smul_left {N d : ℕ} (c : ℝ) (U V : SystemState N d) :
    systemInner (c • U) V = c * systemInner U V := by
  simp only [systemInner_def, Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum]
  ring

/-- Right scalar linearity of `systemInner`. -/
lemma systemInner_smul_right {N d : ℕ} (c : ℝ) (U V : SystemState N d) :
    systemInner U (c • V) = c * systemInner U V := by
  rw [systemInner_comm, systemInner_smul_left, systemInner_comm]

/-- Nonnegativity of `systemNormSq`. -/
lemma systemNormSq_nonneg {N d : ℕ} (U : SystemState N d) :
    0 ≤ systemNormSq U := by
  rw [systemNormSq_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Polarization expansion of `systemNormSq (U - V)`. -/
lemma systemNormSq_sub_eq {N d : ℕ} (U V : SystemState N d) :
    systemNormSq (U - V) = systemNormSq U - 2 * systemInner U V + systemNormSq V := by
  simp only [systemNormSq_def, systemInner_def, Pi.sub_apply, norm_sub_sq_real,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Uniform bound on `systemNormSq (firstOrderRhs φ X)` when $\varphi$ is supported on $[0, R]$
and bounded by $B$ on $[0, R]$. -/
theorem systemNormSq_firstOrderRhs_le {N d : ℕ} {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {φ : ℝ → ℝ} (hsupp : ∀ r, r ∉ Set.Icc 0 R → φ r = 0)
    (hbdd : ∀ r ∈ Set.Icc 0 R, |φ r| ≤ B) (X : SystemState N d) :
    systemNormSq (firstOrderRhs φ X) ≤ (R * B) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [systemNormSq_def, sq_nonneg]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [systemNormSq_def]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)), ‖firstOrderRhs φ X i‖ ^ 2 ≤ (R * B) ^ 2 := by
    intro i _
    exact sq_le_sq' (by linarith [norm_nonneg (firstOrderRhs φ X i), mul_nonneg hR hB])
      (norm_firstOrderRhs_apply_le hR hB hsupp hbdd X i)
  calc
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖firstOrderRhs φ X i‖ ^ 2
      ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (R * B) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hNpos.le)
    _ = (R * B) ^ 2 := by
        simp [inv_mul_cancel_left₀ hNpos.ne']

/-! ### 2. Gradient-flow energy potential representation (Section 3.1 Remark) -/

/-- Pairwise potential energy
$E_U(\mathbf{X}) = -\frac{1}{2N} \sum_{i \neq i'} U(\|\mathbf{x}_{i'} - \mathbf{x}_i\|)$. -/
noncomputable def energyPotential {N d : ℕ} (U : ℝ → ℝ) (X : SystemState N d) : ℝ :=
  -((2 * (N : ℝ))⁻¹) * ∑ i : Fin N, ∑ i' ∈ Finset.univ.erase i, U ‖X i' - X i‖

/-- Gradient-flow identity: if $U'(r) = r\,\varphi(r)$ on $(0, \infty)$ and the agents occupy
distinct positions, then the gradient of $E_U$ with respect to $\mathbf{x}_i$ equals
$(\mathbf{f}_\varphi(\mathbf{X}))_i$. -/
theorem hasGradientAt_energyPotential_eq_firstOrderRhs {N d : ℕ} (hN : 0 < N)
    {U φ : ℝ → ℝ} (hU : ∀ r > 0, HasDerivAt U (r * φ r) r)
    {X : SystemState N d} (hsep : ∀ i i' : Fin N, i ≠ i' → X i ≠ X i') (i : Fin N) :
    HasFDerivAt (fun x ↦ energyPotential U (Function.update X i x))
      (innerSL ℝ (firstOrderRhs φ X i)) (X i) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdecomp : ∀ x : AgentState d,
      energyPotential U (Function.update X i x) =
        (-((N : ℝ)⁻¹) * ∑ i' ∈ Finset.univ.erase i, U ‖X i' - x‖) +
        (-((2 * (N : ℝ))⁻¹) *
          ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase j).erase i, U ‖X k - X j‖) := by
    intro x
    unfold energyPotential
    have hsplit_outer :
        ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
            U ‖Function.update X i x k - Function.update X i x j‖ =
          (∑ k ∈ Finset.univ.erase i, U ‖Function.update X i x k - Function.update X i x i‖) +
          ∑ j ∈ Finset.univ.erase i,
            ∑ k ∈ Finset.univ.erase j,
              U ‖Function.update X i x k - Function.update X i x j‖ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hfirst :
        ∑ k ∈ Finset.univ.erase i, U ‖Function.update X i x k - Function.update X i x i‖ =
          ∑ k ∈ Finset.univ.erase i, U ‖X k - x‖ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [Function.update_of_ne hki]
    have hsecond :
        ∑ j ∈ Finset.univ.erase i,
          ∑ k ∈ Finset.univ.erase j, U ‖Function.update X i x k - Function.update X i x j‖ =
          (∑ j ∈ Finset.univ.erase i, U ‖X j - x‖) +
          ∑ j ∈ Finset.univ.erase i,
            ∑ k ∈ (Finset.univ.erase j).erase i, U ‖X k - X j‖ := by
      have hinner : ∀ j ∈ Finset.univ.erase i,
          ∑ k ∈ Finset.univ.erase j, U ‖Function.update X i x k - Function.update X i x j‖ =
            U ‖X j - x‖ +
            ∑ k ∈ (Finset.univ.erase j).erase i, U ‖X k - X j‖ := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have himem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase j) _ himem]
        congr 1
        · simp [Function.update_of_ne hji, norm_sub_rev]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [Function.update_of_ne hki, Function.update_of_ne hji]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    rw [hsplit_outer, hfirst, hsecond]
    ring
  have hfun_eq : (fun x ↦ energyPotential U (Function.update X i x)) =
      fun x ↦ (-((N : ℝ)⁻¹) * ∑ i' ∈ Finset.univ.erase i, U ‖X i' - x‖) +
        (-((2 * (N : ℝ))⁻¹) *
          ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase j).erase i, U ‖X k - X j‖) := by
    ext x
    exact hdecomp x
  rw [hfun_eq]
  have hterm : ∀ i' ∈ Finset.univ.erase i,
      HasFDerivAt (fun x ↦ U ‖X i' - x‖)
        (-(φ ‖X i' - X i‖ • innerSL ℝ (X i' - X i))) (X i) := by
    intro i' hi'
    have hii' : i ≠ i' := (Finset.mem_erase.mp hi').1.symm
    have hne : X i' - X i ≠ 0 := sub_ne_zero.mpr (hsep i i' hii').symm
    have hrpos : 0 < ‖X i' - X i‖ := norm_pos_iff.mpr hne
    have hrsq_ne : ‖X i' - X i‖ ^ 2 ≠ 0 := pow_ne_zero 2 hrpos.ne'
    have hU' : HasDerivAt U (‖X i' - X i‖ * φ ‖X i' - X i‖) (Real.sqrt (‖X i' - X i‖ ^ 2)) := by
      rw [Real.sqrt_sq hrpos.le]
      exact hU ‖X i' - X i‖ hrpos
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖X i' - X i‖)) (‖X i' - X i‖ ^ 2) := by
      convert Real.hasDerivAt_sqrt hrsq_ne using 2
      rw [Real.sqrt_sq hrpos.le]
    have hV : HasDerivAt (fun u ↦ U (Real.sqrt u))
        ((‖X i' - X i‖ * φ ‖X i' - X i‖) * (1 / (2 * ‖X i' - X i‖))) (‖X i' - X i‖ ^ 2) :=
      hU'.comp (‖X i' - X i‖ ^ 2) hsqrt
    have hsub : HasFDerivAt (fun x : AgentState d ↦ X i' - x)
        (0 - ContinuousLinearMap.id ℝ (AgentState d)) (X i) :=
      (hasFDerivAt_const (X i') (X i)).sub (hasFDerivAt_id (X i))
    have hcomp := hV.hasFDerivAt.comp (X i) hsub.norm_sq
    change HasFDerivAt (fun x : AgentState d ↦ U (Real.sqrt (‖X i' - x‖ ^ 2))) _ (X i) at hcomp
    have hfun_eq : (fun x : AgentState d ↦ U (Real.sqrt (‖X i' - x‖ ^ 2))) =
        fun x ↦ U ‖X i' - x‖ := by
      ext x
      rw [Real.sqrt_sq (norm_nonneg _)]
    rw [hfun_eq] at hcomp
    convert hcomp using 2
    ext v
    simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply,
      ContinuousLinearMap.toSpanSingleton_apply, zero_sub, map_neg, smul_eq_mul]
    have hrne : ‖X i' - X i‖ ≠ 0 := hrpos.ne'
    field_simp [hrne]
    ring
  have hsum : HasFDerivAt (fun x ↦ ∑ i' ∈ Finset.univ.erase i, U ‖X i' - x‖)
      (∑ i' ∈ Finset.univ.erase i, -(φ ‖X i' - X i‖ • innerSL ℝ (X i' - X i))) (X i) :=
    HasFDerivAt.fun_sum hterm
  have hscaled := hsum.const_mul (-((N : ℝ)⁻¹))
  have htotal := hscaled.add_const
    (-((2 * (N : ℝ))⁻¹) *
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase j).erase i, U ‖X k - X j‖)
  convert htotal using 1
  ext v
  simp only [firstOrderRhs_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_apply, sum_apply, neg_apply, smul_eq_mul, sum_inner, Finset.sum_neg_distrib]
  ring

/-! ### 3. Multi-species coupled second-order system (Section 2, eq. `total_eqn`) -/

/-- Number of agents $N_\kappa$ belonging to species $\kappa \in \mathrm{Fin}\,K$. -/
def speciesCount {N K : ℕ} (species : Fin N → Fin K) (κ : Fin K) : ℕ :=
  (Finset.univ.filter fun i ↦ species i = κ).card

/-- Coupled single-agent state $(\mathbf{x}_i, \mathbf{v}_i, \zeta_i) \in \mathbb{R}^d \times
\mathbb{R}^d \times \mathbb{R}$ from Section 2. -/
abbrev CoupledAgentState (d : ℕ) := AgentState d × AgentState d × ℝ

/-- Coupled second-order multi-species interaction right-hand side from Section 2. -/
noncomputable def coupledSecondOrderRhs {N K d : ℕ} (species : Fin N → Fin K)
    (mass : Fin N → ℝ)
    (Fv : CoupledAgentState d → AgentState d) (Fzeta : CoupledAgentState d → ℝ)
    (PhiE PhiA Phizeta : Fin K → Fin K → CoupledAgentState d → CoupledAgentState d → ℝ)
    (wE wA : AgentState d → AgentState d → AgentState d)
    (Y : Fin N → CoupledAgentState d) (i : Fin N) :
    AgentState d × AgentState d × ℝ :=
  let nκ := (speciesCount species (species i) : ℝ)
  ( (Y i).2.1,
    (mass i)⁻¹ • (Fv (Y i) + ∑ i' ∈ Finset.univ.erase i,
      nκ⁻¹ • (PhiE (species i) (species i') (Y i) (Y i') • wE (Y i).1 (Y i').1 +
              PhiA (species i) (species i') (Y i) (Y i') • wA (Y i).2.1 (Y i').2.1)),
    Fzeta (Y i) + ∑ i' ∈ Finset.univ.erase i,
      nκ⁻¹ * Phizeta (species i) (species i') (Y i) (Y i') * ((Y i').2.2 - (Y i).2.2) )

/-- Overdamped reduction (Section 2 Remark): when $K = 1$, $F^{\mathbf{v}}(\mathbf{y}_i) =
-\nu \mathbf{v}_i$ ($\nu \neq 0$), $\Phi^A = 0$, $\mathbf{w}^E(\mathbf{x}_i, \mathbf{x}_{i'}) =
\mathbf{x}_{i'} - \mathbf{x}_i$, and $\Phi^E(\mathbf{y}_i, \mathbf{y}_{i'}) =
\varphi(\|\mathbf{x}_{i'} - \mathbf{x}_i\|)$, vanishing acceleration forces
$\mathbf{v}_i = \nu^{-1} (\mathbf{f}_\varphi(\mathbf{X}))_i$. -/
theorem overdamped_reduction_eq_firstOrderRhs {N d : ℕ} {ν : ℝ} (hν : ν ≠ 0)
    (φ : ℝ → ℝ) (Y : Fin N → CoupledAgentState d) (i : Fin N)
    (hstat : (coupledSecondOrderRhs (K := 1) (fun _ ↦ 0) (fun _ ↦ 1)
      (fun y ↦ -ν • y.2.1) (fun _ ↦ 0)
      (fun _ _ y y' ↦ φ ‖y'.1 - y.1‖) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
      (fun x x' ↦ x' - x) (fun _ _ ↦ 0) Y i).2.1 = 0) :
    (Y i).2.1 = ν⁻¹ • firstOrderRhs φ (fun j ↦ (Y j).1) i := by
  have hcount : speciesCount (fun _ : Fin N ↦ (0 : Fin 1)) 0 = N := by
    simp [speciesCount]
  simp only [coupledSecondOrderRhs, hcount, inv_one, one_smul, zero_smul, add_zero] at hstat
  have hsum_eq :
      ∑ i' ∈ Finset.univ.erase i, (N : ℝ)⁻¹ • (φ ‖(Y i').1 - (Y i).1‖ • ((Y i').1 - (Y i).1)) =
        firstOrderRhs φ (fun j ↦ (Y j).1) i := by
    rw [firstOrderRhs_apply, Finset.smul_sum]
  rw [hsum_eq] at hstat
  have hv : ν • (Y i).2.1 = firstOrderRhs φ (fun j ↦ (Y j).1) i := by
    have h1 := congrArg (fun z ↦ ν • (Y i).2.1 + z) hstat
    rw [add_zero] at h1
    rw [← h1, neg_smul, ← add_assoc, add_neg_cancel, zero_add]
  calc
    (Y i).2.1 = (ν⁻¹ * ν) • (Y i).2.1 := by rw [inv_mul_cancel₀ hν, one_smul]
    _ = ν⁻¹ • (ν • (Y i).2.1) := mul_smul _ _ _
    _ = ν⁻¹ • firstOrderRhs φ (fun j ↦ (Y j).1) i := by rw [hv]

/-! ### 4. Heterogeneous agents, stochastic SDE drift, Riemannian & feature-map extensions -/

/-- Heterogeneous multi-species first-order right-hand side. -/
noncomputable def multiSpeciesFirstOrderRhs {N K d : ℕ} (species : Fin N → Fin K)
    (φ : Fin K → Fin K → ℝ → ℝ) (X : SystemState N d) : SystemState N d :=
  fun i ↦ ∑ i' ∈ Finset.univ.erase i,
    ((speciesCount species (species i) : ℝ)⁻¹) •
      (φ (species i) (species i') ‖X i' - X i‖ • (X i' - X i))

/-- Species-weighted squared norm $\|\mathbf{U}\|_{\mathcal{S}'}^2 =
\sum_{i=1}^N \frac{1}{N_{k(i)}} \|\mathbf{u}_i\|^2$. -/
noncomputable def multiSpeciesNormSq {N K d : ℕ} (species : Fin N → Fin K)
    (U : SystemState N d) : ℝ :=
  ∑ i : Fin N, ((speciesCount species (species i) : ℝ)⁻¹) * ‖U i‖ ^ 2

/-- For a single species ($K = 1$), `multiSpeciesFirstOrderRhs` and `multiSpeciesNormSq`
reduce to `firstOrderRhs` and `systemNormSq`. -/
theorem multiSpeciesFirstOrderRhs_single_species {N d : ℕ} (φ : ℝ → ℝ) (X : SystemState N d) :
    multiSpeciesFirstOrderRhs (K := 1) (fun _ ↦ 0) (fun _ _ ↦ φ) X = firstOrderRhs φ X ∧
      multiSpeciesNormSq (K := 1) (fun _ ↦ 0) X = systemNormSq X := by
  have hcount : speciesCount (fun _ : Fin N ↦ (0 : Fin 1)) 0 = N := by
    simp [speciesCount]
  refine ⟨?_, ?_⟩
  · ext i
    simp [multiSpeciesFirstOrderRhs, firstOrderRhs_apply, hcount, Finset.smul_sum]
  · simp [multiSpeciesNormSq, systemNormSq_def, hcount, Finset.mul_sum]

/-- Continuous-time Girsanov-inspired stochastic drift loss functional for a trajectory
$\mathbf{X} : \mathbb{R} \to (\mathbb{R}^d)^N$ with state-dependent inverse-squared diffusion
weights $W_i(\mathbf{x}_i) = \boldsymbol{\Xi}_i(\mathbf{x}_i)^{-2}$. -/
noncomputable def stochasticDriftLoss {N d : ℕ} (T : ℝ)
    (invCovSq : Fin N → AgentState d → AgentState d →L[ℝ] AgentState d)
    (φ : ℝ → ℝ) (X Xdot : ℝ → SystemState N d) : ℝ :=
  (2 * T)⁻¹ * (∫ t in (0 : ℝ)..T,
    ∑ i : Fin N,
      inner ℝ (firstOrderRhs φ (X t) i) (invCovSq i (X t i) (firstOrderRhs φ (X t) i))) -
    T⁻¹ * (∫ t in (0 : ℝ)..T,
      ∑ i : Fin N, inner ℝ (firstOrderRhs φ (X t) i) (invCovSq i (X t i) (Xdot t i)))

/-- Isotropic constant-diffusion specialization (Section 3.3 Remark): when
$\boldsymbol{\Xi}_i(\mathbf{x})^{-2} = \sigma^{-2} I_d$, `stochasticDriftLoss` reduces to the
$\sigma^{-2}$-scaled Euclidean drift objective. -/
theorem stochasticDriftLoss_isotropic {N d : ℕ} {T σ : ℝ}
    (φ : ℝ → ℝ) (X Xdot : ℝ → SystemState N d) :
    stochasticDriftLoss T (fun _ _ ↦ (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (AgentState d))
      φ X Xdot =
    (2 * σ ^ 2 * T)⁻¹ *
      ((∫ t in (0 : ℝ)..T, ∑ i : Fin N, ‖firstOrderRhs φ (X t) i‖ ^ 2) -
       2 * ∫ t in (0 : ℝ)..T, ∑ i : Fin N, inner ℝ (firstOrderRhs φ (X t) i) (Xdot t i)) := by
  have h1 : ∀ t : ℝ, ∑ i : Fin N,
      inner ℝ (firstOrderRhs φ (X t) i)
        (((σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (AgentState d)) (firstOrderRhs φ (X t) i)) =
      (σ ^ 2)⁻¹ * ∑ i : Fin N, ‖firstOrderRhs φ (X t) i‖ ^ 2 := by
    intro t
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← Finset.mul_sum]
  have h2 : ∀ t : ℝ, ∑ i : Fin N,
      inner ℝ (firstOrderRhs φ (X t) i)
        (((σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (AgentState d)) (Xdot t i)) =
      (σ ^ 2)⁻¹ * ∑ i : Fin N, inner ℝ (firstOrderRhs φ (X t) i) (Xdot t i) := by
    intro t
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right, ← Finset.mul_sum]
  unfold stochasticDriftLoss
  simp_rw [h1, h2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Riemannian submanifold first-order right-hand side using geodesic unit tangent directions
$\mathbf{w}^{\mathbf{x}}(\mathbf{x}_i, \mathbf{x}_{i'})$ (Section 3.4). -/
noncomputable def riemannianFirstOrderRhs {N K d : ℕ} (species : Fin N → Fin K)
    (geodDir : AgentState d → AgentState d → AgentState d)
    (φ : Fin K → Fin K → ℝ → ℝ) (X : SystemState N d) : SystemState N d :=
  fun i ↦ ∑ i' ∈ Finset.univ.erase i,
    ((speciesCount species (species i) : ℝ)⁻¹) •
      (φ (species i) (species i') ‖X i' - X i‖ • geodDir (X i) (X i'))

/-- Riemannian empirical loss functional with metric norm squared `metricNormSq` on
$T_{\mathbf{x}_{i,l}^m}\mathcal{M}$ (Section 3.4). -/
noncomputable def riemannianEmpiricalLoss {N K d L M : ℕ} (species : Fin N → Fin K)
    (geodDir : AgentState d → AgentState d → AgentState d)
    (metricNormSq : AgentState d → AgentState d → ℝ)
    (Xobs XdotObs : Fin L → Fin M → SystemState N d)
    (φ : Fin K → Fin K → ℝ → ℝ) : ℝ :=
  ((L * M : ℝ)⁻¹) * ∑ l : Fin L, ∑ m : Fin M,
    ∑ i : Fin N, ((speciesCount species (species i) : ℝ)⁻¹) *
      metricNormSq (Xobs l m i)
        (XdotObs l m i - riemannianFirstOrderRhs species geodDir φ (Xobs l m) i)

/-- Compositional factorized interaction kernel $\Phi(\mathbf{x}_i, \mathbf{x}_{i'}) =
\phi(B \mathbf{z}(\mathbf{x}_i, \mathbf{x}_{i'}))$. -/
def factorizedKernel {D d' : ℕ} {α : Type*} (z : α → α → Fin D → ℝ)
    (B : Matrix (Fin d') (Fin D) ℝ) (φ : (Fin d' → ℝ) → ℝ) (x x' : α) : ℝ :=
  φ (B.mulVec (z x x'))

/-- Dimension $d + d + \binom{d+1}{2} + \binom{d+1}{2} + d^2$ of the second-order polynomial
feature vector $\mathbf{z}(\mathbf{x}_i, \mathbf{x}_{i'})$. -/
def polyFeatureDim (d : ℕ) : ℕ :=
  d + d + d * (d + 1) / 2 + d * (d + 1) / 2 + d * d

/-- Closed-form identity `polyFeatureDim d = 2 * d ^ 2 + 3 * d` (Section 3.5). -/
theorem polyFeatureDim_eq (d : ℕ) : polyFeatureDim d = 2 * d ^ 2 + 3 * d := by
  unfold polyFeatureDim
  have hdiv : 2 * (d * (d + 1) / 2) = d * (d + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
  have hprod : d * (d + 1) = d * d + d := by ring
  rw [sq]
  omega

/-- Two-agent general interaction vector field (`N = 2` specialization of
`\label{eq:first_order}`). -/
noncomputable def twoAgentGeneralRhs {d : ℕ} (Φ : AgentState d → AgentState d → AgentState d)
    (X : SystemState 2 d) : SystemState 2 d :=
  fun i ↦ ((2 : ℝ)⁻¹) • ∑ i' ∈ Finset.univ.erase i, Φ (X i) (X i')

/-- Two-agent exact kernel extraction identity (Section 3.5, eq. 517): for $N = 2$ agents with
$\mathbf{x}_0 \neq \mathbf{x}_1$ and scalar interaction kernel $\Phi$,
$\Phi(\mathbf{x}_0, \mathbf{x}_1) =
  \frac{2\langle \dot{\mathbf{x}}_0, \mathbf{x}_1 - \mathbf{x}_0 \rangle}
    {\|\mathbf{x}_1 - \mathbf{x}_0\|^2}$. -/
theorem twoAgent_kernel_recovery {d : ℕ} (Φ : AgentState d → AgentState d → ℝ)
    {X Xdot : SystemState 2 d} (hne : X 0 ≠ X 1)
    (hode : Xdot = twoAgentGeneralRhs (fun x x' ↦ Φ x x' • (x' - x)) X) :
    Φ (X 0) (X 1) =
      2 * inner ℝ (Xdot 0) (X 1 - X 0) / ‖X 1 - X 0‖ ^ 2 := by
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have h0 : Xdot 0 = ((2 : ℝ)⁻¹) • (Φ (X 0) (X 1) • (X 1 - X 0)) := by
    rw [hode]
    simp [twoAgentGeneralRhs, herase]
  have hnorm_pos : 0 < ‖X 1 - X 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  rw [h0, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [hnorm_pos.ne']

/-- MPLS Step 1 ordinary least-squares objective over linear predictors $\beta \in \mathbb{R}^D$
(Section 3.5). -/
noncomputable def mplsLinearObjective {D Q : ℕ} (z : Fin Q → Fin D → ℝ) (ψ : Fin Q → ℝ)
    (β : Fin D → ℝ) : ℝ :=
  (2 / (Q : ℝ)) * ∑ q : Fin Q, (ψ q - ∑ j : Fin D, β j * z q j) ^ 2

/-- MPLS Step 2 orthogonal residual projection away from $\hat{\beta}$ (Section 3.5). -/
noncomputable def mplsProjectedResidual {D : ℕ} (βhat z : Fin D → ℝ) (ψ : ℝ) :
    (Fin D → ℝ) × ℝ :=
  let ip := ∑ j : Fin D, βhat j * z j
  let nsq := ∑ j : Fin D, βhat j ^ 2
  (fun j ↦ z j - (ip / nsq) * βhat j, ψ - ip)

/-- MPLS Step 3 Gaussian-weighted centered residual (Section 3.5). -/
noncomputable def mplsCenteredResidual {D Q : ℕ} (lam : ℝ) (u : Fin D → ℝ)
    (ztilde : Fin Q → Fin D → ℝ) (r : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  let w : Fin Q → ℝ := fun q' ↦ Real.exp (-lam * ∑ j : Fin D, (ztilde q' j - u j) ^ 2)
  r q - (∑ q' : Fin Q, w q' * r q') / (∑ q' : Fin Q, w q')

/-- MPLS Step 3 slope-perturbation least-squares objective (Section 3.5). -/
noncomputable def mplsSlopeObjective {D Q : ℕ} (lam : ℝ) (u : Fin D → ℝ)
    (ztilde : Fin Q → Fin D → ℝ) (rtilde : Fin Q → ℝ) (p : Fin D → ℝ) : ℝ :=
  let w : Fin Q → ℝ := fun q ↦ Real.exp (-lam * ∑ j : Fin D, (ztilde q j - u j) ^ 2)
  (2 / (Q : ℝ)) * ∑ q : Fin Q, (w q * rtilde q - ∑ j : Fin D, p j * ztilde q j) ^ 2

/-- First-order coupled position–phase dynamical system (`\label{eq:coupled_system_first}`,
Section 3.6). -/
noncomputable def coupledFirstOrderRhs {N K d dE dZ : ℕ} (species : Fin N → Fin K)
    (Fx : AgentState d × ℝ → AgentState d) (Fzeta : AgentState d × ℝ → ℝ)
    (xiE : AgentState d × ℝ → AgentState d × ℝ → Fin dE → ℝ)
    (xiZ : AgentState d × ℝ → AgentState d × ℝ → Fin dZ → ℝ)
    (phiE : Fin K → Fin K → (Fin dE → ℝ) → ℝ)
    (phiZ : Fin K → Fin K → (Fin dZ → ℝ) → ℝ)
    (Y : Fin N → AgentState d × ℝ) (i : Fin N) : AgentState d × ℝ :=
  let nκ := (speciesCount species (species i) : ℝ)
  ( Fx (Y i) + ∑ i' ∈ Finset.univ.erase i,
      nκ⁻¹ • (phiE (species i) (species i') (xiE (Y i) (Y i')) • ((Y i').1 - (Y i).1)),
    Fzeta (Y i) + ∑ i' ∈ Finset.univ.erase i,
      nκ⁻¹ * phiZ (species i) (species i') (xiZ (Y i) (Y i')) * ((Y i').2 - (Y i).2) )

/-- Second-order coupled position–velocity–phase dynamical system
(`\label{eq:coupled_system_second}`, Section 3.6, using the velocity difference
$\mathbf{v}_{i'} - \mathbf{v}_i$ in the alignment term per line 616). -/
noncomputable def coupledSecondOrderPosVelRhs {N K d dE dA dZ : ℕ} (species : Fin N → Fin K)
    (mass : Fin N → ℝ)
    (Fv : CoupledAgentState d → AgentState d) (Fzeta : CoupledAgentState d → ℝ)
    (xiE : CoupledAgentState d → CoupledAgentState d → Fin dE → ℝ)
    (xiA : CoupledAgentState d → CoupledAgentState d → Fin dA → ℝ)
    (xiZ : CoupledAgentState d → CoupledAgentState d → Fin dZ → ℝ)
    (phiE : Fin K → Fin K → (Fin dE → ℝ) → ℝ)
    (phiA : Fin K → Fin K → (Fin dA → ℝ) → ℝ)
    (phiZ : Fin K → Fin K → (Fin dZ → ℝ) → ℝ)
    (Y : Fin N → CoupledAgentState d) (i : Fin N) : CoupledAgentState d :=
  let nκ := (speciesCount species (species i) : ℝ)
  ( (Y i).2.1,
    (mass i)⁻¹ • (Fv (Y i) + ∑ i' ∈ Finset.univ.erase i,
      nκ⁻¹ • (phiE (species i) (species i') (xiE (Y i) (Y i')) • ((Y i').1 - (Y i).1) +
              phiA (species i) (species i') (xiA (Y i) (Y i')) • ((Y i').2.1 - (Y i).2.1))),
    Fzeta (Y i) + ∑ i' ∈ Finset.univ.erase i,
      nκ⁻¹ * phiZ (species i) (species i') (xiZ (Y i) (Y i')) * ((Y i').2.2 - (Y i).2.2) )

end Papers.arxiv_2311_00875
