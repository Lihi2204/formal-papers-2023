module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02733.CollectiveVlasovPoisson
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Infinite-Rank Symmetric Potential Operator for Vlasov-Poisson Collectivisation

Constructs, for every spatial dimension $N \ge 1$, an explicit genuinely infinite-rank symmetric
linear potential operator $\hat{V} : D \to_{\mathbb{R}} C(Q)$ defined on a point-separating
subspace $D \subseteq C^*(Q)$ containing the range of a Hilbert-space embedding
$\iota : \ell^2(\mathbb{N}) \to C^*(Q)$ together with a continuous bilinear pairing
$B : \ell^2(\mathbb{N}) \to_L \ell^2(\mathbb{N}) \to_L \mathbb{R}$, verifying non-vacuity of the
domain-restricted Vlasov-Poisson collectivisation theory
(`hasPhaseVariationalDerivOn_vlasovPoisson`, `gammaMomentMap_collectivisation_vlasovPoisson`)
beyond finite-rank potentials. All theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».cosMode`, `Papers.«arxiv-2308.02733».yNode`,
  `Papers.«arxiv-2308.02733».lpEvalDual`: cosine modes $\cos(2^{-n} q_0)$, Dirac evaluation nodes
  $((n+1)^{-1}, 0, \dots)$, and the weighted $\ell^2(\mathbb{N})$ embedding into $C^*(Q)$.
* `Papers.«arxiv-2308.02733».infPotentialD`, `Papers.«arxiv-2308.02733».infPotentialVhat`,
  `Papers.«arxiv-2308.02733».infPotentialB`: the explicit point-separating domain $D$, symmetric
  infinite-rank operator $\hat{V}$, and bounded bilinear pairing $B$.
* `Papers.«arxiv-2308.02733».exists_infiniteRank_symmetric_potentialOp`: existential summary of the
  infinite-rank symmetric potential operator package.

## Source correspondence

* Section 5 (`\label{sec:exact_reduction}`, lines 506–517): infinite-rank operator-theoretic
  realization of the self-adjoint potential $\hat{V} : D \to C(Q)$ and domain-restricted
  variational derivative hypothesis for Vlasov-Poisson collectivisation.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_02733

open Finset Function MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

private theorem configFunc_sum_apply {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ConfigSpaceFunc N) (q : ConfigSpace N) :
    (∑ i ∈ s, f i) q = ∑ i ∈ s, f i q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a) q + (∑ i ∈ s, f i) q = _
    rw [ih]

/-- Cosine test mode $q \mapsto \cos(2^{-n} q_0) \in C(Q)$. -/
def cosMode {N : ℕ} (hN : 1 ≤ N) (n : ℕ) : ConfigSpaceFunc N :=
  ConfigSpaceFunc.ofContDiff (fun q ↦ Real.cos ((2⁻¹ : ℝ) ^ n * q ⟨0, hN⟩))
    ((Real.contDiff_cos (n := ∞)).comp (contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) ⟨0, hN⟩).contDiff))

@[simp] theorem cosMode_apply {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (q : ConfigSpace N) :
    cosMode hN n q = Real.cos ((2⁻¹ : ℝ) ^ n * q ⟨0, hN⟩) := by rfl

/-- Evaluation node $y_n = ((n + 1)^{-1}, 0, \dots, 0) \in \mathbb{R}^N$. -/
def yNode {N : ℕ} (hN : 1 ≤ N) (n : ℕ) : ConfigSpace N :=
  ((n + 1 : ℕ) : ℝ)⁻¹ • Pi.single ⟨0, hN⟩ (1 : ℝ)

private theorem yNode_mem_closedBall {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    yNode hN n ∈ Metric.closedBall (0 : ConfigSpace N) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, yNode, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hpi : ‖(Pi.single ⟨0, hN⟩ (1 : ℝ) : ConfigSpace N)‖ = 1 := by
    rw [Pi.norm_single, norm_one]
  rw [hpi, mul_one]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)

private theorem summable_lp_eval {N : ℕ} (hN : 1 ≤ N) (x : lp (fun _ : ℕ ↦ ℝ) 2)
    (σ : ConfigSpaceFunc N) :
    Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * x n * σ (yNode hN n) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ConfigSpace N) 1).exists_bound_of_continuousOn
    σ.contMDiff.continuous.continuousOn
  have hs : Summable fun n : ℕ ↦ ‖x‖ * C * (2⁻¹ : ℝ) ^ n := by
    simpa [one_div] using (summable_geometric_two).mul_left (‖x‖ * C)
  refine Summable.of_norm_bounded hs fun n ↦ ?_
  have hxn : ‖x n‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) x n
  have hσn : ‖σ (yNode hN n)‖ ≤ C := hC (yNode hN n) (yNode_mem_closedBall hN n)
  rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  calc
    (2⁻¹ : ℝ) ^ n * ‖x n‖ * ‖σ (yNode hN n)‖
        ≤ (2⁻¹ : ℝ) ^ n * ‖x‖ * C := by gcongr
    _ = ‖x‖ * C * (2⁻¹ : ℝ) ^ n := by ring

/-- Weighted $\ell^2(\mathbb{N}) \to C^*(Q)$ embedding
$x \mapsto \sum_n 2^{-n} x_n \delta_{y_n}$. -/
def lpEvalDual {N : ℕ} (hN : 1 ≤ N) :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] Module.Dual ℝ (ConfigSpaceFunc N) where
  toFun x :=
    { toFun := fun σ ↦ ∑' n : ℕ, (2⁻¹ : ℝ) ^ n * x n * σ (yNode hN n)
      map_add' := fun σ₁ σ₂ ↦ by
        have hadd : (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * x n * (σ₁ + σ₂) (yNode hN n)) =
            fun n ↦ (2⁻¹ : ℝ) ^ n * x n * σ₁ (yNode hN n) +
              (2⁻¹ : ℝ) ^ n * x n * σ₂ (yNode hN n) := funext fun n ↦ by
          change (2⁻¹ : ℝ) ^ n * x n * (σ₁ (yNode hN n) + σ₂ (yNode hN n)) = _
          ring
        rw [hadd]
        exact (summable_lp_eval hN x σ₁).tsum_add (summable_lp_eval hN x σ₂)
      map_smul' := fun c σ ↦ by
        have hsm : (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * x n * (c • σ) (yNode hN n)) =
            fun n ↦ c * ((2⁻¹ : ℝ) ^ n * x n * σ (yNode hN n)) := funext fun n ↦ by
          change (2⁻¹ : ℝ) ^ n * x n * (c * σ (yNode hN n)) = _
          ring
        rw [hsm, tsum_mul_left]; rfl }
  map_add' x y := by
    ext σ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, lp.coeFn_add,
      Pi.add_apply, mul_add, add_mul]
    exact (summable_lp_eval hN x σ).tsum_add (summable_lp_eval hN y σ)
  map_smul' c x := by
    ext σ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * (c * x n) * σ (yNode hN n)) =
        fun n ↦ c * ((2⁻¹ : ℝ) ^ n * x n * σ (yNode hN n)) from funext fun n ↦ by ring,
      tsum_mul_left]

@[simp] theorem lpEvalDual_apply {N : ℕ} (hN : 1 ≤ N) (x : lp (fun _ : ℕ ↦ ℝ) 2)
    (σ : ConfigSpaceFunc N) :
    lpEvalDual hN x σ = ∑' n : ℕ, (2⁻¹ : ℝ) ^ n * x n * σ (yNode hN n) := by rfl

@[simp] theorem lpEvalDual_single_zero {N : ℕ} (hN : 1 ≤ N) :
    lpEvalDual hN (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) = diracConfigDual (yNode hN 0) := by
  ext σ; rw [lpEvalDual_apply, diracConfigDual_apply]
  have hterm (n : ℕ) :
      (2⁻¹ : ℝ) ^ n * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) n * σ (yNode hN n) =
        if n = 0 then σ (yNode hN 0) else 0 := by
    rw [lp.single_apply]
    rcases n with _ | n
    · simp
    · simp
  simp_rw [hterm]
  exact tsum_ite_eq 0 (fun _ ↦ σ (yNode hN 0))

private theorem abs_lpEvalDual_cosMode_le {N : ℕ} (hN : 1 ≤ N) (x : lp (fun _ : ℕ ↦ ℝ) 2)
    (k : ℕ) : |lpEvalDual hN x (cosMode hN k)| ≤ 2 * ‖x‖ := by
  rw [lpEvalDual_apply]
  have hle : ∀ n : ℕ, ‖(2⁻¹ : ℝ) ^ n * x n * cosMode hN k (yNode hN n)‖ ≤
      ‖x‖ * (2⁻¹ : ℝ) ^ n := fun n ↦ by
    rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have hxn : ‖x n‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) x n
    have hcos : ‖cosMode hN k (yNode hN n)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, cosMode_apply]; exact Real.abs_cos_le_one _
    calc
      (2⁻¹ : ℝ) ^ n * ‖x n‖ * ‖cosMode hN k (yNode hN n)‖
          ≤ (2⁻¹ : ℝ) ^ n * ‖x‖ * 1 := by gcongr
      _ = ‖x‖ * (2⁻¹ : ℝ) ^ n := by ring
  have hs_ub : Summable fun n : ℕ ↦ ‖x‖ * (2⁻¹ : ℝ) ^ n := by
    simpa [one_div] using (summable_geometric_two).mul_left ‖x‖
  calc
    |∑' n : ℕ, (2⁻¹ : ℝ) ^ n * x n * cosMode hN k (yNode hN n)|
        = ‖∑' n : ℕ, (2⁻¹ : ℝ) ^ n * x n * cosMode hN k (yNode hN n)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖x‖ * (2⁻¹ : ℝ) ^ n :=
        norm_tsum_le_tsum_norm ((summable_lp_eval hN x _).norm) |>.trans
          (Summable.tsum_le_tsum hle (summable_lp_eval hN x _).norm hs_ub)
    _ = 2 * ‖x‖ := by
        rw [tsum_mul_left, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, tsum_geometric_two]; ring

private def boundedCosModeSubmodule {N : ℕ} (hN : 1 ≤ N) :
    Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)) where
  carrier := {ν | ∃ C : ℝ, ∀ n : ℕ, |ν (cosMode hN n)| ≤ C}
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  add_mem' := by
    rintro ν₁ ν₂ ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    exact ⟨C₁ + C₂, fun n ↦ by
      rw [LinearMap.add_apply]; exact (abs_add_le _ _).trans (add_le_add (h₁ n) (h₂ n))⟩
  smul_mem' := by
    rintro c ν ⟨C, hC⟩
    exact ⟨|c| * C, fun n ↦ by
      rw [LinearMap.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC n) (abs_nonneg c)⟩

private theorem iteratedDeriv_cos_eq (k : ℕ) (x : ℝ) :
    iteratedDeriv k Real.cos x = Real.cos (x + k * (Real.pi / 2)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k Real.cos =
        fun u ↦ Real.cos (u + k * (Real.pi / 2)) from funext ih]
    have h1 : DifferentiableAt ℝ (fun u : ℝ ↦ u + (k : ℝ) * (Real.pi / 2)) x :=
      differentiableAt_id.add_const _
    rw [show (fun u : ℝ ↦ Real.cos (u + (k : ℝ) * (Real.pi / 2))) =
        Real.cos ∘ fun u : ℝ ↦ u + (k : ℝ) * (Real.pi / 2) from rfl,
      deriv_comp x Real.differentiableAt_cos h1, Real.deriv_cos,
      deriv_add_const, deriv_id'', mul_one, ← Real.cos_add_pi_div_two]
    congr 1; push_cast; ring

private theorem norm_iteratedFDeriv_cosMode_le_one {N : ℕ} (hN : 1 ≤ N) (k n : ℕ)
    (q : ConfigSpace N) : ‖iteratedFDeriv ℝ k (cosMode hN n) q‖ ≤ 1 := by
  let e₀ : ConfigSpace N →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨0, hN⟩
  let Ln : ConfigSpace N →L[ℝ] ℝ := ((2⁻¹ : ℝ) ^ n) • e₀
  have he₀ : ‖e₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [e₀] using norm_le_pi_norm v ⟨0, hN⟩
  have hLn : ‖Ln‖ ≤ 1 := by
    calc
      ‖Ln‖ = ‖((2⁻¹ : ℝ) ^ n)‖ * ‖e₀‖ := norm_smul _ _
      _ ≤ (2⁻¹ : ℝ) ^ n * 1 := by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left he₀ (by positivity)
      _ ≤ 1 := by rw [mul_one]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hcomp : (cosMode hN n : ConfigSpace N → ℝ) = Real.cos ∘ Ln :=
    funext fun v ↦ by simp [cosMode_apply, Ln, e₀]
  rw [hcomp]
  have hle := ContinuousLinearMap.norm_iteratedFDeriv_comp_right_le Ln
    (Real.contDiff_cos (n := (∞ : ℕ∞ω))) q (by simp : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hcos : ‖iteratedFDeriv ℝ k Real.cos (Ln q)‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, iteratedDeriv_cos_eq]
    exact Real.abs_cos_le_one _
  exact hle.trans (by
    simpa using mul_le_mul hcos (pow_le_one₀ (norm_nonneg _) hLn) (by positivity) zero_le_one)

private theorem contDiff_weightedCosSeries {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) (C : ℝ)
    (ha : ∀ n, |a n| ≤ C) :
    ContDiff ℝ ∞ (fun q : ConfigSpace N ↦ ∑' n : ℕ, (2⁻¹ : ℝ) ^ n * a n * cosMode hN n q) := by
  have hC_nn : 0 ≤ C := (abs_nonneg (a 0)).trans (ha 0)
  have hv (k : ℕ) (_ : (k : ℕ∞) ≤ ⊤) : Summable (fun n : ℕ ↦ C * (2⁻¹ : ℝ) ^ n) := by
    simpa [one_div] using (summable_geometric_two).mul_left C
  have hbd (k n : ℕ) (q : ConfigSpace N) (_ : (k : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ k (fun x : ConfigSpace N ↦ (2⁻¹ : ℝ) ^ n * a n * cosMode hN n x) q‖ ≤
        C * (2⁻¹ : ℝ) ^ n := by
    have hsm : (fun x : ConfigSpace N ↦ (2⁻¹ : ℝ) ^ n * a n * cosMode hN n x) =
        ((2⁻¹ : ℝ) ^ n * a n) • (cosMode hN n : ConfigSpace N → ℝ) := funext fun x ↦ rfl
    rw [hsm, iteratedFDeriv_const_smul_apply ((cosMode hN n).smooth.of_le (by simp)).contDiffAt,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hcos := norm_iteratedFDeriv_cosMode_le_one hN k n q
    calc
      (2⁻¹ : ℝ) ^ n * |a n| * ‖iteratedFDeriv ℝ k (cosMode hN n) q‖
          ≤ (2⁻¹ : ℝ) ^ n * C * 1 := by gcongr; exact ha n
      _ = C * (2⁻¹ : ℝ) ^ n := by ring
  exact contDiff_tsum (N := (⊤ : ℕ∞))
    (fun n ↦ contDiff_const.mul (cosMode hN n).smooth) hv hbd

/-- Domain $D = \mathrm{range}(\iota) + \mathrm{span}(\{\delta_q\}) \subseteq C^*(Q)$. -/
def infPotentialD {N : ℕ} (hN : 1 ≤ N) : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)) :=
  LinearMap.range (lpEvalDual hN) ⊔ Submodule.span ℝ (Set.range (diracConfigDual (N := N)))

theorem infPotentialD_sep {N : ℕ} (hN : 1 ≤ N) (σ : ConfigSpaceFunc N)
    (hσ : ∀ δn ∈ infPotentialD hN, δn σ = 0) : σ = 0 := by
  ext q
  have hq := hσ (diracConfigDual q)
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self q)))
  rw [diracConfigDual_apply] at hq
  exact hq

theorem lpEvalDual_mem_infPotentialD {N : ℕ} (hN : 1 ≤ N) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpEvalDual hN x ∈ infPotentialD hN :=
  Submodule.mem_sup_left (LinearMap.mem_range_self _ x)

theorem diracConfigDual_mem_infPotentialD {N : ℕ} (hN : 1 ≤ N) (q : ConfigSpace N) :
    diracConfigDual q ∈ infPotentialD hN :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self q))

private theorem infPotentialD_le_bounded {N : ℕ} (hN : 1 ≤ N) :
    infPotentialD hN ≤ boundedCosModeSubmodule hN := by
  refine sup_le ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, rfl⟩; exact ⟨2 * ‖x‖, abs_lpEvalDual_cosMode_le hN x⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨1, fun n ↦ by rw [diracConfigDual_apply, cosMode_apply]; exact Real.abs_cos_le_one _⟩

private theorem infVhat_summ {N : ℕ} (hN : 1 ≤ N) (u : infPotentialD hN) (q : ConfigSpace N) :
    Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) * cosMode hN n q := by
  obtain ⟨Cu, hCu⟩ := infPotentialD_le_bounded hN u.2
  have hCu_nn : 0 ≤ Cu := (abs_nonneg (u.1 (cosMode hN 0))).trans (hCu 0)
  have hs : Summable fun n : ℕ ↦ Cu * (2⁻¹ : ℝ) ^ n := by
    simpa [one_div] using (summable_geometric_two).mul_left Cu
  refine Summable.of_norm_bounded hs fun n ↦ ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, Real.norm_eq_abs]
  have hcos : |cosMode hN n q| ≤ 1 := by rw [cosMode_apply]; exact Real.abs_cos_le_one _
  calc
    (2⁻¹ : ℝ) ^ n * |u.1 (cosMode hN n)| * |cosMode hN n q|
        ≤ (2⁻¹ : ℝ) ^ n * Cu * 1 := by gcongr; exact hCu n
    _ = Cu * (2⁻¹ : ℝ) ^ n := by ring

/-- Symmetric infinite-rank potential operator $\hat{V}(u)(q) =
\sum_n 2^{-n} \langle u, \cos_n \rangle \cos_n(q)$ on `infPotentialD hN`. -/
def infPotentialVhat {N : ℕ} (hN : 1 ≤ N) : infPotentialD hN →ₗ[ℝ] ConfigSpaceFunc N where
  toFun u := ConfigSpaceFunc.ofContDiff
    (fun q ↦ ∑' n : ℕ, (2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) * cosMode hN n q)
    (let C := (infPotentialD_le_bounded hN u.2).choose
     contDiff_weightedCosSeries hN (fun n ↦ u.1 (cosMode hN n)) C
       (infPotentialD_le_bounded hN u.2).choose_spec)
  map_add' u v := by
    ext q
    change (∑' n : ℕ, (2⁻¹ : ℝ) ^ n * (u + v).1 (cosMode hN n) * cosMode hN n q) =
      (∑' n : ℕ, (2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) * cosMode hN n q) +
        (∑' n : ℕ, (2⁻¹ : ℝ) ^ n * v.1 (cosMode hN n) * cosMode hN n q)
    rw [← (infVhat_summ hN u q).tsum_add (infVhat_summ hN v q)]
    refine tsum_congr fun n ↦ ?_; simp only [Submodule.coe_add, LinearMap.add_apply]; ring
  map_smul' c u := by
    ext q
    change (∑' n : ℕ, (2⁻¹ : ℝ) ^ n * (c • u).1 (cosMode hN n) * cosMode hN n q) =
      c * ∑' n : ℕ, (2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) * cosMode hN n q
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    simp only [SetLike.val_smul, LinearMap.smul_apply, smul_eq_mul]; ring

@[simp] theorem infPotentialVhat_apply {N : ℕ} (hN : 1 ≤ N) (u : infPotentialD hN)
    (q : ConfigSpace N) :
    infPotentialVhat hN u q =
      ∑' n : ℕ, (2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) * cosMode hN n q := by rfl

private theorem infOp_pairing_commutes_dual {N : ℕ} (hN : 1 ≤ N) (u v : infPotentialD hN) :
    v.1 (infPotentialVhat hN u) =
      ∑' n : ℕ, (2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) * v.1 (cosMode hN n) := by
  obtain ⟨Cu, hCu⟩ := infPotentialD_le_bounded hN u.2
  have hCu_nn : 0 ≤ Cu := (abs_nonneg (u.1 (cosMode hN 0))).trans (hCu 0)
  let S : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)) :=
    { carrier := {w | (∃ C : ℝ, ∀ n : ℕ, |w (cosMode hN n)| ≤ C) ∧
        w (infPotentialVhat hN u) =
          ∑' n : ℕ, (2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) * w (cosMode hN n)}
      zero_mem' := ⟨⟨0, fun _ ↦ by simp⟩, by simp⟩
      add_mem' := by
        rintro w₁ w₂ ⟨⟨C₁, h₁⟩, hw₁⟩ ⟨⟨C₂, h₂⟩, hw₂⟩
        refine ⟨⟨C₁ + C₂, fun n ↦ by
          rw [LinearMap.add_apply]; exact (abs_add_le _ _).trans (add_le_add (h₁ n) (h₂ n))⟩, ?_⟩
        have hs_b1 : Summable fun n : ℕ ↦ Cu * C₁ * (2⁻¹ : ℝ) ^ n := by
          simpa [one_div] using (summable_geometric_two).mul_left (Cu * C₁)
        have hs1 : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) * w₁ (cosMode hN n) :=
          Summable.of_norm_bounded hs_b1 fun n ↦ by
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
              Real.norm_eq_abs]
            calc
              (2⁻¹ : ℝ) ^ n * |u.1 (cosMode hN n)| * |w₁ (cosMode hN n)|
                  ≤ (2⁻¹ : ℝ) ^ n * Cu * C₁ := by
                    gcongr
                    · exact hCu n
                    · exact h₁ n
              _ = Cu * C₁ * (2⁻¹ : ℝ) ^ n := by ring
        have hs_b2 : Summable fun n : ℕ ↦ Cu * C₂ * (2⁻¹ : ℝ) ^ n := by
          simpa [one_div] using (summable_geometric_two).mul_left (Cu * C₂)
        have hs2 : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) * w₂ (cosMode hN n) :=
          Summable.of_norm_bounded hs_b2 fun n ↦ by
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
              Real.norm_eq_abs]
            calc
              (2⁻¹ : ℝ) ^ n * |u.1 (cosMode hN n)| * |w₂ (cosMode hN n)|
                  ≤ (2⁻¹ : ℝ) ^ n * Cu * C₂ := by
                    gcongr
                    · exact hCu n
                    · exact h₂ n
              _ = Cu * C₂ * (2⁻¹ : ℝ) ^ n := by ring
        rw [LinearMap.add_apply, hw₁, hw₂, ← hs1.tsum_add hs2]
        congr 1; funext n; simp only [LinearMap.add_apply]; ring
      smul_mem' := by
        rintro c w ⟨⟨Cw, hCw⟩, hw⟩
        refine ⟨⟨|c| * Cw, fun n ↦ by
          rw [LinearMap.smul_apply, smul_eq_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hCw n) (abs_nonneg c)⟩, ?_⟩
        rw [LinearMap.smul_apply, smul_eq_mul, hw, ← tsum_mul_left]
        congr 1; funext n; simp only [LinearMap.smul_apply, smul_eq_mul]; ring }
  have hD_S : infPotentialD hN ≤ S := by
    rw [infPotentialD]; refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨y, rfl⟩
      refine ⟨⟨2 * ‖y‖, abs_lpEvalDual_cosMode_le hN y⟩, ?_⟩
      rw [lpEvalDual_apply]
      simp_rw [infPotentialVhat_apply, lpEvalDual_apply]
      have hbd_prod : ∀ p : ℕ × ℕ,
          ‖(2⁻¹ : ℝ) ^ p.1 * y p.1 * ((2⁻¹ : ℝ) ^ p.2 * u.1 (cosMode hN p.2) *
            cosMode hN p.2 (yNode hN p.1))‖ ≤ ((2⁻¹ : ℝ) ^ p.1 * ‖y‖) * ((2⁻¹ : ℝ) ^ p.2 * Cu) :=
        fun ⟨k, n⟩ ↦ by
          rw [norm_mul, norm_mul, norm_mul, norm_mul,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k),
            Real.norm_eq_abs (y k),
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n),
            Real.norm_eq_abs, Real.norm_eq_abs]
          have hyk : |y k| ≤ ‖y‖ := by
            rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) y k
          have hcos : |cosMode hN n (yNode hN k)| ≤ 1 := by
            rw [cosMode_apply]; exact Real.abs_cos_le_one _
          calc
            (2⁻¹ : ℝ) ^ k * |y k| * ((2⁻¹ : ℝ) ^ n * |u.1 (cosMode hN n)| *
                |cosMode hN n (yNode hN k)|)
                ≤ (2⁻¹ : ℝ) ^ k * ‖y‖ * ((2⁻¹ : ℝ) ^ n * Cu * 1) := by
                  gcongr; exact hCu n
            _ = (2⁻¹ : ℝ) ^ k * ‖y‖ * ((2⁻¹ : ℝ) ^ n * Cu) := by ring
      have hsumm : Summable fun p : ℕ × ℕ ↦
          (2⁻¹ : ℝ) ^ p.1 * y p.1 * ((2⁻¹ : ℝ) ^ p.2 * u.1 (cosMode hN p.2) *
            cosMode hN p.2 (yNode hN p.1)) := by
        have h1 : Summable fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k * ‖y‖ := by
          simpa [one_div, mul_comm] using (summable_geometric_two).mul_left ‖y‖
        have h2 : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * Cu := by
          simpa [one_div, mul_comm] using (summable_geometric_two).mul_left Cu
        exact Summable.of_norm_bounded
          (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)) hbd_prod
      have hswap := Summable.tsum_comm'
        (f := fun k n : ℕ ↦ (2⁻¹ : ℝ) ^ k * y k * ((2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) *
          cosMode hN n (yNode hN k)))
        hsumm
        (fun k ↦ by
          have hs : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ k * ‖y‖ * Cu * (2⁻¹ : ℝ) ^ n := by
            simpa [one_div] using (summable_geometric_two).mul_left ((2⁻¹ : ℝ) ^ k * ‖y‖ * Cu)
          refine Summable.of_norm_bounded hs fun n ↦ ?_
          calc
            ‖(2⁻¹ : ℝ) ^ k * y k * ((2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) *
                cosMode hN n (yNode hN k))‖
                ≤ ((2⁻¹ : ℝ) ^ k * ‖y‖) * ((2⁻¹ : ℝ) ^ n * Cu) := hbd_prod ⟨k, n⟩
            _ = (2⁻¹ : ℝ) ^ k * ‖y‖ * Cu * (2⁻¹ : ℝ) ^ n := by ring)
        (fun n ↦ by
          have hs : Summable fun k : ℕ ↦ (2⁻¹ : ℝ) ^ n * Cu * ‖y‖ * (2⁻¹ : ℝ) ^ k := by
            simpa [one_div] using (summable_geometric_two).mul_left ((2⁻¹ : ℝ) ^ n * Cu * ‖y‖)
          refine Summable.of_norm_bounded hs fun k ↦ ?_
          calc
            ‖(2⁻¹ : ℝ) ^ k * y k * ((2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) *
                cosMode hN n (yNode hN k))‖
                ≤ ((2⁻¹ : ℝ) ^ k * ‖y‖) * ((2⁻¹ : ℝ) ^ n * Cu) := hbd_prod ⟨k, n⟩
            _ = (2⁻¹ : ℝ) ^ n * Cu * ‖y‖ * (2⁻¹ : ℝ) ^ k := by ring)
      have hL : (∑' k : ℕ, (2⁻¹ : ℝ) ^ k * y k * ∑' n : ℕ, (2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) *
            cosMode hN n (yNode hN k)) =
          ∑' k : ℕ, ∑' n : ℕ, (2⁻¹ : ℝ) ^ k * y k * ((2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) *
            cosMode hN n (yNode hN k)) :=
        tsum_congr fun k ↦ by rw [← tsum_mul_left]
      have hR : (∑' n : ℕ, (2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) * ∑' k : ℕ, (2⁻¹ : ℝ) ^ k * y k *
            cosMode hN n (yNode hN k)) =
          ∑' n : ℕ, ∑' k : ℕ, (2⁻¹ : ℝ) ^ k * y k * ((2⁻¹ : ℝ) ^ n * u.1 (cosMode hN n) *
            cosMode hN n (yNode hN k)) :=
        tsum_congr fun n ↦ by rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
      rw [hL, hR, hswap]
    · rintro _ ⟨q, rfl⟩
      refine ⟨⟨1, fun n ↦ by
        rw [diracConfigDual_apply, cosMode_apply]; exact Real.abs_cos_le_one _⟩,
        by simp [diracConfigDual_apply]⟩
  exact (hD_S v.2).2

theorem infPotentialVhat_symm {N : ℕ} (hN : 1 ≤ N) (u v : infPotentialD hN) :
    u.1 (infPotentialVhat hN v) = v.1 (infPotentialVhat hN u) := by
  rw [infOp_pairing_commutes_dual hN v u, infOp_pairing_commutes_dual hN u v]
  exact tsum_congr fun n ↦ by ring

/-- Bounded bilinear form $B(x, y) = \langle \iota x, \hat{V}(\iota y) \rangle$ on
$\ell^2(\mathbb{N})$. -/
def infPotentialB {N : ℕ} (hN : 1 ≤ N) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ :=
  let B_lm : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ lpEvalDual hN x
            (infPotentialVhat hN ⟨lpEvalDual hN y, lpEvalDual_mem_infPotentialD hN y⟩)
          map_add' := fun y₁ y₂ ↦ by
            rw [show (⟨lpEvalDual hN (y₁ + y₂), lpEvalDual_mem_infPotentialD hN (y₁ + y₂)⟩ :
                infPotentialD hN) =
                ⟨lpEvalDual hN y₁, lpEvalDual_mem_infPotentialD hN y₁⟩ +
                  ⟨lpEvalDual hN y₂, lpEvalDual_mem_infPotentialD hN y₂⟩ from
                Subtype.ext (map_add (lpEvalDual hN) y₁ y₂),
              map_add, map_add]
          map_smul' := fun c y ↦ by
            rw [show (⟨lpEvalDual hN (c • y), lpEvalDual_mem_infPotentialD hN (c • y)⟩ :
                infPotentialD hN) =
                c • ⟨lpEvalDual hN y, lpEvalDual_mem_infPotentialD hN y⟩ from
                Subtype.ext (map_smul (lpEvalDual hN) c y),
              map_smul, map_smul, RingHom.id_apply] }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add]
      map_smul' := fun c x ↦ by ext y; simp [map_smul] }
  LinearMap.mkContinuous₂ B_lm 8 fun x y ↦ by
    change ‖lpEvalDual hN x
      (infPotentialVhat hN ⟨lpEvalDual hN y, lpEvalDual_mem_infPotentialD hN y⟩)‖ ≤ 8 * ‖x‖ * ‖y‖
    rw [infOp_pairing_commutes_dual hN ⟨lpEvalDual hN y, lpEvalDual_mem_infPotentialD hN y⟩
      ⟨lpEvalDual hN x, lpEvalDual_mem_infPotentialD hN x⟩]
    have hterm (n : ℕ) :
        ‖(2⁻¹ : ℝ) ^ n * lpEvalDual hN y (cosMode hN n) * lpEvalDual hN x (cosMode hN n)‖ ≤
          (4 * ‖x‖ * ‖y‖) * (2⁻¹ : ℝ) ^ n := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
        Real.norm_eq_abs]
      have hx := abs_lpEvalDual_cosMode_le hN x n
      have hy := abs_lpEvalDual_cosMode_le hN y n
      calc
        (2⁻¹ : ℝ) ^ n * |lpEvalDual hN y (cosMode hN n)| * |lpEvalDual hN x (cosMode hN n)|
            ≤ (2⁻¹ : ℝ) ^ n * (2 * ‖y‖) * (2 * ‖x‖) := by gcongr
        _ = (4 * ‖x‖ * ‖y‖) * (2⁻¹ : ℝ) ^ n := by ring
    have hs_ub : Summable fun n : ℕ ↦ (4 * ‖x‖ * ‖y‖) * (2⁻¹ : ℝ) ^ n := by
      simpa [one_div] using (summable_geometric_two).mul_left (4 * ‖x‖ * ‖y‖)
    have hs : Summable fun n : ℕ ↦
        (2⁻¹ : ℝ) ^ n * lpEvalDual hN y (cosMode hN n) * lpEvalDual hN x (cosMode hN n) :=
      Summable.of_norm_bounded hs_ub hterm
    calc
      ‖∑' n : ℕ, (2⁻¹ : ℝ) ^ n * lpEvalDual hN y (cosMode hN n) *
          lpEvalDual hN x (cosMode hN n)‖
          ≤ ∑' n : ℕ, ‖(2⁻¹ : ℝ) ^ n * lpEvalDual hN y (cosMode hN n) *
              lpEvalDual hN x (cosMode hN n)‖ := norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' n : ℕ, (4 * ‖x‖ * ‖y‖) * (2⁻¹ : ℝ) ^ n :=
          Summable.tsum_le_tsum hterm hs.norm hs_ub
      _ = 8 * ‖x‖ * ‖y‖ := by
          rw [tsum_mul_left, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, tsum_geometric_two]; ring

theorem infPotentialB_apply {N : ℕ} (hN : 1 ≤ N) (x y : lp (fun _ : ℕ ↦ ℝ) 2) :
    infPotentialB hN x y = lpEvalDual hN x
      (infPotentialVhat hN ⟨lpEvalDual hN y, lpEvalDual_mem_infPotentialD hN y⟩) := by
  rfl

private theorem tsum_quarter_pow_eq_zero_imp (b : ℕ → ℝ) (C : ℝ)
    (hb : ∀ n : ℕ, |b n| ≤ C * (2⁻¹ : ℝ) ^ n)
    (hm : ∀ m : ℕ, (∑' n : ℕ, b n * ((4⁻¹ : ℝ) ^ n) ^ m) = 0) :
    ∀ n : ℕ, b n = 0 := by
  intro n
  have hC : 0 ≤ C := (abs_nonneg (b 0)).trans (by simpa using hb 0)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hbn
    have hpos : 0 < |b n| := abs_pos.mpr hbn
    have hsum_m (m : ℕ) : Summable (fun k : ℕ ↦ b k * ((4⁻¹ : ℝ) ^ k) ^ m) := by
      have hs : Summable fun k : ℕ ↦ C * (2⁻¹ : ℝ) ^ k := by
        simpa [one_div] using (summable_geometric_two).mul_left C
      refine Summable.of_norm_bounded hs fun k ↦ ?_
      rw [norm_mul, norm_pow, norm_pow, Real.norm_eq_abs,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
      have h4 : ((4⁻¹ : ℝ) ^ k) ^ m ≤ 1 :=
        pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      calc
        |b k| * ((4⁻¹ : ℝ) ^ k) ^ m ≤ (C * (2⁻¹ : ℝ) ^ k) * 1 := by gcongr; exact hb k
        _ = C * (2⁻¹ : ℝ) ^ k := mul_one _
    have htail_eq (m : ℕ) : b n = -∑' k : ℕ, b (k + 1 + n) * ((4⁻¹ : ℝ) ^ (k + 1)) ^ m := by
      have hsplit := (hsum_m m).sum_add_tsum_nat_add n
      rw [hm m] at hsplit
      have hzero : (∑ i ∈ Finset.range n, b i * ((4⁻¹ : ℝ) ^ i) ^ m) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hzero, zero_add] at hsplit
      have hshift : (∑' k : ℕ, b (k + n) * ((4⁻¹ : ℝ) ^ (k + n)) ^ m) =
          ((4⁻¹ : ℝ) ^ n) ^ m * ∑' k : ℕ, b (k + n) * ((4⁻¹ : ℝ) ^ k) ^ m := by
        rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; rw [pow_add, mul_pow]; ring
      rw [hshift] at hsplit
      have hpow_ne : ((4⁻¹ : ℝ) ^ n) ^ m ≠ 0 := by positivity
      have h0 : (∑' k : ℕ, b (k + n) * ((4⁻¹ : ℝ) ^ k) ^ m) = 0 :=
        (mul_eq_zero.mp hsplit).resolve_left hpow_ne
      have hsum_k : Summable (fun k : ℕ ↦ b (k + n) * ((4⁻¹ : ℝ) ^ k) ^ m) := by
        have h := ((hsum_m m).comp_injective (add_left_injective n)).div_const (((4⁻¹ : ℝ) ^ n) ^ m)
        refine h.congr fun k ↦ ?_
        rw [Function.comp_apply, pow_add, mul_pow]; field_simp [hpow_ne]
      have h0' := hsum_k.tsum_eq_zero_add
      simp only [zero_add, pow_zero, one_pow, mul_one] at h0'
      rw [h0] at h0'
      linarith
    have hbound (m : ℕ) (hm1 : 1 ≤ m) :
        |b n| ≤ ((4 / 3 : ℝ) * C) * (4⁻¹ : ℝ) ^ m := by
      rw [htail_eq m, abs_neg]
      have hterm (k : ℕ) : ‖b (k + 1 + n) * ((4⁻¹ : ℝ) ^ (k + 1)) ^ m‖ ≤
          (C * (4⁻¹ : ℝ) ^ m) * (4⁻¹ : ℝ) ^ k := by
        rw [norm_mul, norm_pow, norm_pow, Real.norm_eq_abs,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
        have hb1 : |b (k + 1 + n)| ≤ C :=
          (hb _).trans (mul_le_of_le_one_right hC (pow_le_one₀ (by norm_num) (by norm_num)))
        have h4k : (4⁻¹ : ℝ) ^ (k * m) ≤ (4⁻¹ : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right k hm1)
        calc
          |b (k + 1 + n)| * ((4⁻¹ : ℝ) ^ (k + 1)) ^ m
              = |b (k + 1 + n)| * ((4⁻¹ : ℝ) ^ m * (4⁻¹ : ℝ) ^ (k * m)) := by
                rw [← pow_mul, add_mul, one_mul, pow_add]; ring
          _ ≤ C * ((4⁻¹ : ℝ) ^ m * (4⁻¹ : ℝ) ^ k) := by gcongr
          _ = (C * (4⁻¹ : ℝ) ^ m) * (4⁻¹ : ℝ) ^ k := by ring
      have hsum_t : Summable fun k : ℕ ↦ b (k + 1 + n) * ((4⁻¹ : ℝ) ^ (k + 1)) ^ m :=
        Summable.of_norm_bounded
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (4⁻¹ : ℝ) < 1)).mul_left
            (C * (4⁻¹ : ℝ) ^ m)) hterm
      calc
        |∑' k : ℕ, b (k + 1 + n) * ((4⁻¹ : ℝ) ^ (k + 1)) ^ m|
            ≤ ∑' k : ℕ, ‖b (k + 1 + n) * ((4⁻¹ : ℝ) ^ (k + 1)) ^ m‖ :=
              (Real.norm_eq_abs _).symm.le.trans (norm_tsum_le_tsum_norm hsum_t.norm)
        _ ≤ ∑' k : ℕ, (C * (4⁻¹ : ℝ) ^ m) * (4⁻¹ : ℝ) ^ k :=
              Summable.tsum_le_tsum hterm hsum_t.norm
                ((summable_geometric_of_lt_one (by norm_num)
                  (by norm_num : (4⁻¹ : ℝ) < 1)).mul_left (C * (4⁻¹ : ℝ) ^ m))
        _ = ((4 / 3 : ℝ) * C) * (4⁻¹ : ℝ) ^ m := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have htend : Filter.Tendsto (fun m : ℕ ↦ ((4 / 3 : ℝ) * C) * (4⁻¹ : ℝ) ^ m) Filter.atTop
        (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹)
        (by norm_num : (4⁻¹ : ℝ) < 1)).const_mul ((4 / 3 : ℝ) * C)
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hpos)).exists_forall_of_atTop
    have hm1 := hm (max m 1) (le_max_left m 1)
    have hbd := hbound (max m 1) (le_max_right m 1)
    linarith

private theorem zerosTendstoZero_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hx : ∃ x : ℕ → ℝ, StrictAnti x ∧ (∀ n, 0 < x n) ∧
      Filter.Tendsto x Filter.atTop (𝓝 0) ∧ ∀ n, f (x n) = 0) :
    ∀ k : ℕ, ∃ y : ℕ → ℝ, StrictAnti y ∧ (∀ n, 0 < y n) ∧
      Filter.Tendsto y Filter.atTop (𝓝 0) ∧ ∀ n, iteratedDeriv k f (y n) = 0 := by
  intro k; induction k with
  | zero => simpa using hx
  | succ k ih =>
    obtain ⟨x, hanti, hpos, htend, hzero⟩ := ih
    have hrolle (n : ℕ) : ∃ c ∈ Set.Ioo (x (n + 1)) (x n),
        deriv (iteratedDeriv k f) c = 0 :=
      exists_deriv_eq_zero (hanti (Nat.lt_succ_self n))
        ((hf.continuous_iteratedDeriv k (by simp)).continuousOn)
        (by rw [hzero (n + 1), hzero n])
    choose y hy_mem hy_zero using hrolle
    refine ⟨y, strictAnti_nat_of_succ_lt fun n ↦ ?_, fun n ↦ ?_, ?_, fun n ↦ ?_⟩
    · exact (hy_mem (n + 1)).2.trans (hy_mem n).1
    · exact (hpos (n + 1)).trans (hy_mem n).1
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (htend.comp (Filter.tendsto_add_atTop_nat 1)) htend
        (fun n ↦ (hy_mem n).1.le) (fun n ↦ (hy_mem n).2.le)
    · rw [iteratedDeriv_succ]; exact hy_zero n

private theorem iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (x : ℝ) :
    iteratedDeriv k (fun r ↦ ∑ i ∈ s, f i r) x = ∑ i ∈ s, iteratedDeriv k (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : ContDiffAt ℝ (k : ℕ∞ω) (f a) x :=
      ((hf a (Finset.mem_insert_self a s)).of_le (by simp)).contDiffAt
    have hf_s : ContDiffAt ℝ (k : ℕ∞ω) (fun r ↦ ∑ i ∈ s, f i r) x :=
      ((ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).of_le (by simp)).contDiffAt
    have hfun : (fun r ↦ ∑ i ∈ insert a s, f i r) = f a + fun r ↦ ∑ i ∈ s, f i r :=
      funext fun r ↦ Finset.sum_insert ha
    rw [hfun, iteratedDeriv_add hf_a hf_s, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem eval_cos_sum_eq_zero_imp {s : Finset ℕ} {c : ℕ → ℝ}
    (hzero : ∀ n : ℕ, (∑ j ∈ s, c j * Real.cos ((2⁻¹ : ℝ) ^ n * ((j + 1 : ℕ) : ℝ)⁻¹)) = 0) :
    ∀ j ∈ s, c j = 0 := by
  let y (j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ)⁻¹
  let F : ℝ → ℝ := fun r ↦ ∑ j ∈ s, c j * Real.cos (r * y j)
  have hF_smooth : ContDiff ℝ ∞ F := ContDiff.sum fun j _ ↦
    contDiff_const.mul ((Real.contDiff_cos (n := ∞)).comp (contDiff_id.mul contDiff_const))
  have hz : ∃ x : ℕ → ℝ, StrictAnti x ∧ (∀ n, 0 < x n) ∧
      Filter.Tendsto x Filter.atTop (𝓝 0) ∧ ∀ n, F (x n) = 0 :=
    ⟨fun n ↦ (2⁻¹ : ℝ) ^ n, strictAnti_nat_of_succ_lt fun n ↦ by
      rw [pow_succ]; linarith [show (0 : ℝ) < (2⁻¹ : ℝ) ^ n by positivity],
      fun n ↦ by positivity,
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), hzero⟩
  have hderiv0 (k : ℕ) : iteratedDeriv k F 0 = 0 := by
    obtain ⟨xk, _, _, htk, hzk⟩ := zerosTendstoZero_iteratedDeriv hF_smooth hz k
    have hcont : Filter.Tendsto (fun n ↦ iteratedDeriv k F (xk n)) Filter.atTop
        (𝓝 (iteratedDeriv k F 0)) :=
      ((hF_smooth.continuous_iteratedDeriv k (by simp)).continuousAt).tendsto.comp htk
    have hlim0 : Filter.Tendsto (fun n ↦ iteratedDeriv k F (xk n)) Filter.atTop (𝓝 0) := by
      simp [hzk]
    exact tendsto_nhds_unique hcont hlim0
  have hmoment (m : ℕ) : (∑ j ∈ s, c j * ((y j) ^ 2) ^ m) = 0 := by
    have hF_eval : iteratedDeriv (2 * m) F 0 =
        (-1 : ℝ) ^ m * ∑ j ∈ s, c j * ((y j) ^ 2) ^ m := by
      have hterm (j : ℕ) :
          iteratedDeriv (2 * m) (fun r : ℝ ↦ c j * Real.cos (y j * r)) 0 =
            (-1 : ℝ) ^ m * (c j * ((y j) ^ 2) ^ m) := by
        rw [iteratedDeriv_const_mul_field (c j) (fun r ↦ Real.cos (y j * r)),
          congr_fun (iteratedDeriv_comp_const_mul (Real.contDiff_cos (n := 2 * m)) (y j)) 0,
          mul_zero, iteratedDeriv_cos_eq, zero_add]
        have hcos : Real.cos (((2 * m : ℕ) : ℝ) * (Real.pi / 2)) = (-1 : ℝ) ^ m := by
          rw [show ((2 * m : ℕ) : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi by push_cast; ring,
            Real.cos_nat_mul_pi]
        rw [hcos, pow_mul]; ring
      have hsum_deriv : iteratedDeriv (2 * m) F 0 =
          ∑ j ∈ s, iteratedDeriv (2 * m) (fun r ↦ c j * Real.cos (y j * r)) 0 := by
        have hF' : F = fun r ↦ ∑ j ∈ s, c j * Real.cos (y j * r) := funext fun r ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm r (y j)]
        rw [hF']
        exact iteratedDeriv_finset_sum s (2 * m) (fun j r ↦ c j * Real.cos (y j * r))
          (fun j _ ↦ contDiff_const.mul ((Real.contDiff_cos (n := (∞ : ℕ∞ω))).comp
            (contDiff_const.mul contDiff_id))) 0
      rw [hsum_deriv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hterm j
    have h0 := hderiv0 (2 * m)
    rw [hF_eval] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by simp)
  have hpoly (P : Polynomial ℝ) : (∑ j ∈ s, c j * Polynomial.eval ((y j) ^ 2) P) = 0 := by
    rw [P.as_sum_support]
    have heval (r : ℝ) :
        Polynomial.eval r (∑ m ∈ P.support, Polynomial.monomial m (P.coeff m)) =
          ∑ m ∈ P.support, Polynomial.eval r (Polynomial.monomial m (P.coeff m)) :=
      map_sum (Polynomial.evalRingHom r) _ P.support
    simp_rw [heval, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [Polynomial.eval_monomial, mul_left_comm (c _), ← Finset.mul_sum]
    rw [hmoment m, mul_zero]
  intro i hi
  let P : Polynomial ℝ := ∏ k ∈ s.erase i, (Polynomial.X - Polynomial.C ((y k) ^ 2))
  have hP := hpoly P
  rw [Finset.sum_eq_single i (fun j hj hne ↦ by
      rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hj⟩)
        (by simp), mul_zero]) (fun hni ↦ absurd hi hni)] at hP
  have hPi : Polynomial.eval ((y i) ^ 2) P ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro k hk
    have hne : k ≠ i := (Finset.mem_erase.mp hk).1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    intro heq
    have hinj : y i = y k := by
      have hi0 : 0 ≤ y i := by dsimp [y]; positivity
      have hk0 : 0 ≤ y k := by dsimp [y]; positivity
      nlinarith [sq_nonneg (y i - y k)]
    have hnat : ((i + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := inv_injective hinj
    exact hne.symm (Nat.succ.inj (by exact_mod_cast hnat))
  exact (mul_eq_zero.mp hP).resolve_right hPi

theorem infPotentialVhat_not_finiteDimensional {N : ℕ} (hN : 1 ≤ N) :
    ¬ FiniteDimensional ℝ (LinearMap.range (infPotentialVhat hN)) := by
  intro hfin
  let v : ℕ → LinearMap.range (infPotentialVhat hN) := fun j ↦
    ⟨infPotentialVhat hN ⟨diracConfigDual (yNode hN j), diracConfigDual_mem_infPotentialD hN _⟩,
      LinearMap.mem_range_self _ _⟩
  let d := Module.finrank ℝ (LinearMap.range (infPotentialVhat hN))
  have hlin : LinearIndependent ℝ (fun j : Fin (d + 1) ↦ v j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    let b (n : ℕ) : ℝ :=
      (2⁻¹ : ℝ) ^ n * ∑ j : Fin (d + 1), c j * cosMode hN n (yNode hN j.1)
    have hc_val : (∑ j : Fin (d + 1), c j • (v j.1 : ConfigSpaceFunc N)) = 0 := by
      simpa using congrArg Subtype.val hc
    have hg (t : ℝ) : (∑' n : ℕ, b n * Real.cos ((2⁻¹ : ℝ) ^ n * t)) = 0 := by
      let q : ConfigSpace N := t • Pi.single ⟨0, hN⟩ 1
      have hq0 := congrFun (congrArg (fun f : ConfigSpaceFunc N ↦ (f : ConfigSpace N → ℝ))
        hc_val) q
      have hsum_j : (∑ j : Fin (d + 1), c j * infPotentialVhat hN
          ⟨diracConfigDual (yNode hN j.1), diracConfigDual_mem_infPotentialD hN _⟩ q) = 0 := by
        rw [configFunc_sum_apply] at hq0
        exact hq0
      have hj_summ (j : Fin (d + 1)) : Summable fun n : ℕ ↦
          c j * ((2⁻¹ : ℝ) ^ n * cosMode hN n (yNode hN j.1) * Real.cos ((2⁻¹ : ℝ) ^ n * t)) := by
        have hs : Summable fun n : ℕ ↦ |c j| * (2⁻¹ : ℝ) ^ n := by
          simpa [one_div] using (summable_geometric_two).mul_left |c j|
        refine Summable.of_norm_bounded hs fun n ↦ ?_
        rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (c j),
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n),
          Real.norm_eq_abs, Real.norm_eq_abs, cosMode_apply]
        have h1 := Real.abs_cos_le_one ((2⁻¹ : ℝ) ^ n * (yNode hN j.1) ⟨0, hN⟩)
        have h2 := Real.abs_cos_le_one ((2⁻¹ : ℝ) ^ n * t)
        calc
          |c j| * ((2⁻¹ : ℝ) ^ n * |Real.cos _| * |Real.cos _|)
              ≤ |c j| * ((2⁻¹ : ℝ) ^ n * 1 * 1) := by gcongr
          _ = |c j| * (2⁻¹ : ℝ) ^ n := by ring
      have hV_j (j : Fin (d + 1)) :
          c j * infPotentialVhat hN ⟨diracConfigDual (yNode hN j.1),
              diracConfigDual_mem_infPotentialD hN _⟩ q =
            ∑' n : ℕ, c j * ((2⁻¹ : ℝ) ^ n * cosMode hN n (yNode hN j.1) *
              Real.cos ((2⁻¹ : ℝ) ^ n * t)) := by
        rw [infPotentialVhat_apply, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        rw [diracConfigDual_apply, cosMode_apply]
        simp [q, Pi.single_eq_same]
      simp_rw [hV_j] at hsum_j
      rw [← Summable.tsum_finsetSum (fun j _ ↦ hj_summ j)] at hsum_j
      rw [← hsum_j]; refine tsum_congr fun n ↦ ?_
      simp only [b, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    let Cs : ℝ := ∑ j : Fin (d + 1), |c j|
    have hb_bd (n : ℕ) : |b n| ≤ Cs * (2⁻¹ : ℝ) ^ n := by
      rw [show b n = (2⁻¹ : ℝ) ^ n * ∑ j : Fin (d + 1), c j * cosMode hN n (yNode hN j.1) from
        rfl, abs_mul, abs_of_nonneg (by positivity), mul_comm ((2⁻¹ : ℝ) ^ n)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, cosMode_apply]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hm (m : ℕ) : (∑' n : ℕ, b n * ((4⁻¹ : ℝ) ^ n) ^ m) = 0 := by
      have h_term (k n : ℕ) (t : ℝ) (_ : (k : ℕ∞) ≤ ⊤) :
          ‖iteratedFDeriv ℝ k (fun r : ℝ ↦ b n * Real.cos ((2⁻¹ : ℝ) ^ n * r)) t‖ ≤
            Cs * (2⁻¹ : ℝ) ^ n := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
          iteratedDeriv_const_mul_field (b n) (fun r ↦ Real.cos ((2⁻¹ : ℝ) ^ n * r)),
          congr_fun (iteratedDeriv_comp_const_mul (Real.contDiff_cos (n := k)) ((2⁻¹ : ℝ) ^ n)) t,
          iteratedDeriv_cos_eq, abs_mul (b n), abs_mul (((2⁻¹ : ℝ) ^ n) ^ k), abs_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n)]
        have hpow1 : ((2⁻¹ : ℝ) ^ n) ^ k ≤ 1 := pow_le_one₀ (by positivity)
          (pow_le_one₀ (by norm_num) (by norm_num))
        have hcos1 : |Real.cos ((2⁻¹ : ℝ) ^ n * t + k * (Real.pi / 2))| ≤ 1 :=
          Real.abs_cos_le_one _
        calc
          |b n| * (((2⁻¹ : ℝ) ^ n) ^ k * |Real.cos _|)
              ≤ (Cs * (2⁻¹ : ℝ) ^ n) * (1 * 1) := by
                gcongr; exact hb_bd n
          _ = Cs * (2⁻¹ : ℝ) ^ n := by ring
      have hv_tsum : ∀ (k : ℕ), (k : ℕ∞) ≤ ⊤ → Summable fun n : ℕ ↦ Cs * (2⁻¹ : ℝ) ^ n :=
        fun _ _ ↦ by simpa [one_div] using (summable_geometric_two).mul_left Cs
      have hts := iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞))
        (fun n : ℕ ↦ contDiff_const.mul ((Real.contDiff_cos (n := (∞ : ℕ∞ω))).comp
          (contDiff_const.mul contDiff_id)))
        hv_tsum h_term (le_top : ((2 * m : ℕ) : ℕ∞) ≤ ⊤) 0
      dsimp only [Function.comp_def, id_eq] at hts
      have h0 : iteratedFDeriv ℝ (2 * m) (fun t : ℝ ↦ ∑' n : ℕ, b n * Real.cos ((2⁻¹ : ℝ) ^ n * t))
          0 (fun _ ↦ 1) = 0 := by
        rw [show (fun t : ℝ ↦ ∑' n : ℕ, b n * Real.cos ((2⁻¹ : ℝ) ^ n * t)) = (0 : ℝ → ℝ) from
          funext hg]
        simp
      have hs_norm : Summable fun n : ℕ ↦
          iteratedFDeriv ℝ (2 * m) (fun r : ℝ ↦ b n * Real.cos ((2⁻¹ : ℝ) ^ n * r)) 0 := by
        have hs : Summable fun n : ℕ ↦ Cs * (2⁻¹ : ℝ) ^ n := by
          simpa [one_div] using (summable_geometric_two).mul_left Cs
        exact Summable.of_norm_bounded hs fun n ↦ h_term (2 * m) n 0 le_top
      rw [hts, ContinuousMultilinearMap.tsum_eval hs_norm] at h0
      simp_rw [← iteratedDeriv_eq_iteratedFDeriv] at h0
      have hcalc (n : ℕ) :
          iteratedDeriv (2 * m) (fun r : ℝ ↦ b n * Real.cos ((2⁻¹ : ℝ) ^ n * r)) 0 =
            (-1 : ℝ) ^ m * (b n * ((4⁻¹ : ℝ) ^ n) ^ m) := by
        rw [iteratedDeriv_const_mul_field (b n) (fun r ↦ Real.cos ((2⁻¹ : ℝ) ^ n * r)),
          congr_fun (iteratedDeriv_comp_const_mul (Real.contDiff_cos (n := 2 * m))
            ((2⁻¹ : ℝ) ^ n)) 0,
          mul_zero, iteratedDeriv_cos_eq, zero_add]
        have hcos : Real.cos (((2 * m : ℕ) : ℝ) * (Real.pi / 2)) = (-1 : ℝ) ^ m := by
          rw [show ((2 * m : ℕ) : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi by push_cast; ring,
            Real.cos_nat_mul_pi]
        rw [hcos, mul_comm 2 m, pow_mul ((2⁻¹ : ℝ) ^ n) m 2,
          ← pow_mul ((2⁻¹ : ℝ) ^ n) m 2, ← pow_mul (2⁻¹ : ℝ) n (m * 2),
          show n * (m * 2) = 2 * (n * m) by ring, pow_mul (2⁻¹ : ℝ) 2 (n * m),
          show (2⁻¹ : ℝ) ^ 2 = (4⁻¹ : ℝ) by norm_num, pow_mul (4⁻¹ : ℝ) n m]
        ring
      simp_rw [hcalc, tsum_mul_left] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by simp)
    have hbn0 := tsum_quarter_pow_eq_zero_imp b Cs hb_bd hm
    have hcos0 (n : ℕ) :
        (∑ k ∈ (Finset.univ : Finset (Fin (d + 1))),
          c k * Real.cos ((2⁻¹ : ℝ) ^ n * ((k.1 + 1 : ℕ) : ℝ)⁻¹)) = 0 := by
      have hn := hbn0 n
      dsimp only [b] at hn
      have hsum := (mul_eq_zero.mp hn).resolve_left (by positivity)
      simpa [cosMode_apply, yNode, Pi.single_eq_same] using hsum
    have hz_all := eval_cos_sum_eq_zero_imp (s := Finset.range (d + 1))
      (c := fun k ↦ if hk : k < d + 1 then c ⟨k, hk⟩ else 0) (fun n ↦ by
        rw [← Fin.sum_univ_eq_sum_range (f := fun k ↦ (if hk : k < d + 1 then c ⟨k, hk⟩ else 0) *
          Real.cos ((2⁻¹ : ℝ) ^ n * ((k + 1 : ℕ) : ℝ)⁻¹))]
        have hfun : (fun k : Fin (d + 1) ↦ (if hk : (k : ℕ) < d + 1 then c ⟨k.1, hk⟩ else 0) *
            Real.cos ((2⁻¹ : ℝ) ^ n * ((k.1 + 1 : ℕ) : ℝ)⁻¹)) =
            fun k : Fin (d + 1) ↦ c k * Real.cos ((2⁻¹ : ℝ) ^ n * ((k.1 + 1 : ℕ) : ℝ)⁻¹) :=
          funext fun k ↦ by simp [k.isLt]
        rw [hfun]; exact hcos0 n)
    have hzj := hz_all j.1 (Finset.mem_range.mpr j.2)
    simp only [j.isLt, ↓reduceDIte] at hzj
    exact hzj
  have hle := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

/-- **Infinite-Rank Symmetric Potential Operator**: for every dimension $N \ge 1$, there exists an
infinite-dimensional Hilbert space $E = \ell^2(\mathbb{N})$, a bounded linear map
$\iota : E \to_{\mathbb{R}} C^*(Q)$, a point-separating subspace $D \subseteq C^*(Q)$ containing
$\mathrm{range}(\iota)$, a symmetric linear operator $\hat{V} : D \to_{\mathbb{R}} C(Q)$ with
**infinite-dimensional range** (`¬ FiniteDimensional ℝ (LinearMap.range Vhat)`), and a continuous
bilinear pairing $B : E \to_L E \to_L \mathbb{R}$ matching $\langle \iota x, \hat{V}(\iota y)
\rangle$. -/
theorem exists_infiniteRank_symmetric_potentialOp (N : ℕ) (hN : 1 ≤ N) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (ι : E →ₗ[ℝ] Module.Dual ℝ (ConfigSpaceFunc N))
      (D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)))
      (Vhat : D →ₗ[ℝ] ConfigSpaceFunc N)
      (B : E →L[ℝ] E →L[ℝ] ℝ),
      (∀ σ : ConfigSpaceFunc N, (∀ δn ∈ D, δn σ = 0) → σ = 0) ∧
      (∀ x : E, ι x ∈ D) ∧
      (∀ x y : D, x.1 (Vhat y) = y.1 (Vhat x)) ∧
      (∀ x y : E, ∃ hιy : ι y ∈ D, B x y = ι x (Vhat ⟨ι y, hιy⟩)) ∧
      (¬ FiniteDimensional ℝ (LinearMap.range Vhat)) :=
  ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, lpEvalDual hN, infPotentialD hN,
    infPotentialVhat hN, infPotentialB hN, infPotentialD_sep hN, lpEvalDual_mem_infPotentialD hN,
    infPotentialVhat_symm hN,
    fun x y ↦ ⟨lpEvalDual_mem_infPotentialD hN y, infPotentialB_apply hN x y⟩,
    infPotentialVhat_not_finiteDimensional hN⟩

end Papers.arxiv_2308_02733

end
