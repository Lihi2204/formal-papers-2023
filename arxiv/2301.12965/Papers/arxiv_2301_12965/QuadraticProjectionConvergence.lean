module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhai, Hengchao Chen, Qiang Sun,
   "Quadratic Matrix Factorization with Applications to Manifold Learning", arXiv:2301.12965
   (v1), https://arxiv.org/abs/2301.12965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12965.QuadraticProjectionTheory

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Quadratic Projection Convergence and Non-Vacuity Witness

Formalization of strong convexity of `surrogateObj` on `S_α × S_α`, Theorem 1
for the alternating minimization sequence `\eqref{equ:21}`, and a concrete `D = 3, d = 2` witness
for Zhai, Chen, and Sun, *Quadratic Matrix Factorization with Applications to Manifold Learning*
(`arXiv:2301.12965v1`), proved under standard Lean axioms.

## Main declarations

* `surrogateObj_strongConvex`, `surrogateObj_stationary_unique`: `(σ_d(A)^2 / 4)`-strong
  convexity of `g(τ, η)` on `S_α × S_α` under `\eqref{equ:34b}` and uniqueness of stationary
  points on `S_α × S_α`.
* `theorem_1`: positive definiteness and minimum singular value bound on `H_g(τ, η)` for all
  `τ, η ∈ S_α`, plus convergence `(τ_s, η_s) → (τ*, τ*)` to a stationary point of `g` and `h`.
* `nonvacuity_quadraticProjection_dim3_2`: concrete non-degenerate `D = 3, d = 2` witness
  (`B ≠ 0`, `σ_2(A) = 4`) jointly satisfying all hypotheses of `theorem_1`.

## Source correspondence

* `manuscript.tex` (`arXiv:2301.12965v1`), Section `\ref{sec:2.2}` (`\eqref{equ:21}`,
  `\eqref{equ:34b}`, `\eqref{equ:38}`, and Theorem `\ref{thm:2}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12965

open Filter Matrix
open scoped InnerProductSpace Topology

/-! ### 1. Strong Convexity and Stationary-Point Uniqueness on `S_α × S_α` -/

private lemma vecL2Norm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecL2Norm (u + v) ≤ vecL2Norm u + vecL2Norm v := by
  rw [vecL2Norm_eq_euclidean_norm, vecL2Norm_eq_euclidean_norm, vecL2Norm_eq_euclidean_norm]
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private lemma vecL2Norm_smul {ι : Type*} [Fintype ι] (c : ℝ) (u : ι → ℝ) :
    vecL2Norm (c • u) = |c| * vecL2Norm u := by
  rw [vecL2Norm_eq_euclidean_norm, vecL2Norm_eq_euclidean_norm]
  exact norm_smul c (WithLp.toLp 2 u)

private lemma vecL2NormSq_sum_elim {d : ℕ} (u v : Fin d → ℝ) :
    vecL2NormSq (Sum.elim u v) = vecL2NormSq u + vecL2NormSq v := by
  simp [vecL2NormSq_def, Fintype.sum_sum_type]

private lemma abs_apply_le_vecL2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ vecL2Norm v := by
  rw [vecL2Norm_def, vecL2NormSq_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i))

private lemma abs_dotProduct_le_vecL2Norm_mul {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ vecL2Norm u * vecL2Norm v := by
  have h := abs_real_inner_le_norm
    (WithLp.toLp 2 u : EuclideanSpace ℝ ι) (WithLp.toLp 2 v : EuclideanSpace ℝ ι)
  simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm v u,
    ← vecL2Norm_eq_euclidean_norm] using h

private lemma vecL2Norm_segment_le {ι : Type*} [Fintype ι] {u v : ι → ℝ} {alpha t : ℝ}
    (hu : vecL2Norm u ≤ alpha) (hv : vecL2Norm v ≤ alpha)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    vecL2Norm (u + t • (v - u)) ≤ alpha := by
  have hseg : u + t • (v - u) = (1 - t) • u + t • v := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [hseg]
  have hle := (vecL2Norm_add_le ((1 - t) • u) (t • v)).trans_eq
    (by rw [vecL2Norm_smul, vecL2Norm_smul, abs_of_nonneg (sub_nonneg.mpr ht1),
      abs_of_nonneg ht0])
  exact hle.trans (by nlinarith)

private def pairDotCLM {d : ℕ} (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ z.1 ⬝ᵥ w.1 + z.2 ⬝ᵥ w.2
      map_add' := fun u v ↦ by simp [dotProduct_add]; ring
      map_smul' := fun r u ↦ by simp [dotProduct_smul]; ring }

private lemma pairDotCLM_hessSurrogateCLM {D d : ℕ} (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (tau eta : Fin d → ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    pairDotCLM z (hessSurrogateCLM x c A B tau eta z) =
      Sum.elim z.1 z.2 ⬝ᵥ (hessSurrogate x c A B tau eta *ᵥ Sum.elim z.1 z.2) := by
  let w := hessSurrogate x c A B tau eta *ᵥ Sum.elim z.1 z.2
  have hdot : Sum.elim z.1 z.2 ⬝ᵥ w = z.1 ⬝ᵥ (w ∘ Sum.inl) + z.2 ⬝ᵥ (w ∘ Sum.inr) := by
    simp [dotProduct, Fintype.sum_sum_type, w]
  have hwl : w ∘ Sum.inl = gammaMat A B eta *ᵥ z.1 + hessOffDiag x c A B tau eta *ᵥ z.2 := by
    ext i; simp [w, hessSurrogate_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
  have hwr : w ∘ Sum.inr = (hessOffDiag x c A B tau eta)ᵀ *ᵥ z.1 + gammaMat A B tau *ᵥ z.2 := by
    ext i; simp [w, hessSurrogate_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  rw [hdot, hwl, hwr]
  simp only [pairDotCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    hessSurrogateCLM_apply]

/-- Strong convexity of `surrogateObj x c A B` on `S_α × S_α` with parameter `σ_d(A)^2 / 4`
under `\eqref{equ:34b}`. -/
theorem surrogateObj_strongConvex {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B)
    (hσ : 0 < singularValue A d) {alpha : ℝ} (halpha : 0 ≤ alpha)
    (hb : (2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm) * tensorSliceMaxSV B +
        3 * (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 ≤ singularValue A d ^ 2 / 4)
    {p q : (Fin d → ℝ) × (Fin d → ℝ)}
    (hp1 : vecL2Norm p.1 ≤ alpha) (hp2 : vecL2Norm p.2 ≤ alpha)
    (hq1 : vecL2Norm q.1 ≤ alpha) (hq2 : vecL2Norm q.2 ≤ alpha) :
    surrogateObj x c A B p.1 p.2 + gradSurrogateCLM x c A B p.1 p.2 (q - p) +
        (singularValue A d ^ 2 / 8) *
          (vecL2NormSq (q.1 - p.1) + vecL2NormSq (q.2 - p.2)) ≤
      surrogateObj x c A B q.1 q.2 := by
  let z := q - p
  let m := singularValue A d ^ 2 / 4
  let nz := vecL2NormSq z.1 + vecL2NormSq z.2
  let γ : ℝ → (Fin d → ℝ) × (Fin d → ℝ) := fun t ↦ p + t • z
  have hγ : ∀ t : ℝ, HasDerivAt γ z t := fun t ↦ by
    convert ((hasDerivAt_id t).smul_const z).const_add p using 1
    · ext s <;> simp [γ]
    · simp
  have hball : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      vecL2Norm (γ t).1 ≤ alpha ∧ vecL2Norm (γ t).2 ≤ alpha := fun t ⟨ht0, ht1⟩ ↦
    ⟨vecL2Norm_segment_le hp1 hq1 ht0 ht1, vecL2Norm_segment_le hp2 hq2 ht0 ht1⟩
  let ψ : ℝ → ℝ := fun t ↦ gradSurrogateCLM x c A B (γ t).1 (γ t).2 z - m * t * nz
  have hψ : ∀ t : ℝ, HasDerivAt ψ
      (Sum.elim z.1 z.2 ⬝ᵥ (hessSurrogate x c A B (γ t).1 (γ t).2 *ᵥ Sum.elim z.1 z.2) -
        m * nz) t := fun t ↦ by
    have hgrad := ((pairDotCLM z).hasFDerivAt.comp (γ t)
      (hasFDerivAt_gradSurrogate x c A hB (γ t).1 (γ t).2)).comp_hasDerivAt t (hγ t)
    have heq : ((pairDotCLM z) ∘
        (fun r : (Fin d → ℝ) × (Fin d → ℝ) ↦
          (gradSurrogateTau x c A B r.1 r.2, gradSurrogateEta x c A B r.1 r.2))) ∘ γ =
        fun s ↦ gradSurrogateCLM x c A B (γ s).1 (γ s).2 z := by
      ext s
      simp only [Function.comp_apply, pairDotCLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, gradSurrogateCLM_apply, dotProduct_comm]
    rw [heq, ContinuousLinearMap.comp_apply, pairDotCLM_hessSurrogateCLM] at hgrad
    have hm : HasDerivAt (fun s : ℝ ↦ m * s * nz) (m * nz) t := by
      convert ((hasDerivAt_id t).const_mul m).mul_const nz using 1
      · ext s; simp
      · ring
    exact hgrad.sub hm
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hψ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    obtain ⟨ht1, ht2⟩ := hball t ⟨ht.1.le, ht.2.le⟩
    rw [(hψ t).deriv, sub_nonneg]
    dsimp only [nz]
    rw [← vecL2NormSq_sum_elim]
    exact hessSurrogate_quadForm_ge x c A hB hσ halpha ht1 ht2 hb (Sum.elim z.1 z.2)
  let φ : ℝ → ℝ := fun t ↦
    surrogateObj x c A B (γ t).1 (γ t).2 - surrogateObj x c A B p.1 p.2 -
      t * gradSurrogateCLM x c A B p.1 p.2 z - (m / 2) * t ^ 2 * nz
  have hφ : ∀ t : ℝ, HasDerivAt φ
      (gradSurrogateCLM x c A B (γ t).1 (γ t).2 z -
        gradSurrogateCLM x c A B p.1 p.2 z - m * t * nz) t := fun t ↦ by
    have hg := ((hasFDerivAt_surrogateObj x c A hB (γ t).1 (γ t).2).comp_hasDerivAt t (hγ t))
    have hg0 := (hg.sub_const (surrogateObj x c A B p.1 p.2)).sub
      ((hasDerivAt_id t).mul_const (gradSurrogateCLM x c A B p.1 p.2 z))
    have hq : HasDerivAt (fun s : ℝ ↦ (m / 2) * s ^ 2 * nz) (m * t * nz) t := by
      have hpow := ((hasDerivAt_pow 2 t).const_mul (m / 2)).mul_const nz
      convert hpow using 1; ring
    convert hg0.sub hq using 1
    · ext s; simp [φ]
    · simp
  have hφ_mono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hψ_le := hψ_mono (Set.left_mem_Icc.mpr zero_le_one) ⟨ht.1.le, ht.2.le⟩ ht.1.le
    rw [(hφ t).deriv]
    have hψ0 : ψ 0 = gradSurrogateCLM x c A B p.1 p.2 z := by
      simp [ψ, γ]
    have hψt : ψ t = gradSurrogateCLM x c A B (γ t).1 (γ t).2 z - m * t * nz := rfl
    linarith
  have h01 := hφ_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ1 : γ 1 = q := by simp [γ, z]
  have hφ0 : φ 0 = 0 := by simp [φ, hγ0]
  have hφ1 : φ 1 = surrogateObj x c A B q.1 q.2 - surrogateObj x c A B p.1 p.2 -
      gradSurrogateCLM x c A B p.1 p.2 (q - p) - (singularValue A d ^ 2 / 8) * nz := by
    simp only [φ, hγ1, one_mul, one_pow, mul_one, m, z]
    ring
  have hnz_eq : nz = vecL2NormSq (q.1 - p.1) + vecL2NormSq (q.2 - p.2) := rfl
  rw [hnz_eq] at hφ1
  linarith

/-- Uniqueness of first-order stationary points of `surrogateObj` in `S_α × S_α` under
`\eqref{equ:34b}`. -/
theorem surrogateObj_stationary_unique {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B)
    (hσ : 0 < singularValue A d) {alpha : ℝ} (halpha : 0 ≤ alpha)
    (hb : (2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm) * tensorSliceMaxSV B +
        3 * (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 ≤ singularValue A d ^ 2 / 4)
    {p q : (Fin d → ℝ) × (Fin d → ℝ)}
    (hp1 : vecL2Norm p.1 ≤ alpha) (hp2 : vecL2Norm p.2 ≤ alpha)
    (hq1 : vecL2Norm q.1 ≤ alpha) (hq2 : vecL2Norm q.2 ≤ alpha)
    (hpt : gradSurrogateTau x c A B p.1 p.2 = 0) (hpe : gradSurrogateEta x c A B p.1 p.2 = 0)
    (hqt : gradSurrogateTau x c A B q.1 q.2 = 0) (hqe : gradSurrogateEta x c A B q.1 q.2 = 0) :
    p = q := by
  have hpq := surrogateObj_strongConvex x c A hB hσ halpha hb hp1 hp2 hq1 hq2
  have hqp := surrogateObj_strongConvex x c A hB hσ halpha hb hq1 hq2 hp1 hp2
  have hgp : gradSurrogateCLM x c A B p.1 p.2 (q - p) = 0 := by
    simp [gradSurrogateCLM_apply, hpt, hpe]
  have hgq : gradSurrogateCLM x c A B q.1 q.2 (p - q) = 0 := by
    simp [gradSurrogateCLM_apply, hqt, hqe]
  have hsub : vecL2NormSq (p.1 - q.1) = vecL2NormSq (q.1 - p.1) ∧
      vecL2NormSq (p.2 - q.2) = vecL2NormSq (q.2 - p.2) := by
    rw [← neg_sub q.1 p.1, vecL2NormSq_neg, ← neg_sub q.2 p.2, vecL2NormSq_neg]
    exact ⟨rfl, rfl⟩
  rw [hgp, add_zero] at hpq
  rw [hgq, add_zero, hsub.1, hsub.2] at hqp
  have hsum : (singularValue A d ^ 2 / 4) *
      (vecL2NormSq (q.1 - p.1) + vecL2NormSq (q.2 - p.2)) ≤ 0 := by linarith
  have hc : 0 < singularValue A d ^ 2 / 4 := by positivity
  have hnn1 := vecL2NormSq_nonneg (q.1 - p.1)
  have hnn2 := vecL2NormSq_nonneg (q.2 - p.2)
  have h0 : vecL2NormSq (q.1 - p.1) + vecL2NormSq (q.2 - p.2) = 0 :=
    le_antisymm (le_of_mul_le_mul_left (by simpa using hsum) hc) (add_nonneg hnn1 hnn2)
  have h1 : q.1 = p.1 := sub_eq_zero.mp ((vecL2NormSq_eq_zero_iff _).mp (by linarith))
  have h2 : q.2 = p.2 := sub_eq_zero.mp ((vecL2NormSq_eq_zero_iff _).mp (by linarith))
  exact Prod.ext h1.symm h2.symm

/-! ### 2. Alternating Minimization Convergence: Theorem 1 -/

private lemma continuous_vecL2Norm {ι : Type*} [Fintype ι] :
    Continuous (vecL2Norm : (ι → ℝ) → ℝ) := by
  have h : (vecL2Norm : (ι → ℝ) → ℝ) = fun v ↦ Real.sqrt (∑ i : ι, (v i) ^ 2) := by
    ext v; rw [vecL2Norm_def, vecL2NormSq_def]
  rw [h]; fun_prop

private lemma continuous_gradSurrogateTau {D d : ℕ} (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) (B : Fin D → Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ gradSurrogateTau x c A B p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  have h : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ gradSurrogateTau x c A B p.1 p.2 i) =
      fun p ↦ (gammaMat A B p.2 *ᵥ p.1) i - zetaVec x c A B p.2 i := by
    ext p; exact gradSurrogateTau_apply x c A B p.1 p.2 i
  rw [h]
  simp only [gammaMat_def, zetaVec_def, mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, tensorAction_apply, Pi.add_apply, Pi.sub_apply]
  fun_prop

private lemma continuous_gradSurrogateEta {D d : ℕ} (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) (B : Fin D → Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ gradSurrogateEta x c A B p.1 p.2) := by
  have h : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ gradSurrogateEta x c A B p.1 p.2) =
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ gradSurrogateTau x c A B p.1 p.2) ∘
        fun p ↦ (p.2, p.1) := by
    ext p i; exact gradSurrogateEta_apply x c A B p.1 p.2 i
  rw [h]
  exact (continuous_gradSurrogateTau x c A B).comp (continuous_snd.prodMk continuous_fst)

private lemma isCompact_ball_prod {d : ℕ} (alpha : ℝ) :
    IsCompact {p : (Fin d → ℝ) × (Fin d → ℝ) | vecL2Norm p.1 ≤ alpha ∧ vecL2Norm p.2 ≤ alpha} := by
  let S : Set (Fin d → ℝ) := {v | vecL2Norm v ≤ alpha}
  have hS_closed : IsClosed S := isClosed_le continuous_vecL2Norm continuous_const
  let box : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-alpha) alpha
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : S ⊆ box := fun v hv i _ ↦ abs_le.mp ((abs_apply_le_vecL2Norm v i).trans hv)
  have hS : IsCompact S := hbox.of_isClosed_subset hS_closed hsub
  exact (show {p : (Fin d → ℝ) × (Fin d → ℝ) |
    vecL2Norm p.1 ≤ alpha ∧ vecL2Norm p.2 ≤ alpha} = S ×ˢ S from rfl) ▸ hS.prod hS

private lemma tendsto_of_mem_isCompact_of_subseq_eq {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {K : Set X} (hK : IsCompact K) {p : ℕ → X} {N : ℕ}
    (hp : ∀ s ≥ N, p s ∈ K) {z : X}
    (huniq : ∀ {φ : ℕ → ℕ} {a : X}, StrictMono φ → Tendsto (p ∘ φ) atTop (nhds a) → a = z) :
    Tendsto p atTop (nhds z) := by
  by_contra hnt
  rw [Filter.not_tendsto_iff_exists_frequently_notMem] at hnt
  rcases hnt with ⟨U, hU, hfreq⟩
  have hfreq' : ∃ᶠ s in atTop, p s ∉ U ∧ N ≤ s :=
    hfreq.and_eventually (Filter.eventually_ge_atTop N)
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq'
  have hφK : ∀ n, (p ∘ φ) n ∈ K := fun n ↦ hp (φ n) (hφ n).2
  obtain ⟨a, _, ψ, hψ_mono, hψ_lim⟩ := hK.tendsto_subseq hφK
  have ha : a = z := huniq (hφ_mono.comp hψ_mono) hψ_lim
  subst ha
  have hev : ∀ᶠ n in atTop, p (φ (ψ n)) ∈ U := hψ_lim.eventually hU
  rcases hev.exists with ⟨n, hn⟩
  exact (hφ (ψ n)).1 hn

private lemma gradSurrogateTau_eq_zero_of_isMin {D d : ℕ} (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) {B : Fin D → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymTensor B) {tau0 eta0 : Fin d → ℝ}
    (hmin : ∀ u : Fin d → ℝ, surrogateObj x c A B tau0 eta0 ≤ surrogateObj x c A B u eta0) :
    gradSurrogateTau x c A B tau0 eta0 = 0 := by
  have hloc : IsLocalMin (fun u ↦ surrogateObj x c A B u eta0) tau0 :=
    Filter.Eventually.of_forall hmin
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) × (Fin d → ℝ) :=
    (ContinuousLinearMap.id ℝ (Fin d → ℝ)).prod 0
  have hfd : HasFDerivAt (fun u ↦ surrogateObj x c A B u eta0)
      ((gradSurrogateCLM x c A B tau0 eta0).comp L) tau0 := by
    have h1 : HasFDerivAt (fun u : Fin d → ℝ ↦ (u, eta0)) L tau0 :=
      (hasFDerivAt_id tau0).prodMk (hasFDerivAt_const eta0 tau0)
    exact (hasFDerivAt_surrogateObj x c A hB tau0 eta0).comp tau0 h1
  have hz := hloc.hasFDerivAt_eq_zero hfd
  ext i
  rw [gradSurrogateTau_apply, Pi.zero_apply]
  simpa [L, gradSurrogateCLM_apply, dotProduct, Pi.single_apply] using
    congrArg (fun f : (Fin d → ℝ) →L[ℝ] ℝ ↦ f (Pi.single i 1)) hz

private lemma gradSurrogateEta_eq_zero_of_isMin {D d : ℕ} (x c : Fin D → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) {B : Fin D → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymTensor B) {tau0 eta0 : Fin d → ℝ}
    (hmin : ∀ v : Fin d → ℝ, surrogateObj x c A B tau0 eta0 ≤ surrogateObj x c A B tau0 v) :
    gradSurrogateEta x c A B tau0 eta0 = 0 := by
  rw [gradSurrogateEta_def]
  refine gradSurrogateTau_eq_zero_of_isMin x c A hB fun u ↦ ?_
  rw [surrogateObj_symm x c A hB eta0 tau0, surrogateObj_symm x c A hB u tau0]
  exact hmin u

/-- Theorem 1: under `0 < σ_d(A)` and `\eqref{equ:34b}`, `H_g(τ, η)` is
positive definite with `σ_min(H_g(τ, η)) ≥ σ_d(A)^2 / 4` on `S_α × S_α`, and any alternating
minimization sequence eventually in `S_α × S_α` converges to a common point `(τ*, τ*)` which is
stationary for both `g` and `h`. -/
theorem theorem_1 {D d : ℕ} (x c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B)
    (hσ : 0 < singularValue A d) {alpha : ℝ} (halpha : 0 < alpha)
    (hb : (2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm) * tensorSliceMaxSV B +
        3 * (D : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 ≤ singularValue A d ^ 2 / 4)
    {tau eta : ℕ → Fin d → ℝ} (hseq : IsAltMinSeq x c A B tau eta)
    (hball : ∃ N : ℕ, ∀ s : ℕ, N ≤ s → vecL2Norm (tau s) ≤ alpha ∧ vecL2Norm (eta s) ≤ alpha) :
    (∀ tau0 eta0 : Fin d → ℝ, vecL2Norm tau0 ≤ alpha → vecL2Norm eta0 ≤ alpha →
      (hessSurrogate x c A B tau0 eta0).PosDef ∧
        singularValue A d ^ 2 / 4 ≤ minSingularValue (hessSurrogate x c A B tau0 eta0)) ∧
    (∃ tauStar : Fin d → ℝ, vecL2Norm tauStar ≤ alpha ∧
      Tendsto tau atTop (nhds tauStar) ∧ Tendsto eta atTop (nhds tauStar) ∧
      gradSurrogateTau x c A B tauStar tauStar = 0 ∧
      gradSurrogateEta x c A B tauStar tauStar = 0 ∧
      fderiv ℝ (projObj x c A B) tauStar = 0) := by
  refine ⟨fun tau0 eta0 htau0 heta0 ↦
    ⟨posDef_hessSurrogate x c A hB hσ halpha.le htau0 heta0 hb,
      minSingularValue_hessSurrogate_ge x c A hB hσ halpha.le htau0 heta0 hb⟩, ?_⟩
  rcases (isAltMinSeq_iff x c A B tau eta).mp hseq with ⟨_, _, hstep⟩
  have htau_upd : ∀ s : ℕ, tau (s + 1) = altMinUpdate x c A B (eta s) := fun s ↦
    (altMinUpdate_isUniqueMin_left x c A B hσ (tau (s + 1)) (eta s)).2
      ((hstep s).1 (altMinUpdate x c A B (eta s)))
  have heta_upd : ∀ s : ℕ, eta (s + 1) = altMinUpdate x c A B (tau (s + 1)) := fun s ↦
    (altMinUpdate_isUniqueMin_right x c A hB hσ (tau (s + 1)) (eta (s + 1))).2
      ((hstep s).2 (altMinUpdate x c A B (tau (s + 1))))
  have hdrop_tau : ∀ s : ℕ,
      (singularValue A d ^ 2 / 4) * vecL2NormSq (tau s - tau (s + 1)) ≤
        surrogateObj x c A B (tau s) (eta s) -
          surrogateObj x c A B (tau (s + 1)) (eta s) := fun s ↦ by
    rw [htau_upd s, surrogateObj_sub_altMinUpdate x c A B hσ (tau s) (eta s)]
    have hq := gammaMat_quadForm_ge A B (eta s) hσ (tau s - altMinUpdate x c A B (eta s))
    linarith
  have hdrop_eta : ∀ s : ℕ,
      (singularValue A d ^ 2 / 4) * vecL2NormSq (eta s - eta (s + 1)) ≤
        surrogateObj x c A B (tau (s + 1)) (eta s) -
          surrogateObj x c A B (tau (s + 1)) (eta (s + 1)) := fun s ↦ by
    rw [heta_upd s, surrogateObj_symm x c A hB (tau (s + 1)) (eta s),
      surrogateObj_symm x c A hB (tau (s + 1)) (altMinUpdate x c A B (tau (s + 1))),
      surrogateObj_sub_altMinUpdate x c A B hσ (eta s) (tau (s + 1))]
    have hq := gammaMat_quadForm_ge A B (tau (s + 1)) hσ
      (eta s - altMinUpdate x c A B (tau (s + 1)))
    linarith
  let gval : ℕ → ℝ := fun s ↦ surrogateObj x c A B (tau s) (eta s)
  have hg_anti : Antitone gval := antitone_nat_of_succ_le fun s ↦ by
    have h1 := (hstep s).1 (tau s)
    have h2 := (hstep s).2 (eta s)
    exact h2.trans h1
  have hg_bdd : BddBelow (Set.range gval) := ⟨0, by rintro _ ⟨s, rfl⟩; exact surrogateObj_nonneg ..⟩
  have hg_lim : Tendsto gval atTop (nhds (⨅ s, gval s)) := tendsto_atTop_ciInf hg_anti hg_bdd
  have hg_diff : Tendsto (fun s ↦ gval s - gval (s + 1)) atTop (nhds 0) := by
    have hd := hg_lim.sub (hg_lim.comp (tendsto_add_atTop_nat 1))
    rwa [sub_self] at hd
  have hc_pos : 0 < singularValue A d ^ 2 / 4 := by positivity
  have hsq_tau_lim : Tendsto (fun s ↦ vecL2NormSq (tau s - tau (s + 1))) atTop (nhds 0) := by
    have h0 : Tendsto (fun s ↦ (4 / singularValue A d ^ 2) * (gval s - gval (s + 1)))
        atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hg_diff
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun s ↦ vecL2NormSq_nonneg _) fun s ↦ ?_
    have h1 : surrogateObj x c A B (tau (s + 1)) (eta (s + 1)) ≤
        surrogateObj x c A B (tau (s + 1)) (eta s) := (hstep s).2 (eta s)
    have h2 := hdrop_tau s
    have h3 : (singularValue A d ^ 2 / 4) * vecL2NormSq (tau s - tau (s + 1)) ≤
        gval s - gval (s + 1) := by dsimp only [gval]; linarith
    have hc_inv : (4 / singularValue A d ^ 2) * (singularValue A d ^ 2 / 4) = 1 := by
      field_simp [hσ.ne']
    calc vecL2NormSq (tau s - tau (s + 1))
        = (4 / singularValue A d ^ 2) *
            ((singularValue A d ^ 2 / 4) * vecL2NormSq (tau s - tau (s + 1))) := by
          rw [← mul_assoc, hc_inv, one_mul]
      _ ≤ (4 / singularValue A d ^ 2) * (gval s - gval (s + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hsq_eta_lim : Tendsto (fun s ↦ vecL2NormSq (eta s - eta (s + 1))) atTop (nhds 0) := by
    have h0 : Tendsto (fun s ↦ (4 / singularValue A d ^ 2) * (gval s - gval (s + 1)))
        atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hg_diff
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun s ↦ vecL2NormSq_nonneg _) fun s ↦ ?_
    have h1 : surrogateObj x c A B (tau (s + 1)) (eta s) ≤
        surrogateObj x c A B (tau s) (eta s) := (hstep s).1 (tau s)
    have h2 := hdrop_eta s
    have h3 : (singularValue A d ^ 2 / 4) * vecL2NormSq (eta s - eta (s + 1)) ≤
        gval s - gval (s + 1) := by dsimp only [gval]; linarith
    have hc_inv : (4 / singularValue A d ^ 2) * (singularValue A d ^ 2 / 4) = 1 := by
      field_simp [hσ.ne']
    calc vecL2NormSq (eta s - eta (s + 1))
        = (4 / singularValue A d ^ 2) *
            ((singularValue A d ^ 2 / 4) * vecL2NormSq (eta s - eta (s + 1))) := by
          rw [← mul_assoc, hc_inv, one_mul]
      _ ≤ (4 / singularValue A d ^ 2) * (gval s - gval (s + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hdiff_zero : ∀ {u : ℕ → Fin d → ℝ},
      Tendsto (fun s ↦ vecL2NormSq (u s - u (s + 1))) atTop (nhds 0) →
      Tendsto (fun s ↦ u (s + 1) - u s) atTop (nhds 0) := fun {u} hsq ↦ by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hsqrt : Tendsto (fun s ↦ Real.sqrt (vecL2NormSq (u s - u (s + 1)))) atTop (nhds 0) := by
      simpa only [Real.sqrt_zero] using hsq.sqrt
    have habs : Tendsto (fun s ↦ |u (s + 1) i - u s i|) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
        (fun s ↦ abs_nonneg _) fun s ↦ ?_
      have h1 := abs_apply_le_vecL2Norm (u s - u (s + 1)) i
      rwa [vecL2Norm_def, Pi.sub_apply, abs_sub_comm] at h1
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using habs)
  have htau_diff := hdiff_zero hsq_tau_lim
  have heta_diff := hdiff_zero hsq_eta_lim
  have hgrad_tau : ∀ s : ℕ, gradSurrogateTau x c A B (tau (s + 1)) (eta s) = 0 := fun s ↦
    gradSurrogateTau_eq_zero_of_isMin x c A hB (hstep s).1
  have hgrad_eta : ∀ s : ℕ, gradSurrogateEta x c A B (tau (s + 1)) (eta (s + 1)) = 0 := fun s ↦
    gradSurrogateEta_eq_zero_of_isMin x c A hB (hstep s).2
  rcases hball with ⟨N, hN⟩
  let K : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
    {p | vecL2Norm p.1 ≤ alpha ∧ vecL2Norm p.2 ≤ alpha}
  have hK : IsCompact K := isCompact_ball_prod alpha
  let p : ℕ → (Fin d → ℝ) × (Fin d → ℝ) := fun s ↦ (tau s, eta s)
  have hpK : ∀ s ≥ N, p s ∈ K := fun s hs ↦ hN s hs
  have hsubseq_stat : ∀ {φ : ℕ → ℕ} {a : (Fin d → ℝ) × (Fin d → ℝ)},
      StrictMono φ → Tendsto (p ∘ φ) atTop (nhds a) →
      a ∈ K ∧ gradSurrogateTau x c A B a.1 a.2 = 0 ∧
        gradSurrogateEta x c A B a.1 a.2 = 0 ∧ a.1 = a.2 := by
    intro φ a hφ hlim
    have haK : a ∈ K := hK.isClosed.mem_of_tendsto hlim
      ((Filter.eventually_ge_atTop N).mono fun n hn ↦ hpK (φ n) (hn.trans (hφ.id_le n)))
    have hlim_tau : Tendsto (fun n ↦ tau (φ n)) atTop (nhds a.1) :=
      (continuous_fst.tendsto a).comp hlim
    have hlim_eta : Tendsto (fun n ↦ eta (φ n)) atTop (nhds a.2) :=
      (continuous_snd.tendsto a).comp hlim
    have hlim_tau1 : Tendsto (fun n ↦ tau (φ n + 1)) atTop (nhds a.1) := by
      have hsum := hlim_tau.add (htau_diff.comp hφ.tendsto_atTop)
      simpa only [add_zero, Function.comp_apply, add_sub_cancel] using hsum
    have hlim_eta1 : Tendsto (fun n ↦ eta (φ n + 1)) atTop (nhds a.2) := by
      have hsum := hlim_eta.add (heta_diff.comp hφ.tendsto_atTop)
      simpa only [add_zero, Function.comp_apply, add_sub_cancel] using hsum
    have hgt : gradSurrogateTau x c A B a.1 a.2 = 0 := by
      have hlim_g := ((continuous_gradSurrogateTau x c A B).tendsto a).comp
        (by rw [nhds_prod_eq]; exact hlim_tau1.prodMk hlim_eta)
      dsimp only [Function.comp_def] at hlim_g
      have hz : (fun n ↦ gradSurrogateTau x c A B (tau (φ n + 1)) (eta (φ n))) = fun _ ↦ 0 := by
        ext n i; exact congrArg (fun f ↦ f i) (hgrad_tau (φ n))
      rw [hz] at hlim_g
      exact tendsto_nhds_unique hlim_g tendsto_const_nhds
    have hge : gradSurrogateEta x c A B a.1 a.2 = 0 := by
      have hlim_g := ((continuous_gradSurrogateEta x c A B).tendsto a).comp
        (by rw [nhds_prod_eq]; exact hlim_tau1.prodMk hlim_eta1)
      dsimp only [Function.comp_def] at hlim_g
      have hz : (fun n ↦ gradSurrogateEta x c A B (tau (φ n + 1)) (eta (φ n + 1))) =
          fun _ ↦ 0 := by
        ext n i; exact congrArg (fun f ↦ f i) (hgrad_eta (φ n))
      rw [hz] at hlim_g
      exact tendsto_nhds_unique hlim_g tendsto_const_nhds
    have heq : a = (a.2, a.1) := by
      refine surrogateObj_stationary_unique x c A hB hσ halpha.le hb haK.1 haK.2 haK.2 haK.1
        hgt hge ?_ ?_
      · simpa only [gradSurrogateEta_def] using hge
      · simpa only [gradSurrogateEta_def] using hgt
    exact ⟨haK, hgt, hge, congrArg Prod.fst heq⟩
  obtain ⟨a0, _, φ0, hφ0_mono, hφ0_lim⟩ :=
    hK.tendsto_subseq (x := fun n ↦ p (N + n)) fun n ↦ hpK (N + n) (Nat.le_add_right N n)
  have hφ0' : StrictMono (fun n ↦ N + φ0 n) := fun _ _ hij ↦ Nat.add_lt_add_left (hφ0_mono hij) N
  obtain ⟨ha0K, ha0t, ha0e, ha0_eq⟩ := hsubseq_stat hφ0' hφ0_lim
  have huniq : ∀ {φ : ℕ → ℕ} {a : (Fin d → ℝ) × (Fin d → ℝ)},
      StrictMono φ → Tendsto (p ∘ φ) atTop (nhds a) → a = a0 := by
    intro φ a hφ hlim
    obtain ⟨haK, hat, hae, _⟩ := hsubseq_stat hφ hlim
    exact surrogateObj_stationary_unique x c A hB hσ halpha.le hb haK.1 haK.2 ha0K.1 ha0K.2
      hat hae ha0t ha0e
  have hp_lim : Tendsto p atTop (nhds a0) := tendsto_of_mem_isCompact_of_subseq_eq hK hpK huniq
  have htau_lim : Tendsto tau atTop (nhds a0.1) := (continuous_fst.tendsto a0).comp hp_lim
  have heta_lim : Tendsto eta atTop (nhds a0.1) := by
    rw [ha0_eq]; exact (continuous_snd.tendsto a0).comp hp_lim
  have ha0t' : gradSurrogateTau x c A B a0.1 a0.1 = 0 := by
    simpa only [← ha0_eq] using ha0t
  have ha0e' : gradSurrogateEta x c A B a0.1 a0.1 = 0 := by
    simpa only [← ha0_eq] using ha0e
  exact ⟨a0.1, ha0K.1, htau_lim, heta_lim, ha0t', ha0e',
    (hasFDerivAt_projObj_zero_of_surrogateObj x c A hB ha0t' ha0e').2⟩

/-! ### 3. Concrete Non-Degenerate `D = 3, d = 2` Non-Vacuity Witness -/

private lemma singularValue_fin2_const_mul {D : ℕ} {M : Matrix (Fin D) (Fin 2) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hdot : ∀ u v : Fin 2 → ℝ, (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = c ^ 2 * (u ⬝ᵥ v))
    (k : Fin 2) : singularValue M (k + 1) = c := by
  let L := Matrix.toEuclideanLin M
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : ∀ i : Fin 2, (LinearMap.adjoint L ∘ₗ L) (e i) = (c ^ 2 : ℝ) • e i := fun i ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_smul_left,
      starRingEnd_apply, star_trivial]
    have hL : ∀ w : EuclideanSpace ℝ (Fin 2),
        (L w).ofLp = M *ᵥ w.ofLp := fun _ ↦ rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, hL, hL]
    simpa only [smul_eq_mul] using hdot v.ofLp (e i).ofLp
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis L e
    (μ := fun _ ↦ c ^ 2) (fun _ _ _ ↦ le_rfl) he k
  rw [singularValue_def, Nat.add_sub_cancel]
  exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg L k) hc).mp hsq

/-- Joint non-vacuity witness (`D = 3, d = 2`, `B ≠ 0`, `σ_2(A) = 4`) demonstrating that all
hypotheses of `theorem_1` are simultaneously satisfiable for a genuinely quadratic projection. -/
theorem nonvacuity_quadraticProjection_dim3_2 :
    ∃ (x c : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 2) ℝ)
      (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (alpha : ℝ)
      (tau eta : ℕ → Fin 2 → ℝ),
      IsSymTensor B ∧ B ≠ 0 ∧ 0 < singularValue A 2 ∧ 0 < alpha ∧
      (2 * vecL1Norm (x - c) + 4 * alpha * A.rowL2L1Norm) * tensorSliceMaxSV B +
        3 * (3 : ℝ) * alpha ^ 2 * tensorSliceMaxSV B ^ 2 ≤ singularValue A 2 ^ 2 / 4 ∧
      IsAltMinSeq x c A B tau eta ∧
      (∀ s : ℕ, vecL2Norm (tau s) ≤ alpha ∧ vecL2Norm (eta s) ≤ alpha) := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![4, 0], ![0, 4], ![0, 0]]
  let x : Fin 3 → ℝ := ![1 / 8, 0, 0]
  let c : Fin 3 → ℝ := 0
  let B2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 100, 0], ![0, 1 / 100]]
  let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 2 then B2 else 0
  have hB : IsSymTensor B := by
    rw [isSymTensor_iff]
    intro k; fin_cases k
    · change (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 0; simp
    · change (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 0; simp
    · change B2ᵀ = B2; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB_ne : B ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ ↦ f 2 0 0) h0
    norm_num [B, B2] at hval
  have hA_dot : ∀ u v : Fin 2 → ℝ, (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = (4 : ℝ) ^ 2 * (u ⬝ᵥ v) := fun u v ↦ by
    simp [A, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring
  have hA_sv : singularValue A 2 = 4 :=
    singularValue_fin2_const_mul (by norm_num) hA_dot ⟨1, by decide⟩
  have hσ : 0 < singularValue A 2 := by rw [hA_sv]; norm_num
  have hB2_dot : ∀ u v : Fin 2 → ℝ,
      (B2 *ᵥ u) ⬝ᵥ (B2 *ᵥ v) = (1 / 100 : ℝ) ^ 2 * (u ⬝ᵥ v) := fun u v ↦ by
    simp [B2, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hB2_sv : singularValue B2 1 = 1 / 100 :=
    singularValue_fin2_const_mul (by norm_num) hB2_dot ⟨0, by decide⟩
  have hB0_sv : singularValue (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 0 :=
    singularValue_fin2_const_mul le_rfl (fun u v ↦ by simp) ⟨0, by decide⟩
  have hb_val : tensorSliceMaxSV B = 1 / 100 := by
    rw [tensorSliceMaxSV_def]
    simp only [show (0 : ℕ) < 3 by decide, ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
    · fin_cases k
      · simp [B, hB0_sv]
      · simp [B, hB0_sv]
      · simp [B, hB2_sv]
    · simpa [B, hB2_sv] using Finset.le_sup' (fun k : Fin 3 ↦ singularValue (B k) 1)
        (Finset.mem_univ (2 : Fin 3))
  have hrowA : A.rowL2L1Norm = 8 := by
    simp [Matrix.rowL2L1Norm_def, Matrix.rowL2Norm_def, Fin.sum_univ_three, Fin.sum_univ_two, A]
    norm_num
  have hxc : vecL1Norm (x - c) = 1 / 8 := by
    simp [vecL1Norm_def, Fin.sum_univ_three, x, c]
  have hb_cond : (2 * vecL1Norm (x - c) + 4 * (1 : ℝ) * A.rowL2L1Norm) * tensorSliceMaxSV B +
      3 * (3 : ℝ) * (1 : ℝ) ^ 2 * tensorSliceMaxSV B ^ 2 ≤ singularValue A 2 ^ 2 / 4 := by
    rw [hxc, hrowA, hb_val, hA_sv]; norm_num
  obtain ⟨⟨tau, eta⟩, hseq, _⟩ := existsUnique_altMinSeq x c A hB hσ
  have hzeta : ∀ v : Fin 2 → ℝ, zetaVec x c A B v = ![1 / 2, 0] := fun v ↦ by
    ext i; fin_cases i
    · simp [zetaVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
        x, c, A, B, B2]; norm_num
    · simp [zetaVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
        x, c, A, B, B2]
  have hupd_le : ∀ v : Fin 2 → ℝ, vecL2Norm (altMinUpdate x c A B v) ≤ 1 := fun v ↦ by
    let u := altMinUpdate x c A B v
    have hgu : gammaMat A B v *ᵥ u = zetaVec x c A B v := by
      rw [show u = (gammaMat A B v)⁻¹ *ᵥ zetaVec x c A B v from altMinUpdate_def x c A B v,
        Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gammaMat A B v hσ)),
        Matrix.one_mulVec]
    have hq := gammaMat_quadForm_ge A B v hσ u
    rw [hA_sv, hgu, hzeta] at hq
    have hdot := (le_abs_self _).trans (abs_dotProduct_le_vecL2Norm_mul u ![1 / 2, 0])
    have hn12 : vecL2Norm ![(1 / 2 : ℝ), 0] = 1 / 2 := by
      simp [vecL2Norm_def, vecL2NormSq_def]
    rw [hn12] at hdot
    rw [← sq_vecL2Norm] at hq
    have hu_nn := vecL2Norm_nonneg u
    nlinarith
  rcases (isAltMinSeq_iff x c A B tau eta).mp hseq with ⟨ht0, he0, hstep⟩
  have hball : ∀ s : ℕ, vecL2Norm (tau s) ≤ 1 ∧ vecL2Norm (eta s) ≤ 1 := by
    intro s
    induction s with
    | zero => simp [ht0, he0]
    | succ s _ =>
      have ht_eq : tau (s + 1) = altMinUpdate x c A B (eta s) :=
        (altMinUpdate_isUniqueMin_left x c A B hσ (tau (s + 1)) (eta s)).2
          ((hstep s).1 (altMinUpdate x c A B (eta s)))
      have he_eq : eta (s + 1) = altMinUpdate x c A B (tau (s + 1)) :=
        (altMinUpdate_isUniqueMin_right x c A hB hσ (tau (s + 1)) (eta (s + 1))).2
          ((hstep s).2 (altMinUpdate x c A B (tau (s + 1))))
      rw [ht_eq, he_eq]
      exact ⟨hupd_le _, hupd_le _⟩
  exact ⟨x, c, A, B, 1, tau, eta, hB, hB_ne, hσ, one_pos, hb_cond, hseq, hball⟩

end Papers.arxiv_2301_12965
