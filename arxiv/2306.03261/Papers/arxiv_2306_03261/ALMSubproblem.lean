module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Tan, "On Lagrange multipliers of
   constrained optimization in Hilbert spaces", arXiv:2306.03261,
   https://arxiv.org/abs/2306.03261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2306_03261.Defs
import «Papers».arxiv_2306_03261.StrongConvexity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Classical Augmented Lagrangian Subproblem and Residual Fejér Monotonicity

Existence and uniqueness of classical augmented Lagrangian subproblem minimizers, existence of
classical augmented Lagrangian iterate sequences from any initial multiplier, first-order
optimality characterizations of subproblem iterates, and Fejér monotonicity of the primal
constraint residuals in real Hilbert spaces.

## Main declarations

- `Papers.arxiv_2306_03261.existsUnique_isALMSubproblemMinimizer`: unique global minimizer of the
  augmented Lagrangian subproblem over `U × K`.
- `Papers.arxiv_2306_03261.exists_isALMIterateSeq`: existence of an augmented Lagrangian iterate
  sequence starting from any initial multiplier `lam₀ : X`.
- `Papers.arxiv_2306_03261.alm_stationary_inner` and
  `Papers.arxiv_2306_03261.alm_stationary_u`: primal stationarity `∇θ(u^{k+1}) + S^* λ^{k+1} = 0`
  of augmented Lagrangian iterates.
- `Papers.arxiv_2306_03261.alm_mem_K`, `Papers.arxiv_2306_03261.alm_normal_cone`, and
  `Papers.arxiv_2306_03261.alm_residual_update`: dual normal-cone membership and multiplier
  residual update of augmented Lagrangian iterates.
- `Papers.arxiv_2306_03261.alm_fejer_step`, `Papers.arxiv_2306_03261.alm_residual_norm_sq_le`,
  `Papers.arxiv_2306_03261.alm_residual_norm_le`, and
  `Papers.arxiv_2306_03261.alm_residual_norm_sq_antitone`: Fejér monotonicity of the primal
  feasibility residuals `r^k = S u^k - ζ^k`.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), Appendix A.1–A.2.1: classical augmented Lagrangian method
  `eq:ALM` (Eq. A.3), first-order optimality system `eq:FOD_ALM` (Eq. A.4) and `eq:lambda_zeta`
  (Eq. A.5), and residual Fejér monotonicity `eq:Fejer_m` (Eq. A.6).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology InnerProductSpace Set

public section

section SubproblemExistence

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private noncomputable def almProdFst : WithLp 2 (U × X) →L[ℝ] U :=
  (ContinuousLinearMap.fst ℝ U X).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ U X).toContinuousLinearMap

private noncomputable def almProdSnd : WithLp 2 (U × X) →L[ℝ] X :=
  (ContinuousLinearMap.snd ℝ U X).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ U X).toContinuousLinearMap

private noncomputable def almProdRes (S : U →L[ℝ] X) : WithLp 2 (U × X) →L[ℝ] X :=
  S.comp almProdFst - almProdSnd

private noncomputable def almProdObjective (θ : U → ℝ) (S : U →L[ℝ] X) (β : ℝ) (lam : X)
    (p : WithLp 2 (U × X)) : ℝ :=
  almObjective θ S β lam (WithLp.ofLp p).1 (WithLp.ofLp p).2

private lemma almProdFst_apply (p : WithLp 2 (U × X)) :
    almProdFst (U := U) (X := X) p = (WithLp.ofLp p).1 :=
  rfl

private lemma almProdSnd_apply (p : WithLp 2 (U × X)) :
    almProdSnd (U := U) (X := X) p = (WithLp.ofLp p).2 :=
  rfl

private lemma almProdRes_apply (S : U →L[ℝ] X) (p : WithLp 2 (U × X)) :
    almProdRes S p = S (WithLp.ofLp p).1 - (WithLp.ofLp p).2 :=
  rfl

private lemma almProdObjective_eq (θ : U → ℝ) (S : U →L[ℝ] X) (β : ℝ) (lam : X) :
    almProdObjective θ S β lam = fun p ↦
      θ (almProdFst p) + ⟪lam, almProdRes S p⟫_ℝ + (β / 2) * ‖almProdRes S p‖ ^ 2 := by
  ext p
  simp [almProdObjective, almProdFst_apply, almProdRes_apply]

private lemma hasFDerivAt_almProdObjective {θ : U → ℝ} (hθ : Differentiable ℝ θ)
    (S : U →L[ℝ] X) (β : ℝ) (lam : X) (p : WithLp 2 (U × X)) :
    HasFDerivAt (almProdObjective θ S β lam)
      ((fderiv ℝ θ (almProdFst p)).comp almProdFst +
        (innerSL ℝ lam).comp (almProdRes S) +
        (β / 2) • (2 • (innerSL ℝ (almProdRes S p)).comp (almProdRes S))) p := by
  rw [almProdObjective_eq]
  have h1 : HasFDerivAt (fun q : WithLp 2 (U × X) ↦ θ (almProdFst q))
      ((fderiv ℝ θ (almProdFst p)).comp almProdFst) p :=
    (hθ (almProdFst p)).hasFDerivAt.comp p almProdFst.hasFDerivAt
  have h2 : HasFDerivAt (fun q : WithLp 2 (U × X) ↦ ⟪lam, almProdRes S q⟫_ℝ)
      ((innerSL ℝ lam).comp (almProdRes S)) p :=
    ((innerSL ℝ lam).comp (almProdRes S)).hasFDerivAt
  have h3 : HasFDerivAt (fun q : WithLp 2 (U × X) ↦ (β / 2) * ‖almProdRes S q‖ ^ 2)
      ((β / 2) • (2 • (innerSL ℝ (almProdRes S p)).comp (almProdRes S))) p :=
    ((almProdRes S).hasFDerivAt (x := p)).norm_sq.const_mul (β / 2)
  exact (h1.add h2).add h3

private lemma differentiable_almProdObjective {θ : U → ℝ} (hθ : Differentiable ℝ θ)
    (S : U →L[ℝ] X) (β : ℝ) (lam : X) :
    Differentiable ℝ (almProdObjective θ S β lam) :=
  fun p ↦ (hasFDerivAt_almProdObjective hθ S β lam p).differentiableAt

variable [CompleteSpace U] [CompleteSpace X]

private lemma fderiv_apply_eq_inner_gradient_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x : H} (hf : DifferentiableAt ℝ f x)
    (w : H) : fderiv ℝ f x w = ⟪gradient f x, w⟫_ℝ := by
  have heq := DFunLike.congr_fun (hf.hasFDerivAt.unique hf.hasGradientAt.hasFDerivAt) w
  rwa [toDual_apply_apply] at heq

private lemma inner_gradient_almProdObjective {θ : U → ℝ} (hθ : Differentiable ℝ θ)
    (S : U →L[ℝ] X) (β : ℝ) (lam : X) (p w : WithLp 2 (U × X)) :
    ⟪gradient (almProdObjective θ S β lam) p, w⟫_ℝ =
      ⟪gradient θ (almProdFst p), almProdFst w⟫_ℝ +
        ⟪lam + β • almProdRes S p, almProdRes S w⟫_ℝ := by
  have hf := hasFDerivAt_almProdObjective hθ S β lam p
  have hg := (differentiable_almProdObjective hθ S β lam p).hasGradientAt.hasFDerivAt
  have hw := DFunLike.congr_fun (hg.unique hf) w
  rw [toDual_apply_apply] at hw
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, innerSL_apply_apply] at hw
  rw [fderiv_apply_eq_inner_gradient_local (hθ (almProdFst p)) (almProdFst w)] at hw
  rw [hw, inner_add_left, real_inner_smul_left]
  ring

private lemma isStronglyConvexGrad_almProdObjective {c₀ β : ℝ} {θ : U → ℝ}
    (hc₀ : 0 < c₀) (hβ : 0 < β) (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ)
    (S : U →L[ℝ] X) (lam : X) :
    IsStronglyConvexGrad (min (β / 2) (c₀ / (2 * ‖S‖ ^ 2 + 1)))
      (almProdObjective θ S β lam) := by
  let γ : ℝ := min (β / 2) (c₀ / (2 * ‖S‖ ^ 2 + 1))
  have hγ_pos : 0 < γ := by positivity
  have hγ_β : 2 * γ ≤ β := by
    have hle : γ ≤ β / 2 := min_le_left _ _
    linarith
  have hγ_c₀ : γ * (2 * ‖S‖ ^ 2 + 1) ≤ c₀ := by
    have hle : γ ≤ c₀ / (2 * ‖S‖ ^ 2 + 1) := min_le_right _ _
    exact (le_div_iff₀ (by positivity)).mp hle
  rw [isStronglyConvexGrad_iff]
  intro p q
  rw [isStronglyConvexGrad_iff] at hsc
  have hdiff : ⟪p - q, gradient (almProdObjective θ S β lam) p -
        gradient (almProdObjective θ S β lam) q⟫_ℝ =
      ⟪almProdFst p - almProdFst q,
        gradient θ (almProdFst p) - gradient θ (almProdFst q)⟫_ℝ +
        β * ‖almProdRes S p - almProdRes S q‖ ^ 2 := by
    rw [inner_sub_right, real_inner_comm _ (p - q), real_inner_comm _ (p - q),
      inner_gradient_almProdObjective hθ S β lam p (p - q),
      inner_gradient_almProdObjective hθ S β lam q (p - q)]
    have hfst : almProdFst (p - q) = almProdFst p - almProdFst q := map_sub almProdFst p q
    have hres : almProdRes S (p - q) = almProdRes S p - almProdRes S q :=
      map_sub (almProdRes S) p q
    rw [hfst, hres]
    have h1 : ⟪gradient θ (almProdFst p), almProdFst p - almProdFst q⟫_ℝ -
        ⟪gradient θ (almProdFst q), almProdFst p - almProdFst q⟫_ℝ =
        ⟪almProdFst p - almProdFst q,
          gradient θ (almProdFst p) - gradient θ (almProdFst q)⟫_ℝ := by
      rw [← inner_sub_left, real_inner_comm]
    have h2 : ⟪lam + β • almProdRes S p, almProdRes S p - almProdRes S q⟫_ℝ -
        ⟪lam + β • almProdRes S q, almProdRes S p - almProdRes S q⟫_ℝ =
        β * ‖almProdRes S p - almProdRes S q‖ ^ 2 := by
      rw [← inner_sub_left]
      have hsub : (lam + β • almProdRes S p) - (lam + β • almProdRes S q) =
          β • (almProdRes S p - almProdRes S q) := by
        rw [add_sub_add_left_eq_sub, ← smul_sub]
      rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith
  rw [hdiff]
  let δu : U := almProdFst p - almProdFst q
  let δζ : X := almProdSnd p - almProdSnd q
  have hres_eq : almProdRes S p - almProdRes S q = S δu - δζ := by
    have hpq : almProdRes S p - almProdRes S q = almProdRes S (p - q) :=
      (map_sub (almProdRes S) p q).symm
    have hdu : δu = almProdFst (p - q) := (map_sub almProdFst p q).symm
    have hdz : δζ = almProdSnd (p - q) := (map_sub almProdSnd p q).symm
    rw [hpq, hdu, hdz]
    rfl
  have hnorm_pq : ‖p - q‖ ^ 2 = ‖δu‖ ^ 2 + ‖δζ‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hζ_bound : ‖δζ‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 * ‖δu‖ ^ 2 + 2 * ‖S δu - δζ‖ ^ 2 := by
    have htri : ‖δζ‖ ≤ ‖S‖ * ‖δu‖ + ‖S δu - δζ‖ := by
      calc
        ‖δζ‖ = ‖S δu - (S δu - δζ)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖S δu‖ + ‖S δu - δζ‖ := norm_sub_le _ _
        _ ≤ ‖S‖ * ‖δu‖ + ‖S δu - δζ‖ := by gcongr; exact S.le_opNorm δu
    have hsq1 : ‖δζ‖ ^ 2 ≤ (‖S‖ * ‖δu‖ + ‖S δu - δζ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : 0 ≤ (‖S‖ * ‖δu‖ - ‖S δu - δζ‖) ^ 2 := sq_nonneg _
    linarith
  have hstep1 : γ * (‖δu‖ ^ 2 + ‖δζ‖ ^ 2) ≤
      (γ * (2 * ‖S‖ ^ 2 + 1)) * ‖δu‖ ^ 2 + (2 * γ) * ‖S δu - δζ‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hζ_bound hγ_pos.le
    linarith
  have hstep2 : (γ * (2 * ‖S‖ ^ 2 + 1)) * ‖δu‖ ^ 2 ≤ c₀ * ‖δu‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hγ_c₀ (sq_nonneg _)
  have hstep3 : (2 * γ) * ‖S δu - δζ‖ ^ 2 ≤ β * ‖S δu - δζ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hγ_β (sq_nonneg _)
  have hmon : c₀ * ‖δu‖ ^ 2 ≤
      ⟪almProdFst p - almProdFst q,
        gradient θ (almProdFst p) - gradient θ (almProdFst q)⟫_ℝ :=
    hsc (almProdFst p) (almProdFst q)
  rw [hnorm_pq, hres_eq]
  linarith

/-- Unique global minimizer attainment for the classical augmented Lagrangian subproblem
`min_{(u, ζ) ∈ U × K} L_β(u, ζ; lam)` when `c₀ > 0`, `β > 0`, and `K` is nonempty, closed, and
convex. -/
theorem existsUnique_isALMSubproblemMinimizer {c₀ β : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X}
    {K : Set X} (hc₀ : 0 < c₀) (hβ : 0 < β) (hK_ne : K.Nonempty) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ)
    (lam : X) :
    ∃! p : U × X, IsALMSubproblemMinimizer θ S K β lam p.1 p.2 := by
  let M : Set (WithLp 2 (U × X)) := almProdSnd ⁻¹' K
  have hM_ne : M.Nonempty := by
    obtain ⟨ζ₀, hζ₀⟩ := hK_ne
    exact ⟨WithLp.toLp 2 (0, ζ₀), hζ₀⟩
  have hM_cl : IsClosed M := hK_cl.preimage almProdSnd.continuous
  have hM_conv : Convex ℝ M := hK_conv.linear_preimage almProdSnd.toLinearMap
  have hγ : 0 < min (β / 2) (c₀ / (2 * ‖S‖ ^ 2 + 1)) := by positivity
  obtain ⟨pStar, ⟨hp_mem, hp_min⟩, hp_uniq⟩ :=
    existsUnique_isMinOn_of_isStronglyConvexGrad hγ hM_ne hM_cl hM_conv
      (differentiable_almProdObjective hθ S β lam)
      (isStronglyConvexGrad_almProdObjective hc₀ hβ hθ hsc S lam)
  refine ⟨WithLp.ofLp pStar, ?_, ?_⟩
  · dsimp only
    rw [isALMSubproblemMinimizer_iff]
    refine ⟨hp_mem, fun u ζ hζ ↦ ?_⟩
    exact hp_min (WithLp.toLp 2 (u, ζ)) hζ
  · rintro ⟨u, ζ⟩ hmin
    dsimp only at hmin
    rw [isALMSubproblemMinimizer_iff] at hmin
    have heq : WithLp.toLp 2 (u, ζ) = pStar := by
      apply hp_uniq
      refine ⟨hmin.1, fun q hq ↦ ?_⟩
      exact hmin.2 (WithLp.ofLp q).1 (WithLp.ofLp q).2 hq
    exact congrArg WithLp.ofLp heq

/-- Existence of a classical augmented Lagrangian iterate sequence `(uSeq, ζSeq, lamSeq)` starting
from any initial multiplier `lam₀ : X` when `c₀ > 0`, `β > 0`, and `K` is nonempty, closed, and
convex. -/
theorem exists_isALMIterateSeq {c₀ β : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X}
    (hc₀ : 0 < c₀) (hβ : 0 < β) (hK_ne : K.Nonempty) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ)
    (lam₀ : X) :
    ∃ (uSeq : ℕ → U) (ζSeq : ℕ → X) (lamSeq : ℕ → X),
      lamSeq 0 = lam₀ ∧ IsALMIterateSeq θ S K β uSeq ζSeq lamSeq := by
  have hex : ∀ lam : X, ∃ p : U × X, IsALMSubproblemMinimizer θ S K β lam p.1 p.2 :=
    fun lam ↦ (existsUnique_isALMSubproblemMinimizer hc₀ hβ hK_ne hK_cl hK_conv hθ hsc lam).exists
  choose step hstep using hex
  let lamSeq : ℕ → X := fun k ↦
    Nat.rec lam₀ (fun _ lk ↦ lk + β • (S (step lk).1 - (step lk).2)) k
  let uSeq : ℕ → U := fun k ↦
    match k with
    | 0 => (step lam₀).1
    | n + 1 => (step (lamSeq n)).1
  let ζSeq : ℕ → X := fun k ↦
    match k with
    | 0 => (step lam₀).2
    | n + 1 => (step (lamSeq n)).2
  refine ⟨uSeq, ζSeq, lamSeq, rfl, ?_⟩
  rw [isALMIterateSeq_iff]
  intro k
  exact ⟨hstep (lamSeq k), rfl⟩

end SubproblemExistence

section BasicIterateProperties

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Feasibility `ζSeq (k + 1) ∈ K` of the auxiliary primal variable at every step of the classical
augmented Lagrangian method. -/
theorem alm_mem_K {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {β : ℝ}
    {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X}
    (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq) (k : ℕ) :
    ζSeq (k + 1) ∈ K :=
  ((isALMIterateSeq_iff.mp hALM k).1 |> isALMSubproblemMinimizer_iff.mp).1

/-- Multiplier update identity `β • (S (uSeq (k + 1)) - ζSeq (k + 1)) = lamSeq (k + 1) - lamSeq k`
at every step of the classical augmented Lagrangian method. -/
theorem alm_residual_update {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {β : ℝ}
    {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X}
    (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq) (k : ℕ) :
    β • (S (uSeq (k + 1)) - ζSeq (k + 1)) = lamSeq (k + 1) - lamSeq k := by
  have h := (isALMIterateSeq_iff.mp hALM k).2
  rw [h, add_sub_cancel_left]

/-- Normal-cone optimality condition `lamSeq (k + 1) ∈ normalConeAt (ζSeq (k + 1)) K` at every
step of the classical augmented Lagrangian method on a convex set `K`. -/
theorem alm_normal_cone {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {β : ℝ}
    {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} (hK_conv : Convex ℝ K)
    (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq) (k : ℕ) :
    lamSeq (k + 1) ∈ normalConeAt (ζSeq (k + 1)) K := by
  rw [mem_normalConeAt_iff]
  intro ζ hζ
  obtain ⟨hmin, hlam⟩ := isALMIterateSeq_iff.mp hALM k
  rw [isALMSubproblemMinimizer_iff] at hmin
  obtain ⟨hζ₁, hopt⟩ := hmin
  by_contra hlt
  push Not at hlt
  let u₁ : U := uSeq (k + 1)
  let ζ₁ : X := ζSeq (k + 1)
  let d : X := ζ - ζ₁
  let r₁ : X := S u₁ - ζ₁
  have hlim : Tendsto (fun n : ℕ ↦ -⟪lamSeq (k + 1), d⟫_ℝ +
      (β / 2) * (((n : ℝ) + 2)⁻¹) * ‖d‖ ^ 2) atTop (𝓝 (-⟪lamSeq (k + 1), d⟫_ℝ)) := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnat
    have hterm : Tendsto (fun n : ℕ ↦ (β / 2) * ((n : ℝ) + 2)⁻¹ * ‖d‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hinv.const_mul (β / 2)).mul_const (‖d‖ ^ 2)
    simpa using tendsto_const_nhds.add hterm
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 0 hlt).exists
  let t : ℝ := ((n : ℝ) + 2)⁻¹
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hmem : ζ₁ + t • d ∈ K := by
    have hc := hK_conv hζ₁ hζ (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
    have heq : (1 - t) • ζ₁ + t • ζ = ζ₁ + t • d := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [← heq]
  have hineq : almObjective θ S β (lamSeq k) u₁ ζ₁ ≤
      almObjective θ S β (lamSeq k) u₁ (ζ₁ + t • d) :=
    hopt u₁ (ζ₁ + t • d) hmem
  simp only [almObjective_apply] at hineq
  have hsub_r : S u₁ - (ζ₁ + t • d) = r₁ - t • d := by
    simp only [r₁]
    abel
  have hsub_r0 : S u₁ - ζ₁ = r₁ := rfl
  have hnorm_r : ‖r₁ - t • d‖ ^ 2 = ‖r₁‖ ^ 2 - 2 * t * ⟪r₁, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right]
    ring
  have hinner_lam : ⟪lamSeq k, r₁ - t • d⟫_ℝ = ⟪lamSeq k, r₁⟫_ℝ - t * ⟪lamSeq k, d⟫_ℝ := by
    rw [inner_sub_right, inner_smul_right]
  have hlam_inner : ⟪lamSeq (k + 1), d⟫_ℝ = ⟪lamSeq k, d⟫_ℝ + β * ⟪r₁, d⟫_ℝ := by
    rw [hlam, inner_add_left, real_inner_smul_left]
  rw [hsub_r, hsub_r0, hnorm_r, hinner_lam] at hineq
  have hdiff_eq : (θ u₁ + (⟪lamSeq k, r₁⟫_ℝ - t * ⟪lamSeq k, d⟫_ℝ) +
        β / 2 * (‖r₁‖ ^ 2 - 2 * t * ⟪r₁, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2)) -
      (θ u₁ + ⟪lamSeq k, r₁⟫_ℝ + β / 2 * ‖r₁‖ ^ 2) =
      t * (-⟪lamSeq (k + 1), d⟫_ℝ + (β / 2) * t * ‖d‖ ^ 2) := by
    rw [hlam_inner]
    ring
  have hdiff_nonneg : 0 ≤ t * (-⟪lamSeq (k + 1), d⟫_ℝ + (β / 2) * t * ‖d‖ ^ 2) := by
    linarith
  have hnonneg : 0 ≤ -⟪lamSeq (k + 1), d⟫_ℝ + (β / 2) * t * ‖d‖ ^ 2 :=
    nonneg_of_mul_nonneg_right hdiff_nonneg ht_pos
  linarith [hn]

end BasicIterateProperties

section PrimalStationarityAndFejer

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Variational primal stationarity `⟪∇θ(u^{k+1}), v⟫ + ⟪λ^{k+1}, S v⟫ = 0` at every step of the
classical augmented Lagrangian method. -/
theorem alm_stationary_inner {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {β : ℝ}
    {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} (hθ : Differentiable ℝ θ)
    (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq) (k : ℕ) (v : U) :
    ⟪gradient θ (uSeq (k + 1)), v⟫_ℝ + ⟪lamSeq (k + 1), S v⟫_ℝ = 0 := by
  obtain ⟨hmin, hlam⟩ := isALMIterateSeq_iff.mp hALM k
  rw [isALMSubproblemMinimizer_iff] at hmin
  obtain ⟨hζ₁, hopt⟩ := hmin
  let u₁ : U := uSeq (k + 1)
  let ζ₁ : X := ζSeq (k + 1)
  let φ : U → ℝ := fun u ↦ almObjective θ S β (lamSeq k) u ζ₁
  have hloc : IsLocalMin φ u₁ := by
    have hmin_univ : IsMinOn φ Set.univ u₁ := fun u _ ↦ hopt u ζ₁ hζ₁
    exact hmin_univ.isLocalMin Filter.univ_mem
  have hres : HasFDerivAt (fun u : U ↦ S u - ζ₁) S u₁ :=
    S.hasFDerivAt.sub_const ζ₁
  have hφ_deriv : HasFDerivAt φ
      (fderiv ℝ θ u₁ + (innerSL ℝ (lamSeq k)).comp S +
        (β / 2) • (2 • (innerSL ℝ (S u₁ - ζ₁)).comp S)) u₁ := by
    have h1 : HasFDerivAt θ (fderiv ℝ θ u₁) u₁ := (hθ u₁).hasFDerivAt
    have h2 : HasFDerivAt (fun u : U ↦ ⟪lamSeq k, S u - ζ₁⟫_ℝ)
        ((innerSL ℝ (lamSeq k)).comp S) u₁ :=
      (innerSL ℝ (lamSeq k)).hasFDerivAt.comp u₁ hres
    have h3 : HasFDerivAt (fun u : U ↦ (β / 2) * ‖S u - ζ₁‖ ^ 2)
        ((β / 2) • (2 • (innerSL ℝ (S u₁ - ζ₁)).comp S)) u₁ :=
      hres.norm_sq.const_mul (β / 2)
    have hφ_eq : φ = fun u ↦ θ u + ⟪lamSeq k, S u - ζ₁⟫_ℝ + (β / 2) * ‖S u - ζ₁‖ ^ 2 := by
      ext u
      simp [φ]
    rw [hφ_eq]
    exact (h1.add h2).add h3
  have hzero : ((fderiv ℝ θ u₁ + (innerSL ℝ (lamSeq k)).comp S +
      (β / 2) • (2 • (innerSL ℝ (S u₁ - ζ₁)).comp S)) v) = 0 :=
    congrArg (fun L : StrongDual ℝ U ↦ L v) (hloc.hasFDerivAt_eq_zero hφ_deriv)
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, innerSL_apply_apply] at hzero
  have hfderiv : fderiv ℝ θ u₁ v = ⟪gradient θ u₁, v⟫_ℝ := by
    have heq := DFunLike.congr_fun ((hθ u₁).hasFDerivAt.unique (hθ u₁).hasGradientAt.hasFDerivAt) v
    rwa [toDual_apply_apply] at heq
  rw [hfderiv] at hzero
  rw [hlam, inner_add_left, real_inner_smul_left]
  linarith

/-- Operator-adjoint primal stationarity `∇θ(u^{k+1}) + S^*(λ^{k+1}) = 0` at every step of the
classical augmented Lagrangian method in Hilbert spaces. -/
theorem alm_stationary_u [CompleteSpace X] {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X} {β : ℝ}
    {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} (hθ : Differentiable ℝ θ)
    (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq) (k : ℕ) :
    gradient θ (uSeq (k + 1)) + S.adjoint (lamSeq (k + 1)) = 0 := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_add_left, inner_zero_left, S.adjoint_inner_left]
  exact alm_stationary_inner hθ hALM k v

/-- Quantitative Fejér monotonicity step
`‖r^{k+2}‖² + ‖r^{k+2} - r^{k+1}‖² + 2 c₀ β⁻¹ ‖u^{k+2} - u^{k+1}‖² ≤ ‖r^{k+1}‖²`
for the primal residuals `r^j = S u^j - ζ^j` of the classical augmented Lagrangian method. -/
theorem alm_fejer_step {c₀ β : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X}
    {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} (hβ : 0 < β) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ)
    (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq) (k : ℕ) :
    ‖S (uSeq (k + 2)) - ζSeq (k + 2)‖ ^ 2 +
      ‖(S (uSeq (k + 2)) - ζSeq (k + 2)) - (S (uSeq (k + 1)) - ζSeq (k + 1))‖ ^ 2 +
      2 * c₀ * β⁻¹ * ‖uSeq (k + 2) - uSeq (k + 1)‖ ^ 2 ≤
        ‖S (uSeq (k + 1)) - ζSeq (k + 1)‖ ^ 2 := by
  let u₁ : U := uSeq (k + 1)
  let u₂ : U := uSeq (k + 2)
  let ζ₁ : X := ζSeq (k + 1)
  let ζ₂ : X := ζSeq (k + 2)
  let lam₁ : X := lamSeq (k + 1)
  let lam₂ : X := lamSeq (k + 2)
  let r₁ : X := S u₁ - ζ₁
  let r₂ : X := S u₂ - ζ₂
  have hres₂ : β • r₂ = lam₂ - lam₁ := alm_residual_update hALM (k + 1)
  have hstat₁ : ⟪gradient θ u₁, u₂ - u₁⟫_ℝ + ⟪lam₁, S (u₂ - u₁)⟫_ℝ = 0 :=
    alm_stationary_inner hθ hALM k (u₂ - u₁)
  have hstat₂ : ⟪gradient θ u₂, u₂ - u₁⟫_ℝ + ⟪lam₂, S (u₂ - u₁)⟫_ℝ = 0 :=
    alm_stationary_inner hθ hALM (k + 1) (u₂ - u₁)
  have hS_term : β * ⟪S (u₂ - u₁), r₂⟫_ℝ = -⟪u₂ - u₁, gradient θ u₂ - gradient θ u₁⟫_ℝ := by
    have h1 : ⟪β • r₂, S (u₂ - u₁)⟫_ℝ = ⟪lam₂ - lam₁, S (u₂ - u₁)⟫_ℝ := by rw [hres₂]
    rw [real_inner_smul_left, real_inner_comm _ r₂, inner_sub_left] at h1
    have h2 : ⟪u₂ - u₁, gradient θ u₂ - gradient θ u₁⟫_ℝ =
        ⟪gradient θ u₂, u₂ - u₁⟫_ℝ - ⟪gradient θ u₁, u₂ - u₁⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm _ (u₂ - u₁), real_inner_comm _ (u₂ - u₁)]
    linarith
  have hζ_term : 0 ≤ β * ⟪ζ₂ - ζ₁, r₂⟫_ℝ := by
    have hn₁ := mem_normalConeAt_iff.mp (alm_normal_cone hK_conv hALM k) ζ₂ (alm_mem_K hALM (k + 1))
    have hn₂ := mem_normalConeAt_iff.mp (alm_normal_cone hK_conv hALM (k + 1)) ζ₁ (alm_mem_K hALM k)
    have hsum : 0 ≤ ⟪lam₂ - lam₁, ζ₂ - ζ₁⟫_ℝ := by
      have hflip : ⟪lam₂, ζ₁ - ζ₂⟫_ℝ = -⟪lam₂, ζ₂ - ζ₁⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      rw [inner_sub_left]
      linarith
    rw [← hres₂, real_inner_smul_left, real_inner_comm _ r₂] at hsum
    exact hsum
  have hsc_step : c₀ * ‖u₂ - u₁‖ ^ 2 ≤ ⟪u₂ - u₁, gradient θ u₂ - gradient θ u₁⟫_ℝ :=
    (isStronglyConvexGrad_iff.mp hsc) u₂ u₁
  have hinner_le : β * ⟪r₂ - r₁, r₂⟫_ℝ ≤ -(c₀ * ‖u₂ - u₁‖ ^ 2) := by
    have hr_sub : r₂ - r₁ = S (u₂ - u₁) - (ζ₂ - ζ₁) := by
      simp only [r₁, r₂, map_sub]
      abel
    rw [hr_sub, inner_sub_left]
    linarith
  have hident : ‖r₁‖ ^ 2 = ‖r₂‖ ^ 2 - 2 * ⟪r₂ - r₁, r₂⟫_ℝ + ‖r₂ - r₁‖ ^ 2 := by
    have h := norm_sub_sq_real r₂ (r₂ - r₁)
    rw [sub_sub_cancel, real_inner_comm] at h
    exact h
  have hhalf_eq : (β / 2) * (‖r₂‖ ^ 2 - ‖r₁‖ ^ 2 + ‖r₂ - r₁‖ ^ 2) = β * ⟪r₂ - r₁, r₂⟫_ℝ := by
    rw [hident]
    ring
  have hhalf : (β / 2) * (‖r₂‖ ^ 2 - ‖r₁‖ ^ 2 + ‖r₂ - r₁‖ ^ 2) ≤ -(c₀ * ‖u₂ - u₁‖ ^ 2) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * β⁻¹ by positivity)
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hlhs : (2 * β⁻¹) * ((β / 2) * (‖r₂‖ ^ 2 - ‖r₁‖ ^ 2 + ‖r₂ - r₁‖ ^ 2)) =
      ‖r₂‖ ^ 2 - ‖r₁‖ ^ 2 + ‖r₂ - r₁‖ ^ 2 := by
    field_simp
  rw [hlhs] at hmul
  have hrhs : (2 * β⁻¹) * -(c₀ * ‖u₂ - u₁‖ ^ 2) = -(2 * c₀ * β⁻¹ * ‖u₂ - u₁‖ ^ 2) := by ring
  rw [hrhs] at hmul
  linarith

/-- Monotone decrease `‖r^{k+2}‖² ≤ ‖r^{k+1}‖²` of squared primal residual norms along the
classical augmented Lagrangian method when `β > 0` and `c₀ ≥ 0`. -/
theorem alm_residual_norm_sq_le {c₀ β : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X}
    {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} (hβ : 0 < β) (hc₀ : 0 ≤ c₀) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ)
    (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq) (k : ℕ) :
    ‖S (uSeq (k + 2)) - ζSeq (k + 2)‖ ^ 2 ≤ ‖S (uSeq (k + 1)) - ζSeq (k + 1)‖ ^ 2 := by
  have hstep := alm_fejer_step hβ hK_conv hθ hsc hALM k
  have h1 : 0 ≤ ‖(S (uSeq (k + 2)) - ζSeq (k + 2)) - (S (uSeq (k + 1)) - ζSeq (k + 1))‖ ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ 2 * c₀ * β⁻¹ * ‖uSeq (k + 2) - uSeq (k + 1)‖ ^ 2 := by positivity
  linarith

/-- Monotone decrease `‖r^{k+2}‖ ≤ ‖r^{k+1}‖` of primal residual norms along the classical
augmented Lagrangian method when `β > 0` and `c₀ ≥ 0`. -/
theorem alm_residual_norm_le {c₀ β : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X}
    {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} (hβ : 0 < β) (hc₀ : 0 ≤ c₀) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ)
    (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq) (k : ℕ) :
    ‖S (uSeq (k + 2)) - ζSeq (k + 2)‖ ≤ ‖S (uSeq (k + 1)) - ζSeq (k + 1)‖ := by
  have hsq := alm_residual_norm_sq_le hβ hc₀ hK_conv hθ hsc hALM k
  nlinarith [norm_nonneg (S (uSeq (k + 2)) - ζSeq (k + 2)),
    norm_nonneg (S (uSeq (k + 1)) - ζSeq (k + 1))]

/-- Antitonicity `‖r^k‖² ≤ ‖r^n‖²` for `1 ≤ n ≤ k` of squared primal residual norms along the
classical augmented Lagrangian method. -/
theorem alm_residual_norm_sq_antitone {c₀ β : ℝ} {θ : U → ℝ} {S : U →L[ℝ] X} {K : Set X}
    {uSeq : ℕ → U} {ζSeq lamSeq : ℕ → X} (hβ : 0 < β) (hc₀ : 0 ≤ c₀) (hK_conv : Convex ℝ K)
    (hθ : Differentiable ℝ θ) (hsc : IsStronglyConvexGrad c₀ θ)
    (hALM : IsALMIterateSeq θ S K β uSeq ζSeq lamSeq) {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) :
    ‖S (uSeq k) - ζSeq k‖ ^ 2 ≤ ‖S (uSeq n) - ζSeq n‖ ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  clear hnk
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    have hstep := alm_residual_norm_sq_le hβ hc₀ hK_conv hθ hsc hALM (m + d)
    have hidx1 : n + d = m + d + 1 := by omega
    have hidx2 : n + (d + 1) = m + d + 2 := by omega
    rw [hidx2]
    exact hstep.trans (hidx1 ▸ ih)

end PrimalStationarityAndFejer

end

end Papers.arxiv_2306_03261
