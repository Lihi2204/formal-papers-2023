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
public import Mathlib.Analysis.InnerProductSpace.PiL2
import «Papers».arxiv_2306_03261.StrongConvexity
import «Papers».arxiv_2306_03261.SurrogateCones
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linearized Quadratic Surrogate Model and Guignard Constraint Qualification

Properties of the linearized quadratic surrogate model at a constrained minimizer in Hilbert spaces,
equivalence of classical KKT multipliers between the general problem and its surrogate model,
characterization of polar weak sequential tangent cones by Fréchet gradients of local minimizer
objectives, necessity and sufficiency of polar linearizing cone inclusions for universal surrogate
model existence, a genuine real-carrier counterexample when the radial cone of `K - G(uStar)` is
unclosed, and extension to nonsmooth generalized derivatives.

## Main declarations

- `Papers.«arxiv-2306.03261».surrogateSet_sub_eq`, `fderiv_mem_surrogateSet_iff`, and
  `linearizingCone_surrogate_eq`: structural identities for the shifted constraint set and
  linearizing cone of the surrogate problem.
- `Papers.«arxiv-2306.03261».isProperLagrangeMultiplier_surrogate_iff_isGeneralKKT`: equivalence of
  classical KKT multipliers for the surrogate problem and the general nonlinear problem.
- `Papers.«arxiv-2306.03261».isSurrogateModel_iff_neg_gradient_mem_polarCone`: polar linearizing
  cone characterization of global optimality in the surrogate problem.
- `Papers.«arxiv-2306.03261».neg_gradient_image_localMinObjectives_eq_polarCone`: identity
  `{-∇f(uStar) | f ∈ F(uStar)} = T_w(M, uStar)°` in Hilbert spaces.
- `Papers.«arxiv-2306.03261».counterexample_guignard_unclosed_radial_cone`: counterexample on
  `U = ℝ` and `X = ℝ²` with a closed convex disk showing that universal surrogate model existence
  does not imply literal `L(K, uStar)° ⊆ T_w(M, uStar)°` when `cone(K - G(uStar))` is not closed.
- `Papers.«arxiv-2306.03261».forall_isSurrogateModel_iff_polarCone_subset` and
  `forall_isSurrogateModel_iff_isGuignardCondition`: unconditional polar-inclusion equivalence and
  closed-cone Guignard constraint qualification equivalence for surrogate model existence.
- `Papers.«arxiv-2306.03261».isModelGlobalMinimizer_nonsmooth_surrogate`: global optimality of the
  quadratic surrogate model in nonsmooth settings via generalized derivatives.

## Source correspondence

- `KKT_Tan-arXiv.tex` (`arXiv:2306.03261`): `thm:sm_e`, `eq:sm`,
  `eq:KK_e`, `eq:so_L`, `lem:so_KKT` (`eq:sm_KKT`, `eq:GO_KKT`), `eq:c_iff`, `eq:L_sub_T`,
  `def:sm`, `eq:GCQ`, proof of `thm:sm_e`, and Subsection 2.5.

## Formalization notes

See `README.md#formalization-notes` for the distinction between the unclosed radial cone
`L(K, uStar)` and `closedLinearizingCone G K uStar` demonstrated by
`counterexample_guignard_unclosed_radial_cone`.
-/

namespace Papers.arxiv_2306_03261

open Filter Topology InnerProductSpace Set
open scoped EuclideanSpace

public section

section SurrogateIdentitiesAndKKT

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Translation identity `(surrogateSet G K uStar) - G'(uStar) uStar = K - G(uStar)`. -/
theorem surrogateSet_sub_eq (G : U → X) (K : Set X) (uStar : U) :
    (fun z ↦ z - fderiv ℝ G uStar uStar) '' surrogateSet G K uStar =
      (fun ζ ↦ ζ - G uStar) '' K := by
  ext x
  simp only [Set.mem_image, mem_surrogateSet_iff]
  constructor
  · rintro ⟨z, ⟨ζ, hζ, rfl⟩, rfl⟩
    exact ⟨ζ, hζ, by abel⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨ζ - G uStar + fderiv ℝ G uStar uStar, ⟨ζ, hζ, rfl⟩, by abel⟩

/-- Feasibility equivalence `G'(uStar) uStar ∈ surrogateSet G K uStar ↔ G(uStar) ∈ K`. -/
theorem fderiv_mem_surrogateSet_iff (G : U → X) (K : Set X) (uStar : U) :
    fderiv ℝ G uStar uStar ∈ surrogateSet G K uStar ↔ G uStar ∈ K := by
  rw [mem_surrogateSet_iff]
  constructor
  · rintro ⟨ζ, hζ, heq⟩
    have hsub : ζ - G uStar = 0 := by
      have h := congrArg (fun x ↦ x - fderiv ℝ G uStar uStar) heq
      simpa [add_sub_cancel_right] using h
    rwa [← sub_eq_zero.mp hsub]
  · intro hG
    exact ⟨G uStar, hG, by simp⟩

/-- Convexity of the shifted constraint set `surrogateSet G K uStar` whenever `K` is convex. -/
theorem convex_surrogateSet (G : U → X) {K : Set X} (hK : Convex ℝ K) (uStar : U) :
    Convex ℝ (surrogateSet G K uStar) := by
  rw [surrogateSet_def]
  have heq : (fun ζ ↦ ζ - G uStar + fderiv ℝ G uStar uStar) =
      fun ζ ↦ (-G uStar + fderiv ℝ G uStar uStar) + ζ := by
    ext ζ
    abel
  rw [heq]
  exact hK.translate (-G uStar + fderiv ℝ G uStar uStar)

/-- Equality of the linearizing cone of the surrogate problem at `uStar` with `L(K, uStar)`. -/
theorem linearizingCone_surrogate_eq (G : U → X) (K : Set X) (uStar : U) :
    linearizingCone (fderiv ℝ G uStar) (surrogateSet G K uStar) uStar =
      linearizingCone G K uStar := by
  ext w
  rw [mem_linearizingCone_iff, mem_linearizingCone_iff, (fderiv ℝ G uStar).fderiv]
  refine exists_congr fun t ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  rw [mem_surrogateSet_iff]
  constructor
  · rintro ⟨ζ, hζ, heq⟩
    have h : ζ = G uStar + fderiv ℝ G uStar v := by
      have h1 := congrArg (fun x ↦ x - fderiv ℝ G uStar uStar + G uStar) heq
      simpa [add_sub_cancel_right, sub_add_cancel, add_comm] using h1
    rwa [← h]
  · intro hv
    refine ⟨G uStar + fderiv ℝ G uStar v, hv, ?_⟩
    abel

/-- Equivalence of classical KKT proper Lagrange multipliers for the surrogate optimization problem
and classical KKT multipliers for the general nonlinear optimization problem at `uStar`. -/
theorem isProperLagrangeMultiplier_surrogate_iff_isGeneralKKT [CompleteSpace U] (f : U → ℝ)
    (G : U → X) (K : Set X) (uStar : U) (c : ℝ) (lamBar : X) :
    IsProperLagrangeMultiplier (surrogateObjective f uStar c) (fderiv ℝ G uStar)
        (surrogateSet G K uStar) uStar lamBar ↔
      IsGeneralKKT f G K uStar lamBar := by
  rw [isProperLagrangeMultiplier_iff, isGeneralKKT_iff, gradient_surrogateObjective]
  simp only [sub_self, smul_zero, add_zero]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h ζ hζ
    have hmem : ζ - G uStar + fderiv ℝ G uStar uStar ∈ surrogateSet G K uStar :=
      mem_surrogateSet_iff.mpr ⟨ζ, hζ, rfl⟩
    simpa [add_sub_cancel_right] using h _ hmem
  · rintro h z hz
    obtain ⟨ζ, hζ, rfl⟩ := mem_surrogateSet_iff.mp hz
    simpa [add_sub_cancel_right] using h ζ hζ

/-- Sufficiency of the classical KKT system of the surrogate problem for global optimality when
`c ≥ 0` and `G(uStar) ∈ K`. -/
theorem isSurrogateModel_of_isProperLagrangeMultiplier_surrogate [CompleteSpace U] {f : U → ℝ}
    {G : U → X} {K : Set X} {uStar : U} {c : ℝ} {lamBar : X} (hc : 0 ≤ c)
    (huStar : G uStar ∈ K)
    (hkkt : IsProperLagrangeMultiplier (surrogateObjective f uStar c) (fderiv ℝ G uStar)
      (surrogateSet G K uStar) uStar lamBar) :
    IsSurrogateModel f G K uStar c := by
  obtain ⟨hstat, hcomp⟩ := isGeneralKKT_iff.mp
    ((isProperLagrangeMultiplier_surrogate_iff_isGeneralKKT f G K uStar c lamBar).mp hkkt)
  rw [isSurrogateModel_iff, isModelGlobalMinimizer_iff, fderiv_mem_surrogateSet_iff]
  refine ⟨huStar, fun u hu ↦ ?_⟩
  obtain ⟨ζ, hζ, hζ_eq⟩ := mem_surrogateSet_iff.mp hu
  have hsub : fderiv ℝ G uStar (u - uStar) = ζ - G uStar := by
    rw [map_sub, ← hζ_eq]; abel
  have hstat_u := hstat (u - uStar)
  rw [hsub] at hstat_u
  have hcomp_ζ := hcomp ζ hζ
  simp only [surrogateObjective_apply, sub_self, inner_zero_right, norm_zero, sq, mul_zero,
    add_zero]
  have hquad : 0 ≤ (c / 2) * (‖u - uStar‖ * ‖u - uStar‖) := by positivity
  linarith

/-- Polar-cone characterization of global optimality in the quadratic surrogate problem: for
`c ≥ 0`, convex `K`, and feasible `uStar`, `IsSurrogateModel f G K uStar c` holds if and only if
`-∇f(uStar) ∈ L(K, uStar)°`. -/
theorem isSurrogateModel_iff_neg_gradient_mem_polarCone [CompleteSpace U] {f : U → ℝ} {G : U → X}
    {K : Set X} {uStar : U} {c : ℝ} (hc : 0 ≤ c) (hK_conv : Convex ℝ K)
    (huStar : G uStar ∈ K) :
    IsSurrogateModel f G K uStar c ↔
      -gradient f uStar ∈ Optimization.polarCone (linearizingCone G K uStar) := by
  rw [isSurrogateModel_iff,
    isModelGlobalMinimizer_iff_gradient_nonneg hc (convex_surrogateSet G hK_conv uStar)
      (differentiable_surrogateObjective f uStar c)
      (isStronglyConvexGrad_surrogateObjective f uStar c),
    fderiv_mem_surrogateSet_iff, gradient_surrogateObjective, Optimization.mem_polarCone_iff]
  simp only [sub_self, smul_zero, add_zero]
  constructor
  · rintro ⟨_, hgrad⟩ w hw
    rw [mem_linearizingCone_iff] at hw
    obtain ⟨t, v, ht, hv, rfl⟩ := hw
    have hfeas : fderiv ℝ G uStar (uStar + v) ∈ surrogateSet G K uStar := by
      rw [mem_surrogateSet_iff]
      exact ⟨G uStar + fderiv ℝ G uStar v, hv, by rw [map_add]; abel⟩
    have hnn := hgrad (uStar + v) hfeas
    rw [add_sub_cancel_left] at hnn
    rw [inner_neg_left, inner_smul_right]
    nlinarith [ht.le]
  · intro hpol
    refine ⟨huStar, fun u hu ↦ ?_⟩
    obtain ⟨ζ, hζ, hζ_eq⟩ := mem_surrogateSet_iff.mp hu
    have hmem : u - uStar ∈ linearizingCone G K uStar := by
      rw [mem_linearizingCone_iff]
      refine ⟨1, u - uStar, zero_lt_one, ?_, (one_smul ℝ _).symm⟩
      have heq : G uStar + fderiv ℝ G uStar (u - uStar) = ζ := by
        rw [map_sub, ← hζ_eq]; abel
      rwa [heq]
    have hle := hpol (u - uStar) hmem
    rw [inner_neg_left] at hle
    linarith

/-- Equivalence of `IsSurrogateModel` with `-∇f(uStar) ∈ T(M_tilde, uStar)°` on the surrogate
feasible set `M_tilde = G'(uStar) ⁻¹' surrogateSet G K uStar`. -/
theorem isSurrogateModel_iff_neg_gradient_mem_polarCone_seqTangentCone [CompleteSpace U]
    {f : U → ℝ} {G : U → X} {K : Set X} {uStar : U} {c : ℝ} (hc : 0 ≤ c) (hK_conv : Convex ℝ K)
    (huStar : G uStar ∈ K) :
    IsSurrogateModel f G K uStar c ↔
      -gradient f uStar ∈
        Optimization.polarCone
          (seqTangentCone ((fderiv ℝ G uStar) ⁻¹' surrogateSet G K uStar) uStar) := by
  rw [← closure_linearizingCone_eq_seqTangentCone (fderiv ℝ G uStar)
      (convex_surrogateSet G hK_conv uStar) ((fderiv_mem_surrogateSet_iff G K uStar).mpr huStar),
    Optimization.polarCone_closure, linearizingCone_surrogate_eq,
    isSurrogateModel_iff_neg_gradient_mem_polarCone hc hK_conv huStar]

end SurrogateIdentitiesAndKKT

section GouldTolleAndTheoremOne

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma exists_radius_linear_lower_bound {M : Set U} {uStar g : U}
    (hg : ∀ v ∈ weakSeqTangentCone M uStar, 0 ≤ ⟪g, v⟫_ℝ) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ M, u ≠ uStar → ‖u - uStar‖ ≤ δ →
      -⟪g, u - uStar⟫_ℝ ≤ (‖g‖ + 1) * (2 : ℝ)⁻¹ ^ k * ‖u - uStar‖ := by
  by_contra hcontra
  push Not at hcontra
  have hseq : ∀ n : ℕ, ∃ u ∈ M, u ≠ uStar ∧ ‖u - uStar‖ ≤ 1 / ((n : ℝ) + 1) ∧
      (‖g‖ + 1) * (2 : ℝ)⁻¹ ^ k * ‖u - uStar‖ < -⟪g, u - uStar⟫_ℝ :=
    fun n ↦ hcontra (1 / ((n : ℝ) + 1)) (by positivity)
  choose u huM hu_ne hu_le hu_viol using hseq
  let t : ℕ → ℝ := fun n ↦ ‖u n - uStar‖
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ norm_sub_pos_iff.mpr (hu_ne n)
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (ht_pos n).le) hu_le tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_lim : Tendsto u atTop (𝓝 uStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact ht_lim
  let d : ℕ → U := fun n ↦ (t n)⁻¹ • (u n - uStar)
  have hd_norm : ∀ n : ℕ, ‖d n‖ = 1 := fun n ↦ by
    dsimp [d, t]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (ht_pos n)).le, inv_mul_cancel₀ (ht_pos n).ne']
  have hd_viol : ∀ n : ℕ, ⟪d n, g⟫_ℝ ≤ -((‖g‖ + 1) * (2 : ℝ)⁻¹ ^ k) := fun n ↦ by
    have hmul : t n * ((‖g‖ + 1) * (2 : ℝ)⁻¹ ^ k) < t n * (-⟪d n, g⟫_ℝ) := by
      have hrew : t n * (-⟪d n, g⟫_ℝ) = -⟪g, u n - uStar⟫_ℝ := by
        dsimp [d]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
        field_simp [(ht_pos n).ne']
      rw [hrew]
      linarith [hu_viol n]
    have hlt := lt_of_mul_lt_mul_left hmul (ht_pos n).le
    linarith
  let H₀ : Submodule ℝ U := (Submodule.span ℝ (Set.range d)).topologicalClosure
  have hH₀_closed : IsClosed (H₀ : Set U) :=
    (Submodule.span ℝ (Set.range d)).isClosed_topologicalClosure
  have : CompleteSpace H₀ := hH₀_closed.completeSpace_coe
  have : TopologicalSpace.SeparableSpace H₀ := by
    have hsep_span : TopologicalSpace.IsSeparable (Submodule.span ℝ (Set.range d) : Set U) :=
      (Set.countable_range d).isSeparable.span
    have hsep_cl : TopologicalSpace.IsSeparable (H₀ : Set U) := by
      dsimp [H₀]
      exact TopologicalSpace.isSeparable_closure.mpr hsep_span
    exact hsep_cl.separableSpace
  have hd_mem : ∀ n : ℕ, d n ∈ H₀ := fun n ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  let d₀ : ℕ → H₀ := fun n ↦ ⟨d n, hd_mem n⟩
  let φ_seq : ℕ → WeakDual ℝ H₀ := fun n ↦ StrongDual.toWeakDual (toDual ℝ H₀ (d₀ n))
  have hφ_ball : ∀ n : ℕ,
      φ_seq n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H₀) 1 := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, φ_seq]
    change ‖toDual ℝ H₀ (d₀ n)‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact (hd_norm n).le
  obtain ⟨ψ, _, ns, hns_mono, hφ_lim⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ H₀ (0 : StrongDual ℝ H₀) 1 hφ_ball
  let v₀ : H₀ := (toDual ℝ H₀).symm (WeakDual.toStrongDual ψ)
  let v : U := (v₀ : U)
  have hweak_H₀ : ∀ y : H₀, Tendsto (fun n ↦ ⟪d (ns n), (y : U)⟫_ℝ) atTop (𝓝 ⟪v, (y : U)⟫_ℝ) := by
    intro y
    have heval := (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hφ_lim) y
    have hlhs : (fun i ↦ topDualPairing ℝ H₀ ((φ_seq ∘ ns) i) y) =
        fun n ↦ ⟪d (ns n), (y : U)⟫_ℝ := by
      ext n
      rfl
    have hrhs : topDualPairing ℝ H₀ ψ y = ⟪v, (y : U)⟫_ℝ := by
      change (WeakDual.toStrongDual ψ) y = ⟪v₀, y⟫_ℝ
      rw [← (toDual ℝ H₀).apply_symm_apply (WeakDual.toStrongDual ψ)]
      rfl
    rwa [hlhs, hrhs] at heval
  have hweak_U : ∀ w : U, Tendsto (fun n ↦ ⟪d (ns n), w⟫_ℝ) atTop (𝓝 ⟪v, w⟫_ℝ) := by
    intro w
    let y : H₀ := ⟨H₀.starProjection w, Submodule.starProjection_apply_mem H₀ w⟩
    have horth : ∀ x ∈ H₀, ⟪x, w⟫_ℝ = ⟪x, (y : U)⟫_ℝ := by
      intro x hx
      have hz := Submodule.starProjection_inner_eq_zero w x hx
      rw [real_inner_comm, inner_sub_right] at hz
      exact sub_eq_zero.mp hz
    have hlhs : (fun n ↦ ⟪d (ns n), w⟫_ℝ) = fun n ↦ ⟪d (ns n), (y : U)⟫_ℝ := by
      ext n
      exact horth (d (ns n)) (hd_mem (ns n))
    rw [hlhs, horth v v₀.2]
    exact hweak_H₀ y
  have hv_mem : v ∈ weakSeqTangentCone M uStar := by
    rw [mem_weakSeqTangentCone_iff]
    exact ⟨u ∘ ns, t ∘ ns, fun n ↦ huM (ns n), fun n ↦ ht_pos (ns n),
      hu_lim.comp hns_mono.tendsto_atTop, ht_lim.comp hns_mono.tendsto_atTop, hweak_U⟩
  have hge0 : 0 ≤ ⟪v, g⟫_ℝ := by
    rw [real_inner_comm]
    exact hg v hv_mem
  have hle_neg : ⟪v, g⟫_ℝ ≤ -((‖g‖ + 1) * (2 : ℝ)⁻¹ ^ k) :=
    le_of_tendsto' (hweak_U g) fun n ↦ hd_viol (ns n)
  have hpos_rhs : 0 < (‖g‖ + 1) * (2 : ℝ)⁻¹ ^ k := by positivity
  linarith

omit [CompleteSpace U] in
private lemma hasFDerivAt_smooth_hypot (c d : ℝ) (hd : 0 < d) (h : U) :
    HasFDerivAt (fun y : U ↦ c * (Real.sqrt (‖y‖ ^ 2 + d ^ 2) - d))
      ((c / Real.sqrt (‖h‖ ^ 2 + d ^ 2)) • innerSL ℝ h) h := by
  have hsq : HasFDerivAt (fun y : U ↦ ‖y‖ ^ 2 + d ^ 2) (2 • innerSL ℝ h) h :=
    (hasFDerivAt_id h).norm_sq.add_const (d ^ 2)
  have hne : ‖h‖ ^ 2 + d ^ 2 ≠ 0 := by positivity
  have hsqrt := (hsq.sqrt hne).sub_const d |>.const_mul c
  convert hsqrt using 1
  ext z
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply]
  have hrt : Real.sqrt (‖h‖ ^ 2 + d ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hrt]

omit [CompleteSpace U] in
private lemma opNorm_smooth_hypot_fderiv_le {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d) (h : U) :
    ‖(c / Real.sqrt (‖h‖ ^ 2 + d ^ 2)) • innerSL ℝ h‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun z ↦ ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
  have hrt_pos : 0 < Real.sqrt (‖h‖ ^ 2 + d ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_nonneg (div_nonneg hc hrt_pos.le)]
  have hcs : |⟪h, z⟫_ℝ| ≤ ‖h‖ * ‖z‖ := abs_real_inner_le_norm h z
  have hle_rt : ‖h‖ ≤ Real.sqrt (‖h‖ ^ 2 + d ^ 2) :=
    calc
      ‖h‖ = Real.sqrt (‖h‖ ^ 2) := (Real.sqrt_sq (norm_nonneg h)).symm
      _ ≤ Real.sqrt (‖h‖ ^ 2 + d ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg d))
  calc
    c / Real.sqrt (‖h‖ ^ 2 + d ^ 2) * |⟪h, z⟫_ℝ|
        ≤ c / Real.sqrt (‖h‖ ^ 2 + d ^ 2) * (‖h‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left hcs (div_nonneg hc hrt_pos.le)
    _ = c * (‖h‖ / Real.sqrt (‖h‖ ^ 2 + d ^ 2)) * ‖z‖ := by ring
    _ ≤ c * 1 * ‖z‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
          exact mul_le_mul_of_nonneg_left ((div_le_one hrt_pos).mpr hle_rt) hc
    _ = c * ‖z‖ := by ring

/-- Characterization of the polar weak sequential tangent cone in a real Hilbert space:
`{-∇f(uStar) | f ∈ localMinObjectives M uStar} = T_w(M, uStar)°`. -/
theorem neg_gradient_image_localMinObjectives_eq_polarCone (M : Set U) (uStar : U) :
    {w : U | ∃ f ∈ localMinObjectives M uStar, w = -gradient f uStar} =
      Optimization.polarCone (weakSeqTangentCone M uStar) := by
  ext w
  rw [Set.mem_ofPred]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [mem_localMinObjectives_iff] at hf
    exact neg_gradient_mem_polarCone_weakSeqTangentCone (hf.1 uStar) hf.2
  · intro hw
    let g : U := -w
    have hg : ∀ v ∈ weakSeqTangentCone M uStar, 0 ≤ ⟪g, v⟫_ℝ := fun v hv ↦ by
      have h := Optimization.mem_polarCone_iff.mp hw v hv
      dsimp [g]; rw [inner_neg_left]; linarith
    choose δ_raw hδ_raw_pos hδ_raw_spec using exists_radius_linear_lower_bound hg
    let δ : ℕ → ℝ := Nat.rec (min (δ_raw 0) 1) fun k prev ↦ min (δ_raw (k + 1)) (prev / 2)
    have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by
      induction k with
      | zero => exact lt_min (hδ_raw_pos 0) zero_lt_one
      | succ k ih => exact lt_min (hδ_raw_pos (k + 1)) (half_pos ih)
    have hδ_le_raw : ∀ k : ℕ, δ k ≤ δ_raw k := fun k ↦ by
      cases k <;> exact min_le_left _ _
    have hδ_le_pow : ∀ k : ℕ, δ k ≤ (2 : ℝ)⁻¹ ^ k := fun k ↦ by
      induction k with
      | zero => dsimp [δ]; rw [pow_zero]; exact min_le_right (δ_raw 0) 1
      | succ k ih => rw [pow_succ]; linarith [show δ (k + 1) ≤ δ k / 2 from min_le_right _ _]
    let cSeq : ℕ → ℝ := fun k ↦ 3 * (‖g‖ + 1) * (2 : ℝ)⁻¹ ^ k
    have hc_nonneg : ∀ k : ℕ, 0 ≤ cSeq k := fun k ↦ by dsimp [cSeq]; positivity
    have hc_summable : Summable cSeq :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (3 * (‖g‖ + 1))
    let ψ : ℕ → U → ℝ := fun k h ↦
      cSeq k * (Real.sqrt (‖h‖ ^ 2 + (δ (k + 1)) ^ 2) - δ (k + 1))
    let ψ' : ℕ → U → U →L[ℝ] ℝ := fun k h ↦
      (cSeq k / Real.sqrt (‖h‖ ^ 2 + (δ (k + 1)) ^ 2)) • innerSL ℝ h
    have hψ_fderiv : ∀ (k : ℕ) (h : U), HasFDerivAt (ψ k) (ψ' k h) h :=
      fun k h ↦ hasFDerivAt_smooth_hypot (cSeq k) (δ (k + 1)) (hδ_pos (k + 1)) h
    have hψ'_bound : ∀ (k : ℕ) (h : U), ‖ψ' k h‖ ≤ cSeq k :=
      fun k h ↦ opNorm_smooth_hypot_fderiv_le (hc_nonneg k) (hδ_pos (k + 1)) h
    have hψ_zero : ∀ k : ℕ, ψ k 0 = 0 := fun k ↦ by
      dsimp [ψ]
      rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (hδ_pos (k + 1)).le, sub_self,
        mul_zero]
    have hψ0_summable : Summable (fun k ↦ ψ k 0) := by simp_rw [hψ_zero]; exact summable_zero
    let φ : U → ℝ := fun h ↦ ∑' k : ℕ, ψ k h
    have hφ_fderiv : ∀ h : U, HasFDerivAt φ (∑' k : ℕ, ψ' k h) h :=
      fun h ↦ hasFDerivAt_tsum hc_summable hψ_fderiv hψ'_bound hψ0_summable h
    have hψ_summable : ∀ h : U, Summable (fun k ↦ ψ k h) :=
      fun h ↦ summable_of_summable_hasFDerivAt hc_summable hψ_fderiv hψ'_bound hψ0_summable h
    let f : U → ℝ := fun u ↦ ⟪g, u - uStar⟫_ℝ + φ (u - uStar)
    have hf_fderiv : ∀ u : U,
        HasFDerivAt f (toDual ℝ U g + ∑' k : ℕ, ψ' k (u - uStar)) u := by
      intro u
      have hsub : HasFDerivAt (fun y : U ↦ y - uStar) (ContinuousLinearMap.id ℝ U) u :=
        (hasFDerivAt_id u).sub_const uStar
      have h1 : HasFDerivAt (fun y : U ↦ ⟪g, y - uStar⟫_ℝ) (toDual ℝ U g) u := by
        simpa [Function.comp_def] using (toDual ℝ U g).hasFDerivAt.comp u hsub
      have h2 : HasFDerivAt (fun y : U ↦ φ (y - uStar)) (∑' k : ℕ, ψ' k (u - uStar)) u := by
        simpa [Function.comp_def] using (hφ_fderiv (u - uStar)).comp u hsub
      exact h1.add h2
    have hf_diff : Differentiable ℝ f := fun u ↦ (hf_fderiv u).differentiableAt
    have hf_grad : gradient f uStar = g := by
      have hψ'0 : ∀ k : ℕ, ψ' k 0 = 0 := fun k ↦ by simp [ψ']
      have hf_at : HasFDerivAt f (toDual ℝ U g) uStar := by
        simpa [sub_self, hψ'0, tsum_zero] using hf_fderiv uStar
      apply ext_inner_right ℝ
      intro z
      have h := DFunLike.congr_fun ((hf_diff uStar).hasGradientAt.hasFDerivAt.unique hf_at) z
      simpa [toDual_apply_apply] using h
    have hf_min : IsLocalMinOn f M uStar := by
      rw [IsLocalMinOn, nhdsWithin]
      have hball : Metric.closedBall uStar (δ 0) ∈ 𝓝 uStar :=
        Metric.closedBall_mem_nhds uStar (hδ_pos 0)
      filter_upwards [Filter.mem_inf_of_left hball, Filter.mem_inf_of_right (Subset.rfl)]
        with u hu_ball hu_M
      have hf_uStar : f uStar = 0 := by simp [f, φ, hψ_zero]
      rw [hf_uStar]
      by_cases hu_eq : u = uStar
      · subst hu_eq
        simp [hf_uStar]
      · let r : ℝ := ‖u - uStar‖
        have hr_pos : 0 < r := norm_sub_pos_iff.mpr hu_eq
        have hr_le0 : r ≤ δ 0 := by simpa [Metric.mem_closedBall, dist_eq_norm, r] using hu_ball
        have hex_lt : ∃ m : ℕ, δ m < r := by
          have hlim : Tendsto δ atTop (𝓝 0) :=
            squeeze_zero (fun m ↦ (hδ_pos m).le) hδ_le_pow
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
          exact ((tendsto_order.mp hlim).2 r hr_pos).exists
        obtain ⟨m, hm_lt⟩ := hex_lt
        have hex_k : ∀ n : ℕ, δ n < r → ∃ k : ℕ, δ (k + 1) < r ∧ r ≤ δ k := by
          intro n
          induction n with
          | zero => intro h0; linarith
          | succ k ih =>
            intro hk1
            rcases lt_or_ge (δ k) r with hk | hk
            · exact ih hk
            · exact ⟨k, hk1, hk⟩
        obtain ⟨k, hm_spec, hr_le_k⟩ := hex_k m hm_lt
        have hg_bound : -⟪g, u - uStar⟫_ℝ ≤ (‖g‖ + 1) * (2 : ℝ)⁻¹ ^ k * r :=
          hδ_raw_spec k u hu_M hu_eq (hr_le_k.trans (hδ_le_raw k))
        have hψ_nonneg : ∀ j : ℕ, 0 ≤ ψ j (u - uStar) := by
          intro j
          dsimp [ψ]
          refine mul_nonneg (hc_nonneg j) (sub_nonneg.mpr ?_)
          calc
            δ (j + 1) = Real.sqrt ((δ (j + 1)) ^ 2) := (Real.sqrt_sq (hδ_pos (j + 1)).le).symm
            _ ≤ Real.sqrt (‖u - uStar‖ ^ 2 + (δ (j + 1)) ^ 2) :=
                Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
        have hφ_ge : ψ k (u - uStar) ≤ φ (u - uStar) :=
          (hψ_summable (u - uStar)).le_tsum k fun j _ ↦ hψ_nonneg j
        have hsqrt_ge : r / 3 ≤ Real.sqrt (r ^ 2 + (δ (k + 1)) ^ 2) - δ (k + 1) := by
          have hd_le : δ (k + 1) ≤ r := hm_spec.le
          have hsq_le : (δ (k + 1) + r / 3) ^ 2 ≤ r ^ 2 + (δ (k + 1)) ^ 2 := by
            nlinarith [hδ_pos (k + 1)]
          have hle := Real.sqrt_le_sqrt hsq_le
          rw [Real.sqrt_sq (by linarith [hδ_pos (k + 1), hr_pos])] at hle
          linarith
        have hψ_k_ge : (‖g‖ + 1) * (2 : ℝ)⁻¹ ^ k * r ≤ ψ k (u - uStar) := by
          dsimp [ψ, cSeq, r] at hsqrt_ge ⊢
          calc
            (‖g‖ + 1) * (2 : ℝ)⁻¹ ^ k * ‖u - uStar‖
                = 3 * (‖g‖ + 1) * (2 : ℝ)⁻¹ ^ k * (‖u - uStar‖ / 3) := by ring
            _ ≤ 3 * (‖g‖ + 1) * (2 : ℝ)⁻¹ ^ k *
                  (Real.sqrt (‖u - uStar‖ ^ 2 + (δ (k + 1)) ^ 2) - δ (k + 1)) :=
                mul_le_mul_of_nonneg_left hsqrt_ge (hc_nonneg k)
        dsimp [f]
        linarith
    refine ⟨f, ?_, ?_⟩
    · rw [mem_localMinObjectives_iff]
      exact ⟨hf_diff, hf_min⟩
    · rw [hf_grad]
      dsimp [g]
      rw [neg_neg]

/-- Unconditional polar-inclusion theorem for surrogate model existence: for `c > 0`, convex `K`,
and feasible `uStar ∈ G ⁻¹' K`, the quadratic surrogate model has `uStar` as global minimizer for
every `f ∈ localMinObjectives (G ⁻¹' K) uStar` if and only if
`T_w(G ⁻¹' K, uStar)° ⊆ L(K, uStar)°`. -/
theorem forall_isSurrogateModel_iff_polarCone_subset {G : U → X} {K : Set X} {uStar : U} {c : ℝ}
    (hc : 0 < c) (hK_conv : Convex ℝ K) (huStar : uStar ∈ G ⁻¹' K) :
    (∀ f ∈ localMinObjectives (G ⁻¹' K) uStar, IsSurrogateModel f G K uStar c) ↔
      Optimization.polarCone (weakSeqTangentCone (G ⁻¹' K) uStar) ⊆
        Optimization.polarCone (linearizingCone G K uStar) := by
  constructor
  · intro hall w hw
    rw [← neg_gradient_image_localMinObjectives_eq_polarCone] at hw
    obtain ⟨f, hf, rfl⟩ := hw
    exact (isSurrogateModel_iff_neg_gradient_mem_polarCone hc.le hK_conv huStar).mp (hall f hf)
  · intro hsub f hf
    rw [mem_localMinObjectives_iff] at hf
    have hmem := neg_gradient_mem_polarCone_weakSeqTangentCone (hf.1 uStar) hf.2
    exact (isSurrogateModel_iff_neg_gradient_mem_polarCone hc.le hK_conv huStar).mpr (hsub hmem)

omit [CompleteSpace U] in
/-- Helper showing `closedLinearizingCone G K uStar ⊆ closure (linearizingCone G K uStar)` whenever
the positive radial cone `{t • (ζ - G uStar) | t > 0, ζ ∈ K}` is closed in `X`. -/
theorem closedLinearizingCone_subset_closure_linearizingCone_of_isClosed {G : U → X} {K : Set X}
    {uStar : U}
    (hcl : IsClosed {z : X | ∃ (t : ℝ) (ζ : X), 0 < t ∧ ζ ∈ K ∧ z = t • (ζ - G uStar)}) :
    closedLinearizingCone G K uStar ⊆ closure (linearizingCone G K uStar) := by
  rw [closedLinearizingCone_eq_linearizingCone_of_isClosed hcl]
  exact subset_closure

/-- Equivalence between universal surrogate model existence and Guignard's constraint qualification
`IsGuignardCondition G K uStar` whenever `G` is Fréchet differentiable at `uStar` and
`closedLinearizingCone G K uStar ⊆ closure (linearizingCone G K uStar)`. -/
theorem forall_isSurrogateModel_iff_isGuignardCondition {G : U → X} {K : Set X} {uStar : U}
    {c : ℝ} (hc : 0 < c) (hK_conv : Convex ℝ K) (huStar : uStar ∈ G ⁻¹' K)
    (hG : DifferentiableAt ℝ G uStar)
    (hcl : closedLinearizingCone G K uStar ⊆ closure (linearizingCone G K uStar)) :
    (∀ f ∈ localMinObjectives (G ⁻¹' K) uStar, IsSurrogateModel f G K uStar c) ↔
      IsGuignardCondition G K uStar := by
  rw [forall_isSurrogateModel_iff_polarCone_subset hc hK_conv huStar, isGuignardCondition_iff]
  have hrev : Optimization.polarCone (linearizingCone G K uStar) ⊆
      Optimization.polarCone (weakSeqTangentCone (G ⁻¹' K) uStar) := by
    calc
      Optimization.polarCone (linearizingCone G K uStar)
          = Optimization.polarCone (closure (linearizingCone G K uStar)) :=
              (Optimization.polarCone_closure _).symm
      _ ⊆ Optimization.polarCone (closedLinearizingCone G K uStar) :=
            Optimization.polarCone_antitone hcl
      _ ⊆ Optimization.polarCone (weakSeqTangentCone (G ⁻¹' K) uStar) :=
            polarCone_closedLinearizingCone_subset hG hK_conv
  exact ⟨fun h ↦ Subset.antisymm h hrev, fun heq ↦ heq.subset⟩

omit [CompleteSpace U] in
/-- Global optimality of `uStar` for the nonsmooth quadratic surrogate problem associated with a
generalized gradient `p : U` and generalized Jacobian `S_u : U →L[ℝ] X`. -/
theorem isModelGlobalMinimizer_nonsmooth_surrogate {f : U → ℝ} {G : U → X} {K : Set X} {uStar : U}
    {c : ℝ} (hc : 0 < c) (huStar : G uStar ∈ K) (p : U) (S_u : U →L[ℝ] X)
    (hp : ∀ v ∈ weakSeqTangentCone (G ⁻¹' K) uStar, 0 ≤ ⟪p, v⟫_ℝ)
    (hpol : Optimization.polarCone (weakSeqTangentCone (G ⁻¹' K) uStar) ⊆
      Optimization.polarCone
        {w : U | ∃ (t : ℝ) (v : U), 0 < t ∧ G uStar + S_u v ∈ K ∧ w = t • v}) :
    IsModelGlobalMinimizer (fun u ↦ f uStar + ⟪p, u - uStar⟫_ℝ + (c / 2) * ‖u - uStar‖ ^ 2)
      S_u ((fun ζ ↦ ζ - G uStar + S_u uStar) '' K) uStar := by
  rw [isModelGlobalMinimizer_iff]
  refine ⟨⟨G uStar, huStar, by simp⟩, fun u hu ↦ ?_⟩
  obtain ⟨ζ, hζ, hζ_eq⟩ := hu
  have hneg_p : -p ∈ Optimization.polarCone (weakSeqTangentCone (G ⁻¹' K) uStar) :=
    (neg_mem_polarCone_weakSeqTangentCone_of_variational_ineq (fun _ ↦ p) (G ⁻¹' K) uStar).mp hp
  have hmem : u - uStar ∈ {w : U | ∃ (t : ℝ) (v : U), 0 < t ∧ G uStar + S_u v ∈ K ∧ w = t • v} := by
    refine ⟨1, u - uStar, zero_lt_one, ?_, (one_smul ℝ _).symm⟩
    have heq : G uStar + S_u (u - uStar) = ζ := by
      calc
        G uStar + S_u (u - uStar) = G uStar + S_u u - S_u uStar := by rw [map_sub]; abel
        _ = G uStar + (ζ - G uStar + S_u uStar) - S_u uStar := by rw [← hζ_eq]
        _ = ζ := by abel
    rwa [heq]
  have hpol_mem := hpol hneg_p
  rw [Optimization.mem_polarCone_iff] at hpol_mem
  have hle := hpol_mem (u - uStar) hmem
  rw [inner_neg_left] at hle
  have hlhs : f uStar + ⟪p, uStar - uStar⟫_ℝ + (c / 2) * ‖uStar - uStar‖ ^ 2 = f uStar := by
    simp
  rw [hlhs]
  have hquad : 0 ≤ (c / 2) * ‖u - uStar‖ ^ 2 := by positivity
  linarith

end GouldTolleAndTheoremOne

section CounterexampleUnclosedRadialCone

private def ceDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ζ | (ζ 0) ^ 2 + (ζ 1 - 1) ^ 2 ≤ 1}

private noncomputable def ceMap (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[u, u ^ 2]

private lemma hasDerivAt_ceMap (u : ℝ) :
    HasDerivAt ceMap (!₂[(1 : ℝ), 0] + (2 * u) • !₂[(0 : ℝ), 1]) u := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hce : ∀ x : ℝ, ceMap x = x • e₀ + (x * x) • e₁ := by
    intro x
    ext j
    fin_cases j <;> simp [ceMap, e₀, e₁, sq]
  have h1 : HasDerivAt (fun x : ℝ ↦ x • e₀ + (x * x) • e₁)
      ((1 : ℝ) • e₀ + (1 * u + u * 1) • e₁) u :=
    ((hasDerivAt_id u).smul_const e₀).add
      (((hasDerivAt_id u).mul (hasDerivAt_id u)).smul_const e₁)
  have h2 : (1 : ℝ) • e₀ + (1 * u + u * 1) • e₁ = e₀ + (2 * u) • e₁ := by
    rw [one_smul]
    congr 2
    ring
  rw [h2] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall hce)

private lemma linearizingCone_ceMap_zero :
    linearizingCone ceMap ceDisk 0 = {0} := by
  ext w
  rw [mem_linearizingCone_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, v, _, hv, rfl⟩
    have hd0 : HasDerivAt ceMap !₂[(1 : ℝ), 0] 0 := by
      simpa using hasDerivAt_ceMap 0
    have hfderiv_v : fderiv ℝ ceMap 0 v = v • !₂[(1 : ℝ), 0] := by
      rw [hd0.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply]
    have hG0 : ceMap 0 = 0 := by
      ext j
      fin_cases j <;> simp [ceMap]
    rw [hfderiv_v, hG0, zero_add] at hv
    change ((v • !₂[(1 : ℝ), 0]) 0) ^ 2 + ((v • !₂[(1 : ℝ), 0]) 1 - 1) ^ 2 ≤ 1 at hv
    have hv0_coord : (v • !₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = v := by simp
    have hv1_coord : (v • !₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp
    rw [hv0_coord, hv1_coord] at hv
    have hv0 : v = 0 := by nlinarith [sq_nonneg v]
    simp [hv0]
  · rintro rfl
    refine ⟨1, 0, zero_lt_one, ?_, by simp⟩
    simp [ceDisk, ceMap]

/-- Genuine Hilbert-space counterexample on `U = ℝ` and `X = EuclideanSpace ℝ (Fin 2)` with closed
convex disk `K₁ = {ζ | (ζ 0)² + (ζ 1 - 1)² ≤ 1}`, smooth constraint `G(u) = (u, u²)`, minimizer
`uStar = 0`, and global objective `f₀(u) = u² / 2`: every `f ∈ localMinObjectives (G ⁻¹' K₁) 0`
admits the quadratic surrogate model at `uStar = 0`, yet `L(K₁, 0)° = ℝ` is strictly larger than
`T_w(G ⁻¹' K₁, 0)° = {0}`, refuting the unclosed-cone inclusion `L(K₁, 0)° ⊆ T_w(G ⁻¹' K₁, 0)°`
and literal `IsGuignardCondition G K₁ 0`. -/
theorem counterexample_guignard_unclosed_radial_cone :
    let K₁ : Set (EuclideanSpace ℝ (Fin 2)) := {ζ | (ζ 0) ^ 2 + (ζ 1 - 1) ^ 2 ≤ 1}
    let G : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ !₂[u, u ^ 2]
    let uStar : ℝ := 0
    let f₀ : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    IsClosed K₁ ∧
      Convex ℝ K₁ ∧
      Differentiable ℝ G ∧
      Differentiable ℝ f₀ ∧
      uStar ∈ G ⁻¹' K₁ ∧
      (∀ u ∈ G ⁻¹' K₁, f₀ uStar ≤ f₀ u) ∧
      (∀ f ∈ localMinObjectives (G ⁻¹' K₁) uStar, IsSurrogateModel f G K₁ uStar 1) ∧
      ¬ (Optimization.polarCone (linearizingCone G K₁ uStar) ⊆
          Optimization.polarCone (weakSeqTangentCone (G ⁻¹' K₁) uStar)) ∧
      ¬ IsGuignardCondition G K₁ uStar := by
  change IsClosed ceDisk ∧ Convex ℝ ceDisk ∧ Differentiable ℝ ceMap ∧
    Differentiable ℝ (fun u : ℝ ↦ u ^ 2 / 2) ∧ (0 : ℝ) ∈ ceMap ⁻¹' ceDisk ∧
    (∀ u ∈ ceMap ⁻¹' ceDisk, (0 : ℝ) ^ 2 / 2 ≤ u ^ 2 / 2) ∧
    (∀ f ∈ localMinObjectives (ceMap ⁻¹' ceDisk) 0, IsSurrogateModel f ceMap ceDisk 0 1) ∧
    ¬ (Optimization.polarCone (linearizingCone ceMap ceDisk 0) ⊆
        Optimization.polarCone (weakSeqTangentCone (ceMap ⁻¹' ceDisk) 0)) ∧
    ¬ IsGuignardCondition ceMap ceDisk 0
  have hK₁_eq : ceDisk = Metric.closedBall (!₂[(0 : ℝ), 1]) 1 := by
    ext ζ
    simp only [ceDisk, Set.mem_ofPred, Metric.mem_closedBall, dist_eq_norm]
    have hnorm_sq : ‖ζ - !₂[(0 : ℝ), 1]‖ ^ 2 = (ζ 0) ^ 2 + (ζ 1 - 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, hnorm_sq]
  have hK₁_cl : IsClosed ceDisk := hK₁_eq ▸ Metric.isClosed_closedBall
  have hK₁_conv : Convex ℝ ceDisk := hK₁_eq ▸ convex_closedBall (!₂[(0 : ℝ), 1]) 1
  have hG_diff : Differentiable ℝ ceMap := fun u ↦ (hasDerivAt_ceMap u).differentiableAt
  have hf₀_diff : Differentiable ℝ (fun u : ℝ ↦ u ^ 2 / 2) :=
    (differentiable_id.pow 2).div_const 2
  have huStar_feas : (0 : ℝ) ∈ ceMap ⁻¹' ceDisk := by simp [ceDisk, ceMap]
  have hf₀_min : ∀ u ∈ ceMap ⁻¹' ceDisk, (0 : ℝ) ^ 2 / 2 ≤ u ^ 2 / 2 := by
    intro u _
    have hnn : 0 ≤ u ^ 2 / 2 := by positivity
    linarith
  have hIcc_sub : Icc (-1 : ℝ) 1 ⊆ ceMap ⁻¹' ceDisk := by
    intro u hu
    simp only [Set.mem_preimage, ceDisk, Set.mem_ofPred, ceMap, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    nlinarith [sq_nonneg u, hu2]
  have hdir_mem : ∀ s ∈ Icc (-1 : ℝ) 1, s ∈ weakSeqTangentCone (ceMap ⁻¹' ceDisk) 0 := by
    intro s hs
    apply seqTangentCone_subset_weakSeqTangentCone
    rw [mem_seqTangentCone_iff]
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨fun n ↦ t n * s, t, ?_, ?_, ?_, ht0, ?_⟩
    · intro n
      apply hIcc_sub
      have ht_nn : 0 ≤ t n := by dsimp [t]; positivity
      have ht_le1 : t n ≤ 1 := by
        dsimp [t]; rw [one_div]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    · intro n; dsimp [t]; positivity
    · simpa using ht0.mul_const s
    · have hconst : (fun n : ℕ ↦ (t n)⁻¹ • (t n * s - (0 : ℝ))) = fun _ ↦ s := by
        ext n
        have ht_ne : t n ≠ 0 := by dsimp [t]; positivity
        simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ht_ne]
      rw [hconst]
      exact tendsto_const_nhds
  have hpolar_weak_sub :
      Optimization.polarCone (weakSeqTangentCone (ceMap ⁻¹' ceDisk) 0) ⊆ {0} := by
    intro w hw
    rw [Optimization.mem_polarCone_iff] at hw
    have h1 := hw 1 (hdir_mem 1 ⟨by norm_num, by norm_num⟩)
    have h2 := hw (-1) (hdir_mem (-1) ⟨by norm_num, by norm_num⟩)
    simp only [RCLike.inner_apply, RCLike.conj_to_real] at h1 h2
    rw [Set.mem_singleton_iff]
    linarith
  have hpolar_lin_univ : Optimization.polarCone (linearizingCone ceMap ceDisk 0) = Set.univ := by
    rw [linearizingCone_ceMap_zero]
    ext w
    simp [Optimization.mem_polarCone_iff]
  have hsurr_all :
      ∀ f ∈ localMinObjectives (ceMap ⁻¹' ceDisk) 0, IsSurrogateModel f ceMap ceDisk 0 1 := by
    rw [forall_isSurrogateModel_iff_polarCone_subset zero_lt_one hK₁_conv huStar_feas,
      hpolar_lin_univ]
    exact subset_univ _
  have hnot_sub : ¬ (Optimization.polarCone (linearizingCone ceMap ceDisk 0) ⊆
      Optimization.polarCone (weakSeqTangentCone (ceMap ⁻¹' ceDisk) 0)) := by
    intro hsub
    have hmem : (1 : ℝ) ∈ Optimization.polarCone (linearizingCone ceMap ceDisk 0) := by
      simp [hpolar_lin_univ]
    have h0 := hpolar_weak_sub (hsub hmem)
    norm_num at h0
  have hnot_gcq : ¬ IsGuignardCondition ceMap ceDisk 0 := by
    rw [isGuignardCondition_iff]
    intro heq
    exact hnot_sub heq.symm.subset
  exact ⟨hK₁_cl, hK₁_conv, hG_diff, hf₀_diff, huStar_feas, hf₀_min, hsurr_all, hnot_sub, hnot_gcq⟩

end CounterexampleUnclosedRadialCone

end

end Papers.arxiv_2306_03261
