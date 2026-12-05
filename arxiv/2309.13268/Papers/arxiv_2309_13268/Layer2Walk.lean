module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.Layer3Prog
public import Papers.arxiv_2309_13268.VertexWalk
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer 2 Graph-Independent Angles, Registers, and `2 r₁`-Query Walk Step

This module builds the Layer-2 vertex-walk infrastructure (`main.tex:730-746`) for Guanzhong Li
and Lvzhou Li, *Derandomization of quantum algorithm for triangle finding* (`arXiv:2309.13268`):

* **Graph-independent exact angles (`l2IterCount`, `l2Angles`, `l2Angles_spec`)**: extracts the
  fixed-`β` exact-search phase pair `(α₁, α₂)` from Lemma 3 (`fixed_beta_exact_search`) and Lemma 1
  (`vertexWalk_eedp_5d`) solely on the 5-dimensional reduced space `ℂ⁵`, independent of the graph
  `G` or target set `K`, yielding `layer2_exact_search_fixed_angles`.
* **Layer-2 fiber registers (`L2Pos`, `L2Data`, `L2WalkWork`, `L2State`, `L2FiberWork`)**: boxed
  structures storing `(R₂, yIdx, G₁₂, yCol, l3)` on a fixed outer `r₁`-subset `R₁`.
* **Layer-2 vertex-walk step (`l2WalkStepProg`)**: concrete `2 * r₁`-query `QProg` implementing
  `W₂(θ₁, θ₂) = Q_y† ∘ Π_B† ∘ U_B(θ₂) ∘ Π_B ∘ Q_y ∘ U_A(θ₁)`, intertwined with
  `vertexWalkStep (n - r₁) r₂ θ₁ θ₂` via the isometric embedding `l2FiberEmbed`.
* **0-query preparation (`l2PrepUnitary`)**: prepares the uniform vertex-walk initial state from
  Layer 1's stored data state `l2FiberInitState` (`|D(R₁)⟩`) without any oracle queries.
-/

public section

namespace Papers.arxiv_2309_13268

open Finset Cslib.Quantum
open scoped InnerProductSpace BigOperators

/-! ### 1. Graph-Independent Layer-2 Exact Search Angles (`l2IterCount`, `l2Angles`) -/

/-- Layer-2 outer iteration count `k₂ = ⌈14 / √ε₂⌉ + 1 = O(√(n₁ / r₂))`. -/
@[expose] noncomputable def l2IterCount (n₁ r₂ : ℕ) : ℕ :=
  Nat.ceil (14 / Real.sqrt (vw5Prob n₁ r₂ 2)) + 1

theorem l2IterCount_le (n₁ r₂ : ℕ) :
    (l2IterCount n₁ r₂ : ℝ) ≤ 14 / Real.sqrt (vw5Prob n₁ r₂ 2) + 2 := by
  unfold l2IterCount; push_cast
  have h := (Nat.ceil_lt_add_one
    (by positivity : (0 : ℝ) ≤ 14 / Real.sqrt (vw5Prob n₁ r₂ 2))).le
  linarith only [h]

/-- Marked class-2 subspace of `VertexWalkSpace n₁ r₂` for a 2-element subset `K`. -/
@[expose] noncomputable def l2MarkedSubspace (n₁ r₂ : ℕ) (K : Finset (Fin n₁)) :
    Submodule ℂ (VertexWalkSpace n₁ r₂) :=
  Submodule.span ℂ ((fun s ↦ vwKet s) '' (vertexWalkClass n₁ r₂ K 2 : Set _))

theorem vwKet_mem_l2MarkedSubspace {n₁ r₂ : ℕ} {K : Finset (Fin n₁)}
    {s : VertexWalkState n₁ r₂} (hs : s ∈ vertexWalkClass n₁ r₂ K 2) :
    vwKet s ∈ l2MarkedSubspace n₁ r₂ K :=
  Submodule.subset_span ⟨s, hs, rfl⟩

theorem vwKet_mem_orthogonal_l2MarkedSubspace {n₁ r₂ : ℕ} {K : Finset (Fin n₁)}
    {s : VertexWalkState n₁ r₂} (hs : s ∉ vertexWalkClass n₁ r₂ K 2) :
    vwKet s ∈ (l2MarkedSubspace n₁ r₂ K)ᗮ := by
  rw [l2MarkedSubspace, Submodule.mem_orthogonal]; intro u hu
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
  rintro _ ⟨s', hs', rfl⟩
  have hne : s' ≠ s := fun h ↦ hs (h ▸ hs')
  change ⟪EuclideanSpace.single s' (1 : ℂ), EuclideanSpace.single s (1 : ℂ)⟫_ℂ = 0
  rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single, hne.symm]

/-- Graph-independent 5D exactness specification for the Layer-2 phase pair `(α₁, α₂)`. -/
def l2AnglesProp (n₁ r₂ : ℕ) (p : ℝ × ℝ) : Prop :=
  let M₅ : Submodule ℂ (EuclideanSpace ℂ (Fin 5)) := ℂ ∙ EuclideanSpace.single (2 : Fin 5) (1 : ℂ)
  let U₅ := iterLinearIsometryEquiv
    (vw5Step n₁ r₂ (vwEedpTheta1 n₁ r₂) (vwEedpTheta2 n₁ r₂)) (vwEedpT r₂)
  let W₅ := ((markedPhaseShift M₅ p.2).trans U₅).trans ((markedPhaseShift M₅ p.1).trans U₅)
  ‖⟪EuclideanSpace.single (2 : Fin 5) (1 : ℂ), W₅^[l2IterCount n₁ r₂] (vw5Init n₁ r₂)⟫_ℂ‖ = 1

private theorem exists_l2Angles {n₁ r₂ : ℕ} (hr₂ : 2 ≤ r₂) (hscale : 32 * r₂ ≤ n₁) :
    ∃ p : ℝ × ℝ, l2AnglesProp n₁ r₂ p := by
  have hN10 : 10 ≤ n₁ := by omega
  have hN : r₂ + 3 ≤ n₁ := by omega
  set lam := vw5Prob n₁ r₂ 2
  have hlam_pos : 0 < lam := vw5Prob_pos hr₂ hN 2
  have hlam_le : lam ≤ 1 / 16 := by
    have hfrac := layer2_marked_fraction (n₁ := n₁) (r₂ := r₂) (by omega)
    dsimp only [lam]; rw [hfrac]
    have h1 : 1 - (r₂ : ℝ) / ((n₁ : ℝ) - 1) ≤ 1 := by
      have : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast (by omega : 2 ≤ n₁)
      have hpos : (0 : ℝ) ≤ (r₂ : ℝ) / ((n₁ : ℝ) - 1) :=
        div_nonneg (by positivity) (by linarith only [this])
      linarith only [hpos]
    have h2 : 2 * ((r₂ : ℝ) / (n₁ : ℝ)) ≤ 1 / 16 := by
      have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (by omega : 0 < n₁)
      rw [show 2 * ((r₂ : ℝ) / (n₁ : ℝ)) = (2 * (r₂ : ℝ)) / (n₁ : ℝ) by ring,
        div_le_iff₀ hn1_pos]
      have : 32 * (r₂ : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hscale
      linarith only [this]
    nlinarith only [h1, h2, (by positivity : 0 ≤ 2 * ((r₂ : ℝ) / (n₁ : ℝ)))]
  have hk : 14 / Real.sqrt lam < (l2IterCount n₁ r₂ : ℝ) := by
    unfold l2IterCount; push_cast
    linarith only [Nat.le_ceil (14 / Real.sqrt lam)]
  set β := vwEedpBeta n₁ r₂
  set β' := 2 * Real.pi - β
  have hpb := vwEedp_param_bounds hN10 hr₂ hN
  have hβ'_0 : 0 < β' := by linarith only [hpb.2.2.2, Real.pi_pos]
  have hβ'_2pi : β' < 2 * Real.pi := by linarith only [hpb.2.2.1, Real.pi_pos]
  have hsin_eq : Real.sin (β' / 2) = Real.sin (β / 2) := by
    rw [show β' / 2 = Real.pi - β / 2 by simp only [β']; ring, Real.sin_pi_sub]
  have hsin_ge : 0.06 ≤ Real.sin (β' / 2) := by
    rw [hsin_eq]
    have h1 : 0.02 * Real.pi < β / 2 := by linarith only [hpb.2.2.1]
    have h2 : β / 2 < 0.8 * Real.pi := by linarith only [hpb.2.2.2]
    have hsin002 : 0.06 ≤ Real.sin (0.02 * Real.pi) := by
      have hgt := (Real.sin_gt_sub_cube (by positivity : 0 < 0.02 * Real.pi)).le
      have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
      have h2' : (0.02 * Real.pi) ^ 2 ≤ 0.004 := by nlinarith only [hpi_lo, hpi_hi]
      have h3' : (0.02 * Real.pi) ^ 3 ≤ 0.001 := by nlinarith only [h2', hpi_lo, hpi_hi]
      linarith only [hgt, hpi_lo, h3']
    by_cases hmid : β / 2 ≤ Real.pi / 2
    · exact le_trans hsin002 (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [Real.pi_pos]) hmid h1.le)
    · push Not at hmid
      rw [← Real.sin_pi_sub]
      exact le_trans hsin002 (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [Real.pi_pos]) (by linarith only [hmid])
        (by linarith only [h2, Real.pi_pos]))
  have hsin_pos : 0 < Real.sin (β' / 2) := by linarith only [hsin_ge]
  have harg_le : Real.sqrt lam * Real.sin (β' / 2) ≤ 1 / 4 := by
    have hslam : Real.sqrt lam ≤ 1 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith only [hlam_le]
    nlinarith only [hslam, hsin_pos, Real.sin_le_one (β' / 2)]
  set a := Real.sqrt lam * Real.sin (β' / 2)
  have harcsin_pos : 0 < Real.arcsin a :=
    Real.arcsin_pos.mpr (mul_pos (Real.sqrt_pos.mpr hlam_pos) hsin_pos)
  have harcsin_lt : 4 * Real.arcsin a < Real.pi / 2 := by
    have h14 : Real.arcsin (1 / 4) < Real.pi / 8 := by
      rw [Real.arcsin_lt_iff_lt_sin ⟨by norm_num, by norm_num⟩
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩]
      have hgt := Real.sin_gt_sub_cube (by positivity : 0 < Real.pi / 8)
      have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
      have h2' : (Real.pi / 8) ^ 2 ≤ 0.16 := by nlinarith only [hpi_lo, hpi_hi]
      have h3' : (Real.pi / 8) ^ 3 ≤ 0.07 := by nlinarith only [h2', hpi_lo, hpi_hi]
      linarith only [hgt, hpi_lo, h3']
    linarith only [Real.arcsin_le_arcsin harg_le, h14]
  have hmod_eq : modPiHalf (4 * Real.arcsin a) = 4 * Real.arcsin a :=
    modPiHalf_eq_self (by linarith only [harcsin_pos, Real.pi_pos]) (by linarith only [harcsin_lt])
  have hmod_ne : modPiHalf (4 * Real.arcsin a) ≠ 0 := by rw [hmod_eq]; linarith only [harcsin_pos]
  have hk_lower : betaFixedKLower lam β' < (l2IterCount n₁ r₂ : ℝ) := by
    rw [betaFixedKLower_eq_of_pos_lt (by linarith only [harcsin_pos])
      (by linarith only [harcsin_lt])]
    have hge : a ≤ Real.arcsin a := by
      have ha0 : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg lam) hsin_pos.le
      have hsin_le := Real.sin_le (Real.arcsin_nonneg.mpr ha0)
      rwa [Real.sin_arcsin (by linarith only [ha0]) (by linarith only [harg_le])] at hsin_le
    have hden_ge : 0.24 * Real.sqrt lam ≤ 4 * Real.arcsin a := by
      nlinarith only [hge, hsin_ge, Real.sqrt_nonneg lam]
    have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
    have hfrac : Real.pi / (4 * Real.arcsin a) ≤ 14 / Real.sqrt lam := by
      rw [div_le_div_iff₀ (by linarith only [harcsin_pos]) (Real.sqrt_pos.mpr hlam_pos)]
      nlinarith only [hden_ge, hpi_hi, Real.sqrt_nonneg lam]
    linarith only [hfrac, hk]
  set M₅ : Submodule ℂ (EuclideanSpace ℂ (Fin 5)) := ℂ ∙ EuclideanSpace.single (2 : Fin 5) (1 : ℂ)
  set ψ₅ := vw5Init n₁ r₂
  have he_norm : ‖EuclideanSpace.single (2 : Fin 5) (1 : ℂ)‖ = 1 := by
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hproj5 : (M₅.starProjection ψ₅ : EuclideanSpace ℂ (Fin 5)) =
      (Real.sqrt lam : ℂ) • EuclideanSpace.single (2 : Fin 5) (1 : ℂ) := by
    have hinner : ⟪EuclideanSpace.single (2 : Fin 5) (1 : ℂ), ψ₅⟫_ℂ = (Real.sqrt lam : ℂ) := by
      rw [EuclideanSpace.inner_single_left]; simp [ψ₅, vw5Init_apply, lam]
    have hker : M₅.starProjection
        (ψ₅ - (Real.sqrt lam : ℂ) • EuclideanSpace.single (2 : Fin 5) (1 : ℂ)) = 0 := by
      refine LinearMap.mem_ker.mp ((Submodule.ker_starProjection M₅).symm ▸ ?_)
      rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left, inner_sub_right, inner_smul_right, hinner, inner_self_eq_norm_sq_to_K,
        he_norm]; simp
    conv_lhs =>
      rw [show ψ₅ = (Real.sqrt lam : ℂ) • EuclideanSpace.single (2 : Fin 5) (1 : ℂ) +
        (ψ₅ - (Real.sqrt lam : ℂ) • EuclideanSpace.single (2 : Fin 5) (1 : ℂ)) by abel]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)), hker, add_zero]
  have hproj_sq : ‖(M₅.starProjection ψ₅ : EuclideanSpace ℂ (Fin 5))‖ ^ 2 = lam := by
    rw [hproj5, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), he_norm,
      mul_one, Real.sq_sqrt hlam_pos.le]
  have hket_eq : ketTarget M₅ ψ₅ = EuclideanSpace.single (2 : Fin 5) (1 : ℂ) :=
    ketTarget_eq_of_proj_eq_smul hproj5 (Real.sqrt_pos.mpr hlam_pos) he_norm
  obtain ⟨α₁, α₂, hsearch⟩ := fixed_beta_exact_search (M := M₅) (ψ₀ := ψ₅) (norm_vw5Init hr₂ hN)
    (by rw [hproj_sq]; exact hlam_pos) hβ'_0 hβ'_2pi (by rw [hproj_sq]; exact hmod_ne)
    (by rw [hproj_sq]; exact hk_lower)
  refine ⟨(α₁, α₂), ?_⟩
  unfold l2AnglesProp
  set U₅ := iterLinearIsometryEquiv
    (vw5Step n₁ r₂ (vwEedpTheta1 n₁ r₂) (vwEedpTheta2 n₁ r₂)) (vwEedpT r₂)
  set Q₅ := (genGrover M₅ ψ₅ α₂ β').trans (genGrover M₅ ψ₅ α₁ β')
  set W₅ := ((markedPhaseShift M₅ α₂).trans U₅).trans ((markedPhaseShift M₅ α₁).trans U₅)
  have h5_eedp := (vertexWalk_eedp_5d hN10 hr₂ hN).2
  have hW₅_step : ∀ v : EuclideanSpace ℂ (Fin 5),
      W₅ v = Complex.exp (Complex.I * ((2 * β : ℝ) : ℂ)) • Q₅ v := fun v ↦ by
    simp only [W₅, U₅, Q₅, LinearIsometryEquiv.trans_apply, iterLinearIsometryEquiv_apply,
      genGrover_apply, β', ψ₅, β, initPhaseShift_two_pi_sub]
    rw [h5_eedp, h5_eedp, map_smul, map_smul, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hW₅_iter : ∀ k : ℕ, W₅^[k] ψ₅ =
      Complex.exp (Complex.I * (((k : ℝ) * (2 * β) : ℝ) : ℂ)) • Q₅^[k] ψ₅ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul, hW₅_step,
        smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  change ‖⟪EuclideanSpace.single (2 : Fin 5) (1 : ℂ), W₅^[l2IterCount n₁ r₂] ψ₅⟫_ℂ‖ = 1
  rw [hW₅_iter, inner_smul_right, norm_mul,
    show ‖Complex.exp (Complex.I * (((l2IterCount n₁ r₂ : ℝ) * (2 * β) : ℝ) : ℂ))‖ = 1 by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _, one_mul, ← hket_eq]
  exact hsearch

/-- Canonical graph-independent Layer-2 exact search angles `(α₁, α₂)` depending only on
`(n₁, r₂)`. -/
noncomputable def l2Angles (n₁ r₂ : ℕ) : ℝ × ℝ := by
  classical exact if h : ∃ p, l2AnglesProp n₁ r₂ p then h.choose else (0, 0)

theorem l2Angles_spec {n₁ r₂ : ℕ} (hr₂ : 2 ≤ r₂) (hscale : 32 * r₂ ≤ n₁) :
    l2AnglesProp n₁ r₂ (l2Angles n₁ r₂) := by
  classical
  have hex := exists_l2Angles hr₂ hscale
  unfold l2Angles
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- Any two unit vectors with `‖⟪u, x⟫‖ = 1` are collinear (`x = ⟪u, x⟫ • u`). -/
theorem eq_smul_of_norm_inner_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u x : E} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (h : ‖⟪u, x⟫_ℂ‖ = 1) :
    x = ⟪u, x⟫_ℂ • u := by
  have hsq : ‖x - ⟪u, x⟫_ℂ • u‖ ^ 2 = 0 := by
    have hC : ⟪x - ⟪u, x⟫_ℂ • u, x - ⟪u, x⟫_ℂ • u⟫_ℂ = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hx, hu]
      have hc : (starRingEnd ℂ) ⟪u, x⟫_ℂ * ⟪u, x⟫_ℂ = 1 := by
        rw [Complex.conj_mul', h]; simp
      have hsym : ⟪x, u⟫_ℂ = (starRingEnd ℂ) ⟪u, x⟫_ℂ := (inner_conj_symm x u).symm
      rw [hsym]
      simp only [Complex.coe_algebraMap, one_pow, Complex.ofReal_one, mul_one]
      linear_combination -hc
    rw [inner_self_eq_norm_sq_to_K] at hC
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_zero,
      Complex.ofReal_inj] at hC
    exact hC
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- **Graph-Independent Full-Space Exactness**: Using the fixed angles `(α₁, α₂) = l2Angles n₁ r₂`,
for EVERY 2-element subset `K ⊆ Fin n₁`, `l2IterCount n₁ r₂` alternating rounds land strictly on
the ray `ℂ ∙ vw5BasisVec n₁ r₂ K 2 ⊆ l2MarkedSubspace n₁ r₂ K`. -/
theorem layer2_exact_search_fixed_angles {n₁ r₂ : ℕ} {K : Finset (Fin n₁)} (hK : K.card = 2)
    (hr₂ : 2 ≤ r₂) (hscale : 32 * r₂ ≤ n₁) :
    let t := vwEedpT r₂
    let U :=
      iterLinearIsometryEquiv (vertexWalkStep n₁ r₂ (vwEedpTheta1 n₁ r₂) (vwEedpTheta2 n₁ r₂)) t
    let M := l2MarkedSubspace n₁ r₂ K
    let α := l2Angles n₁ r₂
    let res :=
      (((markedPhaseShift M α.2).trans U).trans ((markedPhaseShift M α.1).trans U))^[
        l2IterCount n₁ r₂] (vertexWalkInit n₁ r₂)
    res ∈ (ℂ ∙ vw5BasisVec n₁ r₂ K 2) ∧ res ∈ M ∧ ‖res‖ = 1 := by
  intro t U M α res
  have hN : r₂ + 3 ≤ n₁ := by omega
  have hspec := l2Angles_spec hr₂ hscale
  unfold l2AnglesProp at hspec
  let E := vertexWalkEmbed n₁ r₂ K hK hr₂ hN
  set M₅ : Submodule ℂ (EuclideanSpace ℂ (Fin 5)) := ℂ ∙ EuclideanSpace.single (2 : Fin 5) (1 : ℂ)
  set U₅ := iterLinearIsometryEquiv (vw5Step n₁ r₂ (vwEedpTheta1 n₁ r₂) (vwEedpTheta2 n₁ r₂)) t
  set W₅ := ((markedPhaseShift M₅ α.2).trans U₅).trans ((markedPhaseShift M₅ α.1).trans U₅)
  set Wfull := ((markedPhaseShift M α.2).trans U).trans ((markedPhaseShift M α.1).trans U)
  have hmarked : ∀ (θ : ℝ) (v : EuclideanSpace ℂ (Fin 5)),
      markedPhaseShift M θ (E v) = E (markedPhaseShift M₅ θ v) := by
    intro θ v
    have hv : v = ∑ i : Fin 5, v i • EuclideanSpace.single i (1 : ℂ) := by
      ext j; simp [eucl_sum_apply, EuclideanSpace.single]
    have hE_single : ∀ i : Fin 5, E (EuclideanSpace.single i (1 : ℂ)) = vw5BasisVec n₁ r₂ K i := by
      intro i
      rw [show E _ = vertexWalkEmbed n₁ r₂ K hK hr₂ hN (EuclideanSpace.single i (1 : ℂ)) from rfl,
        vertexWalkEmbed_apply, Finset.sum_eq_single i]
      · simp [EuclideanSpace.single]
      · intro j _ hji; simp [EuclideanSpace.single, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hmem_full : vw5BasisVec n₁ r₂ K 2 ∈ M :=
      vw5BasisVec_mem_of_vwKet_mem fun s hs ↦ vwKet_mem_l2MarkedSubspace hs
    have horth_full : ∀ i : Fin 5, i ≠ 2 → vw5BasisVec n₁ r₂ K i ∈ Mᗮ := by
      intro i hi; rw [Submodule.mem_orthogonal]; intro u hu
      unfold M l2MarkedSubspace at hu
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
      rintro _ ⟨s, hs, rfl⟩
      rw [PiLp.inner_apply, Finset.sum_eq_single s]
      · have hsnot : s ∉ vertexWalkClass n₁ r₂ K i :=
          Finset.disjoint_left.mp (vertexWalkClass_disjoint K hi.symm) hs
        simp [vwKet_apply, vw5BasisVec_apply, hsnot]
      · intro s' _ hne; simp [vwKet_apply, hne]
      · intro hs'; exact absurd (Finset.mem_univ s) hs'
    have horth_5 : ∀ i : Fin 5, i ≠ 2 → EuclideanSpace.single i (1 : ℂ) ∈ M₅ᗮ := fun i hi ↦ by
      rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single, hi]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, hE_single]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = 2
    · subst hi; rw [markedPhaseShift_of_mem _ hmem_full,
        markedPhaseShift_of_mem _ (Submodule.mem_span_singleton_self _), map_smul, hE_single]
    · rw [markedPhaseShift_of_mem_orthogonal _ (horth_full i hi),
        markedPhaseShift_of_mem_orthogonal _ (horth_5 i hi), hE_single]
  have hinter : ∀ k : ℕ, Wfull^[k] (E (vw5Init n₁ r₂)) = E (W₅^[k] (vw5Init n₁ r₂)) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [Wfull, W₅, U, U₅, LinearIsometryEquiv.trans_apply, iterLinearIsometryEquiv_apply]
      rw [hmarked, vertexWalkStep_embed hK hr₂ hN, hmarked, vertexWalkStep_embed hK hr₂ hN]
  have hnorm5 : ‖W₅^[l2IterCount n₁ r₂] (vw5Init n₁ r₂)‖ = 1 := by
    have hiter_norm : ∀ k : ℕ, ‖W₅^[k] (vw5Init n₁ r₂)‖ = 1 := fun k ↦ by
      induction k with
      | zero => exact norm_vw5Init hr₂ hN
      | succ k ih => rw [Function.iterate_succ_apply', LinearIsometryEquiv.norm_map, ih]
    exact hiter_norm _
  have he_norm : ‖EuclideanSpace.single (2 : Fin 5) (1 : ℂ)‖ = 1 := by
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  have h5_eq : W₅^[l2IterCount n₁ r₂] (vw5Init n₁ r₂) =
      ⟪EuclideanSpace.single (2 : Fin 5) (1 : ℂ), W₅^[l2IterCount n₁ r₂] (vw5Init n₁ r₂)⟫_ℂ •
        EuclideanSpace.single (2 : Fin 5) (1 : ℂ) :=
    eq_smul_of_norm_inner_eq_one he_norm hnorm5 hspec
  have hE2 : E (EuclideanSpace.single (2 : Fin 5) (1 : ℂ)) = vw5BasisVec n₁ r₂ K 2 := by
    rw [show E _ = vertexWalkEmbed n₁ r₂ K hK hr₂ hN (EuclideanSpace.single (2 : Fin 5) (1 : ℂ))
      from rfl, vertexWalkEmbed_apply, Finset.sum_eq_single 2]
    · simp [EuclideanSpace.single]
    · intro j _ hj; simp [EuclideanSpace.single, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hres_eq : res =
      ⟪EuclideanSpace.single (2 : Fin 5) (1 : ℂ), W₅^[l2IterCount n₁ r₂] (vw5Init n₁ r₂)⟫_ℂ •
        vw5BasisVec n₁ r₂ K 2 := by
    dsimp only [res]
    conv_lhs => rw [← vertexWalkEmbed_init hK hr₂ hN, hinter, h5_eq, map_smul, hE2]
  have hmem_M : vw5BasisVec n₁ r₂ K 2 ∈ M :=
    vw5BasisVec_mem_of_vwKet_mem fun s hs ↦ vwKet_mem_l2MarkedSubspace hs
  refine ⟨?_, ?_, ?_⟩
  · rw [hres_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [hres_eq]; exact Submodule.smul_mem _ _ hmem_M
  · dsimp only [res]
    rw [← vertexWalkEmbed_init hK hr₂ hN, hinter, LinearIsometry.norm_map, hnorm5]

/-! ### 2. Layer-2 Registers, Subspace Embedding, and `2 r₁`-Query Walk Step -/

/-- Layer-2 position register `(R₂, yIdx)` where `R₂ ⊆ [n]` has size `r₂` and `yIdx` indexes
`[n] \ (R₁ ∪ R₂)`. -/
@[ext] structure L2Pos (n r₁ r₂ : ℕ) where
  /-- Current `r₂`-subset `R₂`. -/
  R₂ : SubsetCard n r₂
  /-- Index into `[n] \ (R₁ ∪ R₂)` specifying the current Layer-2 walk vertex `y`. -/
  yIdx : Fin (n - r₁ - r₂)
  deriving DecidableEq

/-- Equivalence between `L2Pos` and `SubsetCard n r₂ × Fin (n - r₁ - r₂)`. -/
def L2Pos.equivProd (n r₁ r₂ : ℕ) :
    L2Pos n r₁ r₂ ≃ SubsetCard n r₂ × Fin (n - r₁ - r₂) where
  toFun p := (p.R₂, p.yIdx)
  invFun t := ⟨t.1, t.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

instance (n r₁ r₂ : ℕ) : Fintype (L2Pos n r₁ r₂) :=
  Fintype.ofEquiv _ (L2Pos.equivProd n r₁ r₂).symm

/-- Combined Layer-2 edge-weight matrix storing `r₁ × (r₂ + 1)` weights (`G₁₂` plus `yCol`). -/
abbrev L2Data (M r₁ r₂ : ℕ) := Fin (r₁ * (r₂ + 1)) → WeightBits M

/-- Equivalence packing `(G₁₂, yCol)` into `L2Data M r₁ r₂`. -/
def l2TableEquiv (M r₁ r₂ : ℕ) :
    (L1DataMat M r₁ r₂ × (Fin r₁ → WeightBits M)) ≃ L2Data M r₁ r₂ where
  toFun p q :=
    let ij := (finProdFinEquiv (m := r₁) (n := r₂ + 1)).symm q
    if h : ij.2.val < r₂ then p.1 (finProdFinEquiv (ij.1, ⟨ij.2.val, h⟩)) else p.2 ij.1
  invFun f :=
    (fun q ↦
      let ij := (finProdFinEquiv (m := r₁) (n := r₂)).symm q
      f (finProdFinEquiv (ij.1, ij.2.castSucc)),
     fun i ↦ f (finProdFinEquiv (i, Fin.last r₂)))
  left_inv p := by
    rcases p with ⟨G₁₂, yCol⟩
    refine Prod.ext (funext fun q ↦ ?_) (funext fun i ↦ ?_)
    · simp only [Equiv.symm_apply_apply, Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta,
        Prod.mk.eta, Equiv.apply_symm_apply]
    · simp only [Equiv.symm_apply_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  right_inv f := by
    funext q
    set ij := (finProdFinEquiv (m := r₁) (n := r₂ + 1)).symm q with hij
    have hq : finProdFinEquiv ij = q := by rw [hij, Equiv.apply_symm_apply]
    dsimp only; rw [← hij]
    by_cases h : ij.2.val < r₂
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
      have hcast : (⟨ij.2.val, h⟩ : Fin r₂).castSucc = ij.2 := Fin.ext rfl
      rw [hcast, Prod.mk.eta, hq]
    · have hlast : ij.2 = Fin.last r₂ := Fin.ext (by have := ij.2.isLt; simp; omega)
      simp only [h, ↓reduceDIte, ← hlast, Prod.mk.eta, hq]

/-- Boxed Layer-2 walk workspace `(pos, tbl)` so `DecidableEq` synthesizes without deep `Prod`
nesting. -/
@[ext] structure L2WalkWork (n M r₁ r₂ : ℕ) where
  /-- Layer-2 walk position `(R₂, yIdx)`. -/
  pos : L2Pos n r₁ r₂
  /-- Packed `r₁ × (r₂ + 1)` edge-weight table `(G₁₂, yCol)`. -/
  tbl : L2Data M r₁ r₂
  deriving DecidableEq

/-- Equivalence between `L2WalkWork` and `L2Pos × L2Data`. -/
@[expose] def L2WalkWork.equivProd (n M r₁ r₂ : ℕ) :
    L2WalkWork n M r₁ r₂ ≃ L2Pos n r₁ r₂ × L2Data M r₁ r₂ where
  toFun w := (w.pos, w.tbl)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

instance (n M r₁ r₂ : ℕ) : Fintype (L2WalkWork n M r₁ r₂) :=
  Fintype.ofEquiv _ (L2WalkWork.equivProd n M r₁ r₂).symm

/-- Classical Layer-2 state `(R₂, yIdx, G₁₂, yCol)` controlling the Layer-3 phase oracle. -/
@[ext] structure L2State (n M r₁ r₂ : ℕ) where
  /-- Current `r₂`-subset `R₂`. -/
  R₂ : SubsetCard n r₂
  /-- Index of `y` inside `[n] \ (R₁ ∪ R₂)`. -/
  yIdx : Fin (n - r₁ - r₂)
  /-- Stored `r₁ × r₂` matrix `G_{R₁, R₂}`. -/
  G₁₂ : L1DataMat M r₁ r₂
  /-- Temporary `r₁`-vector for column `G_{R₁, y}` (`0` outside walk steps). -/
  yCol : Fin r₁ → WeightBits M
  deriving DecidableEq

/-- Equivalence between `L2State` and nested products (for `Fintype`). -/
def L2State.equivProd (n M r₁ r₂ : ℕ) :
    L2State n M r₁ r₂ ≃
      SubsetCard n r₂ × Fin (n - r₁ - r₂) × L1DataMat M r₁ r₂ × (Fin r₁ → WeightBits M) where
  toFun st := (st.R₂, st.yIdx, st.G₁₂, st.yCol)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _⟩ ↦ rfl

instance (n M r₁ r₂ : ℕ) : Fintype (L2State n M r₁ r₂) :=
  Fintype.ofEquiv _ (L2State.equivProd n M r₁ r₂).symm

/-- Complete Layer-2 fiber workspace `(R₂, yIdx, G₁₂, yCol, l3)` on a fixed `R₁`. -/
@[ext] structure L2FiberWork (n M r₁ r₂ m : ℕ) where
  /-- Current `r₂`-subset `R₂`. -/
  R₂ : SubsetCard n r₂
  /-- Index of `y` inside `[n] \ (R₁ ∪ R₂)`. -/
  yIdx : Fin (n - r₁ - r₂)
  /-- Stored `r₁ × r₂` matrix `G_{R₁, R₂}`. -/
  G₁₂ : L1DataMat M r₁ r₂
  /-- Temporary `r₁`-vector for column `G_{R₁, y}`. -/
  yCol : Fin r₁ → WeightBits M
  /-- Boxed Layer-3+4 workspace ancilla. -/
  l3 : L3WorkBox n M r₁ r₂ m
  deriving DecidableEq

/-- Equivalence factoring `L2FiberWork` as `L3WorkBox × L2State` for Layer-3 control. -/
@[expose, simps] def L2FiberWork.equivL3State (n M r₁ r₂ m : ℕ) :
    L2FiberWork n M r₁ r₂ m ≃ L3WorkBox n M r₁ r₂ m × L2State n M r₁ r₂ where
  toFun w := (w.l3, ⟨w.R₂, w.yIdx, w.G₁₂, w.yCol⟩)
  invFun p := ⟨p.2.R₂, p.2.yIdx, p.2.G₁₂, p.2.yCol, p.1⟩
  left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ ↦ rfl

/-- Equivalence factoring `L2FiberWork` as `L2WalkWork × L3WorkBox` for Layer-2 walk steps. -/
@[expose] def L2FiberWork.equivWalkL3 (n M r₁ r₂ m : ℕ) :
    L2FiberWork n M r₁ r₂ m ≃ L2WalkWork n M r₁ r₂ × L3WorkBox n M r₁ r₂ m where
  toFun w := (⟨⟨w.R₂, w.yIdx⟩, l2TableEquiv M r₁ r₂ (w.G₁₂, w.yCol)⟩, w.l3)
  invFun p :=
    let t := (l2TableEquiv M r₁ r₂).symm p.1.tbl
    ⟨p.1.pos.R₂, p.1.pos.yIdx, t.1, t.2, p.2⟩
  left_inv w := by rcases w with ⟨_, _, _, _, _⟩; simp [Equiv.symm_apply_apply]
  right_inv p := by rcases p with ⟨⟨⟨_, _⟩, _⟩, _⟩; simp [Equiv.apply_symm_apply]

instance (n M r₁ r₂ m : ℕ) : Fintype (L2FiberWork n M r₁ r₂ m) :=
  Fintype.ofEquiv _ (L2FiberWork.equivL3State n M r₁ r₂ m).symm

/-- Boxed passive registers `(R₂, G₁₂, yCol, l3)` untouched by `l2PrepUnitary`. -/
@[ext] structure L2PrepRest (n M r₁ r₂ m : ℕ) where
  /-- Current `r₂`-subset `R₂`. -/
  R₂ : SubsetCard n r₂
  /-- Stored `r₁ × r₂` matrix `G_{R₁, R₂}`. -/
  G₁₂ : L1DataMat M r₁ r₂
  /-- Temporary `r₁`-vector `yCol`. -/
  yCol : Fin r₁ → WeightBits M
  /-- Boxed Layer-3+4 workspace ancilla. -/
  l3 : L3WorkBox n M r₁ r₂ m
  deriving DecidableEq

/-- Equivalence factoring `L2FiberWork` as `Fin (n - r₁ - r₂) × L2PrepRest`. -/
def L2FiberWork.equivPrep (n M r₁ r₂ m : ℕ) :
    L2FiberWork n M r₁ r₂ m ≃ Fin (n - r₁ - r₂) × L2PrepRest n M r₁ r₂ m where
  toFun w := (w.yIdx, ⟨w.R₂, w.G₁₂, w.yCol, w.l3⟩)
  invFun p := ⟨p.2.R₂, p.1, p.2.G₁₂, p.2.yCol, p.2.l3⟩
  left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ ↦ rfl

/-- Equivalence between `L2PrepRest` and nested products (for `Fintype`). -/
def L2PrepRest.equivProd (n M r₁ r₂ m : ℕ) :
    L2PrepRest n M r₁ r₂ m ≃
      SubsetCard n r₂ × L1DataMat M r₁ r₂ × (Fin r₁ → WeightBits M) × L3WorkBox n M r₁ r₂ m where
  toFun r := (r.R₂, r.G₁₂, r.yCol, r.l3)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _⟩ ↦ rfl

instance (n M r₁ r₂ m : ℕ) : Fintype (L2PrepRest n M r₁ r₂ m) :=
  Fintype.ofEquiv _ (L2PrepRest.equivProd n M r₁ r₂ m).symm

/-- Vertex `y ∈ [n] \ (R₁ ∪ R₂)` corresponding to `p : L2Pos n r₁ r₂`. -/
@[expose] def l2YVertex {n r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (p : L2Pos n r₁ r₂) : Fin n :=
  let rem : Finset (Fin n) := Finset.univ \ (R₁.val ∪ p.R₂.val)
  if h : rem.card = n - r₁ - r₂ then rem.orderEmbOfFin h p.yIdx else ⟨0, hn⟩

/-- Complement embedding `Fin (n - r₁) ↪o Fin n` enumerating `[n] \ R₁` in ascending order. -/
@[expose] def l2CompEmb {n r₁ : ℕ} (R₁ : SubsetCard n r₁) : Fin (n - r₁) ↪o Fin n :=
  (Finset.univ \ R₁.val).orderEmbOfFin (by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, R₁.prop])

theorem l2CompEmb_notMem {n r₁ : ℕ} (R₁ : SubsetCard n r₁) (j : Fin (n - r₁)) :
    l2CompEmb R₁ j ∉ R₁.val := by
  have hm := Finset.orderEmbOfFin_mem (Finset.univ \ R₁.val)
    (by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, R₁.prop]) j
  exact (Finset.mem_sdiff.mp hm).2

/-- Map a subset `S ⊆ Fin (n - r₁)` of size `k` to a subset of `Fin n` disjoint from `R₁`. -/
@[expose] def l2MapSubset {n r₁ k : ℕ} (R₁ : SubsetCard n r₁) (S : SubsetCard (n - r₁) k) :
    SubsetCard n k :=
  ⟨S.val.map (l2CompEmb R₁).toEmbedding, by rw [Finset.card_map, S.prop]⟩

theorem l2MapSubset_disjoint {n r₁ k : ℕ} (R₁ : SubsetCard n r₁) (S : SubsetCard (n - r₁) k) :
    Disjoint (l2MapSubset R₁ S).val R₁.val := by
  rw [Finset.disjoint_left]; intro v hv
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
  exact l2CompEmb_notMem R₁ j

theorem l2MapSubset_injective {n r₁ k : ℕ} (R₁ : SubsetCard n r₁) :
    Function.Injective (l2MapSubset (k := k) R₁) := by
  intro S₁ S₂ hEq
  apply Subtype.ext
  have hval : S₁.val.map (l2CompEmb R₁).toEmbedding = S₂.val.map (l2CompEmb R₁).toEmbedding :=
    congrArg Subtype.val hEq
  ext j
  have hm : l2CompEmb R₁ j ∈ S₁.val.map (l2CompEmb R₁).toEmbedding ↔
      l2CompEmb R₁ j ∈ S₂.val.map (l2CompEmb R₁).toEmbedding := by rw [hval]
  simpa [Finset.mem_map, (l2CompEmb R₁).injective.eq_iff] using hm

/-- Canonical injection `ι_{R₁} : VertexWalkState (n - r₁) r₂ → L2Pos n r₁ r₂` mapping
`s = (S, v)` to `(R₂(S), yIdx(eR₁ v))`. -/
def l2PosInj {n r₁ r₂ : ℕ} (R₁ : SubsetCard n r₁) (s : VertexWalkState (n - r₁) r₂) :
    L2Pos n r₁ r₂ :=
  let R₂ : SubsetCard n r₂ := l2MapSubset R₁ ⟨s.1.1, s.2.1⟩
  let rem : Finset (Fin n) := Finset.univ \ (R₁.val ∪ R₂.val)
  have hdisj : Disjoint R₁.val R₂.val := (l2MapSubset_disjoint R₁ ⟨s.1.1, s.2.1⟩).symm
  have hcard : rem.card = n - r₁ - r₂ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, R₁.prop, R₂.prop]; omega
  have hy_mem : l2CompEmb R₁ s.1.2 ∈ rem := by
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_union, not_or]
    refine ⟨l2CompEmb_notMem R₁ s.1.2, ?_⟩
    intro hv
    obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp hv
    exact s.2.2 ((l2CompEmb R₁).injective hEq ▸ hj)
  ⟨R₂, (rem.orderIsoOfFin hcard).symm ⟨l2CompEmb R₁ s.1.2, hy_mem⟩⟩

theorem l2PosInj_R₂_val {n r₁ r₂ : ℕ} (R₁ : SubsetCard n r₁)
    (s : VertexWalkState (n - r₁) r₂) :
    (l2PosInj R₁ s).R₂.val = s.1.1.map (l2CompEmb R₁).toEmbedding := by
  unfold l2PosInj l2MapSubset; rfl

theorem l2YVertex_l2PosInj {n r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (s : VertexWalkState (n - r₁) r₂) :
    l2YVertex hn R₁ (l2PosInj R₁ s) = l2CompEmb R₁ s.1.2 := by
  unfold l2YVertex l2PosInj
  dsimp only
  set R₂ : SubsetCard n r₂ := l2MapSubset R₁ ⟨s.1.1, s.2.1⟩
  set rem : Finset (Fin n) := Finset.univ \ (R₁.val ∪ R₂.val)
  have hdisj : Disjoint R₁.val R₂.val := (l2MapSubset_disjoint R₁ ⟨s.1.1, s.2.1⟩).symm
  have hcard : rem.card = n - r₁ - r₂ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, R₁.prop, R₂.prop]; omega
  rw [dite_eq_left_of_eq_true (eq_true hcard)]
  exact congrArg Subtype.val ((rem.orderIsoOfFin hcard).apply_symm_apply _)

theorem l2PosInj_injective {n r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁) :
    Function.Injective (l2PosInj (r₂ := r₂) R₁) := by
  intro s₁ s₂ hEq
  have hR₂ : (l2PosInj R₁ s₁).R₂.val = (l2PosInj R₁ s₂).R₂.val :=
    congrArg (fun p ↦ p.R₂.val) hEq
  have hS : s₁.1.1 = s₂.1.1 := by
    ext j
    have hmem : l2CompEmb R₁ j ∈ (l2PosInj R₁ s₁).R₂.val ↔
        l2CompEmb R₁ j ∈ (l2PosInj R₁ s₂).R₂.val := by rw [hR₂]
    simpa [l2PosInj_R₂_val, Finset.mem_map, (l2CompEmb R₁).injective.eq_iff] using hmem
  have hy : l2CompEmb R₁ s₁.1.2 = l2CompEmb R₁ s₂.1.2 := by
    rw [← l2YVertex_l2PosInj hn R₁ s₁, ← l2YVertex_l2PosInj hn R₁ s₂, hEq]
  exact Subtype.ext (Prod.ext hS ((l2CompEmb R₁).injective hy))

theorem l2PosInj_surj_disjoint {n r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (p : L2Pos n r₁ r₂) (hdisj : Disjoint p.R₂.val R₁.val) :
    ∃ s : VertexWalkState (n - r₁) r₂, l2PosInj R₁ s = p := by
  set comp := Finset.univ \ R₁.val
  have hcomp : comp.card = n - r₁ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, R₁.prop]
  have hp_sub : p.R₂.val ⊆ comp := by
    intro v hv; rw [Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hv⟩
  set S : Finset (Fin (n - r₁)) := p.R₂.val.attach.image fun x ↦
    (comp.orderIsoOfFin hcomp).symm ⟨x.1, hp_sub x.2⟩
  have hS_map : S.map (l2CompEmb R₁).toEmbedding = p.R₂.val := by
    ext v; simp only [Finset.mem_map, S, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨j, ⟨w, hw, rfl⟩, rfl⟩
      have ha : l2CompEmb R₁ ((comp.orderIsoOfFin hcomp).symm ⟨w, hp_sub hw⟩) = w :=
        congrArg Subtype.val ((comp.orderIsoOfFin hcomp).apply_symm_apply ⟨w, hp_sub hw⟩)
      exact ha.symm ▸ hw
    · intro hv
      refine ⟨(comp.orderIsoOfFin hcomp).symm ⟨v, hp_sub hv⟩, ⟨v, hv, rfl⟩, ?_⟩
      exact congrArg Subtype.val ((comp.orderIsoOfFin hcomp).apply_symm_apply ⟨v, hp_sub hv⟩)
  have hS_card : S.card = r₂ := by
    have := congrArg Finset.card hS_map
    rw [Finset.card_map, p.R₂.prop] at this; exact this
  set rem : Finset (Fin n) := Finset.univ \ (R₁.val ∪ p.R₂.val)
  have hrem_card : rem.card = n - r₁ - r₂ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj.symm, R₁.prop, p.R₂.prop]; omega
  set y := l2YVertex hn R₁ p
  have hy_rem : y ∈ rem := by
    dsimp only [y, l2YVertex]; rw [dite_eq_left_of_eq_true (eq_true hrem_card)]
    exact Finset.orderEmbOfFin_mem rem hrem_card p.yIdx
  have hy_comp : y ∈ comp := by
    rw [Finset.mem_sdiff] at hy_rem ⊢
    exact ⟨hy_rem.1, fun h ↦ hy_rem.2 (Finset.mem_union_left _ h)⟩
  set v : Fin (n - r₁) := (comp.orderIsoOfFin hcomp).symm ⟨y, hy_comp⟩
  have hv_emb : l2CompEmb R₁ v = y :=
    congrArg Subtype.val ((comp.orderIsoOfFin hcomp).apply_symm_apply ⟨y, hy_comp⟩)
  have hv_notMem : v ∉ S := by
    intro hvS
    have : y ∈ p.R₂.val := by
      rw [← hS_map, Finset.mem_map]; exact ⟨v, hvS, hv_emb⟩
    exact (Finset.mem_sdiff.mp hy_rem).2 (Finset.mem_union_right _ this)
  refine ⟨⟨(S, v), hS_card, hv_notMem⟩, ?_⟩
  ext1
  · exact Subtype.ext hS_map
  · have hR₂_eq : (l2PosInj R₁ ⟨(S, v), hS_card, hv_notMem⟩).R₂ = p.R₂ := Subtype.ext hS_map
    have hy_eq :
        l2YVertex hn R₁ (l2PosInj R₁ ⟨(S, v), hS_card, hv_notMem⟩) = l2YVertex hn R₁ p := by
      rw [l2YVertex_l2PosInj hn R₁, hv_emb]
    unfold l2YVertex at hy_eq
    rw [hR₂_eq] at hy_eq
    change (if h : rem.card = n - r₁ - r₂ then rem.orderEmbOfFin h _ else ⟨0, hn⟩) =
      (if h : rem.card = n - r₁ - r₂ then rem.orderEmbOfFin h p.yIdx else ⟨0, hn⟩) at hy_eq
    rw [dite_eq_left_of_eq_true (eq_true hrem_card),
      dite_eq_left_of_eq_true (eq_true hrem_card)] at hy_eq
    exact (rem.orderEmbOfFin hrem_card).injective hy_eq

private theorem phaseShift_map_isometry {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (e : E →ₗᵢ[ℂ] F) (S : Submodule ℂ E) (θ : ℝ) (x : E) :
    phaseShift (S.map e.toLinearMap) θ (e x) = e (phaseShift S θ x) := by
  set u := S.starProjection x
  set v := x - u
  have hu : u ∈ S := Submodule.starProjection_apply_mem S x
  have hv : v ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    have hproj : ⟪w, u⟫_ℂ = ⟪w, x⟫_ℂ := by
      simpa [u, Submodule.starProjection_eq_self_iff.mpr hw] using
        (Submodule.inner_starProjection_left_eq_right S w x).symm
    rw [inner_sub_right, hproj, sub_self]
  have heu : e u ∈ S.map e.toLinearMap := ⟨u, hu, rfl⟩
  have hev : e v ∈ (S.map e.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨w, hw, rfl⟩
    change ⟪e w, e v⟫_ℂ = 0
    rw [e.inner_map_map]; exact (Submodule.mem_orthogonal S v).mp hv w hw
  have hx : x = u + v := by simp [v]
  rw [hx, map_add, map_add, map_add, map_add,
    phaseShift_of_mem _ _ heu, phaseShift_of_mem _ _ hu,
    phaseShift_of_mem_orthogonal _ _ hev, phaseShift_of_mem_orthogonal _ _ hv, map_smul]

/-- Linear isometry embedding `VertexWalkSpace (n - r₁) r₂` into `EuclideanSpace ℂ (L2Pos n r₁ r₂)`
along `l2PosInj R₁`. -/
noncomputable def l2PosEmbed {n r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁) :
    VertexWalkSpace (n - r₁) r₂ →ₗᵢ[ℂ] EuclideanSpace ℂ (L2Pos n r₁ r₂) where
  toFun φ := ∑ s : VertexWalkState (n - r₁) r₂, φ s • ket (l2PosInj R₁ s)
  map_add' x y := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]
  norm_map' φ := by
    have hsq : ‖∑ s : VertexWalkState (n - r₁) r₂, φ s • ket (l2PosInj R₁ s)‖ ^ 2 = ‖φ‖ ^ 2 := by
      have hC : ⟪∑ s : VertexWalkState (n - r₁) r₂, φ s • ket (l2PosInj R₁ s),
          ∑ s : VertexWalkState (n - r₁) r₂, φ s • ket (l2PosInj R₁ s)⟫_ℂ = ⟪φ, φ⟫_ℂ := by
        rw [sum_inner, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single s]
        · rw [inner_smul_left, inner_smul_right, inner_ket_self]; simp [Complex.conj_mul']
        · intro s' _ hs'
          rw [inner_smul_left, inner_smul_right,
            inner_ket_ne (fun h ↦ hs' (l2PosInj_injective hn R₁ h).symm)]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at hC
      exact_mod_cast hC
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Embedded subspace `A` on `L2Pos n r₁ r₂`. -/
noncomputable def l2PosSubA {n r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁) :
    Submodule ℂ (EuclideanSpace ℂ (L2Pos n r₁ r₂)) :=
  Submodule.span ℂ (Set.range fun S : SubsetCard (n - r₁) r₂ ↦
    l2PosEmbed hn R₁ (vertexWalkPhiA (n - r₁) r₂ S.val))

/-- Embedded subspace `B` on `L2Pos n r₁ r₂`. -/
noncomputable def l2PosSubB {n r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁) :
    Submodule ℂ (EuclideanSpace ℂ (L2Pos n r₁ r₂)) :=
  Submodule.span ℂ (Set.range fun T : SubsetCard (n - r₁) (r₂ + 1) ↦
    l2PosEmbed hn R₁ (vertexWalkPhiB (n - r₁) r₂ T.val))

/-- Column-sorting permutation `Fin (r₂ + 1) ≃ Fin (r₂ + 1)` mapping `[R₂[0], …, R₂[r₂-1], y]` to
ascending positions in `insert y R₂` when `y ∉ R₂` (identity otherwise). -/
def finsetInsertPerm {n r₂ : ℕ} (R₂ : SubsetCard n r₂) (y : Fin n) :
    Equiv.Perm (Fin (r₂ + 1)) :=
  if hy : y ∉ R₂.val then
    let T : Finset (Fin n) := insert y R₂.val
    have hT : T.card = r₂ + 1 := by rw [Finset.card_insert_of_notMem hy, R₂.prop]
    { toFun := fun i ↦
        if h : i.val < r₂ then
          (T.orderIsoOfFin hT).symm
            ⟨R₂.val.orderEmbOfFin R₂.prop ⟨i.val, h⟩,
              Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem R₂.val R₂.prop ⟨i.val, h⟩)⟩
        else
          (T.orderIsoOfFin hT).symm ⟨y, Finset.mem_insert_self y R₂.val⟩
      invFun := fun k ↦
        if hv : T.orderEmbOfFin hT k = y then Fin.last r₂
        else
          let hvS : T.orderEmbOfFin hT k ∈ R₂.val := by
            have hmem : T.orderEmbOfFin hT k ∈ insert y R₂.val :=
              Finset.orderEmbOfFin_mem T hT k
            rcases Finset.mem_insert.mp hmem with hEq | hS
            · exact absurd hEq hv
            · exact hS
          ((R₂.val.orderIsoOfFin R₂.prop).symm ⟨T.orderEmbOfFin hT k, hvS⟩).castSucc
      left_inv := fun i ↦ by
        by_cases h : i.val < r₂
        · simp only [h, ↓reduceDIte]
          have hmem : R₂.val.orderEmbOfFin R₂.prop ⟨i.val, h⟩ ∈ R₂.val :=
            Finset.orderEmbOfFin_mem R₂.val R₂.prop ⟨i.val, h⟩
          have hv : T.orderEmbOfFin hT ((T.orderIsoOfFin hT).symm
              ⟨R₂.val.orderEmbOfFin R₂.prop ⟨i.val, h⟩, Finset.mem_insert_of_mem hmem⟩) =
              R₂.val.orderEmbOfFin R₂.prop ⟨i.val, h⟩ :=
            congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
          have hne : R₂.val.orderEmbOfFin R₂.prop ⟨i.val, h⟩ ≠ y := fun hEq ↦ hy (hEq ▸ hmem)
          simp only [hv, hne, ↓reduceDIte]
          apply Fin.ext
          change ((R₂.val.orderIsoOfFin R₂.prop).symm
            ⟨R₂.val.orderEmbOfFin R₂.prop ⟨i.val, h⟩, hmem⟩).val = i.val
          exact congrArg Fin.val ((R₂.val.orderIsoOfFin R₂.prop).symm_apply_apply ⟨i.val, h⟩)
        · simp only [h, ↓reduceDIte]
          have hv : T.orderEmbOfFin hT ((T.orderIsoOfFin hT).symm
              ⟨y, Finset.mem_insert_self y R₂.val⟩) = y :=
            congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply _)
          simp only [hv, ↓reduceDIte]
          apply Fin.ext; simp only [Fin.val_last]; omega
      right_inv := fun k ↦ by
        dsimp only
        by_cases hv : T.orderEmbOfFin hT k = y
        · simp only [hv, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
          have hEq : (⟨y, Finset.mem_insert_self y R₂.val⟩ : T) = T.orderIsoOfFin hT k :=
            Subtype.ext hv.symm
          rw [hEq, (T.orderIsoOfFin hT).symm_apply_apply]
        · simp only [hv, ↓reduceDIte, Fin.val_castSucc, Fin.isLt]
          have hvS : T.orderEmbOfFin hT k ∈ R₂.val := by
            have hmem : T.orderEmbOfFin hT k ∈ insert y R₂.val :=
              Finset.orderEmbOfFin_mem T hT k
            rcases Finset.mem_insert.mp hmem with hEq | hS
            · exact absurd hEq hv
            · exact hS
          have hval : R₂.val.orderEmbOfFin R₂.prop
              ((R₂.val.orderIsoOfFin R₂.prop).symm ⟨T.orderEmbOfFin hT k, hvS⟩) =
              T.orderEmbOfFin hT k :=
            congrArg Subtype.val ((R₂.val.orderIsoOfFin R₂.prop).apply_symm_apply ⟨_, hvS⟩)
          have hEq : (⟨R₂.val.orderEmbOfFin R₂.prop
              ((R₂.val.orderIsoOfFin R₂.prop).symm ⟨T.orderEmbOfFin hT k, hvS⟩),
              Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem R₂.val R₂.prop _)⟩ : T) =
              T.orderIsoOfFin hT k := Subtype.ext hval
          rw [hEq, (T.orderIsoOfFin hT).symm_apply_apply] }
  else Equiv.refl _

private theorem finsetInsertPerm_symm_elem {n r₂ : ℕ} (R₂ : SubsetCard n r₂) {y : Fin n}
    (hy : y ∉ R₂.val) (k : Fin (r₂ + 1)) :
    let T : Finset (Fin n) := insert y R₂.val
    let hT : T.card = r₂ + 1 := by rw [Finset.card_insert_of_notMem hy, R₂.prop]
    let j := (finsetInsertPerm R₂ y).symm k
    (if h : j.val < r₂ then R₂.val.orderEmbOfFin R₂.prop ⟨j.val, h⟩ else y) =
      T.orderEmbOfFin hT k := by
  intro T hT j
  have hj_def : j = (finsetInsertPerm R₂ y).symm k := rfl
  rw [hj_def]
  unfold finsetInsertPerm
  rw [dite_eq_left_of_eq_true (eq_true hy)]
  dsimp only [Equiv.coe_fn_symm_mk]
  by_cases hv : (insert y R₂.val).orderEmbOfFin hT k = y
  · simp only [hv, ↓reduceDIte, Fin.val_last, lt_self_iff_false]; exact hv.symm
  · simp only [hv, ↓reduceDIte, Fin.val_castSucc, Fin.isLt]
    exact congrArg Subtype.val ((R₂.val.orderIsoOfFin R₂.prop).apply_symm_apply _)

/-- Column-sorting permutation on `L2Pos × L2Data` sorting the `r₂ + 1` columns `[R₂, y]` into
ascending order of `insert y R₂`. -/
def l2SortBPerm {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁) :
    Equiv.Perm (L2Pos n r₁ r₂ × L2Data M r₁ r₂) where
  toFun p :=
    (p.1, fun q ↦
      let ij := (finProdFinEquiv (m := r₁) (n := r₂ + 1)).symm q
      let k := (finsetInsertPerm p.1.R₂ (l2YVertex hn R₁ p.1)).symm ij.2
      p.2 (finProdFinEquiv (ij.1, k)))
  invFun p :=
    (p.1, fun q ↦
      let ij := (finProdFinEquiv (m := r₁) (n := r₂ + 1)).symm q
      let k := finsetInsertPerm p.1.R₂ (l2YVertex hn R₁ p.1) ij.2
      p.2 (finProdFinEquiv (ij.1, k)))
  left_inv p := by
    rcases p with ⟨pos, tbl⟩
    refine Prod.ext rfl (funext fun q ↦ ?_)
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Prod.mk.eta]
  right_inv p := by
    rcases p with ⟨pos, tbl⟩
    refine Prod.ext rfl (funext fun q ↦ ?_)
    simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Unitary `Π_B` sorting the `r₂ + 1` columns of `L2Data` controlled on `L2Pos`. -/
noncomputable def l2SortBUnitary {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁) :
    ValueState (Fin n × Fin n) (WeightBits M) (L2Pos n r₁ r₂ × L2Data M r₁ r₂) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L2Pos n r₁ r₂ × L2Data M r₁ r₂) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (l2SortBPerm hn R₁)))

/-- `r₁`-query subprogram XORing `G.weight (R₁[i], y)` into column `Fin.last r₂` of `L2Data`. -/
noncomputable def l2QueryYProg {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁) :
    QProg (Fin n × Fin n) (WeightBits M) (L2Pos n r₁ r₂ × L2Data M r₁ r₂) :=
  let slot : Fin r₁ → L2Pos n r₁ r₂ → Fin (r₁ * (r₂ + 1)) :=
    fun i _ ↦ finProdFinEquiv (i, Fin.last r₂)
  let addr : Fin r₁ → L2Pos n r₁ r₂ → Fin n × Fin n :=
    fun i p ↦ (R₁.val.orderEmbOfFin R₁.prop i, l2YVertex hn R₁ p)
  queryTableSeq (M := M) r₁ slot addr

@[simp] theorem queries_l2QueryYProg {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁) :
    (l2QueryYProg (M := M) (r₂ := r₂) hn R₁).queries = r₁ := by
  simp [l2QueryYProg]

/-- Concrete `2 * r₁`-query Layer-2 walk step `W₂(θ₁, θ₂) = Q_y† ∘ Π_B† ∘ U_B(θ₂) ∘ Π_B ∘ Q_y ∘
U_A(θ₁)` on `L2Pos × L2Data`. -/
noncomputable def l2WalkStepCore {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (θ₁ θ₂ : ℝ) : QProg (Fin n × Fin n) (WeightBits M) (L2Pos n r₁ r₂ × L2Data M r₁ r₂) :=
  let U_A := liftWalkUnitary (ι := Fin n × Fin n) (V := WeightBits M) (B := L2Data M r₁ r₂)
    (phaseShift (l2PosSubA hn R₁) θ₁)
  let U_B := liftWalkUnitary (ι := Fin n × Fin n) (V := WeightBits M) (B := L2Data M r₁ r₂)
    (phaseShift (l2PosSubB hn R₁) θ₂)
  let PiB := l2SortBUnitary (M := M) (r₂ := r₂) hn R₁
  (l2QueryYProg hn R₁).symm.comp ((QProg.ofUnitary (PiB.trans (U_B.trans PiB.symm))).comp
    ((l2QueryYProg hn R₁).comp (QProg.ofUnitary U_A)))

@[simp] theorem queries_l2WalkStepCore {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (θ₁ θ₂ : ℝ) : (l2WalkStepCore (M := M) (r₂ := r₂) hn R₁ θ₁ θ₂).queries = 2 * r₁ := by
  simp only [l2WalkStepCore, QProg.queries_comp, QProg.queries_symm, queries_l2QueryYProg,
    QProg.queries_ofUnitary]
  ring

/-- Boxed `2 * r₁`-query Layer-2 walk step acting on `L2WalkWork`. -/
noncomputable def l2WalkStepBox {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (θ₁ θ₂ : ℝ) : QProg (Fin n × Fin n) (WeightBits M) (L2WalkWork n M r₁ r₂) :=
  (l2WalkStepCore (M := M) (r₂ := r₂) hn R₁ θ₁ θ₂).reindexWork
    (L2WalkWork.equivProd n M r₁ r₂).symm

@[simp] theorem queries_l2WalkStepBox {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (θ₁ θ₂ : ℝ) : (l2WalkStepBox (M := M) (r₂ := r₂) hn R₁ θ₁ θ₂).queries = 2 * r₁ := by
  simp [l2WalkStepBox]

/-- Layer-2 walk step lifted to `L2FiberWork` (`2 * r₁` queries, leaving `l3` untouched). -/
noncomputable def l2WalkStepProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (θ₁ θ₂ : ℝ) : QProg (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m) :=
  (QProg.controlled (2 * r₁)
    (fun _ : L3WorkBox n M r₁ r₂ m ↦ l2WalkStepBox (M := M) (r₂ := r₂) hn R₁ θ₁ θ₂)
    (fun _ ↦ queries_l2WalkStepBox hn R₁ θ₁ θ₂)).reindexWork
      (L2FiberWork.equivWalkL3 n M r₁ r₂ m).symm

@[simp] theorem queries_l2WalkStepProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (θ₁ θ₂ : ℝ) : (l2WalkStepProg (M := M) (r₂ := r₂) (m := m) hn R₁ θ₁ θ₂).queries = 2 * r₁ := by
  simp [l2WalkStepProg]

/-- Expected `L2Data` for a position `p : L2Pos`: `G_{R₁, p.R₂}` in columns `0..r₂-1` and `0` in
column `r₂`. -/
def l2DataOf {n M r₁ r₂ : ℕ} (G : WeightedGraph n M) (R₁ : SubsetCard n r₁)
    (p : L2Pos n r₁ r₂) : L2Data M r₁ r₂ :=
  l2TableEquiv M r₁ r₂ (dataMatrix G R₁ p.R₂, 0)

private def l2SortedDataOf {n M r₁ r₂ : ℕ} (G : WeightedGraph n M) (R₁ : SubsetCard n r₁)
    (T : Finset (Fin n)) : L2Data M r₁ r₂ :=
  if hT : T.card = r₂ + 1 then
    dataMatrix G R₁ ⟨T, hT⟩
  else 0

private theorem l2_step_data_eq {n M r₁ r₂ : ℕ} (hn : 0 < n) (G : WeightedGraph n M)
    (R₁ : SubsetCard n r₁) (p : L2Pos n r₁ r₂) (hdisj : Disjoint p.R₂.val R₁.val) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let T : Finset (Fin n) := insert (l2YVertex hn R₁ p) p.R₂.val
    l2SortBUnitary hn R₁
        ((l2QueryYProg (M := M) hn R₁).eval (weightOracleStep M) G.weight
          (ket (zeroIdx, (0 : WeightBits M), (p, l2DataOf G R₁ p)))) =
      ket (zeroIdx, (0 : WeightBits M), (p, l2SortedDataOf G R₁ T)) := by
  intro zeroIdx T
  set rem : Finset (Fin n) := Finset.univ \ (R₁.val ∪ p.R₂.val)
  have hrem_card : rem.card = n - r₁ - r₂ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj.symm, R₁.prop, p.R₂.prop]; omega
  have hy_not : l2YVertex hn R₁ p ∉ p.R₂.val := by
    have hmem : l2YVertex hn R₁ p ∈ rem := by
      unfold l2YVertex; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hrem_card)]
      exact Finset.orderEmbOfFin_mem rem hrem_card p.yIdx
    exact fun h ↦ (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right _ h)
  have hT_card : T.card = r₂ + 1 := by rw [Finset.card_insert_of_notMem hy_not, p.R₂.prop]
  rw [l2QueryYProg, eval_queryTableSeq_ket_zero hn]
  have hpi : ∀ (w : L2Pos n r₁ r₂ × L2Data M r₁ r₂),
      l2SortBUnitary hn R₁ (ket (zeroIdx, (0 : WeightBits M), w)) =
        ket (zeroIdx, (0 : WeightBits M), l2SortBPerm hn R₁ w) := fun w ↦ by
    ext ⟨i, v, w'⟩
    change (ket (zeroIdx, (0 : WeightBits M), w)).ofLp (i, v, (l2SortBPerm hn R₁).symm w') = _
    simp only [ket_apply, Prod.mk.injEq]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨rfl, rfl, hw⟩; exact ⟨rfl, rfl, by rw [← hw, Equiv.apply_symm_apply]⟩
    · rintro ⟨rfl, rfl, hw⟩; exact ⟨rfl, rfl, by rw [hw, Equiv.symm_apply_apply]⟩
  rw [hpi]
  refine congrArg ket (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun q ↦ ?_))))
  dsimp only [l2SortBPerm, Equiv.coe_fn_mk]
  set ij := (finProdFinEquiv (m := r₁) (n := r₂ + 1)).symm q with hij
  set k := (finsetInsertPerm p.R₂ (l2YVertex hn R₁ p)).symm ij.2 with hk
  have hinj : Function.Injective (fun i : Fin r₁ ↦
      (finProdFinEquiv (m := r₁) (n := r₂ + 1)) (i, Fin.last r₂)) := by
    intro i₁ i₂ hEq; exact (Prod.mk.inj (finProdFinEquiv.injective hEq)).1
  rw [tableSeqUpdate_apply_of_injective G.weight p r₁ _ _ hinj]
  unfold l2SortedDataOf
  rw [dite_eq_left_of_eq_true (eq_true hT_card), dataMatrix_apply]
  simp only [← hij]
  have hk_elem : (if h : k.val < r₂ then p.R₂.val.orderEmbOfFin p.R₂.prop ⟨k.val, h⟩
      else l2YVertex hn R₁ p) = T.orderEmbOfFin hT_card ij.2 := by
    rw [hk]; exact finsetInsertPerm_symm_elem p.R₂ hy_not ij.2
  by_cases hkr : k.val < r₂
  · have hnot : ¬ ∃ i : Fin r₁, finProdFinEquiv (i, Fin.last r₂) = finProdFinEquiv (ij.1, k) := by
      rintro ⟨i, hi⟩
      have h2 := (Prod.mk.inj (finProdFinEquiv.injective hi)).2
      have hval := congrArg Fin.val h2
      simp only [Fin.val_last] at hval; omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    unfold l2DataOf l2TableEquiv; dsimp only [Equiv.coe_fn_mk]
    simp only [Equiv.symm_apply_apply, hkr, ↓reduceDIte, dataMatrix_finProdFinEquiv]
    simp only [hkr, ↓reduceDIte] at hk_elem
    rw [hk_elem]
  · have hklast : k = Fin.last r₂ := Fin.ext (by have := k.isLt; simp; omega)
    have hex : ∃ i : Fin r₁, finProdFinEquiv (i, Fin.last r₂) = finProdFinEquiv (ij.1, k) :=
      ⟨ij.1, by rw [hklast]⟩
    have hch : hex.choose = ij.1 := hinj (by
      dsimp only; rw [hex.choose_spec, hklast])
    rw [dite_eq_left_of_eq_true (eq_true hex), hch]
    unfold l2DataOf l2TableEquiv; dsimp only [Equiv.coe_fn_mk]
    simp only [Equiv.symm_apply_apply, hkr, ↓reduceDIte, Pi.zero_apply, zero_add]
    simp only [hkr, ↓reduceDIte] at hk_elem
    rw [hk_elem]

/-- Isometric embedding of `VertexWalkSpace (n - r₁) r₂` into Layer-2 fiber states
`ValueState ... (L2FiberWork n M r₁ r₂ m)` with exact `G_{R₁, R₂}`, `yCol = 0`, and clean
`l3DefaultWorkBox`. -/
noncomputable def l2FiberEmbed {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M) (R₁ : SubsetCard n r₁) :
    VertexWalkSpace (n - r₁) r₂ →ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m) where
  toFun φ :=
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
    ∑ s : VertexWalkState (n - r₁) r₂,
      φ s • ket (zeroIdx, (0 : WeightBits M),
        (⟨(l2PosInj R₁ s).R₂, (l2PosInj R₁ s).yIdx, dataMatrix G R₁ (l2PosInj R₁ s).R₂, 0,
          l3₀⟩ : L2FiberWork n M r₁ r₂ m))
  map_add' x y := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]
  norm_map' φ := by
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
    let mkW : VertexWalkState (n - r₁) r₂ → L2FiberWork n M r₁ r₂ m := fun s ↦
      ⟨(l2PosInj R₁ s).R₂, (l2PosInj R₁ s).yIdx, dataMatrix G R₁ (l2PosInj R₁ s).R₂, 0, l3₀⟩
    have hsq : ‖∑ s : VertexWalkState (n - r₁) r₂,
        φ s • ket (zeroIdx, (0 : WeightBits M), mkW s)‖ ^ 2 = ‖φ‖ ^ 2 := by
      have hC : ⟪∑ s : VertexWalkState (n - r₁) r₂,
            φ s • ket (zeroIdx, (0 : WeightBits M), mkW s),
          ∑ s : VertexWalkState (n - r₁) r₂,
            φ s • ket (zeroIdx, (0 : WeightBits M), mkW s)⟫_ℂ = ⟪φ, φ⟫_ℂ := by
        rw [sum_inner, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single s]
        · rw [inner_smul_left, inner_smul_right, inner_ket_self]; simp [Complex.conj_mul']
        · intro s' _ hs'
          rw [inner_smul_left, inner_smul_right, inner_ket_ne]
          · simp
          · intro hEq
            have hw := (Prod.mk.inj (Prod.mk.inj hEq).2).2
            have hp : l2PosInj R₁ s = l2PosInj R₁ s' :=
              L2Pos.ext (congrArg L2FiberWork.R₂ hw) (congrArg L2FiberWork.yIdx hw)
            exact hs' (l2PosInj_injective hn R₁ hp).symm
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at hC
      exact_mod_cast hC
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit formula for `l2FiberEmbed` on any vector `φ`. -/
theorem l2FiberEmbed_apply {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M) (R₁ : SubsetCard n r₁)
    (φ : VertexWalkSpace (n - r₁) r₂) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
    l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁ φ =
      ∑ s : VertexWalkState (n - r₁) r₂,
        φ s • ket (zeroIdx, (0 : WeightBits M),
          (⟨(l2PosInj R₁ s).R₂, (l2PosInj R₁ s).yIdx, dataMatrix G R₁ (l2PosInj R₁ s).R₂, 0,
            l3₀⟩ : L2FiberWork n M r₁ r₂ m)) := by
  unfold l2FiberEmbed; rfl

/-- Action of `l2FiberEmbed` on a computational basis ket `vwKet s`. -/
theorem l2FiberEmbed_vwKet {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M) (R₁ : SubsetCard n r₁)
    (s : VertexWalkState (n - r₁) r₂) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
    let p := l2PosInj R₁ s
    l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁ (vwKet s) =
      ket (zeroIdx, (0 : WeightBits M),
        (⟨p.R₂, p.yIdx, dataMatrix G R₁ p.R₂, 0, l3₀⟩ : L2FiberWork n M r₁ r₂ m)) := by
  rw [l2FiberEmbed_apply]
  rw [Finset.sum_eq_single s]
  · simp [vwKet_apply]
  · intro s' _ hs'; simp [vwKet_apply, hs']
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem eval_l2WalkStepCore_embed {n M r₁ r₂ : ℕ} (hn : 0 < n) (G : WeightedGraph n M)
    (R₁ : SubsetCard n r₁) (θ₁ θ₂ : ℝ) (φ : VertexWalkSpace (n - r₁) r₂) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    (l2WalkStepCore (M := M) (r₂ := r₂) hn R₁ θ₁ θ₂).eval (weightOracleStep M) G.weight
        (∑ p : L2Pos n r₁ r₂, (l2PosEmbed hn R₁ φ) p •
          ket (zeroIdx, (0 : WeightBits M), (p, l2DataOf G R₁ p))) =
      ∑ p : L2Pos n r₁ r₂, (l2PosEmbed hn R₁ (vertexWalkStep (n - r₁) r₂ θ₁ θ₂ φ)) p •
        ket (zeroIdx, (0 : WeightBits M), (p, l2DataOf G R₁ p)) := by
  classical
  intro zeroIdx
  have hSubA : l2PosSubA (r₂ := r₂) hn R₁ =
      (vertexWalkSubspaceA (n - r₁) r₂).map (l2PosEmbed hn R₁).toLinearMap := by
    rw [l2PosSubA, map_vertexWalkSubspaceA]; rfl
  have hSubB : l2PosSubB (r₂ := r₂) hn R₁ =
      (vertexWalkSubspaceB (n - r₁) r₂).map (l2PosEmbed hn R₁).toLinearMap := by
    rw [l2PosSubB, map_vertexWalkSubspaceB]; rfl
  have hPosEmbed_apply : ∀ (ψ : VertexWalkSpace (n - r₁) r₂) (p : L2Pos n r₁ r₂),
      (l2PosEmbed hn R₁ ψ) p = ∑ s : VertexWalkState (n - r₁) r₂,
        if p = l2PosInj R₁ s then ψ s else 0 := fun ψ p ↦ by
    change (∑ s : VertexWalkState (n - r₁) r₂, ψ s • ket (l2PosInj R₁ s)).ofLp p = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [ket_apply]
  let gA : SubsetCard n r₂ → EuclideanSpace ℂ (L2Pos n r₁ r₂) := fun R₂ ↦
    if h : ∃ S : SubsetCard (n - r₁) r₂, l2MapSubset R₁ S = R₂ then
      l2PosEmbed hn R₁ (vertexWalkPhiA (n - r₁) r₂ h.choose.val)
    else 0
  have hspanA : Submodule.span ℂ (Set.range gA) = l2PosSubA hn R₁ := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨R₂, rfl⟩
      dsimp only [gA]
      split_ifs with h
      · exact Submodule.subset_span ⟨h.choose, rfl⟩
      · exact Submodule.zero_mem _
    · rw [l2PosSubA, Submodule.span_le]; rintro _ ⟨S, rfl⟩
      have hex : ∃ S' : SubsetCard (n - r₁) r₂, l2MapSubset R₁ S' = l2MapSubset R₁ S := ⟨S, rfl⟩
      have hch : hex.choose = S := l2MapSubset_injective R₁ hex.choose_spec
      have hg : gA (l2MapSubset R₁ S) = l2PosEmbed hn R₁ (vertexWalkPhiA (n - r₁) r₂ S.val) := by
        dsimp only [gA]; rw [dite_eq_left_of_eq_true (eq_true hex), hch]
      dsimp only; rw [← hg]; exact Submodule.subset_span ⟨l2MapSubset R₁ S, rfl⟩
  have hUA := liftWalkUnitary_phaseShift_fiber (ι := Fin n × Fin n) (V := WeightBits M)
    (B := L2Data M r₁ r₂) (fun p : L2Pos n r₁ r₂ ↦ p.R₂) gA
    (fun R₂ p hne ↦ by
      dsimp only [gA]
      split_ifs with h
      · rw [hPosEmbed_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        split_ifs with hp
        · have hS_ne : s.1.1 ≠ h.choose.val := fun hS ↦ by
            apply hne; rw [hp, ← h.choose_spec]
            apply Subtype.ext; dsimp only [l2PosInj, l2MapSubset]; rw [hS]
            rfl
          simp [vertexWalkPhiA_apply, hS_ne]
        · rfl
      · rfl)
    (l2DataOf G R₁)
    (fun p₁ p₂ hEq ↦ by unfold l2DataOf; rw [hEq])
    θ₁ zeroIdx (0 : WeightBits M) (l2PosEmbed hn R₁ φ)
  rw [hspanA] at hUA
  set φ₁ := vertexWalkUA (n - r₁) r₂ θ₁ φ
  have hφ₁_eq : phaseShift (l2PosSubA (r₂ := r₂) hn R₁) θ₁ (l2PosEmbed hn R₁ φ) =
      l2PosEmbed hn R₁ φ₁ := by
    rw [hSubA, phaseShift_map_isometry]; rfl
  set fiberB : L2Pos n r₁ r₂ → Finset (Fin n) := fun p ↦ insert (l2YVertex hn R₁ p) p.R₂.val
  let gB : Finset (Fin n) → EuclideanSpace ℂ (L2Pos n r₁ r₂) := fun U ↦
    if h : ∃ T : SubsetCard (n - r₁) (r₂ + 1), (l2MapSubset R₁ T).val = U then
      l2PosEmbed hn R₁ (vertexWalkPhiB (n - r₁) r₂ h.choose.val)
    else 0
  have hspanB : Submodule.span ℂ (Set.range gB) = l2PosSubB hn R₁ := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨U, rfl⟩
      dsimp only [gB]
      split_ifs with h
      · exact Submodule.subset_span ⟨h.choose, rfl⟩
      · exact Submodule.zero_mem _
    · rw [l2PosSubB, Submodule.span_le]; rintro _ ⟨T, rfl⟩
      have hex : ∃ T' : SubsetCard (n - r₁) (r₂ + 1),
          (l2MapSubset R₁ T').val = (l2MapSubset R₁ T).val := ⟨T, rfl⟩
      have hch : hex.choose = T := l2MapSubset_injective R₁ (Subtype.ext hex.choose_spec)
      have hg : gB (l2MapSubset R₁ T).val =
          l2PosEmbed hn R₁ (vertexWalkPhiB (n - r₁) r₂ T.val) := by
        dsimp only [gB]; rw [dite_eq_left_of_eq_true (eq_true hex), hch]
      dsimp only; rw [← hg]; exact Submodule.subset_span ⟨(l2MapSubset R₁ T).val, rfl⟩
  have hUB := liftWalkUnitary_phaseShift_fiber (ι := Fin n × Fin n) (V := WeightBits M)
    (B := L2Data M r₁ r₂) fiberB gB
    (fun U p hne ↦ by
      dsimp only [gB]
      split_ifs with h
      · rw [hPosEmbed_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        split_ifs with hp
        · have hT_ne : insert s.1.2 s.1.1 ≠ h.choose.val := fun hT ↦ by
            apply hne; rw [hp, ← h.choose_spec]; dsimp only [fiberB]
            rw [l2YVertex_l2PosInj hn R₁ s, l2PosInj_R₂_val, l2MapSubset]
            exact (Finset.map_insert (l2CompEmb R₁).toEmbedding s.1.2 s.1.1).symm.trans
              (congrArg (Finset.map (l2CompEmb R₁).toEmbedding) hT)
          simp [vertexWalkPhiB_apply, hT_ne]
        · rfl
      · rfl)
    (fun p ↦ l2SortedDataOf G R₁ (fiberB p))
    (fun p₁ p₂ hEq ↦ by rw [hEq])
    θ₂ zeroIdx (0 : WeightBits M) (l2PosEmbed hn R₁ φ₁)
  rw [hspanB] at hUB
  have hφ₂_eq : phaseShift (l2PosSubB (r₂ := r₂) hn R₁) θ₂ (l2PosEmbed hn R₁ φ₁) =
      l2PosEmbed hn R₁ (vertexWalkStep (n - r₁) r₂ θ₁ θ₂ φ) := by
    rw [hSubB, phaseShift_map_isometry]; rfl
  have hsupp : ∀ (ψ : VertexWalkSpace (n - r₁) r₂) (p : L2Pos n r₁ r₂),
      ¬ Disjoint p.R₂.val R₁.val → (l2PosEmbed hn R₁ ψ) p = 0 := fun ψ p hnd ↦ by
    rw [hPosEmbed_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hp
    · exfalso; apply hnd; rw [hp]; exact l2MapSubset_disjoint R₁ ⟨s.1.1, s.2.1⟩
    · rfl
  rw [l2WalkStepCore, QProg.eval_comp, QProg.eval_comp, QProg.eval_comp, QProg.eval_ofUnitary,
    QProg.eval_ofUnitary, QProg.eval_symm _ _ (weightOracleStep_symm M),
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply]
  rw [hUA, hφ₁_eq, map_sum, map_sum]
  have hpush : (∑ p : L2Pos n r₁ r₂,
      l2SortBUnitary hn R₁
        ((l2QueryYProg (M := M) hn R₁).eval (weightOracleStep M) G.weight
          ((l2PosEmbed hn R₁ φ₁) p • ket (zeroIdx, (0 : WeightBits M), (p, l2DataOf G R₁ p))))) =
      ∑ p : L2Pos n r₁ r₂,
        (l2PosEmbed hn R₁ φ₁) p • ket (zeroIdx, (0 : WeightBits M),
          (p, l2SortedDataOf G R₁ (fiberB p))) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hdisj : Disjoint p.R₂.val R₁.val
    · rw [map_smul, map_smul, l2_step_data_eq hn G R₁ p hdisj]
    · simp [hsupp φ₁ p hdisj]
  rw [hpush, hUB, hφ₂_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hdisj : Disjoint p.R₂.val R₁.val
  · rw [map_smul, map_smul, ← l2_step_data_eq hn G R₁ p hdisj,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  · simp [hsupp _ p hdisj]

private theorem eval_l2WalkStepBox_embed {n M r₁ r₂ : ℕ} (hn : 0 < n) (G : WeightedGraph n M)
    (R₁ : SubsetCard n r₁) (θ₁ θ₂ : ℝ) (φ : VertexWalkSpace (n - r₁) r₂) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    (l2WalkStepBox (M := M) (r₂ := r₂) hn R₁ θ₁ θ₂).eval (weightOracleStep M) G.weight
        (∑ p : L2Pos n r₁ r₂, (l2PosEmbed hn R₁ φ) p •
          ket (zeroIdx, (0 : WeightBits M), (⟨p, l2DataOf G R₁ p⟩ : L2WalkWork n M r₁ r₂))) =
      ∑ p : L2Pos n r₁ r₂, (l2PosEmbed hn R₁ (vertexWalkStep (n - r₁) r₂ θ₁ θ₂ φ)) p •
        ket (zeroIdx, (0 : WeightBits M), (⟨p, l2DataOf G R₁ p⟩ : L2WalkWork n M r₁ r₂)) := by
  intro zeroIdx
  let iso : ValueState (Fin n × Fin n) (WeightBits M) (L2Pos n r₁ r₂ × L2Data M r₁ r₂) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L2WalkWork n M r₁ r₂) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (L2WalkWork.equivProd n M r₁ r₂).symm))
  have hiso_ket : ∀ p : L2Pos n r₁ r₂,
      iso (ket (zeroIdx, (0 : WeightBits M), (p, l2DataOf G R₁ p))) =
        ket (zeroIdx, (0 : WeightBits M), (⟨p, l2DataOf G R₁ p⟩ : L2WalkWork n M r₁ r₂)) := by
    intro p; ext ⟨i, v, w⟩
    change (ket (zeroIdx, (0 : WeightBits M), (p, l2DataOf G R₁ p))).ofLp
      (i, v, L2WalkWork.equivProd n M r₁ r₂ w) = _
    rcases w with ⟨p', tbl'⟩
    simp only [ket_apply, L2WalkWork.equivProd, Equiv.coe_fn_mk, Prod.mk.injEq,
      L2WalkWork.mk.injEq]
  have hsum : ∀ ψ : VertexWalkSpace (n - r₁) r₂,
      (∑ p : L2Pos n r₁ r₂, (l2PosEmbed hn R₁ ψ) p •
          ket (zeroIdx, (0 : WeightBits M), (⟨p, l2DataOf G R₁ p⟩ : L2WalkWork n M r₁ r₂))) =
        iso (∑ p : L2Pos n r₁ r₂, (l2PosEmbed hn R₁ ψ) p •
          ket (zeroIdx, (0 : WeightBits M), (p, l2DataOf G R₁ p))) := fun ψ ↦ by
    rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, hiso_ket]
  rw [hsum φ, hsum, l2WalkStepBox, QProg.eval_reindexWork]
  change iso ((l2WalkStepCore hn R₁ θ₁ θ₂).eval (weightOracleStep M) G.weight
    (iso.symm (iso _))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, eval_l2WalkStepCore_embed hn G R₁ θ₁ θ₂ φ]

/-- Intertwining of `l2WalkStepProg` with `vertexWalkStep (n - r₁) r₂ θ₁ θ₂` via `l2FiberEmbed`. -/
theorem eval_l2WalkStepProg_embed {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M) (R₁ : SubsetCard n r₁)
    (θ₁ θ₂ : ℝ) (φ : VertexWalkSpace (n - r₁) r₂) :
    (l2WalkStepProg (M := M) (r₂ := r₂) (m := m) hn R₁ θ₁ θ₂).eval (weightOracleStep M) G.weight
        (l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁ φ) =
      l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁ (vertexWalkStep (n - r₁) r₂ θ₁ θ₂ φ) := by
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
  let e := (L2FiberWork.equivWalkL3 n M r₁ r₂ m).symm
  let iso : ValueState (Fin n × Fin n) (WeightBits M)
        (L2WalkWork n M r₁ r₂ × L3WorkBox n M r₁ r₂ m) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) e))
  have hiso_ket : ∀ (p : L2Pos n r₁ r₂),
      iso (ket (zeroIdx, (0 : WeightBits M),
          ((⟨p, l2DataOf G R₁ p⟩ : L2WalkWork n M r₁ r₂), l3₀))) =
        ket (zeroIdx, (0 : WeightBits M),
          (⟨p.R₂, p.yIdx, dataMatrix G R₁ p.R₂, 0, l3₀⟩ : L2FiberWork n M r₁ r₂ m)) := fun p ↦ by
    ext ⟨i, v, w⟩
    change (ket (zeroIdx, (0 : WeightBits M),
      ((⟨p, l2DataOf G R₁ p⟩ : L2WalkWork n M r₁ r₂), l3₀))).ofLp (i, v, e.symm w) = _
    simp only [ket_apply, Prod.mk.injEq]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨rfl, rfl, hw⟩
      refine ⟨rfl, rfl, ?_⟩
      have h1 : w = e (⟨p, l2DataOf G R₁ p⟩, l3₀) := by rw [← hw, Equiv.apply_symm_apply]
      rw [h1]; dsimp only [e, L2FiberWork.equivWalkL3, l2DataOf]
      simp [Equiv.symm_apply_apply]
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨rfl, rfl, ?_⟩
      dsimp only [e, L2FiberWork.equivWalkL3, l2DataOf]
      rfl
  have hsum_eq : ∀ ψ : VertexWalkSpace (n - r₁) r₂,
      l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁ ψ =
        iso (∑ p : L2Pos n r₁ r₂, (l2PosEmbed hn R₁ ψ) p •
          ket (zeroIdx, (0 : WeightBits M),
            ((⟨p, l2DataOf G R₁ p⟩ : L2WalkWork n M r₁ r₂), l3₀))) := fun ψ ↦ by
    rw [map_sum]
    have hPos : ∀ p : L2Pos n r₁ r₂, (l2PosEmbed hn R₁ ψ) p =
        ∑ s : VertexWalkState (n - r₁) r₂, if p = l2PosInj R₁ s then ψ s else 0 := fun p ↦ by
      change (∑ s : VertexWalkState (n - r₁) r₂, ψ s • ket (l2PosInj R₁ s)).ofLp p = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; simp [ket_apply]
    conv_rhs =>
      arg 2; ext p; rw [map_smul, hiso_ket, hPos, Finset.sum_smul]
    rw [Finset.sum_comm]
    rw [l2FiberEmbed_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (l2PosInj R₁ s)]
    · simp [zeroIdx, l3₀]
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_eq φ, hsum_eq, l2WalkStepProg, QProg.eval_reindexWork]
  change iso ((QProg.controlled (2 * r₁) _ _).eval
    (weightOracleStep M) G.weight (iso.symm (iso _))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, QProg.eval_controlled]
  congr 1
  ext ⟨i, v, ww, l3⟩
  rw [fiberUnitary_apply]
  by_cases hl3 : l3 = l3₀
  · subst hl3
    have hslice : (WithLp.toLp 2 fun q : (Fin n × Fin n) × WeightBits M × L2WalkWork n M r₁ r₂ ↦
        (∑ p' : L2Pos n r₁ r₂, (l2PosEmbed hn R₁ φ) p' •
          ket (zeroIdx, (0 : WeightBits M),
            ((⟨p', l2DataOf G R₁ p'⟩ : L2WalkWork n M r₁ r₂), l3₀))).ofLp
          (q.1, q.2.1, q.2.2, l3₀)) =
        ∑ p' : L2Pos n r₁ r₂, (l2PosEmbed hn R₁ φ) p' •
          ket (zeroIdx, (0 : WeightBits M), (⟨p', l2DataOf G R₁ p'⟩ : L2WalkWork n M r₁ r₂)) := by
      ext ⟨a, b, c⟩
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
        Prod.mk.injEq, and_true]
    rw [hslice, eval_l2WalkStepBox_embed hn G R₁ θ₁ θ₂ φ]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Prod.mk.injEq, and_true]
    rfl
  · have hzero : (WithLp.toLp 2 fun q : (Fin n × Fin n) × WeightBits M × L2WalkWork n M r₁ r₂ ↦
        (∑ p' : L2Pos n r₁ r₂, (l2PosEmbed hn R₁ φ) p' •
          ket (zeroIdx, (0 : WeightBits M),
            ((⟨p', l2DataOf G R₁ p'⟩ : L2WalkWork n M r₁ r₂), l3₀))).ofLp
          (q.1, q.2.1, q.2.2, l3)) = 0 := by
      ext ⟨a, b, c⟩
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
        Prod.mk.injEq, hl3, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, PiLp.zero_apply]
    rw [hzero, map_zero]
    simp only [PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      ket_apply, Prod.mk.injEq, hl3, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-! ### 3. Zero-Query Layer-2 Initial State Preparation (`l2PrepUnitary`) -/

/-- 0-query Layer-2 preparation unitary mapping `|0_{yIdx}⟩ ↦ |unif_{yIdx}⟩` on `L2FiberWork`
without touching `(R₂, G₁₂, yCol, l3)`. -/
noncomputable def l2PrepUnitary {n M r₁ r₂ m : ℕ} (hN₂ : 0 < n - r₁ - r₂) :
    ValueState (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m) :=
  let U_y := unitaryMapUnit (ket (⟨0, hN₂⟩ : Fin (n - r₁ - r₂)))
    (uniformState (Finset.univ : Finset (Fin (n - r₁ - r₂))))
  let iso : ValueState (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M)
        (Fin (n - r₁ - r₂) × L2PrepRest n M r₁ r₂ m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) (L2FiberWork.equivPrep n M r₁ r₂ m)))
  iso.trans ((liftWalkUnitary U_y).trans iso.symm)

/-- Layer-1 data state `|D(R₁)⟩` embedded into `L2FiberWork` with clean `yIdx = 0`, `yCol = 0`,
and `l3 = l3DefaultWorkBox`. -/
@[expose] noncomputable def l2FiberInitState {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M)
    (R₁ : SubsetCard n r₁) :
    ValueState (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m) :=
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val R₁.val
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
  ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
    ∑ R₂ ∈ valid, ket (zeroIdx, (0 : WeightBits M),
      ⟨R₂, ⟨0, hN₂⟩, dataMatrix G R₁ R₂, 0, l3₀⟩)

theorem l2FiberInitState_eq_smul_sum {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M)
    (R₁ : SubsetCard n r₁) :
    let valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val R₁.val
    l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G R₁ = ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
      ∑ R₂ ∈ valid, ket ((⟨0, hn⟩, ⟨0, hn⟩), (0 : WeightBits M),
        (⟨R₂, ⟨0, hN₂⟩, dataMatrix G R₁ R₂, 0, l3DefaultWorkBox hr₁ hr₂ hN₃⟩ :
          L2FiberWork n M r₁ r₂ m)) := rfl

/-- `l2PrepUnitary` maps `l2FiberInitState` directly to `l2FiberEmbed (vertexWalkInit ...)`. -/
theorem l2PrepUnitary_initState {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) (R₁ : SubsetCard n r₁) :
    l2PrepUnitary (M := M) (m := m) hN₂ (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G R₁) =
      l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁ (vertexWalkInit (n - r₁) r₂) := by
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let valid : Finset (SubsetCard n r₂) := Finset.univ.filter fun R₂ ↦ Disjoint R₂.val R₁.val
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
  have hcard_vw : Fintype.card (VertexWalkState (n - r₁) r₂) = valid.card * (n - r₁ - r₂) := by
    have hbij : (Finset.univ : Finset (VertexWalkState (n - r₁) r₂)).card =
        (valid ×ˢ (Finset.univ : Finset (Fin (n - r₁ - r₂)))).card := by
      refine Finset.card_bij (fun s _ ↦ ((l2PosInj R₁ s).R₂, (l2PosInj R₁ s).yIdx)) ?_ ?_ ?_
      · intro s _
        rw [Finset.mem_product, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, l2MapSubset_disjoint R₁ ⟨s.1.1, s.2.1⟩⟩, Finset.mem_univ _⟩
      · intro s₁ _ s₂ _ hEq
        exact l2PosInj_injective hn R₁ (L2Pos.ext (Prod.mk.inj hEq).1 (Prod.mk.inj hEq).2)
      · rintro ⟨R₂, yIdx⟩ hmem
        rw [Finset.mem_product, Finset.mem_filter] at hmem
        obtain ⟨s, hs⟩ := l2PosInj_surj_disjoint hn R₁ ⟨R₂, yIdx⟩ hmem.1.2
        exact ⟨s, Finset.mem_univ _, Prod.ext (congrArg L2Pos.R₂ hs) (congrArg L2Pos.yIdx hs)⟩
    simpa [Finset.card_product] using hbij
  have hnorm_u : ‖uniformState (Finset.univ : Finset (Fin (n - r₁ - r₂)))‖ = 1 :=
    norm_uniformState ⟨⟨0, hN₂⟩, Finset.mem_univ _⟩
  have hprep_R₂ : ∀ R₂ : SubsetCard n r₂,
      l2PrepUnitary (M := M) (m := m) hN₂
          (ket (zeroIdx, (0 : WeightBits M), ⟨R₂, ⟨0, hN₂⟩, dataMatrix G R₁ R₂, 0, l3₀⟩)) =
        ((Real.sqrt ((n - r₁ - r₂ : ℕ) : ℝ) : ℂ)⁻¹) •
          ∑ yIdx : Fin (n - r₁ - r₂),
            ket (zeroIdx, (0 : WeightBits M), ⟨R₂, yIdx, dataMatrix G R₁ R₂, 0, l3₀⟩) := by
    intro R₂
    unfold l2PrepUnitary
    dsimp only [LinearIsometryEquiv.trans_apply]
    set B : L2PrepRest n M r₁ r₂ m := ⟨R₂, dataMatrix G R₁ R₂, 0, l3₀⟩
    have h1 : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.prodCongr (.refl (Fin n × Fin n)) (Equiv.prodCongr (.refl (WeightBits M))
          (L2FiberWork.equivPrep n M r₁ r₂ m)))
        (ket (zeroIdx, (0 : WeightBits M), ⟨R₂, ⟨0, hN₂⟩, dataMatrix G R₁ R₂, 0, l3₀⟩)) =
        ∑ yIdx : Fin (n - r₁ - r₂),
          (ket (⟨0, hN₂⟩ : Fin (n - r₁ - r₂)) yIdx) •
            ket (zeroIdx, (0 : WeightBits M), (yIdx, B)) := by
      rw [Finset.sum_eq_single ⟨0, hN₂⟩]
      · simp only [ket_apply, ↓reduceIte, one_smul]
        ext ⟨i, v, y, b⟩
        change (ket (zeroIdx, (0 : WeightBits M),
            (⟨R₂, ⟨0, hN₂⟩, dataMatrix G R₁ R₂, 0, l3₀⟩ : L2FiberWork n M r₁ r₂ m))).ofLp
            (i, v, (L2FiberWork.equivPrep n M r₁ r₂ m).symm (y, b)) = _
        rcases b with ⟨r2', g', yc', l3'⟩
        simp only [L2FiberWork.equivPrep, Equiv.coe_fn_symm_mk, ket_apply, Prod.mk.injEq,
          L2FiberWork.mk.injEq, L2PrepRest.mk.injEq, B]
        refine if_congr ?_ rfl rfl
        tauto
      · intro y _ hy; simp [ket_apply, hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, liftWalkUnitary_ket_sum, unitaryMapUnit_apply (norm_ket _) hnorm_u, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun yIdx _ ↦ ?_
    rw [map_smul, uniformState_apply]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
    congr 1
    ext ⟨i, v, w⟩
    change (ket (zeroIdx, (0 : WeightBits M), (yIdx, B))).ofLp
        (i, v, L2FiberWork.equivPrep n M r₁ r₂ m w) = _
    rcases w with ⟨r2', y', g', yc', l3'⟩
    simp only [L2FiberWork.equivPrep, Equiv.coe_fn_mk, ket_apply, Prod.mk.injEq,
      L2FiberWork.mk.injEq, L2PrepRest.mk.injEq, B]
    refine if_congr ?_ rfl rfl
    tauto
  unfold l2FiberInitState
  dsimp only
  rw [map_smul, map_sum]
  change ((Real.sqrt (valid.card : ℝ) : ℂ)⁻¹) •
      ∑ R₂ ∈ valid, l2PrepUnitary (M := M) (m := m) hN₂
        (ket (zeroIdx, (0 : WeightBits M), ⟨R₂, ⟨0, hN₂⟩, dataMatrix G R₁ R₂, 0, l3₀⟩)) = _
  simp_rw [hprep_R₂, ← Finset.smul_sum, smul_smul, ← mul_inv, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, ← hcard_vw]
  rw [l2FiberEmbed_apply]
  rw [← Finset.sum_product', Finset.smul_sum]
  refine (Finset.sum_bij (fun s _ ↦ ((l2PosInj R₁ s).R₂, (l2PosInj R₁ s).yIdx)) ?_ ?_ ?_ ?_).symm
  · intro s _
    rw [Finset.mem_product, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, l2MapSubset_disjoint R₁ ⟨s.1.1, s.2.1⟩⟩, Finset.mem_univ _⟩
  · intro s₁ _ s₂ _ hEq
    exact l2PosInj_injective hn R₁ (L2Pos.ext (Prod.mk.inj hEq).1 (Prod.mk.inj hEq).2)
  · rintro ⟨R₂, yIdx⟩ hmem
    rw [Finset.mem_product, Finset.mem_filter] at hmem
    obtain ⟨s, hs⟩ := l2PosInj_surj_disjoint hn R₁ ⟨R₂, yIdx⟩ hmem.1.2
    exact ⟨s, Finset.mem_univ _, Prod.ext (congrArg L2Pos.R₂ hs) (congrArg L2Pos.yIdx hs)⟩
  · intro s _
    simp only [vertexWalkInit_apply, zeroIdx, l3₀]

end Papers.arxiv_2309_13268
