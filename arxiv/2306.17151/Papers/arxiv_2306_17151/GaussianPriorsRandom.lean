module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17151.GaussianPriors

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Proposition 3 Instantiations for Random-Design and Fixed-Design Linear Risks

This module completes Proposition 3 of *"Local Risk Bounds
for Statistical Aggregation"* (`arXiv:2306.17151v1`) by directly instantiating
`globalEntropicComplexity` and `localEntropicComplexity` on the actual random-design
`populationRisk` (proving existence of an unconstrained population risk minimizer $\theta^\star$
under finite second moments without requiring invertibility of $\Sigma$) and on the fixed-design
expected empirical risk.

## Main declarations

- `Papers.arxiv_2306_17151.exists_isMinOn_populationRisk_linearPredictor`: existence of
  $\theta^\star \in \arg\min_{\theta \in \mathbb{R}^d} R(f_\theta)$ for any probability measure $P$
  with $(X, Y) \in L^2(P)$.
- `Papers.arxiv_2306_17151.globalEntropicComplexity_gaussianPrior_randomDesign`,
  `Papers.arxiv_2306_17151.localEntropicComplexity_gaussianPrior_randomDesign`:
  direct random-design Proposition 3 complexity identities for
  `populationRisk P (linearPredictor ·)`.
- `Papers.arxiv_2306_17151.entropicComplexity_gaussianPrior_fixedDesign`: direct fixed-design
  Proposition 3 minimizer and global/local complexity identities for expected empirical risk.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- Section 3.2 (`\label{sec:gauss-priors}`, lines 816–843) — Proposition 3.
- Appendix A.8 (`\label{sec:proof-gaussian-complexities}`, lines 2959–3024).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_17151

section Proposition3Instantiation

private lemma memLp_two_linearPredictor {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    (θ : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ linearPredictor θ z.1) 2 P := by
  have h : MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪θ, z.1⟫) 2 P :=
    ((innerSL ℝ) θ).comp_memLp' hX
  have heq : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ linearPredictor θ z.1) =
      fun z ↦ ⟪θ, z.1⟫ := funext fun z ↦ linearPredictor_apply θ z.1
  rwa [heq]

private lemma continuous_populationRisk_linearPredictor {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hX : MemLp Prod.fst 2 P) (hY : MemLp Prod.snd 2 P) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ populationRisk P (linearPredictor θ)) := by
  set S := popSecondMomentMatrix P
  set bVec : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j : Fin d ↦ ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 * z.1 j ∂P)
  have hb_int : ∀ j : Fin d, Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 * z.1 j) P := by
    intro j
    have hcoord : MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 j) 2 P := by
      have heq : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 j) =
          fun z ↦ linearPredictor (EuclideanSpace.single j 1) z.1 := by
        ext z; simp [linearPredictor_apply, EuclideanSpace.inner_single_left]
      rw [heq]; exact memLp_two_linearPredictor hX _
    exact hY.integrable_mul hcoord
  have h_eq : (fun θ : EuclideanSpace ℝ (Fin d) ↦ populationRisk P (linearPredictor θ)) =
      fun θ ↦ ⟪θ, S.toEuclideanLin θ⟫ - 2 * ⟪θ, bVec⟫ +
        ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 ^ 2 ∂P := by
    ext θ
    have hlin := memLp_two_linearPredictor hX θ
    have hsq1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (linearPredictor θ z.1) ^ 2) P :=
      hlin.integrable_sq
    have hcross : Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ 2 * (z.2 * linearPredictor θ z.1)) P :=
      (hY.integrable_mul hlin).const_mul 2
    have hsq2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 ^ 2) P := hY.integrable_sq
    have h_inner_b : ⟪θ, bVec⟫ =
        ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 * linearPredictor θ z.1 ∂P := by
      rw [PiLp.inner_apply]
      simp only [bVec, RCLike.inner_apply, conj_trivial]
      have h_sum_int :
          ∑ j : Fin d, (∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 * z.1 j ∂P) * θ.ofLp j =
          ∑ j : Fin d, ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 * (θ.ofLp j * z.1 j) ∂P := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_mul_const]
        refine integral_congr_ae (.of_forall fun z ↦ by ring)
      have h_term_int : ∀ j : Fin d, Integrable
          (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 * (θ.ofLp j * z.1 j)) P := fun j ↦ by
        have : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 * (θ.ofLp j * z.1 j)) =
            fun z ↦ θ.ofLp j * (z.2 * z.1 j) := by ext z; ring
        rw [this]; exact (hb_int j).const_mul _
      have h_finset_sum : ∀ s : Finset (Fin d),
          Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
            ∑ j ∈ s, z.2 * (θ.ofLp j * z.1 j)) P ∧
          ∑ j ∈ s, ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 * (θ.ofLp j * z.1 j) ∂P =
            ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, ∑ j ∈ s, z.2 * (θ.ofLp j * z.1 j) ∂P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            have hadd : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
                z.2 * (θ.ofLp a * z.1 a) + ∑ j ∈ s, z.2 * (θ.ofLp j * z.1 j)) P :=
              (h_term_int a).add ih.1
            have hcongr : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
                ∑ j ∈ insert a s, z.2 * (θ.ofLp j * z.1 j)) =
                fun z ↦ z.2 * (θ.ofLp a * z.1 a) + ∑ j ∈ s, z.2 * (θ.ofLp j * z.1 j) := by
              ext z; exact Finset.sum_insert ha
            refine ⟨hcongr ▸ hadd, ?_⟩
            calc ∑ j ∈ insert a s,
                    ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 * (θ.ofLp j * z.1 j) ∂P
                = (∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 * (θ.ofLp a * z.1 a) ∂P) +
                    ∑ j ∈ s, ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 * (θ.ofLp j * z.1 j) ∂P :=
                  Finset.sum_insert ha
              _ = (∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 * (θ.ofLp a * z.1 a) ∂P) +
                    ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, ∑ j ∈ s, z.2 * (θ.ofLp j * z.1 j) ∂P := by
                  rw [ih.2]
              _ = ∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
                    (z.2 * (θ.ofLp a * z.1 a) + ∑ j ∈ s, z.2 * (θ.ofLp j * z.1 j)) ∂P :=
                  (integral_add (h_term_int a) ih.1).symm
              _ = ∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
                    ∑ j ∈ insert a s, z.2 * (θ.ofLp j * z.1 j) ∂P :=
                  integral_congr_ae (.of_forall fun z ↦ by
                    dsimp only; rw [Finset.sum_insert ha])
      rw [h_sum_int, (h_finset_sum Finset.univ).2]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [linearPredictor_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsub_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (linearPredictor θ z.1) ^ 2 - 2 * (z.2 * linearPredictor θ z.1)) P :=
      hsq1.sub hcross
    calc populationRisk P (linearPredictor θ)
        = ∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
            ((linearPredictor θ z.1) ^ 2 - 2 * (z.2 * linearPredictor θ z.1) + z.2 ^ 2) ∂P := by
          rw [populationRisk_def]
          refine integral_congr_ae (.of_forall fun z ↦ by ring)
      _ = (∫ z : EuclideanSpace ℝ (Fin d) × ℝ, (linearPredictor θ z.1) ^ 2 ∂P -
            2 * ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 * linearPredictor θ z.1 ∂P) +
            ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 ^ 2 ∂P := by
          rw [integral_add hsub_int hsq2, integral_sub hsq1 hcross, integral_const_mul]
      _ = ⟪θ, S.toEuclideanLin θ⟫ - 2 * ⟪θ, bVec⟫ +
            ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, z.2 ^ 2 ∂P := by
          rw [inner_popSecondMomentMatrix_toEuclideanLin hX, h_inner_b]
          simp_rw [sq]
  rw [h_eq]
  refine ((continuous_id.inner S.toEuclideanLin.continuous_of_finiteDimensional).sub
    (continuous_const.mul (continuous_id.inner continuous_const))).add continuous_const

private lemma populationRisk_add_ker_eq {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P)
    {θ v : EuclideanSpace ℝ (Fin d)} (hv : (popSecondMomentMatrix P).toEuclideanLin v = 0) :
    populationRisk P (linearPredictor (θ + v)) = populationRisk P (linearPredictor θ) := by
  have hv_sq : ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, (linearPredictor v z.1) ^ 2 ∂P = 0 := by
    have h := inner_popSecondMomentMatrix_toEuclideanLin hX v v
    rw [hv, inner_zero_right] at h
    simpa only [sq] using h.symm
  have hv_ae_sq : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (linearPredictor v z.1) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun z ↦ sq_nonneg _)
      (memLp_two_linearPredictor hX v).integrable_sq).mp hv_sq
  have hv_ae : ∀ᵐ z ∂P, linearPredictor v z.1 = 0 :=
    hv_ae_sq.mono fun z hz ↦ sq_eq_zero_iff.mp hz
  rw [populationRisk_def, populationRisk_def]
  refine integral_congr_ae (hv_ae.mono fun z hz ↦ ?_)
  simp only [linearPredictor_apply] at hz ⊢
  rw [inner_add_left, hz, add_zero]

private lemma inner_pos_of_mem_ker_orthogonal {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ (LinearMap.ker (popSecondMomentMatrix P).toEuclideanLin)ᗮ) (hu0 : u ≠ 0) :
    0 < ⟪u, (popSecondMomentMatrix P).toEuclideanLin u⟫ := by
  set S := popSecondMomentMatrix P
  have hnn : 0 ≤ ⟪u, S.toEuclideanLin u⟫ := by
    rw [inner_popSecondMomentMatrix_toEuclideanLin hX u u]
    exact integral_nonneg fun z ↦ mul_self_nonneg _
  refine lt_of_le_of_ne hnn fun heq ↦ hu0 ?_
  have h_sq_zero : ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, (linearPredictor u z.1) ^ 2 ∂P = 0 := by
    simpa only [sq] using (inner_popSecondMomentMatrix_toEuclideanLin hX u u).symm.trans heq.symm
  have h_ae : ∀ᵐ z ∂P, linearPredictor u z.1 = 0 :=
    ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun z ↦ sq_nonneg _)
      (memLp_two_linearPredictor hX u).integrable_sq).mp h_sq_zero).mono fun z hz ↦
        sq_eq_zero_iff.mp hz
  have h_orth : ∀ w : EuclideanSpace ℝ (Fin d), ⟪w, S.toEuclideanLin u⟫ = 0 := fun w ↦ by
    rw [inner_popSecondMomentMatrix_toEuclideanLin hX w u]
    exact integral_eq_zero_of_ae (h_ae.mono fun z hz ↦ by dsimp only; rw [hz, mul_zero]; rfl)
  have hker : S.toEuclideanLin u = 0 := inner_self_eq_zero.mp (h_orth _)
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ u).mp hu u hker)

/-- **Existence of an unconstrained population-risk minimizer** (`main.tex` line 822 / 2961):
for any probability distribution $P$ on $\mathbb{R}^d \times \mathbb{R}$ with finite second moments
$(X, Y) \in L^2(P)$, the linear risk $\theta \mapsto R(f_\theta)$ attains its global minimum on
$\mathbb{R}^d$ (even when $\Sigma = \mathbb{E}[X X^\top]$ is singular). -/
theorem exists_isMinOn_populationRisk_linearPredictor {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hX : MemLp Prod.fst 2 P) (hY : MemLp Prod.snd 2 P) :
    ∃ θStar : EuclideanSpace ℝ (Fin d),
      IsMinOn (fun θ ↦ populationRisk P (linearPredictor θ)) Set.univ θStar := by
  set E := EuclideanSpace ℝ (Fin d)
  set S := popSecondMomentMatrix P
  set K : Submodule ℝ E := LinearMap.ker S.toEuclideanLin
  set Kperp : Submodule ℝ E := Kᗮ
  let f : E → ℝ := fun θ ↦ populationRisk P (linearPredictor θ)
  have hf_cont : Continuous f := continuous_populationRisk_linearPredictor hX hY
  have hf_ker : ∀ θ v, v ∈ K → f (θ + v) = f θ := fun θ v hv ↦
    populationRisk_add_ker_eq hX hv
  let SphereK : Set E := (Kperp : Set E) ∩ Metric.sphere 0 1
  by_cases hne : SphereK.Nonempty
  · have h_comp : IsCompact SphereK :=
      (isCompact_sphere (0 : E) 1).inter_left (Submodule.isClosed_of_finiteDimensional Kperp)
    let q : E → ℝ := fun u ↦ ⟪u, S.toEuclideanLin u⟫
    have hq_cont : Continuous q :=
      continuous_id.inner S.toEuclideanLin.continuous_of_finiteDimensional
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := h_comp.exists_isMinOn hne hq_cont.continuousOn
    set c : ℝ := q u₀
    have hc_pos : 0 < c := by
      have hu₀_norm : ‖u₀‖ = 1 := by simpa [SphereK] using hu₀_mem.2
      have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
      exact inner_pos_of_mem_ker_orthogonal hX hu₀_mem.1 hu₀_ne
    have hq_coercive : ∀ u ∈ Kperp, c * ‖u‖ ^ 2 ≤ q u := fun u hu ↦ by
      by_cases hu0 : u = 0
      · simp [hu0, q]
      · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        set w : E := ‖u‖⁻¹ • u
        have hw_mem : w ∈ SphereK := ⟨Kperp.smul_mem _ hu, by
          simp [w, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']⟩
        have hle : c ≤ q w := hu₀_min hw_mem
        have hqw : q w = ‖u‖⁻¹ ^ 2 * q u := by
          simp only [q, w, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          ring
        rw [hqw] at hle
        calc c * ‖u‖ ^ 2 ≤ (‖u‖⁻¹ ^ 2 * q u) * ‖u‖ ^ 2 := by
              exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = q u := by field_simp [hnorm_pos.ne']
    set R₀ : ℝ := f 0
    have hR₀_eq : R₀ = ∫ z : E × ℝ, z.2 ^ 2 ∂P := by
      simp [R₀, f, populationRisk_def, linearPredictor_apply, E]
    have h_quad_lb : ∀ u : E, (1 / 2 : ℝ) * q u - R₀ ≤ f u := fun u ↦ by
      have hlin := memLp_two_linearPredictor hX u
      have h_pt : ∀ z : E × ℝ,
          (1 / 2 : ℝ) * (linearPredictor u z.1) ^ 2 - z.2 ^ 2 ≤
            (linearPredictor u z.1 - z.2) ^ 2 := fun z ↦ by
        nlinarith [sq_nonneg (linearPredictor u z.1 - 2 * z.2)]
      have h_int_l : Integrable (fun z : E × ℝ ↦
          (1 / 2 : ℝ) * (linearPredictor u z.1) ^ 2 - z.2 ^ 2) P :=
        (hlin.integrable_sq.const_mul _).sub hY.integrable_sq
      have h_int_r : Integrable (fun z : E × ℝ ↦ (linearPredictor u z.1 - z.2) ^ 2) P :=
        (hlin.sub hY).integrable_sq
      have h_int := integral_mono h_int_l h_int_r h_pt
      rw [integral_sub (hlin.integrable_sq.const_mul _) hY.integrable_sq,
        integral_const_mul] at h_int
      have hq_int : ∫ z : E × ℝ, (linearPredictor u z.1) ^ 2 ∂P = q u := by
        have h := inner_popSecondMomentMatrix_toEuclideanLin hX u u
        simpa [q, sq] using h.symm
      rw [hq_int, ← hR₀_eq, ← populationRisk_def] at h_int
      exact h_int
    set rad : ℝ := Real.sqrt (4 * R₀ / c + 1)
    have hrad_nonneg : 0 ≤ rad := Real.sqrt_nonneg _
    have h_ball_comp : IsCompact ((Kperp : Set E) ∩ Metric.closedBall 0 rad) :=
      (isCompact_closedBall (0 : E) rad).inter_left (Submodule.isClosed_of_finiteDimensional Kperp)
    have h0_mem : (0 : E) ∈ (Kperp : Set E) ∩ Metric.closedBall 0 rad :=
      ⟨Kperp.zero_mem, Metric.mem_closedBall_self hrad_nonneg⟩
    obtain ⟨θStar, hθ_mem, hθ_min⟩ := h_ball_comp.exists_isMinOn ⟨0, h0_mem⟩ hf_cont.continuousOn
    refine ⟨θStar, fun θ _ ↦ ?_⟩
    set u : E := K.starProjection θ
    have hu_mem : u ∈ K := K.starProjection_apply_mem θ
    have hperp_mem : θ - u ∈ Kperp := Submodule.sub_starProjection_mem_orthogonal θ
    have hθ_eq : θ = (θ - u) + u := (sub_add_cancel θ u).symm
    have hf_u : f θ = f (θ - u) := by rw [← hf_ker (θ - u) u hu_mem, sub_add_cancel]
    change f θStar ≤ f θ
    rw [hf_u]
    by_cases h_in : ‖θ - u‖ ≤ rad
    · exact hθ_min ⟨hperp_mem, by simpa [Metric.mem_closedBall, dist_zero_right] using h_in⟩
    · have hrad_lt : rad < ‖θ - u‖ := lt_of_not_ge h_in
      have hR₀_nn : 0 ≤ R₀ := populationRisk_nonneg P _
      have h_sq_gt : 4 * R₀ / c + 1 < ‖θ - u‖ ^ 2 := by
        have hsq : rad ^ 2 = 4 * R₀ / c + 1 := Real.sq_sqrt (by positivity)
        rw [← hsq]
        exact sq_lt_sq' (by linarith) hrad_lt
      have hf_ge_R₀ : R₀ ≤ f (θ - u) := by
        have hc1 : 2 * R₀ + c / 2 < (1 / 2 : ℝ) * (c * ‖θ - u‖ ^ 2) := by
          have := mul_lt_mul_of_pos_left h_sq_gt (show 0 < c / 2 by positivity)
          have heq : (c / 2) * (4 * R₀ / c + 1) = 2 * R₀ + c / 2 := by
            field_simp [hc_pos.ne']; ring
          linarith
        have hq1 := hq_coercive (θ - u) hperp_mem
        have hql := h_quad_lb (θ - u)
        linarith
      exact (hθ_min h0_mem).trans hf_ge_R₀
  · refine ⟨0, fun θ _ ↦ ?_⟩
    have hKperp_bot : Kperp = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      by_contra hu0
      have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      apply hne
      refine ⟨‖u‖⁻¹ • u, Kperp.smul_mem _ hu, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ hnorm.ne']
    have hθ_ker : θ ∈ K := by
      have hu : θ - K.starProjection θ ∈ Kperp :=
        Submodule.sub_starProjection_mem_orthogonal θ
      rw [hKperp_bot, Submodule.mem_bot, sub_eq_zero] at hu
      rw [hu]
      exact K.starProjection_apply_mem θ
    have h_eq : f θ = f 0 := by
      simpa [zero_add] using hf_ker 0 θ hθ_ker
    exact le_of_eq h_eq.symm

/-- **Proposition 3 (Random-design global entropic complexity)**: for any probability measure $P$ on
$\mathbb{R}^d \times \mathbb{R}$ with $(X, Y) \in L^2(P)$, $\Sigma = \mathbb{E}[X X^\top]$,
$\lambda = \gamma / \beta > 0$, and $\theta_\lambda = \arg\min_\theta \{ R(f_\theta) +
\lambda \lVert\theta\rVert^2 \}$,
$G_{\beta/2}(\mathcal{N}(0, \gamma^{-1} I_d)) = R(f_{\theta_\lambda}) +
\lambda \lVert\theta_\lambda\rVert^2 + \frac{1}{\beta}\log\det(I_d + \lambda^{-1}\Sigma)$. -/
theorem globalEntropicComplexity_gaussianPrior_randomDesign {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hX : MemLp Prod.fst 2 P) (hY : MemLp Prod.snd 2 P)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    let lam := γ / β
    let S := popSecondMomentMatrix P
    ∃ θ_lam : EuclideanSpace ℝ (Fin d),
      IsMinOn (fun θ ↦ populationRisk P (linearPredictor θ) + lam * ‖θ‖ ^ 2) Set.univ θ_lam ∧
      globalEntropicComplexity (β / 2) (isoGaussianPrior d γ)
          (fun θ ↦ populationRisk P (linearPredictor θ)) =
        populationRisk P (linearPredictor θ_lam) + lam * ‖θ_lam‖ ^ 2 +
          (1 / β) * Real.log (1 + lam⁻¹ • S).det := by
  intro lam S
  have hlam : 0 < lam := div_pos hγ hβ
  have hS : S.PosSemidef := posSemidef_popSecondMomentMatrix hX
  obtain ⟨θStar, hmin⟩ := exists_isMinOn_populationRisk_linearPredictor hX hY
  have hqr_pt : ∀ θ, populationRisk P (linearPredictor θ) =
      quadraticRisk (populationRisk P (linearPredictor θStar)) S θStar θ :=
    populationRisk_linearPredictor_eq_quadraticRisk hX hY hmin
  have hqr : (fun θ ↦ populationRisk P (linearPredictor θ)) =
      quadraticRisk (populationRisk P (linearPredictor θStar)) S θStar :=
    funext hqr_pt
  refine ⟨regLinearMinimizer S lam θStar, ?_, ?_⟩
  · have h := isMinOn_regLinearMinimizer (populationRisk P (linearPredictor θStar)) hS hlam θStar
    simpa only [← hqr_pt] using h
  · rw [hqr, hqr_pt (regLinearMinimizer S lam θStar)]
    exact globalEntropicComplexity_gaussianPrior_eq (populationRisk P (linearPredictor θStar))
      hS θStar hβ hγ

/-- **Proposition 3 (Random-design local entropic complexity)**: under the same hypotheses as
`globalEntropicComplexity_gaussianPrior_randomDesign`,
$L_{\beta/2}(\mathcal{N}(0, \gamma^{-1} I_d)) = R(f_{\theta_\lambda}) +
\frac{1}{\beta}\mathrm{tr}[(\Sigma + \lambda I_d)^{-1}\Sigma]$. -/
theorem localEntropicComplexity_gaussianPrior_randomDesign {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hX : MemLp Prod.fst 2 P) (hY : MemLp Prod.snd 2 P)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    let lam := γ / β
    let S := popSecondMomentMatrix P
    ∃ θ_lam : EuclideanSpace ℝ (Fin d),
      IsMinOn (fun θ ↦ populationRisk P (linearPredictor θ) + lam * ‖θ‖ ^ 2) Set.univ θ_lam ∧
      localEntropicComplexity (β / 2) (isoGaussianPrior d γ)
          (fun θ ↦ populationRisk P (linearPredictor θ)) =
        populationRisk P (linearPredictor θ_lam) +
          (1 / β) * ((S + lam • 1)⁻¹ * S).trace := by
  intro lam S
  have hlam : 0 < lam := div_pos hγ hβ
  have hS : S.PosSemidef := posSemidef_popSecondMomentMatrix hX
  obtain ⟨θStar, hmin⟩ := exists_isMinOn_populationRisk_linearPredictor hX hY
  have hqr_pt : ∀ θ, populationRisk P (linearPredictor θ) =
      quadraticRisk (populationRisk P (linearPredictor θStar)) S θStar θ :=
    populationRisk_linearPredictor_eq_quadraticRisk hX hY hmin
  have hqr : (fun θ ↦ populationRisk P (linearPredictor θ)) =
      quadraticRisk (populationRisk P (linearPredictor θStar)) S θStar :=
    funext hqr_pt
  refine ⟨regLinearMinimizer S lam θStar, ?_, ?_⟩
  · have h := isMinOn_regLinearMinimizer (populationRisk P (linearPredictor θStar)) hS hlam θStar
    simpa only [← hqr_pt] using h
  · rw [hqr, hqr_pt (regLinearMinimizer S lam θStar)]
    exact localEntropicComplexity_gaussianPrior_eq (populationRisk P (linearPredictor θStar))
      hS θStar hβ hγ

/-- **Proposition 3 (Fixed-design global and local entropic complexities)**: for deterministic
covariates $X_1, \dots, X_n \in \mathbb{R}^d$ and zero-mean square-integrable noise $Z_i$,
the expected empirical risk $R(\theta) = \mathbb{E}[R_n(\theta)]$ satisfies both Proposition 3
identities with $\Sigma = \widehat{\Sigma}_n$ and $\theta_\lambda =
(\widehat{\Sigma}_n + \lambda I_d)^{-1}\widehat{\Sigma}_n \theta^\star$. -/
theorem entropicComplexity_gaussianPrior_fixedDesign {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    {Z : Ω → Fin n → ℝ} (hZ_mem : ∀ i, MemLp (fun ω ↦ Z ω i) 2 μ)
    (hZ_zero : ∀ i, ∫ ω, Z ω i ∂μ = 0) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    let lam := γ / β
    let S := sampleCovMatrix X
    let θ_lam := regLinearMinimizer S lam θStar
    let R_fd : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦
      ∫ ω, empiricalRisk X (fun i ↦ linearPredictor θStar (X i) + Z ω i)
        (linearPredictor θ) ∂μ
    IsMinOn (fun θ ↦ R_fd θ + lam * ‖θ‖ ^ 2) Set.univ θ_lam ∧
      globalEntropicComplexity (β / 2) (isoGaussianPrior d γ) R_fd =
        R_fd θ_lam + lam * ‖θ_lam‖ ^ 2 + (1 / β) * Real.log (1 + lam⁻¹ • S).det ∧
      localEntropicComplexity (β / 2) (isoGaussianPrior d γ) R_fd =
        R_fd θ_lam + (1 / β) * ((S + lam • 1)⁻¹ * S).trace := by
  intro lam S θ_lam R_fd
  have hlam : 0 < lam := div_pos hγ hβ
  have hS : S.PosSemidef := posSemidef_sampleCovMatrix X
  set R0 : ℝ := (∑ i : Fin n, ∫ ω, (Z ω i) ^ 2 ∂μ) / (n : ℝ)
  have h_eq : R_fd = quadraticRisk R0 S θStar :=
    funext fun θ ↦ fixedDesignRisk_linearPredictor_eq_quadraticRisk X θStar hZ_mem hZ_zero θ
  refine ⟨?_, ?_, ?_⟩
  · have h := isMinOn_regLinearMinimizer R0 hS hlam θStar
    simpa only [h_eq] using h
  · rw [h_eq]
    exact globalEntropicComplexity_gaussianPrior_eq R0 hS θStar hβ hγ
  · rw [h_eq]
    exact localEntropicComplexity_gaussianPrior_eq R0 hS θStar hβ hγ

end Proposition3Instantiation

end Papers.arxiv_2306_17151
