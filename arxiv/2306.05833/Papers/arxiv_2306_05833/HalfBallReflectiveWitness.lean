module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, Pierre-Henri Tournier,
   "Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails",
   arXiv:2306.05833, https://arxiv.org/abs/2306.05833. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05833.ReflectiveFlux3D

/-!
# Concrete `M = 1` Open Lower Unit Half-Ball Witness for Proposition 2

Intended-domain non-vacuity and strict-positivity witness for Proposition 2 (`\label{prop3}`,
eqs. `\eqref{SEE1}` and `\eqref{REE1}`) of Pironneau & Tournier (`arXiv:2306.05833v1`),
instantiated on the open lower unit half-ball $\Omega = B(0, 1) \cap \{z \in \mathbb{R}^3 \mid
\langle z, e_2 \rangle < 0\}$ with equatorial planar mirror disk $\Gamma_0 = B(0, 1) \cap \{z \mid
\langle z, e_2 \rangle = 0\}$, interior point $\mathbf{x}_0 = -(1/2) e_2$, constant extinction
$\kappa \equiv 1$, reflection coefficient $R \equiv 1/2$, boundary inflow $Q \equiv 1$, and zero
volume source $S \equiv 0$.

## Main declarations

- `halfBall_singleMirror_reflFormulation_witness`: verifies that `unfoldedDomain Ω e₂ 0 = B(0, 1)`,
  all hypotheses of `reflMeanIntensity3D_eq` and `reflFluxVector3D_eq` hold jointly, and
  `0 < reflBoundaryMeanIntensity2 Ω n d Γ κ R Q x₀`.

## Source correspondence

- `scatteringPHT.tex`, Section 4 (compiled lines 349–408):
  Proposition 2 (`\label{prop3}`), eqs. `\eqref{SEE1}` and `\eqref{REE1}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_05833

open Filter KineticTransport MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real RealInnerProductSpace Topology

/-- **Non-vacuity & intended-domain witness (`M = 1`)**: on the open lower unit half-ball
`Ω = B(0, 1) ∩ {z ∈ ℝ³ | ⟪z, e₂⟫ < 0}` with equatorial mirror disk `Γ₀ = B(0, 1) ∩ {⟪·, e₂⟫ = 0}`,
interior point `x₀ = -(1/2) e₂`, constant extinction `κ ≡ 1`, reflection coefficient `R ≡ 1/2`,
boundary inflow `Q ≡ 1`, and zero volume source `S ≡ 0`, all geometric and analytic hypotheses of
Proposition 2 (`reflMeanIntensity3D_eq` and `reflFluxVector3D_eq`) hold jointly, the unfolded
reflection domain is the full open unit ball `B(0, 1)`, and the reflected boundary mean intensity
contribution `reflBoundaryMeanIntensity2` is strictly positive. -/
theorem halfBall_singleMirror_reflFormulation_witness :
    let e₂ : UnitSphere 3 := ⟨EuclideanSpace.single 2 1, by simp⟩
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ {z | ⟪z, e₂.1⟫_ℝ < 0}
    let Γ₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ {z | ⟪z, e₂.1⟫_ℝ = 0}
    let x₀ : EuclideanSpace ℝ (Fin 3) := (-(1 / 2 : ℝ)) • e₂.1
    let n : Fin 1 → UnitSphere 3 := fun _ ↦ e₂
    let d : Fin 1 → ℝ := fun _ ↦ 0
    let Γ : Fin 1 → Set (EuclideanSpace ℝ (Fin 3)) := fun _ ↦ Γ₀
    let κ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let R : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ := fun _ _ ↦ 1 / 2
    let Q : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ := fun _ _ ↦ 1
    let S : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ := fun _ _ ↦ 0
    unfoldedDomain Ω e₂ 0 = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      meanIntensity3D (reflIntensity3D Ω n Γ κ R Q S x₀) =
        boundaryMeanIntensity3D Ω κ Q x₀ +
          reflBoundaryMeanIntensity2 Ω n d Γ κ R Q x₀ +
          reflVolumeMeanIntensity Ω n d Γ κ R S x₀ ∧
      fluxVector3D (reflIntensity3D Ω n Γ κ R Q S x₀) =
        boundaryFlux3D Ω κ Q x₀ +
          reflBoundaryFlux2 Ω n d Γ κ R Q x₀ +
          reflVolumeFlux Ω n d Γ κ R S x₀ ∧
      0 < reflBoundaryMeanIntensity2 Ω n d Γ κ R Q x₀ := by
  intro e₂ Ω Γ₀ x₀ n d Γ κ R Q S
  have he₂_norm : ‖e₂.1‖ = 1 := mem_sphere_zero_iff_norm.mp e₂.2
  have he₂_inner : ⟪e₂.1, e₂.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
  have hΩ : Convex ℝ Ω := by
    refine (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).inter fun a ha b hb u v hu hv huv ↦ ?_
    change ⟪u • a + v • b, e₂.1⟫_ℝ < 0
    have ha' : ⟪a, e₂.1⟫_ℝ < 0 := ha
    have hb' : ⟪b, e₂.1⟫_ℝ < 0 := hb
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by linarith
      subst hv1; linarith
    · nlinarith
  have hΩo : IsOpen Ω :=
    isOpen_ball.inter (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
  have hΩb : Bornology.IsBounded Ω := isBounded_ball.subset inter_subset_left
  have hx₀ : x₀ ∈ Ω := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      dsimp only [x₀]
      rw [norm_smul, Real.norm_of_nonpos (by norm_num), he₂_norm]
      norm_num
    · change ⟪x₀, e₂.1⟫_ℝ < 0
      dsimp only [x₀]
      rw [inner_smul_left, RCLike.conj_to_real, he₂_inner]
      norm_num
  have hΓ_sub : ∀ m : Fin 1, Γ m ⊆ frontier Ω ∩ {z | ⟪z, (n m).1⟫_ℝ = d m} := by
    intro _ z hz
    refine ⟨⟨?_, ?_⟩, hz.2⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min ((1 - ‖z‖) / 2) (ε / 2)
      have hδ_pos : 0 < δ :=
        lt_min (half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz.1))) (half_pos hε)
      refine ⟨z - δ • e₂.1, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff]
        calc ‖z - δ • e₂.1‖ ≤ ‖z‖ + ‖δ • e₂.1‖ := norm_sub_le _ _
          _ = ‖z‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, he₂_norm, mul_one]
          _ ≤ ‖z‖ + (1 - ‖z‖) / 2 := add_le_add_right (min_le_left _ _) _
          _ < 1 := by linarith [mem_ball_zero_iff.mp hz.1]
      · change ⟪z - δ • e₂.1, e₂.1⟫_ℝ < 0
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hz.2, he₂_inner]
        linarith
      · rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hδ_pos.le, he₂_norm,
          mul_one]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
    · rw [hΩo.interior_eq]
      intro hzΩ
      have hlt : ⟪z, e₂.1⟫_ℝ < 0 := hzΩ.2
      have heq : ⟪z, e₂.1⟫_ℝ = 0 := hz.2
      linarith
  have hΓ_meas : ∀ m : Fin 1, MeasurableSet (Γ m) := fun _ ↦
    measurableSet_ball.inter
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hΩ_lt : ∀ m : Fin 1, ∀ z ∈ Ω, ⟪z, (n m).1⟫_ℝ < d m := fun _ _ hz ↦ hz.2
  have hW_eq : unfoldedDomain Ω e₂ 0 = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [unfoldedDomain_def]
    have hcl : closure (Ω ∪ mirrorReflect e₂ 0 '' Ω) =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      refine Subset.antisymm (closure_minimal (union_subset
          (inter_subset_left.trans ball_subset_closedBall) ?_) isClosed_closedBall) ?_
      · rintro _ ⟨z, hz, rfl⟩
        rw [mem_closedBall, dist_zero_right]
        have h0 : mirrorReflect e₂ 0 0 = 0 := by simp [mirrorReflect_def]
        rw [← sub_zero (mirrorReflect e₂ 0 z), ← h0, norm_mirrorReflect_sub, sub_zero]
        exact (mem_ball_zero_iff.mp hz.1).le
      · intro z hz
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ : ℝ := min (1 / 2 : ℝ) (ε / 4)
        have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
        have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
        have hδ_ε : δ ≤ ε / 4 := min_le_right _ _
        let sgn : ℝ := if ⟪z, e₂.1⟫_ℝ ≤ 0 then -(δ / 2) else δ / 2
        let w : EuclideanSpace ℝ (Fin 3) := (1 - δ) • z + sgn • e₂.1
        have hsgn_norm : |sgn| = δ / 2 := by
          dsimp only [sgn]; split_ifs <;> simp [abs_of_pos (half_pos hδ_pos)]
        have hw_ball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
          rw [mem_ball_zero_iff]
          calc ‖w‖ ≤ ‖(1 - δ) • z‖ + ‖sgn • e₂.1‖ := norm_add_le _ _
            _ = (1 - δ) * ‖z‖ + |sgn| := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_smul, Real.norm_eq_abs,
                  he₂_norm, mul_one]
            _ ≤ (1 - δ) * 1 + δ / 2 := by
                rw [hsgn_norm]; nlinarith [mem_closedBall_zero_iff.mp hz]
            _ < 1 := by linarith
        have hw_dist : dist z w < ε := by
          rw [dist_eq_norm]
          have hdiff : z - w = δ • z - sgn • e₂.1 := by dsimp only [w]; module
          calc ‖z - w‖ = ‖δ • z - sgn • e₂.1‖ := by rw [hdiff]
            _ ≤ ‖δ • z‖ + ‖sgn • e₂.1‖ := norm_sub_le _ _
            _ = δ * ‖z‖ + |sgn| := by
                rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, norm_smul, Real.norm_eq_abs,
                  he₂_norm, mul_one]
            _ ≤ δ * 1 + δ / 2 := by rw [hsgn_norm]; nlinarith [mem_closedBall_zero_iff.mp hz]
            _ < ε := by linarith
        refine ⟨w, ?_, hw_dist⟩
        by_cases hz_le : ⟪z, e₂.1⟫_ℝ ≤ 0
        · left
          refine ⟨hw_ball, ?_⟩
          change ⟪w, e₂.1⟫_ℝ < 0
          dsimp only [w, sgn]
          split_ifs
          rw [inner_add_left, inner_smul_left, inner_smul_left,
            RCLike.conj_to_real, RCLike.conj_to_real, he₂_inner]
          nlinarith
        · right
          refine ⟨mirrorReflect e₂ 0 w, ⟨?_, ?_⟩, mirrorReflect_involutive e₂ 0 w⟩
          · rw [mem_ball_zero_iff]
            have h0 : mirrorReflect e₂ 0 0 = 0 := by simp [mirrorReflect_def]
            rw [← sub_zero (mirrorReflect e₂ 0 w), ← h0, norm_mirrorReflect_sub, sub_zero]
            exact mem_ball_zero_iff.mp hw_ball
          · change ⟪mirrorReflect e₂ 0 w, e₂.1⟫_ℝ < 0
            rw [inner_mirrorReflect]
            have hw_pos : 0 < ⟪w, e₂.1⟫_ℝ := by
              dsimp only [w, sgn]
              split_ifs
              rw [inner_add_left, inner_smul_left, inner_smul_left,
                RCLike.conj_to_real, RCLike.conj_to_real, he₂_inner]
              push Not at hz_le; nlinarith
            linarith
    rw [hcl, interior_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
  have hW : ∀ m : Fin 1, Convex ℝ (unfoldedDomain Ω (n m) (d m)) := fun _ ↦ by
    dsimp only [n, d]; rw [hW_eq]; exact convex_ball 0 1
  have h_refl : ∀ m : Fin 1, ∀ ω : UnitSphere 3, backwardEntryPoint Ω x₀ ω ∈ Γ m →
      0 < boundaryExitTime Ω (backwardEntryPoint Ω x₀ ω) (dirReflect (n m) ω) := by
    intro _ ω hω
    dsimp only [n, Γ, Γ₀] at hω ⊢
    set x' := backwardEntryPoint Ω x₀ ω
    set s₁ := backwardExitTime Ω x₀ ω
    have hs₁ : 0 < s₁ := backwardExitTime_pos hΩo hΩb hx₀ ω
    have hx'_inner : ⟪x', e₂.1⟫_ℝ = 0 := hω.2
    have hω_neg : ⟪ω.1, e₂.1⟫_ℝ < 0 := by
      have h1 : ⟪x₀ - s₁ • ω.1, e₂.1⟫_ℝ = 0 := by
        rw [← backwardEntryPoint_def]; exact hx'_inner
      rw [inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, he₂_inner] at h1
      have hs₁_pos : 0 < s₁ := hs₁
      nlinarith
    have hω'_pos : 0 < ⟪(dirReflect e₂ ω).1, e₂.1⟫_ℝ := by
      rw [inner_dirReflect]; linarith
    let δ : ℝ := min ((1 - ‖x'‖) / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hω.1))) zero_lt_one
    have hmemS : δ ∈ {s : ℝ | 0 ≤ s ∧ ∀ t ∈ Ioo (0 : ℝ) s, x' - t • (dirReflect e₂ ω).1 ∈ Ω} := by
      refine ⟨hδ_pos.le, fun t ht ↦ ⟨?_, ?_⟩⟩
      · rw [mem_ball_zero_iff]
        calc ‖x' - t • (dirReflect e₂ ω).1‖
              ≤ ‖x'‖ + ‖t • (dirReflect e₂ ω).1‖ := norm_sub_le _ _
          _ = ‖x'‖ + t := by
              rw [norm_smul, Real.norm_of_nonneg ht.1.le,
                mem_sphere_zero_iff_norm.mp (dirReflect e₂ ω).2, mul_one]
          _ < ‖x'‖ + (1 - ‖x'‖) / 2 :=
              add_lt_add_right (ht.2.trans_le (min_le_left _ _)) _
          _ < 1 := by linarith [mem_ball_zero_iff.mp hω.1]
      · change ⟪x' - t • (dirReflect e₂ ω).1, e₂.1⟫_ℝ < 0
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hx'_inner]
        nlinarith [ht.1]
    rw [boundaryExitTime_def]
    exact hδ_pos.trans_le (le_csSup (boundaryExitTime_bddAbove hΩb x' (dirReflect e₂ ω)) hmemS)
  have hS_direct : IntegrableOn (fun y ↦ Real.exp (-segmentOpticalDepth κ x₀ y) /
      ‖y - x₀‖ ^ (2 : ℕ) * S y (radialDir y x₀)) Ω := by
    have h0 : (fun y ↦ Real.exp (-segmentOpticalDepth κ x₀ y) /
        ‖y - x₀‖ ^ (2 : ℕ) * S y (radialDir y x₀)) = fun _ ↦ 0 := by ext y; simp [S]
    rw [h0]; exact integrableOn_zero
  have hS_refl : ∀ m : Fin 1, IntegrableOn (fun y ↦ (Γ m).indicator (fun x' ↦
      Real.exp (-(segmentOpticalDepth κ x₀ x' + segmentOpticalDepth κ x' y)) /
        (‖x₀ - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
        R x' (radialDir x' x₀) * S y (radialDir y x'))
      (mirrorBouncePoint (n m) (d m) x₀ y)) (unfoldedDomain Ω (n m) (d m)) := by
    intro m
    have h0 : (fun y ↦ (Γ m).indicator (fun x' ↦
        Real.exp (-(segmentOpticalDepth κ x₀ x' + segmentOpticalDepth κ x' y)) /
          (‖x₀ - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
          R x' (radialDir x' x₀) * S y (radialDir y x'))
        (mirrorBouncePoint (n m) (d m) x₀ y)) = fun _ ↦ 0 := by
      ext y; by_cases hmem : mirrorBouncePoint (n m) (d m) x₀ y ∈ Γ m <;> simp [hmem, S]
    rw [h0]; exact integrableOn_zero
  have hS_ray : ∀ m : Fin 1, ∀ ω' : UnitSphere 3,
      IntervalIntegrable (fun s ↦ (s ^ (2 : ℕ)) * Ω.indicator (fun y ↦
        (Γ m).indicator (fun x' ↦
          Real.exp (-(segmentOpticalDepth κ x₀ x' + segmentOpticalDepth κ x' y)) /
            (‖x₀ - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
            R x' (radialDir x' x₀) * S y (radialDir y x'))
          (mirrorBouncePoint (n m) (d m) x₀ y)) (mirrorReflect (n m) (d m) x₀ - s • ω'.1))
        volume 0
          (backwardExitTime (unfoldedDomain Ω (n m) (d m)) (mirrorReflect (n m) (d m) x₀) ω') := by
    intro m ω'
    have h0 : (fun s : ℝ ↦ (s ^ (2 : ℕ)) * Ω.indicator (fun y ↦
        (Γ m).indicator (fun x' ↦
          Real.exp (-(segmentOpticalDepth κ x₀ x' + segmentOpticalDepth κ x' y)) /
            (‖x₀ - x'‖ + ‖x' - y‖) ^ (2 : ℕ) *
            R x' (radialDir x' x₀) * S y (radialDir y x'))
          (mirrorBouncePoint (n m) (d m) x₀ y)) (mirrorReflect (n m) (d m) x₀ - s • ω'.1)) =
        fun _ ↦ 0 := by
      ext s
      by_cases hyΩ : mirrorReflect (n m) (d m) x₀ - s • ω'.1 ∈ Ω
      · rw [Ω.indicator_of_mem hyΩ]
        by_cases hyΓ : mirrorBouncePoint (n m) (d m) x₀
            (mirrorReflect (n m) (d m) x₀ - s • ω'.1) ∈ Γ m <;> simp [hyΓ, S]
      · simp [hyΩ]
    rw [h0]; exact intervalIntegrable_const
  have h_pos_bdy : 0 < reflBoundaryMeanIntensity2 Ω n d Γ κ R Q x₀ := by
    rw [reflBoundaryMeanIntensity2_apply, Finset.univ_unique, Finset.sum_singleton]
    have hR_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ R p.1 p.2 :=
      continuous_const
    have hQ_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2 :=
      continuous_const
    have hunfold := integral_mirror_bdry_eq hΩ hΩo hΩb hx₀ (hΓ_sub 0) (hΓ_meas 0) (hΩ_lt 0)
      (hW 0) (κ := κ) continuous_const hR_cont hQ_cont (ψ := fun _ ↦ (1 : ℝ))
      continuous_const (h_refl 0)
    have h_eq_sph : ∫ y in frontier Ω,
        (Γ 0).indicator (fun x' ↦
          R x' (radialDir x' x₀) * Q y (radialDir y x') *
            (negPart ⟪x' - y, domainOuterNormal Ω y⟫_ℝ /
              (‖x' - y‖ * (‖x₀ - x'‖ + ‖x' - y‖) ^ (2 : ℕ))) *
            Real.exp (-(segmentOpticalDepth κ x₀ x' + segmentOpticalDepth κ x' y)))
          (mirrorBouncePoint (n 0) (d 0) x₀ y) ∂μHE[2] =
        ∫ ω in {ω : UnitSphere 3 | backwardEntryPoint Ω x₀ ω ∈ Γ 0},
          R (backwardEntryPoint Ω x₀ ω) ω *
            Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x₀ ω) (dirReflect (n 0) ω))
              (dirReflect (n 0) ω) *
            Real.exp (-(segmentOpticalDepth κ x₀ (backwardEntryPoint Ω x₀ ω) +
              segmentOpticalDepth κ (backwardEntryPoint Ω x₀ ω)
                (boundaryEntryPoint Ω (backwardEntryPoint Ω x₀ ω) (dirReflect (n 0) ω))))
            ∂sphereMeasure 3 := by
      simpa only [mul_one] using hunfold.symm
    rw [h_eq_sph]
    refine mul_pos (by positivity) ?_
    let D₀ : Set (UnitSphere 3) := {ω : UnitSphere 3 | backwardEntryPoint Ω x₀ ω ∈ Γ 0}
    let f_pos : UnitSphere 3 → ℝ := fun ω ↦
      R (backwardEntryPoint Ω x₀ ω) ω *
        Q (boundaryEntryPoint Ω (backwardEntryPoint Ω x₀ ω) (dirReflect (n 0) ω))
          (dirReflect (n 0) ω) *
        Real.exp (-(segmentOpticalDepth κ x₀ (backwardEntryPoint Ω x₀ ω) +
          segmentOpticalDepth κ (backwardEntryPoint Ω x₀ ω)
            (boundaryEntryPoint Ω (backwardEntryPoint Ω x₀ ω) (dirReflect (n 0) ω))))
    have hf_int : IntegrableOn f_pos D₀ (sphereMeasure 3) := by
      have hbp1 := continuous_backwardEntryPoint hΩ hΩo hΩb hx₀
      have hdir_cont : Continuous (dirReflect (n 0)) := continuous_dirReflect (n 0)
      have hbp1_cl : Measurable fun ω : UnitSphere 3 ↦
          (⟨backwardEntryPoint Ω x₀ ω,
            (backwardEntryPoint_mem_frontier hΩ hΩo hΩb hx₀ ω).1⟩ : closure Ω) :=
        (hbp1.subtype_mk _).measurable
      have hbp2_m : Measurable fun ω : UnitSphere 3 ↦
          boundaryEntryPoint Ω (backwardEntryPoint Ω x₀ ω) (dirReflect (n 0) ω) := by
        have heq : (fun ω : UnitSphere 3 ↦
            boundaryEntryPoint Ω (backwardEntryPoint Ω x₀ ω) (dirReflect (n 0) ω)) =
            fun ω ↦ backwardEntryPoint Ω x₀ ω -
              boundaryExitTime Ω (backwardEntryPoint Ω x₀ ω) (dirReflect (n 0) ω) •
                (dirReflect (n 0) ω).1 := funext fun _ ↦ boundaryEntryPoint_def _ _ _
        rw [heq]
        have ht_m : Measurable fun ω : UnitSphere 3 ↦
            boundaryExitTime Ω (backwardEntryPoint Ω x₀ ω) (dirReflect (n 0) ω) :=
          Measurable.comp (measurable_boundaryExitTime_on_closure hΩ hΩo hΩb)
            (Measurable.prodMk hbp1_cl hdir_cont.measurable)
        exact Measurable.sub hbp1.measurable
          (Measurable.smul (f := fun ω : UnitSphere 3 ↦
              boundaryExitTime Ω (backwardEntryPoint Ω x₀ ω) (dirReflect (n 0) ω))
            (g := fun ω : UnitSphere 3 ↦ (dirReflect (n 0) ω).1)
            ht_m (Measurable.comp measurable_subtype_coe hdir_cont.measurable))
      have hseg_m : Measurable
          (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
            segmentOpticalDepth κ p.1 p.2) :=
        (jointly_continuous_segmentOpticalDepth continuous_const).measurable
      have hf_m : Measurable f_pos := by
        dsimp only [f_pos, R, Q]
        exact (Real.continuous_exp.measurable.comp
          (continuous_neg.measurable.comp
            (Measurable.add
              (Measurable.comp
                (g := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
                  segmentOpticalDepth κ p.1 p.2)
                hseg_m (Measurable.prodMk (measurable_const (a := x₀)) hbp1.measurable))
              (Measurable.comp
                (g := fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
                  segmentOpticalDepth κ p.1 p.2)
                hseg_m (Measurable.prodMk hbp1.measurable hbp2_m))))).const_mul ((1 / 2 : ℝ) * 1)
      have hcomp2 : IsCompact (closure Ω ×ˢ closure Ω) :=
        hΩb.isCompact_closure.prod hΩb.isCompact_closure
      have hexp_pair : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          Real.exp (-(segmentOpticalDepth κ x₀ p.1 + segmentOpticalDepth κ p.1 p.2)) :=
        Real.continuous_exp.comp
          (((jointly_continuous_segmentOpticalDepth continuous_const).comp
            (continuous_const.prodMk continuous_fst)).add
            (jointly_continuous_segmentOpticalDepth continuous_const)).neg
      obtain ⟨ME, hME⟩ := hcomp2.exists_bound_of_continuousOn hexp_pair.continuousOn
      let M_b : ℝ := (1 / 2 : ℝ) * (1 * max ME 0)
      have _ : IsFiniteMeasure ((sphereMeasure 3).restrict D₀) := by
        rw [isFiniteMeasure_iff, Measure.restrict_apply_univ]
        exact (measure_mono (subset_univ D₀)).trans_lt (measure_lt_top (sphereMeasure 3) Set.univ)
      refine Integrable.of_bound (Measurable.aestronglyMeasurable hf_m) M_b (ae_of_all _ fun ω ↦ ?_)
      have hx'cl : backwardEntryPoint Ω x₀ ω ∈ closure Ω :=
        (backwardEntryPoint_mem_frontier hΩ hΩo hΩb hx₀ ω).1
      have hycl :
          boundaryEntryPoint Ω (backwardEntryPoint Ω x₀ ω) (dirReflect (n 0) ω) ∈ closure Ω :=
        boundaryEntryPoint_mem_closure_of_mem_closure hΩb hx'cl (dirReflect (n 0) ω)
      dsimp only [f_pos, R, Q, M_b]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num),
        Real.norm_of_nonneg zero_le_one, mul_assoc (1 / 2 : ℝ), one_mul, one_mul]
      exact mul_le_mul_of_nonneg_left
        ((hME (backwardEntryPoint Ω x₀ ω,
          boundaryEntryPoint Ω (backwardEntryPoint Ω x₀ ω) (dirReflect (n 0) ω))
          ⟨hx'cl, hycl⟩).trans (le_max_left ME 0))
        (by norm_num)
    have hf_pos_all : ∀ ω : UnitSphere 3, 0 < f_pos ω := fun ω ↦ by
      dsimp only [f_pos, R, Q]; positivity
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ω ↦ (hf_pos_all ω).le) hf_int]
    have hsupp : Function.support f_pos = Set.univ := by
      ext ω; simp [(hf_pos_all ω).ne']
    rw [hsupp, univ_inter]
    let U : Set (UnitSphere 3) := {ω : UnitSphere 3 | ⟪ω.1, e₂.1⟫_ℝ < -(3 / 4 : ℝ)}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const
    have hU_ne : U.Nonempty := by
      refine ⟨⟨-e₂.1, by simp⟩, ?_⟩
      change ⟪-e₂.1, e₂.1⟫_ℝ < -(3 / 4 : ℝ)
      rw [inner_neg_left, he₂_inner]; norm_num
    have hU_sub : U ⊆ D₀ := by
      intro ω hω
      have hω_lt : ⟪ω.1, e₂.1⟫_ℝ < -(3 / 4 : ℝ) := hω
      let t₀ : ℝ := (1 / 2 : ℝ) / (-⟪ω.1, e₂.1⟫_ℝ)
      have ht₀_pos : 0 < t₀ := div_pos (by norm_num) (by linarith)
      have ht₀_lt : t₀ < 2 / 3 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      let p : EuclideanSpace ℝ (Fin 3) := x₀ - t₀ • ω.1
      have hp_inner : ⟪p, e₂.1⟫_ℝ = 0 := by
        dsimp only [p, x₀, t₀]
        rw [inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, he₂_inner]
        have hne : -⟪ω.1, e₂.1⟫_ℝ ≠ 0 := by linarith
        have hne2 : ⟪ω.1, e₂.1⟫_ℝ ≠ 0 := by linarith
        field_simp [hne, hne2]
        ring
      have hp_norm_sq : ‖p‖ ^ 2 = t₀ ^ 2 - 1 / 4 := by
        rw [← real_inner_self_eq_norm_sq]
        have hx₀_sq : ⟪x₀, x₀⟫_ℝ = 1 / 4 := by
          dsimp only [x₀]
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, he₂_inner]
          ring
        have hx₀ω' : ⟪x₀, ω.1⟫_ℝ = -(1 / 2 : ℝ) * ⟪ω.1, e₂.1⟫_ℝ := by
          dsimp only [x₀]; rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm e₂.1 ω.1]
        have hωx₀ : ⟪ω.1, x₀⟫_ℝ = -(1 / 2 : ℝ) * ⟪ω.1, e₂.1⟫_ℝ := by
          rw [real_inner_comm, hx₀ω']
        have hω_sq : ⟪ω.1, ω.1⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp ω.2, one_pow]
        have ht₀_mul : t₀ * ⟪ω.1, e₂.1⟫_ℝ = -(1 / 2 : ℝ) := by
          dsimp only [t₀]
          have hne : -⟪ω.1, e₂.1⟫_ℝ ≠ 0 := by linarith
          calc (1 / 2 : ℝ) / -⟪ω.1, e₂.1⟫_ℝ * ⟪ω.1, e₂.1⟫_ℝ
              = -((1 / 2 : ℝ) / -⟪ω.1, e₂.1⟫_ℝ * -⟪ω.1, e₂.1⟫_ℝ) := by ring
            _ = -(1 / 2 : ℝ) := by rw [div_mul_cancel₀ _ hne]
        dsimp only [p]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hx₀_sq, hx₀ω', hωx₀, hω_sq]
        nlinarith [ht₀_mul]
      have hp_ball : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        rw [mem_ball_zero_iff]
        have hsq_lt : ‖p‖ ^ 2 < 1 ^ 2 := by nlinarith [hp_norm_sq, ht₀_pos, ht₀_lt]
        nlinarith [norm_nonneg p]
      have hpΓ : p ∈ Γ 0 := ⟨hp_ball, hp_inner⟩
      have hrad : radialDir p x₀ = ω := by
        refine Subtype.ext ?_
        have hdiff : x₀ - p = t₀ • ω.1 := by dsimp only [p]; rw [sub_sub_cancel]
        have hp_ne : x₀ ≠ p := fun h ↦ by
          rw [h, sub_self, eq_comm, smul_eq_zero] at hdiff
          rcases hdiff with h0 | h0
          · exact ht₀_pos.ne' h0
          · have hn := mem_sphere_zero_iff_norm.mp ω.2; rw [h0, norm_zero] at hn; norm_num at hn
        have hnorm : ‖x₀ - p‖ = t₀ := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg ht₀_pos.le,
            mem_sphere_zero_iff_norm.mp ω.2, mul_one]
        rw [coe_radialDir_of_ne hp_ne, hnorm, hdiff, smul_smul, inv_mul_cancel₀ ht₀_pos.ne',
          one_smul]
      have hbp : backwardEntryPoint Ω x₀ ω = p := by
        rw [← hrad]
        exact backwardEntryPoint_radialDir_eq hΩ hΩo hΩb hx₀ (hΓ_sub 0 hpΓ).1
      change backwardEntryPoint Ω x₀ ω ∈ Γ 0
      rwa [hbp]
    exact (hU_open.measure_pos (sphereMeasure 3) hU_ne).trans_le (measure_mono hU_sub)
  have hR_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ R p.1 p.2 :=
    continuous_const
  have hQ_cont : Continuous fun p : EuclideanSpace ℝ (Fin 3) × UnitSphere 3 ↦ Q p.1 p.2 :=
    continuous_const
  exact ⟨hW_eq,
    reflMeanIntensity3D_eq hΩ hΩo hΩb hΓ_sub hΓ_meas hΩ_lt hW hx₀ continuous_const
      hR_cont hQ_cont hS_direct h_refl hS_refl hS_ray,
    reflFluxVector3D_eq hΩ hΩo hΩb hΓ_sub hΓ_meas hΩ_lt hW hx₀ continuous_const
      hR_cont hQ_cont hS_direct h_refl hS_refl hS_ray,
    h_pos_bdy⟩

end Papers.arxiv_2306_05833
