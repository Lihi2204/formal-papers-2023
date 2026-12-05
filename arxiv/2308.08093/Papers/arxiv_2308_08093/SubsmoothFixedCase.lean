module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Emilio Vilches,
   "Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes",
   arXiv:2308.08093, https://arxiv.org/abs/2308.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08093.SweepingLimitHelpers
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Subsmooth Case, Fixed-Set Case, and Non-Vacuity Witnesses (Theorems 3 and 4)

This module proves the convergence theorems of Sections 5 and 6 of Juan Guillermo Garrido and
Emilio Vilches, *"Catching-up Algorithm with Approximate Projections for Moreau's Sweeping
Processes"* (`arXiv:2308.08093`), together with a concrete two-dimensional Hilbert-space
non-vacuity witness, using only standard Lean axioms:

- `thm3_subsmooth`: Theorem 3 (Section 5), uniform convergence along a subsequence of the
  catching-up iterates to a Lipschitz solution of the perturbed sweeping process for an
  equi-uniformly subsmooth family of ball-compact moving sets.
- `thm4_fixed_set`: Theorem 4 (`\label{Main-fixed}`, Section 6), uniform convergence along a
  subsequence to a Lipschitz solution of the perturbed sweeping process for an arbitrary
  ball-compact fixed set `C` (without regularity assumptions on `C`), together with the
  a.e. velocity bound `‖ẋ(t)‖ ≤ 2 (h(x(t)) + √γ)`.
- `nonvacuity_witness_theorems_1_to_4`: joint satisfaction of all hypotheses of Theorems 1–4 on
  `EuclideanSpace ℝ (Fin 2)` with a non-trivial moving/fixed closed unit ball, time- and
  state-dependent perturbation, admissible tolerance sequence, and catching-up nodes.
-/

namespace Papers.arxiv_2308_08093

open scoped ENNReal InnerProductSpace Pointwise
open Filter Metric Set Topology MeasureTheory PaperLib

public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Shared relative-compactness, subsequence-extraction, and Mazur–Lemma 3 helpers -/

omit [InnerProductSpace ℝ H] in
/-- Relative sequential compactness of a bounded sequence whose distance to a nonempty
ball-compact set converges to `0`. -/
private lemma relCompact_of_isBallCompact {S : Set H}
    (hS_bc : IsBallCompact S) (hS_ne : S.Nonempty)
    {u : ℕ → H} {K : ℝ} (hu_bd : ∀ n, ‖u n‖ ≤ K)
    (hu_dist : Tendsto (fun n ↦ Metric.infDist (u n) S) atTop (𝓝 0)) :
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ y : H, Tendsto (fun k ↦ u (φ (ψ k))) atTop (𝓝 y) := by
  intro φ hφ_mono
  have hproj : ∀ k : ℕ, ∃ z ∈ S, ‖u (φ k) - z‖ = Metric.infDist (u (φ k)) S :=
    fun k ↦ hS_bc.exists_mem_metricProjSet hS_ne (u (φ k))
  let y : ℕ → H := fun k ↦ (hproj k).choose
  have hy_mem : ∀ k, y k ∈ S := fun k ↦ (hproj k).choose_spec.1
  have hy_dist : ∀ k, ‖u (φ k) - y k‖ = Metric.infDist (u (φ k)) S :=
    fun k ↦ (hproj k).choose_spec.2
  have hd_lim : Tendsto (fun k ↦ Metric.infDist (u (φ k)) S) atTop (𝓝 0) :=
    hu_dist.comp hφ_mono.tendsto_atTop
  obtain ⟨D, hD⟩ := (Metric.isBounded_range_of_tendsto _ hd_lim).subset_closedBall (0 : ℝ)
  let R : ℝ := max (D + K) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hy_ball : ∀ k, y k ∈ S ∩ Metric.closedBall (0 : H) R := by
    intro k
    refine ⟨hy_mem k, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd_le : Metric.infDist (u (φ k)) S ≤ D := by
      have hm := hD ⟨k, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      exact (le_abs_self _).trans hm
    have hnorm : ‖y k‖ ≤ D + K := by
      calc ‖y k‖ = ‖u (φ k) - (u (φ k) - y k)‖ := by abel_nf
        _ ≤ ‖u (φ k)‖ + ‖u (φ k) - y k‖ := norm_sub_le _ _
        _ = ‖u (φ k)‖ + Metric.infDist (u (φ k)) S := by rw [hy_dist k]
        _ ≤ K + D := add_le_add (hu_bd (φ k)) hd_le
        _ = D + K := add_comm K D
    exact hnorm.trans (le_max_left _ _)
  obtain ⟨y₀, _, ψ, hψ_mono, hy_lim⟩ :=
    (isBallCompact_iff.mp hS_bc R hR_pos).tendsto_subseq hy_ball
  refine ⟨ψ, hψ_mono, y₀, ?_⟩
  have hsub : Tendsto (fun k ↦ u (φ (ψ k)) - y₀) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun k ↦ Metric.infDist (u (φ (ψ k))) S + ‖y (ψ k) - y₀‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ Metric.infDist (u (φ (ψ k))) S) atTop (𝓝 0) :=
        hd_lim.comp hψ_mono.tendsto_atTop
      have h2 : Tendsto (fun k ↦ ‖y (ψ k) - y₀‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (sub_self y₀ ▸ hy_lim.sub tendsto_const_nhds)
      simpa using h1.add h2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hupper
    have heq : u (φ (ψ k)) - y₀ = (u (φ (ψ k)) - y (ψ k)) + (y (ψ k) - y₀) := by abel
    rw [heq]
    calc ‖(u (φ (ψ k)) - y (ψ k)) + (y (ψ k) - y₀)‖
        ≤ ‖u (φ (ψ k)) - y (ψ k)‖ + ‖y (ψ k) - y₀‖ := norm_add_le _ _
      _ = Metric.infDist (u (φ (ψ k))) S + ‖y (ψ k) - y₀‖ := by rw [hy_dist (ψ k)]
  simpa using hsub.add_const y₀

/-- Nonemptiness, closedness, convexity, and norm bound for `(-r) • ∂ d_S(z)` when `0 < r`. -/
private lemma clarkeGradSubdiff_neg_smul_props [CompleteSpace H] (S : Set H) (z : H)
    {r : ℝ} (hr : 0 < r) :
    ((-r) • VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y S) z).Nonempty ∧
    IsClosed ((-r) • VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y S) z) ∧
    Convex ℝ ((-r) • VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y S) z) ∧
    ∀ a ∈ (-r) • VariationalAnalysis.clarkeGradSubdiff (fun y ↦ Metric.infDist y S) z,
      ‖a‖ ≤ r := by
  have hlip := isLocallyLipschitzWithAt_infDist S z
  have hne_c := hlip.nonempty_clarkeGradSubdiff
  have hcl_c := VariationalAnalysis.isClosed_clarkeGradSubdiff (fun y ↦ Metric.infDist y S) z
  have hcv_c := VariationalAnalysis.convex_clarkeGradSubdiff (fun y ↦ Metric.infDist y S) z
  have hne0 : (-r : ℝ) ≠ 0 := by linarith
  refine ⟨hne_c.smul_set, ?_, hcv_c.smul (-r), fun a ha ↦ ?_⟩
  · exact (Homeomorph.smulOfNeZero (-r) hne0).isClosed_image.mpr hcl_c
  · rcases Set.mem_smul_set.mp ha with ⟨g, hg, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr]
    have hg1 := hlip.norm_le_of_mem_clarkeGradSubdiff hg
    nlinarith

/-- Shared Arzelà–Ascoli and Mazur subsequence extraction for ball-compact Hausdorff-Lipschitz
moving sets. -/
private lemma extract_catchingUp_limit [CompleteSpace H] {T L_C L_h γ c K₂ K₅ K₆ : ℝ}
    {C : ℝ → Set H} {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H}
    {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C)
    (hC_bc : ∀ t ∈ Set.Icc (0 : ℝ) T, IsBallCompact (C t))
    (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f) (hε : IsAdmissibleTolerance T ε)
    (hx₀ : x₀ ∈ C 0) (hnodes : IsCatchingUpNodes T C f ε x₀ nodes)
    (hc : 0 ≤ c) (hK₆ : 0 < K₆)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c)
    (hx_bd : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖catchingUpCurve T f nodes n t‖ ≤ K₂)
    (hinf_C : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Metric.infDist (catchingUpCurve T f nodes n t) (C t) ≤
        (K₅ + 2 * L_C) * stepSize T n + 2 * Real.sqrt (ε n))
    (hx_ac : ∀ n : ℕ, ODE.IsAbsolutelyContinuousOn (catchingUpCurve T f nodes n) 0 T)
    (hx_deriv_bd : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      ‖deriv (catchingUpCurve T f nodes n) t‖ ≤ K₆) :
    ∃ (x : ℝ → H) (φ : ℕ → ℕ) (J : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      StrictMono φ ∧
      TendstoUniformlyOn (fun k ↦ catchingUpCurve T f nodes (φ k)) x atTop (Set.Icc (0 : ℝ) T) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ‖x t - x s‖ ≤ K * |t - s|) ∧
      ODE.IsAbsolutelyContinuousOn x 0 T ∧
      x 0 = x₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ C t) ∧
      (∀ m, (J m).Nonempty ∧ (∀ k ∈ J m, m ≤ k ∧ 0 ≤ w m k) ∧ ∑ k ∈ J m, w m k = 1) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
        Tendsto (fun m ↦ ∑ k ∈ J m, w m k • deriv (catchingUpCurve T f nodes (φ k)) t)
          atTop (𝓝 (deriv x t)) := by
  obtain ⟨hLC_nn, hC_necl, _⟩ := isHausdorffLipschitz_iff.mp hC
  obtain ⟨hLh_nn, hh_nn, _, _⟩ := hypH2_iff.mp hH2
  obtain ⟨hγ_pos, _, _⟩ := hypH3_iff.mp hH3
  have hε_nn : ∀ n : ℕ, 0 ≤ ε n := fun n ↦ (isAdmissibleTolerance_iff.mp hε).1 n |>.le
  have hμ_lim : Tendsto (fun n : ℕ ↦ stepSize T n) atTop (𝓝 0) := tendsto_stepSize_zero T
  obtain ⟨_, hsqrt_lim⟩ := tendsto_sqrt_eps_and_ratio hT hε
  let K_lip : ℝ := thm1K6 T L_C L_h γ c (h x₀)
  have hK_lip_nn : 0 ≤ K_lip :=
    (thm1K6_pos hT hLC_nn hLh_nn hγ_pos hc (hh_nn x₀)).le
  have hlip_all : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes n s‖ ≤ K_lip * |t - s| := by
    intro n t ht s hs
    have hL := catchingUpCurve_lipschitzOnWith hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n
    have hdist := hL.dist_le_mul t ht s hs
    rw [dist_eq_norm, Real.dist_eq] at hdist
    exact hdist
  have hrel : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ψ₀ : ℕ → ℕ, StrictMono ψ₀ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ y : H,
        Tendsto (fun k ↦ catchingUpCurve T f nodes (ψ₀ (ψ k)) t) atTop (𝓝 y) := by
    intro t ht
    have hdist_lim : Tendsto (fun n ↦ Metric.infDist (catchingUpCurve T f nodes n t) (C t))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ hinf_C n t ht) ?_
      simpa using (hμ_lim.const_mul (K₅ + 2 * L_C)).add (hsqrt_lim.const_mul 2)
    exact relCompact_of_isBallCompact (hC_bc t ht) (hC_necl t ht).1
      (fun n ↦ hx_bd n t ht) hdist_lim
  obtain ⟨x, φ₁, hφ₁_mono, hx_lip, hx_unif₁⟩ :=
    exists_subseq_uniform_tendsto_of_lipschitz_relCompact hT hK_lip_nn hlip_all hrel
  obtain ⟨hx_ac_lim, φ₂, hφ₂_mono, J, w, hJw, hmazur⟩ :=
    exists_mazur_ae_tendsto_of_ae_norm_le hT hK₆.le
      (fun k ↦ hx_ac (φ₁ k)) (fun k ↦ hx_deriv_bd (φ₁ k)) (fun t ht ↦ hx_unif₁.tendsto_at ht)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hx_unif :
      TendstoUniformlyOn (fun k ↦ catchingUpCurve T f nodes (φ k)) x atTop (Set.Icc (0 : ℝ) T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hx_unif₁ ⊢
    intro η hη
    exact hφ₂_mono.tendsto_atTop.eventually (hx_unif₁ η hη)
  have hx_pt : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Tendsto (fun k ↦ catchingUpCurve T f nodes (φ k) t) atTop (𝓝 (x t)) :=
    fun t ht ↦ hx_unif.tendsto_at ht
  have hx0 : x 0 = x₀ := by
    have hconst : ∀ k, catchingUpCurve T f nodes (φ k) 0 = x₀ := fun k ↦ by
      rw [← gridPoint_zero T (φ k), catchingUpCurve_gridPoint hT f nodes (φ k) 0 (Nat.zero_le _),
        (isCatchingUpNodes_iff.mp hnodes (φ k)).1]
    have hlim := hx_pt 0 ⟨le_rfl, hT.le⟩
    simp_rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hx_mem : ∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ C t := by
    intro t ht
    have hdist_lim : Tendsto (fun k ↦ Metric.infDist (catchingUpCurve T f nodes (φ k) t) (C t))
        atTop (𝓝 (Metric.infDist (x t) (C t))) :=
      (Metric.continuous_infDist_pt (C t)).continuousAt.tendsto.comp (hx_pt t ht)
    have hupper : Tendsto
        (fun k ↦ (K₅ + 2 * L_C) * stepSize T (φ k) + 2 * Real.sqrt (ε (φ k))) atTop (𝓝 0) := by
      have h1 := (hμ_lim.comp hφ_mono.tendsto_atTop).const_mul (K₅ + 2 * L_C)
      have h2 := (hsqrt_lim.comp hφ_mono.tendsto_atTop).const_mul 2
      simpa using h1.add h2
    have hle0 : Metric.infDist (x t) (C t) ≤ 0 :=
      le_of_tendsto_of_tendsto' hdist_lim hupper (fun k ↦ hinf_C (φ k) t ht)
    have heq0 : Metric.infDist (x t) (C t) = 0 := le_antisymm hle0 Metric.infDist_nonneg
    exact ((hC_necl t ht).2.mem_iff_infDist_zero (hC_necl t ht).1).mpr heq0
  exact ⟨x, φ, J, w, hφ_mono, hx_unif, ⟨K_lip, hK_lip_nn, hx_lip⟩, hx_ac_lim, hx0, hx_mem, hJw,
    hmazur⟩

/-- Pointwise limit membership `d ∈ A + B` from Mazur convex-combination convergence and
support-function upper semicontinuity of the two summands (wrapping Lemma 3). -/
private lemma mem_add_of_mazur_supportFun [CompleteSpace H]
    {A_seq B_seq : ℕ → Set H} {A B : Set H} {M_A M_B : ℝ}
    (hA_seq : ∀ k, (A_seq k).Nonempty ∧ IsClosed (A_seq k) ∧ Convex ℝ (A_seq k) ∧
      ∀ a ∈ A_seq k, ‖a‖ ≤ M_A)
    (hA : A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ ∀ a ∈ A, ‖a‖ ≤ M_A)
    (hB_seq : ∀ k, (B_seq k).Nonempty ∧ IsClosed (B_seq k) ∧ Convex ℝ (B_seq k) ∧
      ∀ b ∈ B_seq k, ‖b‖ ≤ M_B)
    (hB : B.Nonempty ∧ IsClosed B ∧ Convex ℝ B)
    {εseq : ℕ → ℝ} (hε_nn : ∀ k, 0 ≤ εseq k) (hε_lim : Tendsto εseq atTop (𝓝 0))
    {dseq : ℕ → H} {d : H} {J : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}
    (hJw : ∀ m, (J m).Nonempty ∧ (∀ k ∈ J m, m ≤ k ∧ 0 ≤ w m k) ∧ ∑ k ∈ J m, w m k = 1)
    (hmazur : Tendsto (fun m ↦ ∑ k ∈ J m, w m k • dseq k) atTop (𝓝 d))
    (hd_mem : ∀ k, dseq k ∈ A_seq k + B_seq k + Metric.closedBall 0 (εseq k))
    (hlimA : ∀ ξ : H, Filter.limsup (fun k ↦ supportFun ξ (A_seq k)) atTop ≤ supportFun ξ A)
    (hlimB : ∀ ξ : H, Filter.limsup (fun k ↦ supportFun ξ (B_seq k)) atTop ≤ supportFun ξ B) :
    d ∈ A + B := by
  let xseq : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hxseq_inj : Function.Injective xseq := by
    intro i j hij
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have heq : (i : ℝ) + 1 = (j : ℝ) + 1 := by
      dsimp only [xseq] at hij
      field_simp [hi.ne', hj.ne'] at hij
      linarith
    exact Nat.cast_injective (add_right_cancel heq)
  have hxseq_ne0 : ∀ k, xseq k ≠ 0 := fun k ↦ by dsimp only [xseq]; positivity
  classical
  let G : ℝ → Set H := fun s ↦
    if hs : ∃ k : ℕ, xseq k = s then A_seq hs.choose + B_seq hs.choose else A + B
  have hG_at : ∀ k, G (xseq k) = A_seq k + B_seq k := by
    intro k
    have hex : ∃ j : ℕ, xseq j = xseq k := ⟨k, rfl⟩
    simp only [G, hex, ↓reduceDIte]
    rw [hxseq_inj hex.choose_spec]
  have hG_zero : G 0 = A + B := by
    have hnot : ¬ ∃ k : ℕ, xseq k = 0 := fun ⟨k, hk⟩ ↦ hxseq_ne0 k hk
    simp only [G, hnot, ↓reduceDIte]
  have hG_valid : ∀ s : ℝ, (G s).Nonempty ∧ IsClosed (G s) ∧ Convex ℝ (G s) := by
    intro s
    dsimp only [G]
    split_ifs with hs
    · obtain ⟨hAne, hAcl, hAcv, hAbd⟩ := hA_seq hs.choose
      obtain ⟨hBne, hBcl, hBcv, _⟩ := hB_seq hs.choose
      exact ⟨hAne.add hBne, isClosed_add_of_bounded_convex hAcl hAcv hAbd hBcl hBcv, hAcv.add hBcv⟩
    · obtain ⟨hAne, hAcl, hAcv, hAbd⟩ := hA
      obtain ⟨hBne, hBcl, hBcv⟩ := hB
      exact ⟨hAne.add hBne, isClosed_add_of_bounded_convex hAcl hAcv hAbd hBcl hBcv, hAcv.add hBcv⟩
  have hconv_hull : ∀ m : ℕ,
      (∑ k ∈ J m, w m k • dseq k) ∈
        convexHull ℝ (⋃ k ≥ m, (G (xseq k) + Metric.closedBall 0 (εseq k))) := by
    intro m
    obtain ⟨_, hw_mem, hw_sum⟩ := hJw m
    refine (convex_convexHull ℝ _).sum_mem (fun k hk ↦ (hw_mem k hk).2) hw_sum fun k hk ↦ ?_
    exact subset_convexHull ℝ _ (Set.mem_iUnion₂.mpr ⟨k, (hw_mem k hk).1, by
      rw [hG_at k]; exact hd_mem k⟩)
  have hsup : ∀ ξ : H, Filter.limsup (fun k ↦ supportFun ξ (G (xseq k))) atTop ≤
      supportFun ξ (G 0) := by
    intro ξ
    simp_rw [hG_at]
    rw [hG_zero]
    have hA_bd_sup : ∀ k, supportFun ξ (A_seq k) ≤ ((‖ξ‖ * M_A : ℝ) : EReal) := fun k ↦
      supportFun_le_iff.mpr fun z hz ↦ EReal.coe_le_coe_iff.mpr
        ((real_inner_le_norm ξ z).trans
          (mul_le_mul_of_nonneg_left ((hA_seq k).2.2.2 z hz) (norm_nonneg ξ)))
    have hB_bd_sup : ∀ k, supportFun ξ (B_seq k) ≤ ((‖ξ‖ * M_B : ℝ) : EReal) := fun k ↦
      supportFun_le_iff.mpr fun z hz ↦ EReal.coe_le_coe_iff.mpr
        ((real_inner_le_norm ξ z).trans
          (mul_le_mul_of_nonneg_left ((hB_seq k).2.2.2 z hz) (norm_nonneg ξ)))
    have hsub_add : Filter.limsup (fun k ↦ supportFun ξ (A_seq k + B_seq k)) atTop ≤
        Filter.limsup (fun k ↦ supportFun ξ (A_seq k)) atTop +
          Filter.limsup (fun k ↦ supportFun ξ (B_seq k)) atTop :=
      (Filter.limsup_le_limsup (Eventually.of_forall fun k ↦ supportFun_add_le ξ _ _)
        (by isBoundedDefault) (by isBoundedDefault)).trans
        (ereal_limsup_add_le hA_bd_sup hB_bd_sup)
    calc Filter.limsup (fun k ↦ supportFun ξ (A_seq k + B_seq k)) atTop
        ≤ Filter.limsup (fun k ↦ supportFun ξ (A_seq k)) atTop +
            Filter.limsup (fun k ↦ supportFun ξ (B_seq k)) atTop := hsub_add
      _ ≤ supportFun ξ A + supportFun ξ B := add_le_add (hlimA ξ) (hlimB ξ)
      _ = supportFun ξ (A + B) := (supportFun_add hA.1 hB.1).symm
  have hmem := lemma3_convergence hG_valid hε_nn tendsto_one_div_add_atTop_nhds_zero_nat
    (tendsto_toWeakSpace_of_tendsto hmazur) hε_lim hconv_hull hsup
  rwa [hG_zero] at hmem

/-- Convergence of the delayed curves `x_{φ k}(θ_{φ k}(t))`, `x_{φ k}(δ_{φ k}(t))`, and
`v_{φ k}(t)` to `x(t)` along a convergent subsequence. -/
private lemma tendsto_step_and_v_curves {T K₃ K₄ : ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ}
    {nodes : ℕ → ℕ → H} {vseq : ℕ → ℝ → H} {x : ℝ → H} {φ : ℕ → ℕ} {t : ℝ}
    (hT : 0 < T) (hε : IsAdmissibleTolerance T ε) (hφ_mono : StrictMono φ)
    (hx_pt : Tendsto (fun k ↦ catchingUpCurve T f nodes (φ k) t) atTop (𝓝 (x t)))
    (hx_v : ∀ n : ℕ, ‖catchingUpCurve T f nodes n t -
        catchingUpCurve T f nodes n (thetaStep T n t)‖ ≤
      K₄ * stepSize T n + 2 * Real.sqrt (ε n))
    (hx_delta : ∀ n : ℕ, ‖catchingUpCurve T f nodes n t -
        catchingUpCurve T f nodes n (deltaStep T n t)‖ ≤
      (K₃ + K₄) * stepSize T n + 3 * Real.sqrt (ε n))
    (hv_close : ∀ n : ℕ,
      ‖vseq n t - catchingUpCurve T f nodes n (thetaStep T n t)‖ < 2 * Real.sqrt (ε n)) :
    Tendsto (fun k ↦ catchingUpCurve T f nodes (φ k) (thetaStep T (φ k) t)) atTop (𝓝 (x t)) ∧
    Tendsto (fun k ↦ catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)) atTop (𝓝 (x t)) ∧
    Tendsto (fun k ↦ vseq (φ k) t) atTop (𝓝 (x t)) := by
  have hμ_lim : Tendsto (fun k ↦ stepSize T (φ k)) atTop (𝓝 0) :=
    (tendsto_stepSize_zero T).comp hφ_mono.tendsto_atTop
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (ε (φ k))) atTop (𝓝 0) :=
    (tendsto_sqrt_eps_and_ratio hT hε).2.comp hφ_mono.tendsto_atTop
  have hθ_lim : Tendsto (fun k ↦ catchingUpCurve T f nodes (φ k) (thetaStep T (φ k) t))
      atTop (𝓝 (x t)) := by
    have hdiff : Tendsto (fun k ↦ catchingUpCurve T f nodes (φ k) (thetaStep T (φ k) t) -
        catchingUpCurve T f nodes (φ k) t) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (hμ_lim.const_mul K₄).add (hsqrt_lim.const_mul 2))
      rw [norm_sub_rev]
      exact hx_v (φ k)
    simpa using hdiff.add hx_pt
  have hδ_lim : Tendsto (fun k ↦ catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t))
      atTop (𝓝 (x t)) := by
    have hdiff : Tendsto (fun k ↦ catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t) -
        catchingUpCurve T f nodes (φ k) t) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (hμ_lim.const_mul (K₃ + K₄)).add (hsqrt_lim.const_mul 3))
      rw [norm_sub_rev]
      exact hx_delta (φ k)
    simpa using hdiff.add hx_pt
  have hv_lim : Tendsto (fun k ↦ vseq (φ k) t) atTop (𝓝 (x t)) := by
    have hdiff : Tendsto (fun k ↦ vseq (φ k) t -
        catchingUpCurve T f nodes (φ k) (thetaStep T (φ k) t)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hv_close (φ k)).le)
        (by simpa using hsqrt_lim.const_mul 2)
    simpa using hdiff.add hθ_lim
  exact ⟨hθ_lim, hδ_lim, hv_lim⟩

/-! ### Section 5: Subsmooth case (Theorem 3) -/

/-- Theorem 3 (Section 5): if `(C(t))_{t ∈ [0, T]}` is Hausdorff-Lipschitz, equi-uniformly
subsmooth, and ball-compact, then under `(ℋ_1^F)`–`(ℋ_3^F)` and an admissible tolerance sequence,
the catching-up curves `(x_n)` converge uniformly along a subsequence to a Lipschitz solution `x`
of the perturbed Moreau sweeping process. -/
theorem thm3_subsmooth [CompleteSpace H] {T L_C L_h γ : ℝ} {C : ℝ → Set H}
    {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H}
    {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C)
    (hC_sub : IsEquiUniformlySubsmooth (fun t : Set.Icc (0 : ℝ) T ↦ C t.1))
    (hC_bc : ∀ t ∈ Set.Icc (0 : ℝ) T, IsBallCompact (C t))
    (hF : IsValidPerturbation T F) (hH1 : HypH1 T F)
    (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f)
    (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) :
    ∃ (x : ℝ → H) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformlyOn (fun k ↦ catchingUpCurve T f nodes (φ k)) x atTop (Set.Icc (0 : ℝ) T) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ‖x t - x s‖ ≤ K * |t - s|) ∧
      IsPerturbedSweepingSol T C F x₀ x := by
  obtain ⟨c, K₁, K₂, K₃, K₄, K₅, K₆, hc, hK₁, _, _, _, _, hK₆, hεc, _, hnode_h, hx_ii, hx_bd,
    _, hx_v, hx_delta, _, hinf_C, hx_ac, hx_deriv_bd⟩ :=
    thm1_constants hT hC hH2 hH3 hε hx₀ hnodes
  obtain ⟨vseq, hv_mem, hv_close, hv_ae⟩ :=
    exists_thm1_d_curve hT hC hH2 hH3 hε hx₀ hnodes
  obtain ⟨x, φ, J, w, hφ_mono, hx_unif, hx_lip, hx_ac_lim, hx0, hx_mem, hJw, hmazur⟩ :=
    extract_catchingUp_limit hT hC hC_bc hH2 hH3 hε hx₀ hnodes hc hK₆ hεc hx_bd hinf_C hx_ac
      hx_deriv_bd
  obtain ⟨hLC_nn, hC_necl, _⟩ := isHausdorffLipschitz_iff.mp hC
  obtain ⟨hLh_nn, hh_nn, hh_lip, hH2_ae⟩ := hypH2_iff.mp hH2
  obtain ⟨hγ_pos, hf_approx, _⟩ := hypH3_iff.mp hH3
  have hμ_lim : Tendsto (fun n : ℕ ↦ stepSize T n) atTop (𝓝 0) := tendsto_stepSize_zero T
  obtain ⟨hratio_lim, _⟩ := tendsto_sqrt_eps_and_ratio hT hε
  let M : ℝ := 4 * c + L_C + h x₀ + L_h * K₁ + Real.sqrt γ
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ h x₀ := hh_nn x₀
    have h2 : 0 ≤ L_h * K₁ := mul_nonneg hLh_nn hK₁.le
    have h3 : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
    dsimp only [M]; linarith
  have hlam_le : ∀ n t, 0 ≤ thm1Lambda T L_C γ h f ε nodes n t / stepSize T n ∧
      thm1Lambda T L_C γ h f ε nodes n t / stepSize T n ≤ M := by
    intro n t
    have hμn : 0 < stepSize T n := stepSize_pos hT n
    rw [thm1Lambda_def, catchingUpCurve_deltaStep hT]
    have hh_le : h (nodes n (stepIndex T n t)) ≤ h x₀ + L_h * K₁ :=
      hnode_h n _ (Nat.le_succ_of_le (stepIndex_le T n t))
    have hh_n_nn : 0 ≤ h (nodes n (stepIndex T n t)) := hh_nn _
    have hrew : (4 * Real.sqrt (ε n) +
        (L_C + h (nodes n (stepIndex T n t)) + Real.sqrt γ) * stepSize T n) / stepSize T n =
        4 * (Real.sqrt (ε n) / stepSize T n) +
          (L_C + h (nodes n (stepIndex T n t)) + Real.sqrt γ) := by
      field_simp [hμn.ne']
    rw [hrew]
    refine ⟨by positivity, ?_⟩
    dsimp only [M]
    linarith [hεc n]
  have hf_ae_all : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      ∀ n : ℕ, ‖f t (catchingUpCurve T f nodes n (deltaStep T n t))‖ ≤ M := by
    rw [ae_all_iff]
    intro n
    have hall : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
        ∀ j ∈ Finset.range (n + 1), ‖f t (nodes n j)‖ ≤ h (nodes n j) + Real.sqrt γ :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ ae_norm_f_le hH2 hH3 (nodes n j)
    filter_upwards [hall] with t ht
    rw [catchingUpCurve_deltaStep hT]
    have hj := stepIndex_lt_succ T n t
    have h1 := ht _ (Finset.mem_range.mpr hj)
    have h2 := hnode_h n _ hj.le
    dsimp only [M]; linarith
  have hv_ae_all := ae_all_iff.mpr hv_ae
  have hx_incl : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      deriv x t ∈ -(VariationalAnalysis.clarkeNormalCone (C t) (x t)) + F t (x t) := by
    filter_upwards [hmazur, hv_ae_all, hf_ae_all, hH2_ae, ae_restrict_mem measurableSet_Icc]
      with t ht_mazur ht_v ht_f ht_H2 ht_Icc
    obtain ⟨hθ_lim, hδ_lim, hv_lim⟩ := tendsto_step_and_v_curves hT hε hφ_mono
      (hx_unif.tendsto_at ht_Icc) (fun n ↦ hx_v n t ht_Icc) (fun n ↦ hx_delta n t ht_Icc)
      (fun n ↦ hv_close n t ht_Icc)
    let A_seq : ℕ → Set H := fun k ↦
      (-M) • VariationalAnalysis.clarkeGradSubdiff
        (fun z ↦ Metric.infDist z (C (thetaStep T (φ k) t))) (vseq (φ k) t)
    let B_seq : ℕ → Set H := fun k ↦
      F t (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)) ∩ Metric.closedBall 0 M
    let A : Set H :=
      (-M) • VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z (C t)) (x t)
    let B : Set H := F t (x t) ∩ Metric.closedBall 0 M
    have hB_seq_props : ∀ k, (B_seq k).Nonempty ∧ IsClosed (B_seq k) ∧ Convex ℝ (B_seq k) ∧
        ∀ b ∈ B_seq k, ‖b‖ ≤ M := by
      intro k
      have hF_k := isValidPerturbation_iff.mp hF t ht_Icc
        (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t))
      refine ⟨⟨f t (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)),
          (mem_approxProjSet_iff.mp (hf_approx t ht_Icc _)).1,
          by simpa [Metric.mem_closedBall, dist_zero_right] using ht_f (φ k)⟩,
        hF_k.2.1.inter Metric.isClosed_closedBall,
        hF_k.2.2.inter (convex_closedBall 0 M),
        fun b hb ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hb.2⟩
    have hx_sub_x0 : ‖x t - x₀‖ ≤ K₁ :=
      le_of_tendsto (hθ_lim.sub tendsto_const_nhds).norm
        (Eventually.of_forall fun k ↦ hx_ii (φ k) t ht_Icc)
    have hB_props : B.Nonempty ∧ IsClosed B ∧ Convex ℝ B := by
      have hF_x := isValidPerturbation_iff.mp hF t ht_Icc (x t)
      have hh_x : h (x t) ≤ h x₀ + L_h * K₁ := by
        have h1 := (le_abs_self (h (x t) - h x₀)).trans (hh_lip (x t) x₀)
        have h2 := mul_le_mul_of_nonneg_left hx_sub_x0 hLh_nn
        linarith
      have hfx_norm : ‖f t (x t)‖ ≤ M := by
        have h1 := norm_sub_le_of_mem_approxProjSet hγ_pos.le (hf_approx t ht_Icc (x t))
        rw [zero_sub, norm_neg] at h1
        have h2 := ht_H2 (x t)
        dsimp only [M]; linarith
      refine ⟨⟨f t (x t), (mem_approxProjSet_iff.mp (hf_approx t ht_Icc (x t))).1,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hfx_norm⟩,
        hF_x.2.1.inter Metric.isClosed_closedBall,
        hF_x.2.2.inter (convex_closedBall 0 M)⟩
    let εseq : ℕ → ℝ := fun k ↦ 3 * Real.sqrt (ε (φ k)) / stepSize T (φ k)
    have hεseq_nn : ∀ k, 0 ≤ εseq k := fun k ↦
      div_nonneg (by positivity) (stepSize_pos hT (φ k)).le
    have hεseq_lim : Tendsto εseq atTop (𝓝 0) := by
      have h1 := (hratio_lim.comp hφ_mono.tendsto_atTop).const_mul 3
      rw [mul_zero] at h1
      exact h1.congr fun k ↦ by dsimp only [εseq, Function.comp_def]; ring
    have hd_mem : ∀ k, deriv (catchingUpCurve T f nodes (φ k)) t ∈
        A_seq k + B_seq k + Metric.closedBall 0 (εseq k) := by
      intro k
      obtain ⟨u, hu, b, hb, hdeq⟩ := ht_v (φ k)
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      have hlam_k := hlam_le (φ k) t
      have hv_k := hv_mem (φ k) t ht_Icc
      let lam : ℝ := thm1Lambda T L_C γ h f ε nodes (φ k) t / stepSize T (φ k)
      have hu_scaled : (lam / M) • u ∈
          VariationalAnalysis.clarkeGradSubdiff
            (fun z ↦ Metric.infDist z (C (thetaStep T (φ k) t))) (vseq (φ k) t) := by
        apply proximalSubdiff_infDist_subset_clarkeGradSubdiff hv_k
        rw [← proximalNormalCone_inter_ball_eq_proximalSubdiff_infDist hv_k] at hu ⊢
        refine ⟨Optimization.smul_mem_proximalNormalCone (div_nonneg hlam_k.1 hM_pos.le) hu.1, ?_⟩
        have hu_norm : ‖u‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hu.2
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg hlam_k.1 hM_pos.le)]
        have hdiv : lam / M ≤ 1 := (div_le_one hM_pos).mpr hlam_k.2
        nlinarith [norm_nonneg u]
      have hmemA : -(lam • u) ∈ A_seq k := by
        refine Set.mem_smul_set.mpr ⟨(lam / M) • u, hu_scaled, ?_⟩
        rw [smul_smul, neg_mul, mul_div_cancel₀ _ hM_pos.ne', neg_smul]
      have hmemB : f t (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)) ∈ B_seq k :=
        ⟨(mem_approxProjSet_iff.mp (hf_approx t ht_Icc _)).1,
          by simpa [Metric.mem_closedBall, dist_zero_right] using ht_f (φ k)⟩
      have hmemErr : (3 * Real.sqrt (ε (φ k)) / stepSize T (φ k)) • b ∈
          Metric.closedBall (0 : H) (εseq k) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (hεseq_nn k)]
        calc εseq k * ‖b‖ ≤ εseq k * 1 := mul_le_mul_of_nonneg_left hb (hεseq_nn k)
          _ = εseq k := mul_one _
      rw [hdeq]
      exact Set.add_mem_add (Set.add_mem_add hmemA hmemB) hmemErr
    have hsub_fam : IsEquiUniformlySubsmooth
        (Option.elim' (C t) (fun k ↦ C (thetaStep T (φ k) t))) := by
      obtain ⟨hsub_cl, hsub_mod⟩ := isEquiUniformlySubsmooth_iff.mp hC_sub
      rw [isEquiUniformlySubsmooth_iff]
      refine ⟨fun o ↦ ?_, fun η hη ↦ ?_⟩
      · cases o with
        | none => exact hsub_cl ⟨t, ht_Icc⟩
        | some k => exact hsub_cl ⟨thetaStep T (φ k) t, thetaStep_mem_Icc hT (φ k) t⟩
      · obtain ⟨δ, hδ, hmod⟩ := hsub_mod η hη
        refine ⟨δ, hδ, fun o ↦ ?_⟩
        cases o with
        | none => exact hmod ⟨t, ht_Icc⟩
        | some k => exact hmod ⟨thetaStep T (φ k) t, thetaStep_mem_Icc hT (φ k) t⟩
    have hdist_C : ∀ z ∈ C t,
        Tendsto (fun k ↦ Metric.infDist z (C (thetaStep T (φ k) t))) atTop (𝓝 0) := by
      intro z hz
      refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_)
        (by simpa using (hμ_lim.comp hφ_mono.tendsto_atTop).const_mul L_C)
      calc Metric.infDist z (C (thetaStep T (φ k) t))
          ≤ L_C * |thetaStep T (φ k) t - t| :=
            hC.infDist_le_of_mem (thetaStep_mem_Icc hT (φ k) t) ht_Icc hz
        _ ≤ L_C * stepSize T (φ k) :=
            mul_le_mul_of_nonneg_left (abs_thetaStep_sub_le hT (φ k) ht_Icc) hLC_nn
    have hdx_AB : deriv x t ∈ A + B :=
      mem_add_of_mazur_supportFun
        (fun k ↦ clarkeGradSubdiff_neg_smul_props _ _ hM_pos)
        (clarkeGradSubdiff_neg_smul_props _ _ hM_pos)
        hB_seq_props hB_props hεseq_nn hεseq_lim hJw ht_mazur hd_mem
        (fun ξ ↦ lemma2_upper_semicontinuity
          (fun k ↦ (hC_necl _ (thetaStep_mem_Icc hT (φ k) t)).1)
          (hC_necl t ht_Icc).1 hsub_fam hdist_C tendsto_const_nhds hv_lim
          (fun k ↦ hv_mem (φ k) t ht_Icc) (hx_mem t ht_Icc) ξ)
        (fun ξ ↦ limsup_supportFun_inter_closedBall_le (hypH1_iff.mp hH1 t ht_Icc) hδ_lim
          (isValidPerturbation_iff.mp hF t ht_Icc (x t)).2.1
          (isValidPerturbation_iff.mp hF t ht_Icc (x t)).2.2 tendsto_const_nhds ξ)
    rcases Set.mem_add.mp hdx_AB with ⟨a, ha, b, hb, hab⟩
    rcases Set.mem_smul_set.mp ha with ⟨g, hg, rfl⟩
    refine Set.mem_add.mpr ⟨(-M) • g, ?_, b, hb.1, hab⟩
    rw [neg_smul]
    refine Set.mem_neg.mpr ?_
    rw [neg_neg]
    have hg_nc : g ∈ VariationalAnalysis.clarkeNormalCone (C t) (x t) :=
      (clarkeGradSubdiff_infDist_subset_clarkeNormalCone_inter_ball (hx_mem t ht_Icc) hg).1
    rw [VariationalAnalysis.clarkeNormalCone_of_mem (hx_mem t ht_Icc)] at hg_nc ⊢
    exact Metric.smul_mem_polarCone hM_pos.le hg_nc
  exact ⟨x, φ, hφ_mono, hx_unif, hx_lip,
    isPerturbedSweepingSol_iff.mpr ⟨hx_ac_lim, hx0, hx_mem, hx_incl⟩⟩

/-! ### Section 6: Fixed-set case (Theorem 4) -/

/-- Theorem 4 (`\label{Main-fixed}`, Section 6): for an arbitrary ball-compact fixed set `C ⊆ H`
(with no subsmoothness or prox-regularity hypothesis), under `(ℋ_1^F)`–`(ℋ_3^F)` and an admissible
tolerance sequence, the catching-up curves `(x_n)` converge uniformly along a subsequence to a
Lipschitz solution `x` of the perturbed sweeping process for `C` satisfying
`‖ẋ(t)‖ ≤ 2 (h(x(t)) + √γ)` a.e. on `[0, T]`. -/
theorem thm4_fixed_set [CompleteSpace H] {T L_h γ : ℝ} {C : Set H}
    {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H}
    {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC_bc : IsBallCompact C)
    (hF : IsValidPerturbation T F) (hH1 : HypH1 T F)
    (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f)
    (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C)
    (hnodes : IsCatchingUpNodes T (fun _ ↦ C) f ε x₀ nodes) :
    ∃ (x : ℝ → H) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformlyOn (fun k ↦ catchingUpCurve T f nodes (φ k)) x atTop (Set.Icc (0 : ℝ) T) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ‖x t - x s‖ ≤ K * |t - s|) ∧
      IsPerturbedSweepingSol T (fun _ ↦ C) F x₀ x ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
        ‖deriv x t‖ ≤ 2 * (h (x t) + Real.sqrt γ)) := by
  have hC_lip : IsHausdorffLipschitz T 0 (fun _ ↦ C) := by
    rw [isHausdorffLipschitz_iff]
    refine ⟨le_rfl, fun _ _ ↦ ⟨⟨x₀, hx₀⟩, hC_bc.isClosed⟩, fun _ _ _ _ ↦ ?_⟩
    simp [Metric.hausdorffEDist_self]
  obtain ⟨c, K₁, K₂, K₃, K₄, K₅, K₆, hc, hK₁, _, _, _, _, hK₆, hεc, _, hnode_h, _, hx_bd,
    _, hx_v, hx_delta, _, hinf_C, hx_ac, hx_deriv_bd⟩ :=
    thm1_constants hT hC_lip hH2 hH3 hε hx₀ hnodes
  obtain ⟨vseq, hv_mem, hv_close, hv_ae⟩ :=
    exists_thm1_d_curve hT hC_lip hH2 hH3 hε hx₀ hnodes
  obtain ⟨x, φ, J, w, hφ_mono, hx_unif, hx_lip, hx_ac_lim, hx0, hx_mem, hJw, hmazur⟩ :=
    extract_catchingUp_limit hT hC_lip (fun _ _ ↦ hC_bc) hH2 hH3 hε hx₀ hnodes hc hK₆ hεc hx_bd
      hinf_C hx_ac hx_deriv_bd
  obtain ⟨hLh_nn, hh_nn, hh_lip, hH2_ae⟩ := hypH2_iff.mp hH2
  obtain ⟨hγ_pos, hf_approx, _⟩ := hypH3_iff.mp hH3
  obtain ⟨hratio_lim, _⟩ := tendsto_sqrt_eps_and_ratio hT hε
  have hh_cont : Continuous h := by
    rw [Metric.continuous_iff]
    intro y η hη
    refine ⟨η / (L_h + 1), by positivity, fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hz
    have h1 := hh_lip z y
    have h2 : L_h * ‖z - y‖ ≤ (L_h + 1) * ‖z - y‖ := by nlinarith [norm_nonneg (z - y)]
    have h3 : (L_h + 1) * ‖z - y‖ < η := by
      have hpos : 0 < L_h + 1 := by linarith
      exact (lt_div_iff₀' hpos).mp hz
    linarith
  let M_bd : ℝ := 4 * c + h x₀ + L_h * K₁ + Real.sqrt γ
  have hf_ae_all : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      ∀ n : ℕ, ‖f t (catchingUpCurve T f nodes n (deltaStep T n t))‖ ≤
        h (catchingUpCurve T f nodes n (deltaStep T n t)) + Real.sqrt γ := by
    rw [ae_all_iff]
    intro n
    have hall : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
        ∀ j ∈ Finset.range (n + 1), ‖f t (nodes n j)‖ ≤ h (nodes n j) + Real.sqrt γ :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ ae_norm_f_le hH2 hH3 (nodes n j)
    filter_upwards [hall] with t ht
    rw [catchingUpCurve_deltaStep hT]
    exact ht _ (Finset.mem_range.mpr (stepIndex_lt_succ T n t))
  have hv_ae_all := ae_all_iff.mpr hv_ae
  have hx_both : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      deriv x t ∈ -(VariationalAnalysis.clarkeNormalCone C (x t)) + F t (x t) ∧
        ‖deriv x t‖ ≤ 2 * (h (x t) + Real.sqrt γ) := by
    filter_upwards [hmazur, hv_ae_all, hf_ae_all, hH2_ae, ae_restrict_mem measurableSet_Icc]
      with t ht_mazur ht_v ht_f ht_H2 ht_Icc
    obtain ⟨_, hδ_lim, hv_lim⟩ := tendsto_step_and_v_curves hT hε hφ_mono
      (hx_unif.tendsto_at ht_Icc) (fun n ↦ hx_v n t ht_Icc) (fun n ↦ hx_delta n t ht_Icc)
      (fun n ↦ hv_close n t ht_Icc)
    let αseq : ℕ → ℝ := fun k ↦
      4 * (Real.sqrt (ε (φ k)) / stepSize T (φ k)) +
        h (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)) + Real.sqrt γ
    let βseq : ℕ → ℝ := fun k ↦
      h (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)) + Real.sqrt γ
    let α : ℝ := h (x t) + Real.sqrt γ
    have hα_pos : 0 < α := by
      have h1 : 0 ≤ h (x t) := hh_nn (x t)
      have h2 : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
      dsimp only [α]; linarith
    have hαseq_pos : ∀ k, 0 < αseq k := fun k ↦ by
      have h1 : 0 ≤ 4 * (Real.sqrt (ε (φ k)) / stepSize T (φ k)) :=
        mul_nonneg (by norm_num) (div_nonneg (Real.sqrt_nonneg _) (stepSize_pos hT (φ k)).le)
      have h2 : 0 ≤ h (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)) := hh_nn _
      have h3 : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
      dsimp only [αseq]; linarith
    have hαseq_le : ∀ k, αseq k ≤ M_bd := fun k ↦ by
      have h1 : Real.sqrt (ε (φ k)) / stepSize T (φ k) ≤ c := hεc (φ k)
      have h2 : h (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)) ≤ h x₀ + L_h * K₁ := by
        rw [catchingUpCurve_deltaStep hT]
        exact hnode_h (φ k) _ (Nat.le_succ_of_le (stepIndex_le T (φ k) t))
      dsimp only [αseq, M_bd]; linarith
    have hβseq_le : ∀ k, βseq k ≤ M_bd := fun k ↦ by
      have h2 : h (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)) ≤ h x₀ + L_h * K₁ := by
        rw [catchingUpCurve_deltaStep hT]
        exact hnode_h (φ k) _ (Nat.le_succ_of_le (stepIndex_le T (φ k) t))
      dsimp only [βseq, M_bd]; linarith
    have hh_lim : Tendsto (fun k ↦ h (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)))
        atTop (𝓝 (h (x t))) :=
      hh_cont.continuousAt.tendsto.comp hδ_lim
    have hβ_lim : Tendsto βseq atTop (𝓝 α) := hh_lim.add tendsto_const_nhds
    have hα_lim : Tendsto αseq atTop (𝓝 α) := by
      have h1 : Tendsto (fun k ↦ 4 * (Real.sqrt (ε (φ k)) / stepSize T (φ k))) atTop (𝓝 0) := by
        simpa using (hratio_lim.comp hφ_mono.tendsto_atTop).const_mul 4
      have h2 := (h1.add hh_lim).add (tendsto_const_nhds (x := Real.sqrt γ))
      simpa [αseq, α] using h2
    have hα_le_M : α ≤ M_bd :=
      le_of_tendsto hα_lim (Eventually.of_forall hαseq_le)
    let A_seq : ℕ → Set H := fun k ↦
      (-αseq k) • VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z C) (vseq (φ k) t)
    let B_seq : ℕ → Set H := fun k ↦
      F t (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)) ∩ Metric.closedBall 0 (βseq k)
    let A : Set H :=
      (-α) • VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z C) (x t)
    let B : Set H := F t (x t) ∩ Metric.closedBall 0 α
    have hA_seq_props : ∀ k, (A_seq k).Nonempty ∧ IsClosed (A_seq k) ∧ Convex ℝ (A_seq k) ∧
        ∀ a ∈ A_seq k, ‖a‖ ≤ M_bd := fun k ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := clarkeGradSubdiff_neg_smul_props C (vseq (φ k) t) (hαseq_pos k)
      exact ⟨h1, h2, h3, fun a ha ↦ (h4 a ha).trans (hαseq_le k)⟩
    have hA_props : A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ ∀ a ∈ A, ‖a‖ ≤ M_bd := by
      obtain ⟨h1, h2, h3, h4⟩ := clarkeGradSubdiff_neg_smul_props C (x t) hα_pos
      exact ⟨h1, h2, h3, fun a ha ↦ (h4 a ha).trans hα_le_M⟩
    have hB_seq_props : ∀ k, (B_seq k).Nonempty ∧ IsClosed (B_seq k) ∧ Convex ℝ (B_seq k) ∧
        ∀ b ∈ B_seq k, ‖b‖ ≤ M_bd := by
      intro k
      have hF_k := isValidPerturbation_iff.mp hF t ht_Icc
        (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t))
      refine ⟨⟨f t (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)),
          (mem_approxProjSet_iff.mp (hf_approx t ht_Icc _)).1,
          by simpa [Metric.mem_closedBall, dist_zero_right, βseq] using ht_f (φ k)⟩,
        hF_k.2.1.inter Metric.isClosed_closedBall,
        hF_k.2.2.inter (convex_closedBall 0 (βseq k)),
        fun b hb ↦ (by simpa [Metric.mem_closedBall, dist_zero_right] using hb.2 :
          ‖b‖ ≤ βseq k).trans (hβseq_le k)⟩
    have hB_props : B.Nonempty ∧ IsClosed B ∧ Convex ℝ B := by
      have hF_x := isValidPerturbation_iff.mp hF t ht_Icc (x t)
      have hfx_norm : ‖f t (x t)‖ ≤ α := by
        have h1 := norm_sub_le_of_mem_approxProjSet hγ_pos.le (hf_approx t ht_Icc (x t))
        rw [zero_sub, norm_neg] at h1
        have h2 := ht_H2 (x t)
        dsimp only [α]; linarith
      refine ⟨⟨f t (x t), (mem_approxProjSet_iff.mp (hf_approx t ht_Icc (x t))).1,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hfx_norm⟩,
        hF_x.2.1.inter Metric.isClosed_closedBall,
        hF_x.2.2.inter (convex_closedBall 0 α)⟩
    let εseq : ℕ → ℝ := fun k ↦ 3 * Real.sqrt (ε (φ k)) / stepSize T (φ k)
    have hεseq_nn : ∀ k, 0 ≤ εseq k := fun k ↦
      div_nonneg (by positivity) (stepSize_pos hT (φ k)).le
    have hεseq_lim : Tendsto εseq atTop (𝓝 0) := by
      have h1 := (hratio_lim.comp hφ_mono.tendsto_atTop).const_mul 3
      rw [mul_zero] at h1
      exact h1.congr fun k ↦ by dsimp only [εseq, Function.comp_def]; ring
    have hd_mem : ∀ k, deriv (catchingUpCurve T f nodes (φ k)) t ∈
        A_seq k + B_seq k + Metric.closedBall 0 (εseq k) := by
      intro k
      obtain ⟨u, hu, b, hb, hdeq⟩ := ht_v (φ k)
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      have hμk : 0 < stepSize T (φ k) := stepSize_pos hT (φ k)
      have hlam_eq : thm1Lambda T 0 γ h f ε nodes (φ k) t / stepSize T (φ k) = αseq k := by
        rw [thm1Lambda_def]
        dsimp only [αseq]
        field_simp [hμk.ne']
        ring
      have hu_clarke : u ∈ VariationalAnalysis.clarkeGradSubdiff
          (fun z ↦ Metric.infDist z C) (vseq (φ k) t) :=
        proximalSubdiff_infDist_subset_clarkeGradSubdiff (hv_mem (φ k) t ht_Icc) hu
      have hmemA : -((thm1Lambda T 0 γ h f ε nodes (φ k) t / stepSize T (φ k)) • u) ∈ A_seq k := by
        rw [hlam_eq, ← neg_smul]
        exact Set.mem_smul_set.mpr ⟨u, hu_clarke, rfl⟩
      have hmemB : f t (catchingUpCurve T f nodes (φ k) (deltaStep T (φ k) t)) ∈ B_seq k :=
        ⟨(mem_approxProjSet_iff.mp (hf_approx t ht_Icc _)).1,
          by simpa [Metric.mem_closedBall, dist_zero_right, βseq] using ht_f (φ k)⟩
      have hmemErr : (3 * Real.sqrt (ε (φ k)) / stepSize T (φ k)) • b ∈
          Metric.closedBall (0 : H) (εseq k) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (hεseq_nn k)]
        calc εseq k * ‖b‖ ≤ εseq k * 1 := mul_le_mul_of_nonneg_left hb (hεseq_nn k)
          _ = εseq k := mul_one _
      rw [hdeq]
      exact Set.add_mem_add (Set.add_mem_add hmemA hmemB) hmemErr
    have hdx_AB : deriv x t ∈ A + B :=
      mem_add_of_mazur_supportFun hA_seq_props hA_props hB_seq_props hB_props
        hεseq_nn hεseq_lim hJw ht_mazur hd_mem
        (fun ξ ↦ limsup_supportFun_smul_clarkeGradSubdiff_infDist_fixed C hα_lim.neg hv_lim ξ)
        (fun ξ ↦ limsup_supportFun_inter_closedBall_le (hypH1_iff.mp hH1 t ht_Icc) hδ_lim
          (isValidPerturbation_iff.mp hF t ht_Icc (x t)).2.1
          (isValidPerturbation_iff.mp hF t ht_Icc (x t)).2.2 hβ_lim ξ)
    rcases Set.mem_add.mp hdx_AB with ⟨a, ha, b, hb, hab⟩
    rcases Set.mem_smul_set.mp ha with ⟨g, hg, rfl⟩
    have hg_both :=
      clarkeGradSubdiff_infDist_subset_clarkeNormalCone_inter_ball (hx_mem t ht_Icc) hg
    refine ⟨?_, ?_⟩
    · refine Set.mem_add.mpr ⟨(-α) • g, ?_, b, hb.1, hab⟩
      rw [neg_smul]
      refine Set.mem_neg.mpr ?_
      rw [neg_neg]
      have hg_nc : g ∈ VariationalAnalysis.clarkeNormalCone C (x t) := hg_both.1
      rw [VariationalAnalysis.clarkeNormalCone_of_mem (hx_mem t ht_Icc)] at hg_nc ⊢
      exact Metric.smul_mem_polarCone hα_pos.le hg_nc
    · have hg_norm : ‖g‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hg_both.2
      have hb_norm : ‖b‖ ≤ α := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hb.2
      rw [← hab]
      calc ‖(-α) • g + b‖ ≤ ‖(-α) • g‖ + ‖b‖ := norm_add_le _ _
        _ = α * ‖g‖ + ‖b‖ := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos]
        _ ≤ α * 1 + α := by nlinarith
        _ = 2 * (h (x t) + Real.sqrt γ) := by dsimp only [α]; ring
  exact ⟨x, φ, hφ_mono, hx_unif, hx_lip,
    isPerturbedSweepingSol_iff.mpr ⟨hx_ac_lim, hx0, hx_mem, hx_both.mono fun _ ht ↦ ht.1⟩,
    hx_both.mono fun _ ht ↦ ht.2⟩

/-! ### Non-vacuity witness for Theorems 1–4 on `EuclideanSpace ℝ (Fin 2)` -/

/-- Joint non-vacuity witness on the two-dimensional Hilbert space `EuclideanSpace ℝ (Fin 2)`:
a translating unit closed ball `C(t) = closedBall (t • e₀) 1` (with `C 0 ≠ C 1`), fixed unit
closed ball `C₀ = closedBall 0 1`, time- and state-dependent perturbation
`F(t, x) = {-x + t • e₀}`, `h(x) = ‖x‖ + 1`, `ε_n = 1 / (n + 1)³`, `T = 1`, `ρ = 1`, `k ≡ 0`,
and catching-up node arrays simultaneously satisfy all hypotheses of Theorems 1, 2, 3, and 4. -/
theorem nonvacuity_witness_theorems_1_to_4 :
    ∃ (C : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
      (C₀ : Set (EuclideanSpace ℝ (Fin 2)))
      (F : ℝ → EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ε : ℕ → ℝ) (k : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
      (nodes nodes_fix : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)),
      (0 : ℝ) < 1 ∧
      C 0 ≠ C 1 ∧
      IsHausdorffLipschitz 1 1 C ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Optimization.IsUniformlyProxRegular (C t) (ENNReal.ofReal 1)) ∧
      IsEquiUniformlySubsmooth (fun t : Set.Icc (0 : ℝ) 1 ↦ C t.1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsBallCompact (C t)) ∧
      IsBallCompact C₀ ∧
      IsValidPerturbation 1 F ∧
      HypH1 1 F ∧
      HypH2 1 F h 1 ∧
      HypH3 1 F 1 f ∧
      IsAdmissibleTolerance 1 ε ∧
      x₀ ∈ C 0 ∧
      x₀ ∈ C₀ ∧
      IsCatchingUpNodes 1 C f ε x₀ nodes ∧
      IsCatchingUpNodes 1 (fun _ ↦ C₀) f ε x₀ nodes_fix ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ k t) ∧
      IntervalIntegrable k volume 0 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x x' : EuclideanSpace ℝ (Fin 2),
        ∀ y ∈ F t x, ∀ y' ∈ F t x', ⟪y - y', x - x'⟫_ℝ ≤ k t * ‖x - x'‖ ^ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let C : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦ Metric.closedBall (t • e₀) 1
  let C₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t x ↦ -x + t • e₀
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun t x ↦ {f t x}
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ + 1
  let ε : ℕ → ℝ := fun n ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 3)
  let k : ℝ → ℝ := fun _ ↦ 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  have hC_ne : ∀ t : ℝ, (C t).Nonempty := fun t ↦ ⟨t • e₀, Metric.mem_closedBall_self zero_le_one⟩
  have hC₀_ne : C₀.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  obtain ⟨nodes, hnodes⟩ := exists_isCatchingUpNodes zero_lt_one (fun t _ ↦ hC_ne t) f hε_pos x₀
  obtain ⟨nodes_fix, hnodes_fix⟩ :=
    exists_isCatchingUpNodes zero_lt_one (fun _ _ ↦ hC₀_ne) f hε_pos x₀
  have hC_diff : C 0 ≠ C 1 := by
    intro hEq
    have hmem : (2 : ℝ) • e₀ ∈ C 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : (2 : ℝ) • e₀ - (1 : ℝ) • e₀ = e₀ := by module
      rw [hsub, he₀_norm]
    rw [← hEq, Metric.mem_closedBall, zero_smul, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀_norm] at hmem
    norm_num at hmem
  have hC_lip : IsHausdorffLipschitz 1 1 C := by
    rw [isHausdorffLipschitz_iff]
    refine ⟨zero_le_one, fun t _ ↦ ⟨hC_ne t, Metric.isClosed_closedBall⟩, fun t _ s _ ↦ ?_⟩
    rw [one_mul]
    refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
    · intro x hx
      refine ⟨x + (s - t) • e₀, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
        have heq : x + (s - t) • e₀ - s • e₀ = x - t • e₀ := by module
        rwa [heq]
      · rw [edist_dist, dist_eq_norm]
        have heq : x - (x + (s - t) • e₀) = (t - s) • e₀ := by module
        rw [heq, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    · intro y hy
      refine ⟨y + (t - s) • e₀, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
        have heq : y + (t - s) • e₀ - t • e₀ = y - s • e₀ := by module
        rwa [heq]
      · rw [edist_dist, dist_eq_norm]
        have heq : y - (y + (t - s) • e₀) = -(t - s) • e₀ := by module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, he₀_norm, mul_one]
  have hC_prox : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Optimization.IsUniformlyProxRegular (C t) (ENNReal.ofReal 1) := fun t _ ↦
    Optimization.isUniformlyProxRegular_of_convex Metric.isClosed_closedBall
      (convex_closedBall _ _) (ENNReal.ofReal_pos.mpr zero_lt_one)
  have hC_sub : IsEquiUniformlySubsmooth (fun t : Set.Icc (0 : ℝ) 1 ↦ C t.1) :=
    isEquiUniformlySubsmooth_of_isUniformlyProxRegular (ENNReal.ofReal_pos.mpr zero_lt_one)
      (fun t ↦ hC_prox t.1 t.2)
  have hC_bc : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsBallCompact (C t) := fun t _ ↦
    isBallCompact_iff.mpr fun r _ ↦
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).of_isClosed_subset
        (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hC₀_bc : IsBallCompact C₀ :=
    isBallCompact_iff.mpr fun r _ ↦
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).of_isClosed_subset
        (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hF_valid : IsValidPerturbation 1 F :=
    isValidPerturbation_iff.mpr fun t _ x ↦
      ⟨Set.singleton_nonempty _, isClosed_singleton, convex_singleton _⟩
  have hH1 : HypH1 1 F := by
    rw [hypH1_iff]
    intro t _
    rw [isUpperSemicontWeak_iff]
    intro S hS_weak
    have htoWeak_cont : Continuous (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))) :=
      WeakBilin.continuous_of_continuous_eval
        (B := (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip)
        (g := toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))) fun φ ↦ φ.continuous
    have hS_cl : IsClosed S := by
      have heq : S = (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))) ⁻¹'
          ((toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))).symm ⁻¹' S) := by
        ext z; simp
      rw [heq]
      exact hS_weak.preimage htoWeak_cont
    have hset : {x : EuclideanSpace ℝ (Fin 2) | (F t x ∩ S).Nonempty} =
        (fun x ↦ f t x) ⁻¹' S := by
      ext x; simp [F]
    rw [hset]
    exact hS_cl.preimage (continuous_neg.add continuous_const)
  have hH2 : HypH2 1 F h 1 := by
    rw [hypH2_iff]
    refine ⟨zero_le_one, fun x ↦ by dsimp only [h]; positivity, fun x y ↦ ?_, ?_⟩
    · dsimp only [h]
      rw [one_mul, show ‖x‖ + 1 - (‖y‖ + 1) = ‖x‖ - ‖y‖ by ring]
      exact abs_norm_sub_norm_le x y
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      intro x
      rw [Metric.infDist_singleton, dist_zero_left]
      calc ‖-x + t • e₀‖ ≤ ‖-x‖ + ‖t • e₀‖ := norm_add_le _ _
        _ = ‖x‖ + |t| * 1 := by rw [norm_neg, norm_smul, Real.norm_eq_abs, he₀_norm]
        _ ≤ ‖x‖ + 1 := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
  have hH3 : HypH3 1 F 1 f := by
    rw [hypH3_iff]
    refine ⟨zero_lt_one, fun t _ x ↦ mem_approxProjSet_iff.mpr ⟨rfl, ?_⟩, fun x ↦ ?_⟩
    · rw [Metric.infDist_singleton, dist_eq_norm]
      linarith
    · exact (continuous_const.add (continuous_id.smul continuous_const)).aestronglyMeasurable
  have hε_adm : IsAdmissibleTolerance 1 ε := by
    rw [isAdmissibleTolerance_iff]
    refine ⟨hε_pos, ?_⟩
    refine tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp only [ε]
    rw [stepSize_def, Nat.cast_add, Nat.cast_one]
    field_simp [hpos.ne']
  refine ⟨C, C₀, F, h, f, ε, k, x₀, nodes, nodes_fix, zero_lt_one, hC_diff, hC_lip, hC_prox,
    hC_sub, hC_bc, hC₀_bc, hF_valid, hH1, hH2, hH3, hε_adm, ?_, ?_, hnodes, hnodes_fix,
    fun _ _ ↦ le_rfl, intervalIntegrable_const, fun t _ x x' y hy y' hy' ↦ ?_⟩
  · simp [C, x₀]
  · simp [C₀, x₀]
  · rw [Set.mem_singleton_iff] at hy hy'
    subst hy hy'
    have hsub : f t x - f t x' = -(x - x') := by dsimp only [f]; abel
    rw [hsub, inner_neg_left, real_inner_self_eq_norm_sq, zero_mul]
    nlinarith [sq_nonneg ‖x - x'‖]

end

end Papers.arxiv_2308_08093
