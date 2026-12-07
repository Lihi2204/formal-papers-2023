module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Jacob, "Only long edges can erase
   the subcritical annulus-crossing phase of weight-dependent random connection models",
   arXiv:2311.04023, https://arxiv.org/abs/2311.04023. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2311_04023.LongEdges

/-!
# Sphere-Covering Renormalization and Existence of a Subcritical Phase (Lemma 3)

Formalizes the Gouéré–Jahnel–Lüchtrath sphere-covering renormalization inequality for annulus
crossings and proves Lemma 3 of Emmanuel Jacob, *Only long edges can erase the subcritical
annulus-crossing phase of weight-dependent random connection models* (`arXiv:2311.04023`).

## Main declarations

- `Papers.arxiv_2311_04023.gouere_jl_renormalization`: dimension-dependent sphere-covering
  renormalization inequality
  $\mathbb{P}_\lambda(C(10r)) \le K \mathbb{P}_\lambda(G(r))^2 + \mathbb{P}_\lambda(F(r)) +
  K C_{\mathrm{mix}} \lambda r^{-\zeta}$.
- `Papers.arxiv_2311_04023.gouere_jl_renormalization_annulus`: corollary replacing
  $\mathbb{P}_\lambda(G(r))$ by $\mathbb{P}_\lambda(C(r))$.
- `Papers.arxiv_2311_04023.criticalAnnulusIntensity_pos`: **Lemma 3** of `arXiv:2311.04023v3`
  ($\widehat{\lambda}_c > 0$ when $H(\lambda_0, 1/20)$ fails under monotonicity and mixing).

## Source correspondence

- `Existence_of_subcritical_phase_dichotomy_arxiv_V2.tex`
  (Section 3, `arXiv:2311.04023v3`):
  - Renormalization inequality for $\mathbb{P}_\lambda(C(10r))$: `gouere_jl_renormalization`,
    `gouere_jl_renormalization_annulus`.
  - Lemma 3 ($\neg H(\lambda, 1/20)$ + monotonicity + mixing $\implies \widehat{\lambda}_c > 0$):
    `criticalAnnulusIntensity_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_04023

/-! ### 1. Compact sphere coverings and walk-decomposition geometry -/

/-- Finite coverings of the concentric spheres of radii `10.9` and `17.6` in $\mathbb{R}^d$ by
balls of radii `0.4` and `0.3` whose centers are separated by distance strictly greater than `6`.
-/
private lemma exists_sphere_cover_renorm (d : ℕ) :
    ∃ (S₁ S₂ : Finset (EuclideanSpace ℝ (Fin d))),
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 10.9,
        ∃ u ∈ S₁, x ∈ Metric.ball u 0.4) ∧
      (∀ u ∈ S₁, 10.5 < ‖u‖ ∧ ‖u‖ < 11.3) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 17.6,
        ∃ v ∈ S₂, x ∈ Metric.ball v 0.3) ∧
      (∀ v ∈ S₂, 17.3 < ‖v‖ ∧ ‖v‖ < 17.9) ∧
      (∀ u ∈ S₁, ∀ v ∈ S₂, 6 < ‖v - u‖) := by
  classical
  obtain ⟨s₁, hs₁⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 10.9).elim_finite_subcover
    (fun u : EuclideanSpace ℝ (Fin d) ↦ Metric.ball u 0.4) (fun _ ↦ Metric.isOpen_ball)
    fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨s₂, hs₂⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 17.6).elim_finite_subcover
    (fun v : EuclideanSpace ℝ (Fin d) ↦ Metric.ball v 0.3) (fun _ ↦ Metric.isOpen_ball)
    fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩
  let S₁ := s₁.filter fun u ↦
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 10.9 ∩ Metric.ball u 0.4).Nonempty
  let S₂ := s₂.filter fun v ↦
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 17.6 ∩ Metric.ball v 0.3).Nonempty
  have hS₁_norm : ∀ u ∈ S₁, 10.5 < ‖u‖ ∧ ‖u‖ < 11.3 := by
    intro u hu
    obtain ⟨z, hz_sph, hz_ball⟩ := (Finset.mem_filter.mp hu).2
    rw [mem_sphere_zero_iff_norm] at hz_sph
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball
    have h1 : ‖z‖ ≤ ‖u‖ + ‖z - u‖ := by
      simpa [sub_add_cancel] using norm_add_le u (z - u)
    have h2 : ‖u‖ ≤ ‖z‖ + ‖z - u‖ := by
      rw [norm_sub_rev]
      simpa [sub_add_cancel] using norm_add_le z (u - z)
    exact ⟨by linarith, by linarith⟩
  have hS₂_norm : ∀ v ∈ S₂, 17.3 < ‖v‖ ∧ ‖v‖ < 17.9 := by
    intro v hv
    obtain ⟨z, hz_sph, hz_ball⟩ := (Finset.mem_filter.mp hv).2
    rw [mem_sphere_zero_iff_norm] at hz_sph
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball
    have h1 : ‖z‖ ≤ ‖v‖ + ‖z - v‖ := by
      simpa [sub_add_cancel] using norm_add_le v (z - v)
    have h2 : ‖v‖ ≤ ‖z‖ + ‖z - v‖ := by
      rw [norm_sub_rev]
      simpa [sub_add_cancel] using norm_add_le z (v - z)
    exact ⟨by linarith, by linarith⟩
  refine ⟨S₁, S₂, ?_, hS₁_norm, ?_, hS₂_norm, ?_⟩
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hs₁ hx)
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, ⟨x, hx, hxu⟩⟩, hxu⟩
  · intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp (hs₂ hx)
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, ⟨x, hx, hxv⟩⟩, hxv⟩
  · intro u hu v hv
    obtain ⟨_, hu_hi⟩ := hS₁_norm u hu
    obtain ⟨hv_lo, _⟩ := hS₂_norm v hv
    have htri : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
      simpa [sub_add_cancel] using norm_add_le (v - u) u
    linarith

/-- Any walk starting at `f a < R` and ending at `R ≤ f b` contains a single step crossing `R`
whose upper endpoint remains reachable to `b`. -/
private lemma exists_walk_step_across {V : Type*} {G : SimpleGraph V} (f : V → ℝ)
    {a b : V} (w : G.Walk a b) {R : ℝ} (ha : f a < R) (hb : R ≤ f b) :
    ∃ u v : V, G.Adj u v ∧ f u < R ∧ R ≤ f v ∧ G.Reachable v b := by
  induction w with
  | nil => linarith
  | @cons u v c hadj rest ih =>
    by_cases hv : R ≤ f v
    · exact ⟨u, v, hadj, ha, hv, ⟨rest⟩⟩
    · exact ih (not_le.mp hv) hb

/-- Starting from `f u < R` with a walk to `b` satisfying `R ≤ f b`, there is a subwalk to a
vertex `v` with `R ≤ f v` where every support vertex `z` either has `f z < R` or is adjacent to a
vertex `p` with `f p < R`. -/
private lemma exists_subwalk_until_ge {V : Type*} {G : SimpleGraph V} (f : V → ℝ)
    {u b : V} (w : G.Walk u b) {R : ℝ} (hu : f u < R) (hb : R ≤ f b) :
    ∃ (v : V) (w' : G.Walk u v), R ≤ f v ∧
      ∀ z ∈ w'.support, f z < R ∨ ∃ p : V, G.Adj p z ∧ f p < R := by
  induction w with
  | nil => linarith
  | @cons x y c hadj rest ih =>
    by_cases hy : R ≤ f y
    · refine ⟨y, SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, hy, fun z hz ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl hu
      · exact Or.inr ⟨x, hadj, hu⟩
    · obtain ⟨v, w', hv, hw'⟩ := ih (not_le.mp hy) hb
      refine ⟨v, SimpleGraph.Walk.cons hadj w', hv, fun z hz ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact Or.inl hu
      · exact hw' z hz'

/-- Radial midpoint projection: if `R₀ * r ≤ ‖z‖ < (R₀ + 1) * r` with `R_mid = R₀ + 0.5 > 0`, and
`Metric.sphere 0 R_mid` is covered by `δ`-balls around `S`, then `z ∈ Metric.ball (r • u)
((0.5 + δ) * r)` for some `u ∈ S`. -/
private lemma exists_ball_center_of_annulus_norm {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {R₀ R_mid δ r : ℝ}
    (hR₀ : 0 < R₀) (hmid : R_mid = R₀ + 0.5) (hr : 0 < r)
    (hcov : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R_mid,
      ∃ u ∈ S, x ∈ Metric.ball u δ)
    {z : EuclideanSpace ℝ (Fin d)} (hz_lo : R₀ * r ≤ ‖z‖) (hz_hi : ‖z‖ < (R₀ + 1) * r) :
    ∃ u ∈ S, z ∈ Metric.ball (r • u) ((0.5 + δ) * r) := by
  have hR_mid : 0 < R_mid := by linarith
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (mul_pos hR₀ hr) hz_lo
  let q : EuclideanSpace ℝ (Fin d) := ((R_mid * r) / ‖z‖) • z
  let x₀ : EuclideanSpace ℝ (Fin d) := r⁻¹ • q
  have hq_norm : ‖q‖ = R_mid * r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hR_mid.le hr.le) hz_pos.le),
      div_mul_cancel₀ _ hz_pos.ne']
  have hx₀_sph : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R_mid := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      hq_norm]
    field_simp [hr.ne']
  obtain ⟨u, huS, hxu⟩ := hcov x₀ hx₀_sph
  have hq_u : dist q (r • u) < δ * r := by
    have hq_eq : q = r • x₀ := by
      simp only [x₀, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [hq_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
    rw [Metric.mem_ball, dist_eq_norm] at hxu
    exact mul_lt_mul_of_pos_right hxu hr
  have hz_q : dist z q ≤ 0.5 * r := by
    have hsub : z - q = (1 - (R_mid * r) / ‖z‖) • z := by
      rw [sub_smul, one_smul]
    calc dist z q = ‖z - q‖ := dist_eq_norm z q
      _ = ‖(1 - (R_mid * r) / ‖z‖) • z‖ := by rw [hsub]
      _ = |1 - (R_mid * r) / ‖z‖| * |‖z‖| := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hz_pos]
      _ = |(1 - (R_mid * r) / ‖z‖) * ‖z‖| := (abs_mul _ _).symm
      _ = |‖z‖ - R_mid * r| := by congr 1; field_simp [hz_pos.ne']
      _ ≤ 0.5 * r := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  refine ⟨u, huS, ?_⟩
  rw [Metric.mem_ball]
  calc dist z (r • u) ≤ dist z q + dist q (r • u) := dist_triangle z q (r • u)
    _ < 0.5 * r + δ * r := add_lt_add_of_le_of_lt hz_q hq_u
    _ = (0.5 + δ) * r := by ring

/-- Geometric renormalization inclusion:
$C(10r) \subseteq F(r) \cup \bigcup_{u \in S_1} \bigcup_{v \in S_2} (G(r, ru) \cap G(r, rv))$. -/
private lemma annulusCrossingEvent_ten_subset {d : ℕ} (M : GeneralizedWDRCM d)
    {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (hcov₁ : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 10.9,
      ∃ u ∈ S₁, x ∈ Metric.ball u 0.4)
    (hnorm₁ : ∀ u ∈ S₁, 10.5 < ‖u‖ ∧ ‖u‖ < 11.3)
    (hcov₂ : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 17.6,
      ∃ v ∈ S₂, x ∈ Metric.ball v 0.3)
    (hnorm₂ : ∀ v ∈ S₂, 17.3 < ‖v‖ ∧ ‖v‖ < 17.9)
    {r : ℝ} (hr : 0 < r) :
    annulusCrossingEvent M (10 * r) ⊆
      badLongEdgeEvent M r ∪
        ⋃ u ∈ S₁, ⋃ v ∈ S₂,
          (localCrossingEvent M r (r • u) ∩ localCrossingEvent M r (r • v)) := by
  intro ω hω
  by_cases hF : ω ∈ badLongEdgeEvent M r
  · exact Or.inl hF
  apply Or.inr
  have hno_long : ∀ x y : ω.1.pts, (connectionGraph M ω).Adj x y →
      ‖x.1.1‖ < 20 * r → dist y.1.1 x.1.1 ≤ r := by
    intro x y hadj hx20
    by_contra hgt
    apply hF
    rw [badLongEdgeEvent_def]
    refine ⟨x, y, hadj, ?_, not_le.mp hgt⟩
    simpa [Metric.mem_ball, dist_zero_right] using hx20
  rw [annulusCrossingEvent_def, pathEvent_def] at hω
  rcases hω with ⟨a, b, ha, hb, ⟨w⟩⟩
  rw [Metric.mem_ball, dist_zero_right] at ha
  rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hb
  have hb20 : 20 * r ≤ ‖b.1.1‖ := by linarith
  have extract_crossing : ∀ (c : EuclideanSpace ℝ (Fin d)) (hc : ‖c‖ < 18),
      ∀ (z : ω.1.pts), (connectionGraph M ω).Reachable z b →
        dist z.1.1 (r • c) < r → ω ∈ localCrossingEvent M r (r • c) := by
    intro c hc z hzb_reach hz_ball
    have hb_out : 2 * r ≤ dist b.1.1 (r • c) := by
      have htri : ‖b.1.1‖ ≤ dist b.1.1 (r • c) + ‖r • c‖ := by
        simpa [dist_eq_norm, sub_add_cancel] using norm_add_le (b.1.1 - r • c) (r • c)
      rw [norm_smul, Real.norm_of_nonneg hr.le] at htri
      nlinarith
    obtain ⟨w_zb⟩ := hzb_reach
    obtain ⟨v_exit, w', hv_exit, hw'_sup⟩ := exists_subwalk_until_ge
      (fun p : ω.1.pts ↦ dist p.1.1 (r • c)) w_zb (R := 2 * r) (by linarith) hb_out
    rw [localCrossingEvent_def, restrictedPathEvent_def]
    refine ⟨z, v_exit, w', ?_, ?_, fun p hp ↦ ?_⟩
    · simpa [Metric.mem_ball] using hz_ball
    · simpa [mem_compl_iff, Metric.mem_ball, not_lt] using hv_exit
    · rw [Metric.mem_ball]
      rcases hw'_sup p hp with hp2 | ⟨q, hq_adj, hq2⟩
      · linarith
      · have hq_norm : ‖q.1.1‖ < 20 * r := by
          have htri : ‖q.1.1‖ ≤ dist q.1.1 (r • c) + ‖r • c‖ := by
            simpa [dist_eq_norm, sub_add_cancel] using norm_add_le (q.1.1 - r • c) (r • c)
          rw [norm_smul, Real.norm_of_nonneg hr.le] at htri
          nlinarith
        have hstep : dist p.1.1 q.1.1 ≤ r := hno_long q p hq_adj hq_norm
        calc dist p.1.1 (r • c) ≤ dist p.1.1 q.1.1 + dist q.1.1 (r • c) :=
              dist_triangle p.1.1 q.1.1 (r • c)
          _ < r + 2 * r := add_lt_add_of_le_of_lt hstep hq2
          _ = 3 * r := by ring
  obtain ⟨u₀, z₁, hadj₁, hu₀_lt, hz₁_ge, hz₁_reach⟩ := exists_walk_step_across
    (fun p : ω.1.pts ↦ ‖p.1.1‖) w (R := 10.4 * r) (by linarith) (by linarith)
  have hz₁_hi : ‖z₁.1.1‖ < (10.4 + 1) * r := by
    have hstep := hno_long u₀ z₁ hadj₁ (by linarith)
    have htri : ‖z₁.1.1‖ ≤ dist z₁.1.1 u₀.1.1 + ‖u₀.1.1‖ := by
      simpa [dist_eq_norm, sub_add_cancel] using norm_add_le (z₁.1.1 - u₀.1.1) u₀.1.1
    linarith
  obtain ⟨u, huS₁, hz₁_ball⟩ := exists_ball_center_of_annulus_norm
    (by norm_num : (0 : ℝ) < 10.4) (by norm_num : (10.9 : ℝ) = 10.4 + 0.5) hr
    hcov₁ hz₁_ge hz₁_hi
  obtain ⟨u₂, z₂, hadj₂, hu₂_lt, hz₂_ge, hz₂_reach⟩ := exists_walk_step_across
    (fun p : ω.1.pts ↦ ‖p.1.1‖) w (R := 17.1 * r) (by linarith) (by linarith)
  have hz₂_hi : ‖z₂.1.1‖ < (17.1 + 1) * r := by
    have hstep := hno_long u₂ z₂ hadj₂ (by linarith)
    have htri : ‖z₂.1.1‖ ≤ dist z₂.1.1 u₂.1.1 + ‖u₂.1.1‖ := by
      simpa [dist_eq_norm, sub_add_cancel] using norm_add_le (z₂.1.1 - u₂.1.1) u₂.1.1
    linarith
  obtain ⟨v, hvS₂, hz₂_ball⟩ := exists_ball_center_of_annulus_norm
    (by norm_num : (0 : ℝ) < 17.1) (by norm_num : (17.6 : ℝ) = 17.1 + 0.5) hr
    hcov₂ hz₂_ge hz₂_hi
  refine mem_iUnion₂.mpr ⟨u, huS₁, mem_iUnion₂.mpr ⟨v, hvS₂, ?_⟩⟩
  rw [Metric.mem_ball] at hz₁_ball hz₂_ball
  exact ⟨extract_crossing u (by linarith [(hnorm₁ u huS₁).2]) z₁ hz₁_reach (by linarith),
    extract_crossing v (by linarith [(hnorm₂ v hvS₂).2]) z₂ hz₂_reach (by linarith)⟩

/-! ### 2. Gouéré–Jahnel–Lüchtrath renormalization inequality -/

/-- **Renormalization inequality** (`arXiv:2311.04023v3`, Section 3): under `IsMixing M zeta`,
there exist dimension-dependent $K > 0$ and mixing constant $C_{\mathrm{mix}} > 0$ such that for
all $\lambda > 0$ and $r > 0$,
$$\mathbb{P}_\lambda(C(10r)) \le K \mathbb{P}_\lambda(G(r))^2 + \mathbb{P}_\lambda(F(r)) +
  K C_{\mathrm{mix}} \lambda r^{-\zeta}.$$ -/
theorem gouere_jl_renormalization {d : ℕ} (M : GeneralizedWDRCM d) {zeta : ℝ}
    (hmix : IsMixing M zeta) :
    ∃ K : ℝ, 0 < K ∧ ∃ C_mix : ℝ, 0 < C_mix ∧
      ∀ (lam : ℝ≥0), 0 < lam → ∀ (r : ℝ), 0 < r →
        annulusCrossingProbReal M lam (10 * r) ≤
          K * (localCrossingProbReal M lam r 0) ^ 2 +
            badLongEdgeProbReal M lam r +
            K * C_mix * (lam : ℝ) * r ^ (-zeta) := by
  obtain ⟨S₁, S₂, hcov₁, hnorm₁, hcov₂, hnorm₂, hsep⟩ := exists_sphere_cover_renorm d
  obtain ⟨_, C_mix, hC_pos, hmix_bound⟩ := (isMixing_iff M zeta).mp hmix
  let K : ℝ := (S₁.card : ℝ) * (S₂.card : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, C_mix, hC_pos, fun lam hlam r hr ↦ ?_⟩
  let P := wdrcmMeasure d lam
  have hpair_bound : ∀ u ∈ S₁, ∀ v ∈ S₂,
      P.real (localCrossingEvent M r (r • u) ∩ localCrossingEvent M r (r • v)) ≤
        (localCrossingProbReal M lam r 0) ^ 2 + C_mix * (lam : ℝ) * r ^ (-zeta) := by
    intro u hu v hv
    have hm_u := measurableSet_localCrossingEvent M r (r • u)
    have hm_v := measurableSet_localCrossingEvent M r (r • v)
    have hcov := covariance_indicator_one_eq P hm_u hm_v
    have hcov_shift := covariance_localCrossing_eq M lam r (r • u) (r • v)
    have hp_u : P.real (localCrossingEvent M r (r • u)) = localCrossingProbReal M lam r 0 := by
      rw [← localCrossingProbReal_def]
      exact localCrossingProbReal_eq_origin M lam r (r • u)
    have hp_v : P.real (localCrossingEvent M r (r • v)) = localCrossingProbReal M lam r 0 := by
      rw [← localCrossingProbReal_def]
      exact localCrossingProbReal_eq_origin M lam r (r • v)
    have hdist_uv : 6 * r < ‖r • v - r • u‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, mul_comm r ‖v - u‖]
      exact mul_lt_mul_of_pos_right (hsep u hu v hv) hr
    have hmix_uv := hmix_bound lam hlam r hr (r • v - r • u) hdist_uv
    have habs_le : cov[(localCrossingOriginEvent M r).indicator (1 : WDRCMSample d → ℝ),
        (localCrossingEvent M r (r • v - r • u)).indicator (1 : WDRCMSample d → ℝ); P] ≤
        C_mix * (lam : ℝ) * r ^ (-zeta) :=
      le_trans (le_abs_self _) hmix_uv
    have h_eq : P.real (localCrossingEvent M r (r • u) ∩ localCrossingEvent M r (r • v)) =
        (localCrossingProbReal M lam r 0) ^ 2 +
          cov[(localCrossingOriginEvent M r).indicator (1 : WDRCMSample d → ℝ),
            (localCrossingEvent M r (r • v - r • u)).indicator (1 : WDRCMSample d → ℝ); P] := by
      calc P.real (localCrossingEvent M r (r • u) ∩ localCrossingEvent M r (r • v))
          = P.real (localCrossingEvent M r (r • u)) * P.real (localCrossingEvent M r (r • v)) +
              cov[(localCrossingEvent M r (r • u)).indicator (1 : WDRCMSample d → ℝ),
                (localCrossingEvent M r (r • v)).indicator (1 : WDRCMSample d → ℝ); P] := by
            linarith [hcov]
        _ = (localCrossingProbReal M lam r 0) ^ 2 +
              cov[(localCrossingOriginEvent M r).indicator (1 : WDRCMSample d → ℝ),
                (localCrossingEvent M r (r • v - r • u)).indicator (1 : WDRCMSample d → ℝ); P] := by
            rw [hp_u, hp_v, sq, hcov_shift]
    linarith
  have hsub := annulusCrossingEvent_ten_subset M hcov₁ hnorm₁ hcov₂ hnorm₂ hr
  have hunion1 : P.real (annulusCrossingEvent M (10 * r)) ≤
      P.real (badLongEdgeEvent M r) +
        P.real (⋃ u ∈ S₁, ⋃ v ∈ S₂,
          (localCrossingEvent M r (r • u) ∩ localCrossingEvent M r (r • v))) :=
    le_trans (measureReal_mono hsub) (measureReal_union_le _ _)
  have hunion2 :
      P.real (⋃ u ∈ S₁, ⋃ v ∈ S₂,
        (localCrossingEvent M r (r • u) ∩ localCrossingEvent M r (r • v))) ≤
      ∑ u ∈ S₁, ∑ v ∈ S₂,
        P.real (localCrossingEvent M r (r • u) ∩ localCrossingEvent M r (r • v)) := by
    refine le_trans (measureReal_biUnion_finset_le S₁ _) ?_
    exact Finset.sum_le_sum fun u _ ↦ measureReal_biUnion_finset_le S₂ _
  have hsum_le :
      ∑ u ∈ S₁, ∑ v ∈ S₂,
        P.real (localCrossingEvent M r (r • u) ∩ localCrossingEvent M r (r • v)) ≤
      (S₁.card : ℝ) * (S₂.card : ℝ) *
        ((localCrossingProbReal M lam r 0) ^ 2 + C_mix * (lam : ℝ) * r ^ (-zeta)) := by
    calc ∑ u ∈ S₁, ∑ v ∈ S₂,
          P.real (localCrossingEvent M r (r • u) ∩ localCrossingEvent M r (r • v))
        ≤ ∑ u ∈ S₁, ∑ _v ∈ S₂,
            ((localCrossingProbReal M lam r 0) ^ 2 + C_mix * (lam : ℝ) * r ^ (-zeta)) :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hpair_bound u hu v hv
      _ = (S₁.card : ℝ) * (S₂.card : ℝ) *
            ((localCrossingProbReal M lam r 0) ^ 2 + C_mix * (lam : ℝ) * r ^ (-zeta)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  have hcard_le : (S₁.card : ℝ) * (S₂.card : ℝ) ≤ K := by
    dsimp only [K]
    linarith
  have hnonneg_rhs : 0 ≤ (localCrossingProbReal M lam r 0) ^ 2 +
      C_mix * (lam : ℝ) * r ^ (-zeta) := by
    have hrpow : 0 ≤ r ^ (-zeta) := Real.rpow_nonneg hr.le _
    positivity
  have hK_mul : (S₁.card : ℝ) * (S₂.card : ℝ) *
      ((localCrossingProbReal M lam r 0) ^ 2 + C_mix * (lam : ℝ) * r ^ (-zeta)) ≤
      K * ((localCrossingProbReal M lam r 0) ^ 2 + C_mix * (lam : ℝ) * r ^ (-zeta)) :=
    mul_le_mul_of_nonneg_right hcard_le hnonneg_rhs
  rw [annulusCrossingProbReal_def, badLongEdgeProbReal_def]
  change P.real (annulusCrossingEvent M (10 * r)) ≤ _
  linarith

/-- Renormalization inequality stated directly in terms of $\mathbb{P}_\lambda(C(r))$. -/
theorem gouere_jl_renormalization_annulus {d : ℕ} (M : GeneralizedWDRCM d) {zeta : ℝ}
    (hmix : IsMixing M zeta) :
    ∃ K : ℝ, 0 < K ∧ ∃ C_mix : ℝ, 0 < C_mix ∧
      ∀ (lam : ℝ≥0), 0 < lam → ∀ (r : ℝ), 0 < r →
        annulusCrossingProbReal M lam (10 * r) ≤
          K * (annulusCrossingProbReal M lam r) ^ 2 +
            badLongEdgeProbReal M lam r +
            K * C_mix * (lam : ℝ) * r ^ (-zeta) := by
  obtain ⟨K, hK, C_mix, hC, hren⟩ := gouere_jl_renormalization M hmix
  refine ⟨K, hK, C_mix, hC, fun lam hlam r hr ↦ ?_⟩
  have hGC : localCrossingProbReal M lam r 0 ≤ annulusCrossingProbReal M lam r :=
    localCrossingOriginProbReal_le_annulusCrossingProbReal M lam r
  have hsq : (localCrossingProbReal M lam r 0) ^ 2 ≤ (annulusCrossingProbReal M lam r) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (localCrossingProbReal_nonneg M lam r 0),
        abs_of_nonneg (annulusCrossingProbReal_nonneg M lam r)]
      exact hGC)
  have hmul : K * (localCrossingProbReal M lam r 0) ^ 2 ≤
      K * (annulusCrossingProbReal M lam r) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hK.le
  linarith [hren lam hlam r hr]

/-! ### 3. Lemma 3: Absence of bad long edges implies $\widehat{\lambda}_c > 0$ -/

/-- **Lemma 3** (`arXiv:2311.04023v3`, Section 3): suppose $H(\lambda_0, 1/20)$ does not hold
for some $\lambda_0 > 0$, and assume both `IsMonotone` and `IsMixing`. Then
$\widehat{\lambda}_c > 0$. -/
theorem criticalAnnulusIntensity_pos {d : ℕ} (M : GeneralizedWDRCM d)
    (hmono : IsMonotone M) {zeta : ℝ} (hmix : IsMixing M zeta)
    {lam0 : ℝ≥0} (hlam0 : 0 < lam0) (hnoLong : ¬ HasLongEdgesAt M lam0 (1 / 20)) :
    0 < criticalAnnulusIntensity M := by
  obtain ⟨K, hK, C_mix, hC, hren⟩ := gouere_jl_renormalization_annulus M hmix
  have hzeta : 0 < zeta := ((isMixing_iff M zeta).mp hmix).1
  rw [hasLongEdgesAt_iff] at hnoLong
  let err : ℝ≥0 → ℝ → ℝ := fun lam r ↦
    badLongEdgeProbReal M lam r + K * C_mix * (lam : ℝ) * r ^ (-zeta)
  have herr_tendsto : Tendsto (err lam0) atTop (nhds 0) := by
    have hL_tendsto : Tendsto (fun r : ℝ ↦ longEdgeProbReal M lam0 r (1 / 20)) atTop (nhds 0) :=
      (tendsto_zero_iff_not_pos_limsup_unit
        (fun r ↦ longEdgeProbReal_nonneg M lam0 r (1 / 20))
        (fun r ↦ longEdgeProbReal_le_one M lam0 r (1 / 20))).mpr hnoLong
    have h20 : Tendsto (fun r : ℝ ↦ (20 : ℝ) * r) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 20)
    have hF_tendsto : Tendsto (badLongEdgeProbReal M lam0) atTop (nhds 0) := by
      have hcomp := hL_tendsto.comp h20
      refine hcomp.congr fun r ↦ ?_
      exact (badLongEdgeProbReal_eq_longEdgeProbReal M lam0 r).symm
    have hrpow_tendsto : Tendsto (fun r : ℝ ↦ K * C_mix * (lam0 : ℝ) * r ^ (-zeta))
        atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hzeta)
    simpa only [err, add_zero] using hF_tendsto.add hrpow_tendsto
  have h_eps_pos : 0 < 1 / (4 * K) := by positivity
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((tendsto_order.mp herr_tendsto).2 _ h_eps_pos)
  let r0 : ℝ := max 1 R₁
  have hr0_ge_one : 1 ≤ r0 := le_max_left 1 R₁
  have hr0_pos : 0 < r0 := lt_of_lt_of_le zero_lt_one hr0_ge_one
  have herr_lam0 : ∀ r : ℝ, r0 ≤ r → err lam0 r < 1 / (4 * K) := fun r hr ↦
    hR₁ r (le_trans (le_max_right 1 R₁) hr)
  -- Choose `0 < lam ≤ lam0` small enough that `P_lam(C(r)) < 1 / (2 * K)` on `[r0, 10 * r0]`.
  let V : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (10 * r0))).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  let δ : ℝ := min (1 / 2) (1 / (4 * K))
  have hδ_pos : 0 < δ := lt_min (by norm_num) h_eps_pos
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
  let t : ℝ := min (lam0 : ℝ) ((-Real.log (1 - δ)) / (V + 1))
  have ht_pos : 0 < t := lt_min hlam0 (div_pos (neg_pos.mpr hlog_neg) (by linarith))
  have ht_le_lam0 : t ≤ (lam0 : ℝ) := min_le_left _ _
  let lam : ℝ≥0 := ⟨t, ht_pos.le⟩
  have hlam_pos : 0 < lam := ht_pos
  have hlam_le : lam ≤ lam0 := ht_le_lam0
  have hinit_exp : 1 - Real.exp (-(t * V)) < 1 / (2 * K) := by
    have ht_div : t ≤ (-Real.log (1 - δ)) / (V + 1) := min_le_right _ _
    have ht_mul : t * (V + 1) ≤ -Real.log (1 - δ) := (le_div_iff₀ (by linarith)).mp ht_div
    have hlog_le : Real.log (1 - δ) ≤ -(t * V) := by nlinarith
    have hexp_le : 1 - δ ≤ Real.exp (-(t * V)) := by
      have h := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (by linarith)] at h
    have hδ_le : δ ≤ 1 / (4 * K) := min_le_right _ _
    have hquarter : 1 / (4 * K) < 1 / (2 * K) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hbase_interval : ∀ r : ℝ, r0 ≤ r → r ≤ 10 * r0 →
      annulusCrossingProbReal M lam r < 1 / (2 * K) := by
    intro r _ hr_hi
    have hvol_le : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal ≤ V :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (Metric.ball_subset_ball hr_hi))
    have hvoid := annulusCrossingProbReal_le_one_sub_exp M lam r
    have hprod_le : (lam : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal ≤
        t * V :=
      mul_le_mul_of_nonneg_left hvol_le ht_pos.le
    have hexp_mono : Real.exp (-(t * V)) ≤
        Real.exp (-((lam : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal)) :=
      Real.exp_le_exp.mpr (neg_le_neg hprod_le)
    linarith
  have herr_lam : ∀ r : ℝ, r0 ≤ r → err lam r < 1 / (4 * K) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr0_pos hr
    have hF_mono : badLongEdgeProbReal M lam r ≤ badLongEdgeProbReal M lam0 r :=
      badLongEdgeProbReal_mono M hmono hlam_le r
    have hmix_mono : K * C_mix * (lam : ℝ) * r ^ (-zeta) ≤
        K * C_mix * (lam0 : ℝ) * r ^ (-zeta) := by
      have hrpow : 0 ≤ r ^ (-zeta) := Real.rpow_nonneg hr_pos.le _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht_le_lam0 (by positivity)) hrpow
    have hle : err lam r ≤ err lam0 r := add_le_add hF_mono hmix_mono
    exact lt_of_le_of_lt hle (herr_lam0 r hr)
  have hind_interval : ∀ (n : ℕ) (r : ℝ), r0 ≤ r → r ≤ (10 : ℝ) ^ (n + 1) * r0 →
      annulusCrossingProbReal M lam r < 1 / (2 * K) := by
    intro n
    induction n with
    | zero =>
      intro r hr_lo hr_hi
      have hr_hi' : r ≤ 10 * r0 := by simpa only [zero_add, pow_one] using hr_hi
      exact hbase_interval r hr_lo hr_hi'
    | succ n ih =>
      intro r hr_lo hr_hi
      by_cases hle_prev : r ≤ (10 : ℝ) ^ (n + 1) * r0
      · exact ih r hr_lo hle_prev
      rw [not_le] at hle_prev
      set r' : ℝ := r / 10 with hr'_def
      have h10r' : 10 * r' = r := by rw [hr'_def]; ring
      have hpow_ge_ten : (10 : ℝ) ≤ (10 : ℝ) ^ (n + 1) := by
        simpa only [pow_one] using
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (Nat.le_add_left 1 n))
      have hr'_lo : r0 ≤ r' := by
        have h1 : (10 : ℝ) * r0 ≤ (10 : ℝ) ^ (n + 1) * r0 := by nlinarith
        linarith
      have hr'_hi : r' ≤ (10 : ℝ) ^ (n + 1) * r0 := by
        have hpow_succ : (10 : ℝ) ^ (n + 1 + 1) = 10 * (10 : ℝ) ^ (n + 1) := by ring
        nlinarith
      have hr'_pos : 0 < r' := lt_of_lt_of_le hr0_pos hr'_lo
      have hih_r' : annulusCrossingProbReal M lam r' < 1 / (2 * K) := ih r' hr'_lo hr'_hi
      have hnonneg_r' : 0 ≤ annulusCrossingProbReal M lam r' :=
        annulusCrossingProbReal_nonneg M lam r'
      have hsq_lt : (annulusCrossingProbReal M lam r') ^ 2 < (1 / (2 * K)) ^ 2 := by
        nlinarith
      have hren_r' := hren lam hlam_pos r' hr'_pos
      have herr_r' := herr_lam r' hr'_lo
      rw [h10r'] at hren_r'
      have hcalc : K * (1 / (2 * K)) ^ 2 + 1 / (4 * K) = 1 / (2 * K) := by
        field_simp [hK.ne']
        ring
      nlinarith
  have hall_ge_r0 : ∀ r : ℝ, r0 ≤ r → annulusCrossingProbReal M lam r < 1 / (2 * K) := by
    intro r hr
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / r0) (by norm_num : (1 : ℝ) < 10)
    have hpow_le : (10 : ℝ) ^ n ≤ (10 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    have hr_le : r ≤ (10 : ℝ) ^ (n + 1) * r0 := by
      have h1 : r / r0 ≤ (10 : ℝ) ^ (n + 1) := le_trans hn.le hpow_le
      exact (div_le_iff₀ hr0_pos).mp h1
    exact hind_interval n r hr hr_le
  -- Show `err lam r → 0` as `r → ∞`.
  have herr_lam_tendsto : Tendsto (err lam) atTop (nhds 0) := by
    have hF_lam_tendsto : Tendsto (badLongEdgeProbReal M lam) atTop (nhds 0) := by
      have hF_lam0_tendsto : Tendsto (badLongEdgeProbReal M lam0) atTop (nhds 0) := by
        have hL_tendsto : Tendsto (fun r : ℝ ↦ longEdgeProbReal M lam0 r (1 / 20)) atTop (nhds 0) :=
          (tendsto_zero_iff_not_pos_limsup_unit
            (fun r ↦ longEdgeProbReal_nonneg M lam0 r (1 / 20))
            (fun r ↦ longEdgeProbReal_le_one M lam0 r (1 / 20))).mpr hnoLong
        have h20 : Tendsto (fun r : ℝ ↦ (20 : ℝ) * r) atTop atTop :=
          tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 20)
        exact (hL_tendsto.comp h20).congr fun r ↦
          (badLongEdgeProbReal_eq_longEdgeProbReal M lam0 r).symm
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF_lam0_tendsto
        (badLongEdgeProbReal_nonneg M lam)
        (fun r ↦ badLongEdgeProbReal_mono M hmono hlam_le r)
    have hrpow_lam_tendsto : Tendsto (fun r : ℝ ↦ K * C_mix * (lam : ℝ) * r ^ (-zeta))
        atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hzeta)
    simpa only [err, add_zero] using hF_lam_tendsto.add hrpow_lam_tendsto
  -- Linearized contraction `f(10 * r) ≤ (1 / 2) * f(r) + err lam r` for `r ≥ r0`.
  have hlin_step : ∀ r : ℝ, r0 ≤ r →
      annulusCrossingProbReal M lam (10 * r) ≤
        (1 / 2) * annulusCrossingProbReal M lam r + err lam r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr0_pos hr
    have hren_r := hren lam hlam_pos r hr_pos
    have hf_le : annulusCrossingProbReal M lam r ≤ 1 / (2 * K) := (hall_ge_r0 r hr).le
    have hf_nn : 0 ≤ annulusCrossingProbReal M lam r := annulusCrossingProbReal_nonneg M lam r
    have hK_half : K * annulusCrossingProbReal M lam r ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hf_le hK.le
      have h2 : K * (1 / (2 * K)) = 1 / 2 := by field_simp [hK.ne']
      linarith
    have hquad_lin : K * (annulusCrossingProbReal M lam r) ^ 2 ≤
        (1 / 2) * annulusCrossingProbReal M lam r := by
      calc K * (annulusCrossingProbReal M lam r) ^ 2
          = (K * annulusCrossingProbReal M lam r) * annulusCrossingProbReal M lam r := by ring
        _ ≤ (1 / 2) * annulusCrossingProbReal M lam r :=
            mul_le_mul_of_nonneg_right hK_half hf_nn
    dsimp only [err]
    linarith
  -- Deduce `Tendsto (fun r ↦ annulusCrossingProbReal M lam r) atTop (nhds 0)` by geometric decay.
  have hten : Tendsto (fun r : ℝ ↦ annulusCrossingProbReal M lam r) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
      ((tendsto_order.mp herr_lam_tendsto).2 (ε / 4) (by positivity))
    let B : ℝ := max r0 R₂
    have hB_ge_r0 : r0 ≤ B := le_max_left r0 R₂
    have hB_ge_R₂ : R₂ ≤ B := le_max_right r0 R₂
    have hdecay : ∀ (j : ℕ) (r : ℝ), (10 : ℝ) ^ j * B ≤ r →
        annulusCrossingProbReal M lam r ≤ (1 / 2 : ℝ) ^ j + ε / 2 := by
      intro j
      induction j with
      | zero =>
        intro r _
        simp only [pow_zero]
        have h1 := annulusCrossingProbReal_le_one M lam r
        linarith
      | succ j ih =>
        intro r hr
        set r' : ℝ := r / 10 with hr'_def
        have h10r' : 10 * r' = r := by rw [hr'_def]; ring
        have hpow_ge_one : (1 : ℝ) ≤ (10 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hr'_ge_pow : (10 : ℝ) ^ j * B ≤ r' := by
          have hpow_succ : (10 : ℝ) ^ (j + 1) = 10 * (10 : ℝ) ^ j := by ring
          nlinarith
        have hr'_ge_B : B ≤ r' := by
          have h1 : B ≤ (10 : ℝ) ^ j * B := by nlinarith [lt_of_lt_of_le hr0_pos hB_ge_r0]
          exact le_trans h1 hr'_ge_pow
        have hr'_ge_r0 : r0 ≤ r' := le_trans hB_ge_r0 hr'_ge_B
        have hr'_ge_R₂ : R₂ ≤ r' := le_trans hB_ge_R₂ hr'_ge_B
        have hstep := hlin_step r' hr'_ge_r0
        rw [h10r'] at hstep
        have hih := ih r' hr'_ge_pow
        have herr_lt := hR₂ r' hr'_ge_R₂
        have hpow_half : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by ring
        linarith
    refine ⟨(10 : ℝ) ^ k * B, fun r hr ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (annulusCrossingProbReal_nonneg M lam r)]
    exact lt_of_le_of_lt (hdecay k r hr) (by linarith)
  rw [criticalAnnulusIntensity_def]
  exact lt_of_lt_of_le (ENNReal.coe_pos.mpr hlam_pos) (le_sSup ⟨lam, hlam_pos, rfl, hten⟩)

end Papers.arxiv_2311_04023
