module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
import Papers.arxiv_2310_13668.StrongConvexity
import Mathlib.Analysis.Convex.Continuous

/-!
# Affine Random Convex Functions and Affine Distance Along Geodesics

Formalization of `lmm:convexAffine` and `lmm:affineDist` (Section 6.2,
`sec_varineq_hadamard_median.tex`) of Christof Schötz, *Variance Inequalities for Transformed
Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v1`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Convex random functions minimized at endpoints (`lmm:convexAffine`) -/

section ConvexAffine

/-- Measurability of the affine interpolation coefficients determined by endpoint evaluations
at `r` and `s`. -/
lemma measurable_affine_coeffs {Q : Type*} [MeasurableSpace Q] {r s : ℝ} {g : Q → ℝ → ℝ}
    (hmr : Measurable fun y ↦ g y r) (hms : Measurable fun y ↦ g y s) :
    Measurable (fun y ↦ if r = s then g y r else (s * g y r - r * g y s) / (s - r)) ∧
      Measurable (fun y ↦ if r = s then 0 else (g y s - g y r) / (s - r)) := by
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceIte]; exact ⟨hmr, measurable_const⟩
  · simp only [hrs, ↓reduceIte]
    exact ⟨(((measurable_const.mul hmr).sub (measurable_const.mul hms)).div_const _),
      ((hms.sub hmr).div_const _)⟩

/-- Lemma `lmm:convexAffine` (explicit-coefficient form): if $g_y : [r, s] \to \mathbb{R}$ is
convex for each $y \in Q$, $G(t) = \mathbb{E}[g_Y(t)]$ exists on $[r, s]$, and
$\min_{t \in [r, s]} G(t) = G(r) = G(s)$, then $G$ is constant on $[r, s]$ and $g_Y$ is affine on
$[r, s]$ almost surely with explicit endpoint-interpolation coefficients $a_Y, b_Y$. -/
theorem ae_affine_of_convexOn_integral_const {Ω Q : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → Q} {r s : ℝ} (hrs : r ≤ s)
    {g : Q → ℝ → ℝ} (hg_conv : ∀ y, ConvexOn ℝ (Icc r s) (g y))
    (hint : ∀ t ∈ Icc r s, Integrable (fun ω ↦ g (Y ω) t) P)
    (hmin : ∀ t ∈ Icc r s, ∫ ω, g (Y ω) r ∂P ≤ ∫ ω, g (Y ω) t ∂P)
    (heq : ∫ ω, g (Y ω) r ∂P = ∫ ω, g (Y ω) s ∂P) :
    let a : Q → ℝ := fun y ↦ if r = s then g y r else (s * g y r - r * g y s) / (s - r)
    let b : Q → ℝ := fun y ↦ if r = s then 0 else (g y s - g y r) / (s - r)
    (∀ t ∈ Icc r s, ∫ ω, g (Y ω) t ∂P = ∫ ω, g (Y ω) r ∂P) ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc r s, g (Y ω) t = a (Y ω) + b (Y ω) * t := by
  intro a b
  rcases hrs.eq_or_lt with rfl | hlt
  · refine ⟨fun t ht ↦ ?_, ae_of_all P fun ω t ht ↦ ?_⟩
    · obtain rfl : t = r := le_antisymm ht.2 ht.1; rfl
    · obtain rfl : t = r := le_antisymm ht.2 ht.1
      simp [a, b]
  have hr_mem : r ∈ Icc r s := left_mem_Icc.2 hlt.le
  have hs_mem : s ∈ Icc r s := right_mem_Icc.2 hlt.le
  have hrs_ne : r ≠ s := hlt.ne
  have hsr_pos : 0 < s - r := sub_pos.2 hlt
  have hG_const : ∀ t ∈ Icc r s, ∫ ω, g (Y ω) t ∂P = ∫ ω, g (Y ω) r ∂P := by
    intro t ht
    set θ := (t - r) / (s - r)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 ht.1) hsr_pos.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 ((div_le_one hsr_pos).2 (sub_le_sub_right ht.2 _))
    have hcomb : (1 - θ) * r + θ * s = t := by
      dsimp [θ]; field_simp [hsr_pos.ne']; ring
    have hpt : ∀ ω, g (Y ω) t ≤ (1 - θ) * g (Y ω) r + θ * g (Y ω) s := fun ω ↦ by
      have hc := (hg_conv (Y ω)).2 hr_mem hs_mem hθ1 hθ0 (by ring)
      simpa only [smul_eq_mul, hcomb] using hc
    have hint_rhs : Integrable (fun ω ↦ (1 - θ) * g (Y ω) r + θ * g (Y ω) s) P :=
      ((hint r hr_mem).const_mul (1 - θ)).add ((hint s hs_mem).const_mul θ)
    have hm := integral_mono (hint t ht) hint_rhs hpt
    rw [integral_add ((hint r hr_mem).const_mul (1 - θ)) ((hint s hs_mem).const_mul θ),
      integral_const_mul, integral_const_mul, ← heq] at hm
    have hrhs : (1 - θ) * ∫ ω, g (Y ω) r ∂P + θ * ∫ ω, g (Y ω) r ∂P = ∫ ω, g (Y ω) r ∂P := by
      ring
    linarith [hmin t ht]
  have hae_pt (t : ℝ) (ht : t ∈ Icc r s) :
      ∀ᵐ ω ∂P, g (Y ω) t = a (Y ω) + b (Y ω) * t := by
    set θ := (t - r) / (s - r)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 ht.1) hsr_pos.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 ((div_le_one hsr_pos).2 (sub_le_sub_right ht.2 _))
    have hcomb : (1 - θ) * r + θ * s = t := by
      dsimp [θ]; field_simp [hsr_pos.ne']; ring
    let Δ : Ω → ℝ := fun ω ↦ (1 - θ) * g (Y ω) r + θ * g (Y ω) s - g (Y ω) t
    have hΔ_nn : ∀ ω, 0 ≤ Δ ω := fun ω ↦ by
      have hc := (hg_conv (Y ω)).2 hr_mem hs_mem hθ1 hθ0 (by ring)
      simp only [smul_eq_mul, hcomb] at hc
      dsimp [Δ]; linarith
    have hsum_int : Integrable (fun ω ↦ (1 - θ) * g (Y ω) r + θ * g (Y ω) s) P :=
      ((hint r hr_mem).const_mul (1 - θ)).add ((hint s hs_mem).const_mul θ)
    have hΔ_int : Integrable Δ P := hsum_int.sub (hint t ht)
    have hsum_eq : ∫ ω, ((1 - θ) * g (Y ω) r + θ * g (Y ω) s) ∂P =
        (1 - θ) * ∫ ω, g (Y ω) r ∂P + θ * ∫ ω, g (Y ω) s ∂P := by
      rw [integral_add ((hint r hr_mem).const_mul (1 - θ)) ((hint s hs_mem).const_mul θ),
        integral_const_mul, integral_const_mul]
    have hΔ_zero : ∫ ω, Δ ω ∂P = 0 := by
      change ∫ ω, ((1 - θ) * g (Y ω) r + θ * g (Y ω) s) - g (Y ω) t ∂P = 0
      rw [integral_sub hsum_int (hint t ht), hsum_eq, ← heq, hG_const t ht]
      ring
    have hae := (integral_eq_zero_iff_of_nonneg hΔ_nn hΔ_int).1 hΔ_zero
    filter_upwards [hae] with ω hω
    have hlin : g (Y ω) t = (1 - θ) * g (Y ω) r + θ * g (Y ω) s := by dsimp [Δ] at hω; linarith
    rw [hlin]
    dsimp [a, b, θ]
    simp only [hrs_ne, ↓reduceIte]
    field_simp [hsr_pos.ne']
    ring
  have hae_rat : ∀ᵐ ω ∂P, ∀ q : {q : ℚ // (q : ℝ) ∈ Ioo r s},
      g (Y ω) (q : ℝ) = a (Y ω) + b (Y ω) * (q : ℝ) :=
    ae_all_iff.2 fun q ↦ hae_pt (q : ℝ) (Ioo_subset_Icc_self q.2)
  refine ⟨hG_const, ?_⟩
  filter_upwards [hae_rat] with ω hω t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hrt
  · simp only [a, b, hrs_ne, ↓reduceIte]
    field_simp [hsr_pos.ne']; ring
  rcases eq_or_lt_of_le ht.2 with rfl | hts
  · simp only [a, b, hrs_ne, ↓reduceIte]
    field_simp [hsr_pos.ne']; ring
  have ht_ioo : t ∈ Ioo r s := ⟨hrt, hts⟩
  have hcont_g : ContinuousAt (g (Y ω)) t :=
    (hg_conv (Y ω)).continuousOn_interior.continuousAt
      (by rw [interior_Icc]; exact isOpen_Ioo.mem_nhds ht_ioo)
  have hcont_aff : ContinuousAt (fun x : ℝ ↦ a (Y ω) + b (Y ω) * x) t := by fun_prop
  have hrat_seq : ∃ q : ℕ → ℚ, (∀ n, (q n : ℝ) ∈ Ioo r s) ∧
      Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 t) := by
    have hex (n : ℕ) : ∃ q : ℚ, max r (t - 1 / (n + 1 : ℝ)) < (q : ℝ) ∧ (q : ℝ) < t :=
      exists_rat_btwn (max_lt hrt (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]))
    refine ⟨fun n ↦ (hex n).choose, fun n ↦ ?_, ?_⟩
    · have hspec := (hex n).choose_spec
      exact ⟨(le_max_left _ _).trans_lt hspec.1, hspec.2.trans hts⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun n ↦ ((le_max_right _ _).trans_lt (hex n).choose_spec.1).le)
        (fun n ↦ (hex n).choose_spec.2.le)
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨q, hq_mem, hq_lim⟩ := hrat_seq
  have hlim1 := hcont_g.tendsto.comp hq_lim
  have hlim2 := (hcont_aff.tendsto.comp hq_lim).congr fun n ↦ (hω ⟨q n, hq_mem n⟩).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- Lemma `lmm:convexAffine` (existential measurable-function form matching the paper statement):
if `g y` is convex on `[r, s]`, integrable under `P` for each `t ∈ [r, s]`, measurable in `y` at
the endpoints `r, s`, and `t ↦ ∫ ω, g (Y ω) t ∂P` attains its minimum at both `r` and `s`, then
the expectation is constant on `[r, s]` and there exist measurable `a, b : Q → ℝ` such that
almost surely `g (Y ω) t = a (Y ω) + b (Y ω) * t` for all `t ∈ [r, s]`. -/
theorem convexOn_ae_affine_of_min_endpoints {Ω Q : Type*} [MeasurableSpace Ω] [MeasurableSpace Q]
    {P : Measure Ω} {Y : Ω → Q} {r s : ℝ} (hrs : r ≤ s)
    {g : Q → ℝ → ℝ} (hg_conv : ∀ y, ConvexOn ℝ (Icc r s) (g y))
    (hmr : Measurable fun y ↦ g y r) (hms : Measurable fun y ↦ g y s)
    (hint : ∀ t ∈ Icc r s, Integrable (fun ω ↦ g (Y ω) t) P)
    (hmin : ∀ t ∈ Icc r s, ∫ ω, g (Y ω) r ∂P ≤ ∫ ω, g (Y ω) t ∂P)
    (heq : ∫ ω, g (Y ω) r ∂P = ∫ ω, g (Y ω) s ∂P) :
    (∀ t ∈ Icc r s, ∫ ω, g (Y ω) t ∂P = ∫ ω, g (Y ω) r ∂P) ∧
      ∃ a b : Q → ℝ, Measurable a ∧ Measurable b ∧
        ∀ᵐ ω ∂P, ∀ t ∈ Icc r s, g (Y ω) t = a (Y ω) + b (Y ω) * t := by
  obtain ⟨hG, hae⟩ := ae_affine_of_convexOn_integral_const hrs hg_conv hint hmin heq
  obtain ⟨hma, hmb⟩ := measurable_affine_coeffs hmr hms
  exact ⟨hG, _, _, hma, hmb, hae⟩

end ConvexAffine

/-! ### Affine distance functions along unit-speed geodesics (`lmm:affineDist`) -/

section AffineDist

private lemma affineDist_params {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {I : Set ℝ} (hγ : IsUnitSpeedGeodesicOn γ I) (hnt : I.Nontrivial)
    {y : Q} {a b : ℝ} (haff : ∀ t ∈ I, dist y (γ t) = a + b * t) :
    ∃ t₀ : ℝ, t₀ ∉ interiorInterval I ∧ (b = 1 ∨ b = -1) ∧
      (∀ t ∈ I, dist y (γ t) = |t - t₀|) ∧
      ((b = 1 → ∀ t ∈ I, t₀ ≤ t ∧ dist y (γ t) = t - t₀) ∧
       (b = -1 → ∀ t ∈ I, t ≤ t₀ ∧ dist y (γ t) = t₀ - t)) := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hnt
  wlog h12 : t₁ < t₂ generalizing t₁ t₂
  · exact this t₂ ht₂ t₁ ht₁ hne.symm (lt_of_le_of_ne (le_of_not_gt h12) hne.symm)
  set s := (t₁ + t₂) / 2
  set δ := (t₂ - t₁) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hs_sub : s - δ = t₁ := by dsimp [s, δ]; ring
  have hs_add : s + δ = t₂ := by dsimp [s, δ]; ring
  have hsI : s ∈ I := (isUnitSpeedGeodesicOn_iff.1 hγ).1.ordConnected.out ht₁ ht₂
    ⟨by linarith, by linarith⟩
  have hgc := isGConvexOn_dist_geodesic hγ y
  obtain ⟨g, hg_inG, hg_s, hg_le⟩ := (isGConvexOn_iff.1 hgc) s hsI
  rcases isInClassG_iff.1 hg_inG with ⟨c, h, hh, rfl⟩
  set u := s - c
  set y₀ := dist y (γ s)
  set m := b * δ
  have hy₀_eq : y₀ = a + b * s := haff s hsI
  have hy₀_sq : u ^ 2 + h ^ 2 = y₀ ^ 2 := by
    have h1 := congrArg (· ^ 2) hg_s
    rw [inClassG_def, Real.sq_sqrt (by positivity)] at h1
    exact h1
  have hm_sq : m ^ 2 = δ ^ 2 := by
    have hle1 : (u - δ) ^ 2 + h ^ 2 ≤ (y₀ - m) ^ 2 := by
      have hg1 : inClassG c h (s - δ) ≤ y₀ - m := by
        have := hg_le (s - δ) (hs_sub ▸ ht₁)
        rwa [haff _ (hs_sub ▸ ht₁),
          show a + b * (s - δ) = y₀ - m by rw [hy₀_eq]; dsimp [m]; ring] at this
      rw [inClassG_def] at hg1
      have hsq1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hg1
      rw [Real.mul_self_sqrt (by positivity)] at hsq1
      simpa only [show s - δ - c = u - δ by dsimp [u]; ring, sq] using hsq1
    have hle2 : (u + δ) ^ 2 + h ^ 2 ≤ (y₀ + m) ^ 2 := by
      have hg2 : inClassG c h (s + δ) ≤ y₀ + m := by
        have := hg_le (s + δ) (hs_add ▸ ht₂)
        rwa [haff _ (hs_add ▸ ht₂),
          show a + b * (s + δ) = y₀ + m by rw [hy₀_eq]; dsimp [m]; ring] at this
      rw [inClassG_def] at hg2
      have hsq2 := mul_self_le_mul_self (Real.sqrt_nonneg _) hg2
      rw [Real.mul_self_sqrt (by positivity)] at hsq2
      simpa only [show s + δ - c = u + δ by dsimp [u]; ring, sq] using hsq2
    have hδ_le_m : δ ^ 2 ≤ m ^ 2 := by linarith
    have hm_le_δ : m ^ 2 ≤ δ ^ 2 := by
      have htri : |dist y (γ (s + δ)) - dist y (γ (s - δ))| ≤ dist (γ (s + δ)) (γ (s - δ)) := by
        rw [dist_comm y (γ (s + δ)), dist_comm y (γ (s - δ))]
        exact abs_dist_sub_le _ _ _
      have hd_γ : dist (γ (s + δ)) (γ (s - δ)) = 2 * δ := by
        rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 _ (hs_add ▸ ht₂) _ (hs_sub ▸ ht₁),
          show s + δ - (s - δ) = 2 * δ by ring, abs_of_pos (by linarith)]
      have hdiff : dist y (γ (s + δ)) - dist y (γ (s - δ)) = 2 * m := by
        rw [haff _ (hs_add ▸ ht₂), haff _ (hs_sub ▸ ht₁)]; dsimp [m]; ring
      rw [hdiff, hd_γ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      have habs : |m| ≤ δ := by linarith
      nlinarith [sq_abs m, abs_nonneg m]
    exact le_antisymm hm_le_δ hδ_le_m
  have hb_sq : b ^ 2 = 1 := by
    have : (b ^ 2 - 1) * δ ^ 2 = 0 := by dsimp [m] at hm_sq; linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sq_pos_of_pos hδ).ne')
  have hb_pm : b = 1 ∨ b = -1 := sq_eq_one_iff.1 hb_sq
  set t₀ := -a / b
  have haff_t₀ (t : ℝ) (ht : t ∈ I) : dist y (γ t) = b * (t - t₀) := by
    rw [haff t ht]
    rcases hb_pm with rfl | rfl <;> (dsimp [t₀]; ring)
  have ht₀_nint : t₀ ∉ interiorInterval I := by
    intro hmem
    obtain ⟨hl, hr⟩ := mem_interiorInterval_iff.1 hmem
    obtain ⟨_, r₁, hr₁, _⟩ := mem_leftTrim_iff.1 hl
    obtain ⟨_, r₂, hr₂, _⟩ := mem_rightTrim_iff.1 hr
    have h1 := haff_t₀ r₁ hr₁
    have h2 := haff_t₀ r₂ hr₂
    rcases hb_pm with hbp | hbn
    · rw [hbp, one_mul] at h1; linarith [dist_nonneg (x := y) (y := γ r₁)]
    · rw [hbn, neg_one_mul] at h2; linarith [dist_nonneg (x := y) (y := γ r₂)]
  refine ⟨t₀, ht₀_nint, hb_pm, fun t ht ↦ ?_, ⟨fun hbp t ht ↦ ?_, fun hbn t ht ↦ ?_⟩⟩
  · have hpos : 0 ≤ b * (t - t₀) := (haff_t₀ t ht) ▸ dist_nonneg
    rcases hb_pm with rfl | rfl
    · rw [one_mul] at hpos
      rw [haff_t₀ t ht, one_mul, abs_of_nonneg hpos]
    · rw [neg_one_mul] at hpos
      rw [haff_t₀ t ht, neg_one_mul, ← abs_neg, neg_sub, abs_of_nonneg (by linarith)]
  · have hpos : 0 ≤ b * (t - t₀) := (haff_t₀ t ht) ▸ dist_nonneg
    rw [hbp, one_mul] at hpos
    exact ⟨by linarith, by rw [haff_t₀ t ht, hbp, one_mul]⟩
  · have hpos : 0 ≤ b * (t - t₀) := (haff_t₀ t ht) ▸ dist_nonneg
    rw [hbn, neg_one_mul] at hpos
    exact ⟨by linarith, by rw [haff_t₀ t ht, hbn]; ring⟩

private lemma affineDist_extend_left {Q : Type*} [MetricSpace Q] [CompleteSpace Q]
    [TauCeti.IsCATZeroSpace Q] {γ : ℝ → Q} {I : Set ℝ} (hI_ne : I.Nonempty)
    (hγ : IsUnitSpeedGeodesicOn γ I) {y : Q} {t₀ : ℝ}
    (hle : ∀ t ∈ I, t₀ ≤ t) (hdist : ∀ t ∈ I, dist y (γ t) = t - t₀) :
    ∃ (γ' : ℝ → Q) (I' : Set ℝ), IsUnitSpeedGeodesicOn γ' I' ∧ I ⊆ I' ∧ EqOn γ' γ I ∧
      t₀ ∈ I' ∧ γ' t₀ = y := by
  classical
  have hbdd : BddBelow I := ⟨t₀, hle⟩
  set a₀ := sInf I
  have hta₀ : t₀ ≤ a₀ := le_csInf hI_ne hle
  have ha₀_le : ∀ t ∈ I, a₀ ≤ t := fun t ht ↦ csInf_le hbdd ht
  obtain ⟨p, hyp, hp_dist⟩ : ∃ p : Q, dist y p = a₀ - t₀ ∧ ∀ t ∈ I, dist p (γ t) = t - a₀ := by
    by_cases ha₀ : a₀ ∈ I
    · refine ⟨γ a₀, hdist a₀ ha₀, fun t ht ↦ ?_⟩
      rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 a₀ ha₀ t ht,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (ha₀_le t ht))]
    · have hex (n : ℕ) : ∃ u ∈ I, u < a₀ + 1 / (n + 1 : ℝ) :=
        exists_lt_of_csInf_lt hI_ne (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
      let u : ℕ → ℝ := fun n ↦ (hex n).choose
      have hu_mem (n : ℕ) : u n ∈ I := (hex n).choose_spec.1
      have hu_lim : Tendsto u atTop (𝓝 a₀) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [add_zero] using
            (tendsto_const_nhds (x := a₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
          (fun n ↦ ha₀_le _ (hu_mem n)) (fun n ↦ (hex n).choose_spec.2.le)
      have h_cauchy : CauchySeq (fun n ↦ γ (u n)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu_lim.cauchySeq ε hε
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        rw [(isUnitSpeedGeodesicOn_iff.1 hγ).2 _ (hu_mem m) _ (hu_mem n)]
        exact hN m hm n hn
      obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete h_cauchy
      refine ⟨p, ?_, fun t ht ↦ ?_⟩
      · have h1 : Tendsto (fun n ↦ dist y (γ (u n))) atTop (𝓝 (dist y p)) :=
          tendsto_const_nhds.dist hp_lim
        have h2 : Tendsto (fun n ↦ dist y (γ (u n))) atTop (𝓝 (a₀ - t₀)) :=
          (hu_lim.sub tendsto_const_nhds).congr fun n ↦ (hdist _ (hu_mem n)).symm
        exact tendsto_nhds_unique h1 h2
      · have h1 : Tendsto (fun n ↦ dist (γ (u n)) (γ t)) atTop (𝓝 (dist p (γ t))) :=
          hp_lim.dist tendsto_const_nhds
        have h2 : Tendsto (fun n ↦ dist (γ (u n)) (γ t)) atTop (𝓝 (t - a₀)) := by
          have habs : |a₀ - t| = t - a₀ := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (ha₀_le t ht))]
          rw [← habs]
          exact ((hu_lim.sub tendsto_const_nhds).abs).congr fun n ↦
            ((isUnitSpeedGeodesicOn_iff.1 hγ).2 _ (hu_mem n) _ ht).symm
        exact tendsto_nhds_unique h1 h2
  let I' : Set ℝ := I ∪ Icc t₀ a₀
  let γ' : ℝ → Q := fun t ↦ if t ∈ I then γ t else catZeroUnitGeodesic y p (t - t₀)
  have hI'_conv : Convex ℝ I' := convex_iff_ordConnected.2 ⟨fun x hx z hz w hw ↦ by
    rcases hx with hxI | hxC <;> rcases hz with hzI | hzC
    · exact Or.inl ((isUnitSpeedGeodesicOn_iff.1 hγ).1.ordConnected.out hxI hzI hw)
    · have hxa : a₀ ≤ x := ha₀_le x hxI
      have hwa : w = a₀ := le_antisymm (hw.2.trans hzC.2) (hxa.trans hw.1)
      have hxa_eq : x = a₀ := le_antisymm (hw.1.trans (hw.2.trans hzC.2)) hxa
      exact Or.inl (hwa ▸ hxa_eq ▸ hxI)
    · by_cases hwa : w ≤ a₀
      · exact Or.inr ⟨hxC.1.trans hw.1, hwa⟩
      · obtain ⟨v, hvI, hvw⟩ := exists_lt_of_csInf_lt hI_ne (not_le.1 hwa)
        exact Or.inl ((isUnitSpeedGeodesicOn_iff.1 hγ).1.ordConnected.out hvI hzI ⟨hvw.le, hw.2⟩)
    · exact Or.inr ⟨hxC.1.trans hw.1, hw.2.trans hzC.2⟩⟩
  have hγ'_seg (t : ℝ) (ht : t ∈ Icc t₀ a₀) : γ' t = catZeroUnitGeodesic y p (t - t₀) := by
    by_cases htI : t ∈ I
    · have hta : t = a₀ := le_antisymm ht.2 (ha₀_le t htI)
      have hdp : dist p (γ t) = 0 := by rw [hp_dist t htI, hta, sub_self]
      have hgp : γ t = p := (dist_eq_zero.1 hdp).symm
      dsimp [γ']
      simp only [htI, ↓reduceIte]
      rw [hgp, hta, ← hyp, catZeroUnitGeodesic_dist]
    · dsimp [γ']
      simp only [htI, ↓reduceIte]
  have hγ'_geod : IsUnitSpeedGeodesicOn γ' I' := by
    rw [isUnitSpeedGeodesicOn_iff]
    refine ⟨hI'_conv, fun s hs u hu ↦ ?_⟩
    wlog hsu : s ≤ u generalizing s u
    · rw [dist_comm, abs_sub_comm]; exact this u hu s hs (le_of_not_ge hsu)
    have hus_geod := isUnitSpeedGeodesicOn_iff.1 (isUnitSpeedGeodesicOn_catZeroUnitGeodesic y p)
    rcases hs with hsI | hsC <;> rcases hu with huI | huC
    · dsimp [γ']
      simp only [hsI, huI, ↓reduceIte]
      exact (isUnitSpeedGeodesicOn_iff.1 hγ).2 s hsI u huI
    · have hsu_eq : s = a₀ ∧ u = a₀ :=
        ⟨le_antisymm (hsu.trans huC.2) (ha₀_le s hsI), le_antisymm huC.2 ((ha₀_le s hsI).trans hsu)⟩
      rw [hsu_eq.1, hsu_eq.2, dist_self, sub_self, abs_zero]
    · rw [hγ'_seg s hsC]
      have hu_eq : γ' u = γ u := by
        dsimp [γ']; simp only [huI, ↓reduceIte]
      rw [hu_eq]
      have hs_sub : s - t₀ ∈ Icc 0 (dist y p) :=
        ⟨sub_nonneg.2 hsC.1, by rw [hyp]; linarith [hsC.2]⟩
      have hys : dist y (catZeroUnitGeodesic y p (s - t₀)) = s - t₀ := by
        have hd := hus_geod.2 0 (left_mem_Icc.2 dist_nonneg) (s - t₀) hs_sub
        rw [catZeroUnitGeodesic_zero, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.2 hsC.1)] at hd
        exact hd
      have hsp : dist (catZeroUnitGeodesic y p (s - t₀)) p = a₀ - s := by
        have hd := hus_geod.2 (s - t₀) hs_sub (dist y p) (right_mem_Icc.2 dist_nonneg)
        have hd' : s - t₀ - dist y p = -(a₀ - s) := by rw [hyp]; ring
        rwa [catZeroUnitGeodesic_dist, hd', abs_neg, abs_of_nonneg (sub_nonneg.2 hsC.2)] at hd
      have hupper : dist (catZeroUnitGeodesic y p (s - t₀)) (γ u) ≤ u - s := by
        have htri := dist_triangle (catZeroUnitGeodesic y p (s - t₀)) p (γ u)
        linarith [hp_dist u huI]
      have hlower : u - s ≤ dist (catZeroUnitGeodesic y p (s - t₀)) (γ u) := by
        have htri := dist_triangle y (catZeroUnitGeodesic y p (s - t₀)) (γ u)
        linarith [hdist u huI]
      rw [abs_of_nonpos (sub_nonpos.2 hsu), neg_sub]
      exact le_antisymm hupper hlower
    · rw [hγ'_seg s hsC, hγ'_seg u huC]
      have hs_sub : s - t₀ ∈ Icc 0 (dist y p) :=
        ⟨sub_nonneg.2 hsC.1, by rw [hyp]; linarith [hsC.2]⟩
      have hu_sub : u - t₀ ∈ Icc 0 (dist y p) :=
        ⟨sub_nonneg.2 huC.1, by rw [hyp]; linarith [huC.2]⟩
      simpa [sub_sub_sub_cancel_right] using hus_geod.2 (s - t₀) hs_sub (u - t₀) hu_sub
  exact ⟨γ', I', hγ'_geod, subset_union_left,
    fun t ht ↦ by dsimp [γ']; simp only [ht, ↓reduceIte], Or.inr ⟨le_rfl, hta₀⟩,
    by rw [hγ'_seg t₀ ⟨le_rfl, hta₀⟩, sub_self, catZeroUnitGeodesic_zero]⟩

/-- Lemma `lmm:affineDist`: if $(\mathcal{Q}, d)$ is Hadamard, $\gamma \in \Gamma_1$ is a
unit-speed geodesic on convex $I \subseteq \mathbb{R}$, and $t \mapsto d(y, \gamma(t))$ is affine
on $I$, then:
1. There exists an extending unit-speed geodesic $\tilde{\gamma} \in \Gamma_1$ containing $\gamma$
   on $I$ and passing through $y$.
2. There exists $t_0 \in \mathbb{R} \setminus \mathring{I}$ such that
   $d(y, \gamma(t)) = |t - t_0|$ on $I$. -/
theorem affineDist_of_affine {Q : Type*} [MetricSpace Q] [CompleteSpace Q]
    [TauCeti.IsCATZeroSpace Q] {γ : ℝ → Q} {I : Set ℝ} (hγ : IsUnitSpeedGeodesicOn γ I)
    {y : Q} {a b : ℝ} (haff : ∀ t ∈ I, dist y (γ t) = a + b * t) :
    (∃ (γ' : ℝ → Q) (I' : Set ℝ), IsUnitSpeedGeodesicOn γ' I' ∧ I ⊆ I' ∧ EqOn γ' γ I ∧
      y ∈ γ' '' I') ∧
      (∃ t₀ : ℝ, t₀ ∉ interiorInterval I ∧ ∀ t ∈ I, dist y (γ t) = |t - t₀|) := by
  by_cases hI_ne : I.Nonempty
  · by_cases hnt : I.Nontrivial
    · obtain ⟨t₀, ht₀_nint, hb_pm, hdist_abs, hb1, hbn1⟩ := affineDist_params hγ hnt haff
      refine ⟨?_, ⟨t₀, ht₀_nint, hdist_abs⟩⟩
      rcases hb_pm with rfl | rfl
      · obtain ⟨γ', I', hγ', hsub, heq, ht₀_mem, hγ'₀⟩ :=
          affineDist_extend_left hI_ne hγ (fun t ht ↦ (hb1 rfl t ht).1)
            (fun t ht ↦ (hb1 rfl t ht).2)
        exact ⟨γ', I', hγ', hsub, heq, t₀, ht₀_mem, hγ'₀⟩
      · let I_ref : Set ℝ := Neg.neg ⁻¹' I
        let γ_ref : ℝ → Q := fun t ↦ γ (-t)
        have hI_ref_ne : I_ref.Nonempty := by
          obtain ⟨t₁, ht₁⟩ := hI_ne; exact ⟨-t₁, by simpa [I_ref] using ht₁⟩
        have hγ_ref : IsUnitSpeedGeodesicOn γ_ref I_ref := by
          rw [isUnitSpeedGeodesicOn_iff]
          refine ⟨fun x hx z hz p q hp hq hpq ↦ by
            simpa only [I_ref, mem_preimage, smul_eq_mul, neg_add, ← mul_neg] using
              (isUnitSpeedGeodesicOn_iff.1 hγ).1 hx hz hp hq hpq, fun s hs u hu ↦ ?_⟩
          rw [show γ_ref s = γ (-s) from rfl, show γ_ref u = γ (-u) from rfl,
            (isUnitSpeedGeodesicOn_iff.1 hγ).2 (-s) hs (-u) hu,
            show -s - -u = -(s - u) by ring, abs_neg]
        obtain ⟨γ'_ref, I'_ref, hγ'_ref, hsub_ref, heq_ref, ht₀_mem, hγ'₀⟩ :=
          affineDist_extend_left hI_ref_ne hγ_ref (t₀ := -t₀)
            (fun t ht ↦ by linarith [(hbn1 rfl (-t) ht).1])
            (fun t ht ↦ by dsimp [γ_ref]; rw [(hbn1 rfl (-t) ht).2]; ring)
        let I' : Set ℝ := Neg.neg ⁻¹' I'_ref
        let γ' : ℝ → Q := fun t ↦ γ'_ref (-t)
        have hγ' : IsUnitSpeedGeodesicOn γ' I' := by
          rw [isUnitSpeedGeodesicOn_iff]
          refine ⟨fun x hx z hz p q hp hq hpq ↦ by
            simpa only [I', mem_preimage, smul_eq_mul, neg_add, ← mul_neg] using
              (isUnitSpeedGeodesicOn_iff.1 hγ'_ref).1 hx hz hp hq hpq, fun s hs u hu ↦ ?_⟩
          rw [show γ' s = γ'_ref (-s) from rfl, show γ' u = γ'_ref (-u) from rfl,
            (isUnitSpeedGeodesicOn_iff.1 hγ'_ref).2 (-s) hs (-u) hu,
            show -s - -u = -(s - u) by ring, abs_neg]
        refine ⟨γ', I', hγ', fun t ht ↦ ?_, fun t ht ↦ ?_, t₀, ?_, ?_⟩
        · exact hsub_ref (by simpa [I_ref] using ht)
        · simpa [γ', γ_ref] using heq_ref (show -t ∈ I_ref by simpa [I_ref] using ht)
        · simpa [I'] using ht₀_mem
        · simpa [γ'] using hγ'₀
    · obtain ⟨t₁, ht₁⟩ := hI_ne
      have huniq : ∀ t ∈ I, t = t₁ := fun t ht ↦ by
        by_contra hne; exact hnt ⟨t, ht, t₁, ht₁, hne⟩
      set t₀ := t₁ - dist y (γ t₁)
      have ht₀_nint : t₀ ∉ interiorInterval I := fun hmem ↦ by
        obtain ⟨_, r₁, hr₁, hlt⟩ := mem_leftTrim_iff.1 (mem_interiorInterval_iff.1 hmem).1
        have : r₁ = t₀ := (huniq r₁ hr₁).trans (huniq t₀ (mem_leftTrim_iff.1
          (mem_interiorInterval_iff.1 hmem).1).1).symm
        linarith
      let γ' : ℝ → Q := fun t ↦ catZeroUnitGeodesic y (γ t₁) (t - t₀)
      let I' : Set ℝ := Icc t₀ t₁
      have hγ' : IsUnitSpeedGeodesicOn γ' I' := by
        rw [isUnitSpeedGeodesicOn_iff]
        refine ⟨convex_Icc t₀ t₁, fun s hs u hu ↦ ?_⟩
        have hbase :=
          isUnitSpeedGeodesicOn_iff.1 (isUnitSpeedGeodesicOn_catZeroUnitGeodesic y (γ t₁))
        have hs' : s - t₀ ∈ Icc 0 (dist y (γ t₁)) :=
          ⟨sub_nonneg.2 hs.1, by dsimp [t₀] at hs ⊢; linarith [hs.2]⟩
        have hu' : u - t₀ ∈ Icc 0 (dist y (γ t₁)) :=
          ⟨sub_nonneg.2 hu.1, by dsimp [t₀] at hu ⊢; linarith [hu.2]⟩
        simpa [γ', sub_sub_sub_cancel_right] using hbase.2 (s - t₀) hs' (u - t₀) hu'
      refine ⟨⟨γ', I', hγ', fun t ht ↦ ?_, fun t ht ↦ ?_, t₀, ⟨le_rfl, ?_⟩, ?_⟩,
        ⟨t₀, ht₀_nint, fun t ht ↦ ?_⟩⟩
      · rw [huniq t ht]; exact ⟨by dsimp [t₀]; linarith [dist_nonneg (x := y) (y := γ t₁)], le_rfl⟩
      · rw [huniq t ht]; dsimp [γ']
        rw [show t₁ - t₀ = dist y (γ t₁) by dsimp [t₀]; ring, catZeroUnitGeodesic_dist]
      · dsimp [t₀]; linarith [dist_nonneg (x := y) (y := γ t₁)]
      · dsimp [γ']; rw [sub_self, catZeroUnitGeodesic_zero]
      · rw [huniq t ht, show t₁ - t₀ = dist y (γ t₁) by dsimp [t₀]; ring, abs_of_nonneg dist_nonneg]
  · rw [not_nonempty_iff_eq_empty] at hI_ne
    subst hI_ne
    refine ⟨⟨fun _ ↦ y, {0}, ?_, empty_subset _, eqOn_empty _ _, 0, mem_singleton 0, rfl⟩,
      ⟨0, fun h ↦ absurd (mem_leftTrim_iff.1 (mem_interiorInterval_iff.1 h).1).1 (notMem_empty _),
        fun _ ht ↦ absurd ht (notMem_empty _)⟩⟩
    rw [isUnitSpeedGeodesicOn_iff]
    refine ⟨convex_singleton 0, fun s hs t ht ↦ ?_⟩
    simp only [mem_singleton_iff] at hs ht; simp [hs, ht]

end AffineDist

end

end Papers.arxiv_2310_13668
