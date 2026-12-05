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

public import «Papers».arxiv_2306_03261.EllipticRegularity
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.VectorMeasure.Operations
import «Papers».arxiv_2306_03261.StrongConvexity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Slater Condition, Robinson Condition, and Measure-Space Multipliers in `C(closure Ω, ℝ)`

Formalization of the Section 5.1 continuous-setting multiplier theory for elliptic optimal control
with pointwise state constraints `y ∈ Y_{ad,1} ⊆ C(closure Ω, ℝ)`:
- Banach-space Robinson condition (`IsBanachRobinsonCondition`) and proof that Slater's condition
  `∃ u₀, L u₀ ∈ interior Y` implies Robinson's condition;
- Hahn–Banach separation existence of a continuous dual multiplier `ℓ : StrongDual ℝ E` for
  convex state constraints under Slater's condition;
- Jordan-type Riesz–Markov–Kakutani representation decomposing any `ℓ : StrongDual ℝ C(K, ℝ)` on a
  compact Hausdorff Borel space `K` into regular finite positive Borel measures `μ⁺, μ⁻` (and
  signed Borel measure `μ⁺.toSignedMeasure - μ⁻.toSignedMeasure`);
- nonemptiness criterion for `interior (continuousStateBoxSet Ω a b)` (`a + δ ≤ y ≤ b - δ`) and
  existence of a dual/regular-measure Lagrange multiplier on `C(closure Ω, ℝ)` under Slater's
  condition for `poissonContinuousOp`.

## Main declarations

- `Papers.arxiv_2306_03261.IsBanachRobinsonCondition`,
  `isBanachRobinsonCondition_of_slater`: Banach-space Robinson constraint qualification from
  Slater's interiority condition.
- `Papers.arxiv_2306_03261.exists_banach_kkt_multiplier_of_slater`: Hahn–Banach existence of
  `ℓ : StrongDual ℝ E` under Slater's condition.
- `Papers.arxiv_2306_03261.exists_regular_measures_of_strongDual_continuousMap`: representation
  of `ℓ : StrongDual ℝ C(K, ℝ)` by regular finite Borel measures `μ⁺, μ⁻`.
- `Papers.arxiv_2306_03261.mem_interior_continuousStateBoxSet_of_margin`,
  `exists_continuous_elliptic_ocp_multiplier_of_slater`: Section 5.1 Robinson CQ, `StrongDual`
  multiplier, and regular Borel measure multiplier on `closure Ω`.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), commented-out Section 5.1 (`sec:OCP`, formalized
  extension from commented-out manuscript material).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology TopologicalSpace InnerProductSpace Set MeasureTheory
open CompactlySupportedContinuousMap
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported

public section

noncomputable section

section BanachSlaterAndHahnBanach

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Robinson's constraint qualification `L(U) - cone(Y - ζStar) = E` for a continuous linear map
`L : U →L[ℝ] E` into a real normed space `E` and constraint set `Y : Set E`. -/
def IsBanachRobinsonCondition (L : U →L[ℝ] E) (ζStar : E) (Y : Set E) : Prop :=
  ∀ e : E, ∃ (v : U) (t : ℝ) (ζ : E), 0 ≤ t ∧ ζ ∈ Y ∧ e = L v - t • (ζ - ζStar)

omit [CompleteSpace U] in
theorem isBanachRobinsonCondition_def (L : U →L[ℝ] E) (ζStar : E) (Y : Set E) :
    IsBanachRobinsonCondition L ζStar Y =
      ∀ e : E, ∃ (v : U) (t : ℝ) (ζ : E), 0 ≤ t ∧ ζ ∈ Y ∧ e = L v - t • (ζ - ζStar) := by
  rfl

omit [CompleteSpace U] in
@[simp]
theorem isBanachRobinsonCondition_iff {L : U →L[ℝ] E} {ζStar : E} {Y : Set E} :
    IsBanachRobinsonCondition L ζStar Y ↔
      ∀ e : E, ∃ (v : U) (t : ℝ) (ζ : E), 0 ≤ t ∧ ζ ∈ Y ∧ e = L v - t • (ζ - ζStar) := by
  rfl

omit [CompleteSpace U] in
/-- Slater's condition `∃ u₀, L u₀ ∈ interior Y` implies Robinson's condition
`IsBanachRobinsonCondition L (L uBar) Y` for any feasible `uBar` (`L uBar ∈ Y`) (line 1282). -/
theorem isBanachRobinsonCondition_of_slater {L : U →L[ℝ] E} {Y : Set E} {uBar : U}
    (hfeas : L uBar ∈ Y) (hslater : ∃ u₀ : U, L u₀ ∈ interior Y) :
    IsBanachRobinsonCondition L (L uBar) Y := by
  obtain ⟨u₀, hu₀⟩ := hslater
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (L u₀) hu₀
  intro e
  by_cases he : e = 0
  · exact ⟨0, 0, L uBar, le_rfl, hfeas, by simp [he]⟩
  · have hnorm : 0 < ‖e‖ := norm_pos_iff.mpr he
    let t₀ : ℝ := r / (2 * ‖e‖)
    have ht₀ : 0 < t₀ := by positivity
    let ζ : E := L u₀ - t₀ • e
    have hζ_ball : ζ ∈ Metric.ball (L u₀) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : ζ - L u₀ = -(t₀ • e) := by dsimp [ζ]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht₀.le]
      have hmul : t₀ * ‖e‖ = r / 2 := by dsimp [t₀]; field_simp
      rw [hmul]; linarith
    have hζ : ζ ∈ Y := interior_subset (hball hζ_ball)
    refine ⟨t₀⁻¹ • (u₀ - uBar), t₀⁻¹, ζ, (inv_pos.mpr ht₀).le, hζ, ?_⟩
    rw [map_smul, map_sub]
    have hdiff : (L u₀ - L uBar) - (ζ - L uBar) = t₀ • e := by dsimp [ζ]; abel
    rw [← smul_sub, hdiff, smul_smul, inv_mul_cancel₀ ht₀.ne', one_smul]

private lemma gradient_sub_nonneg_of_convex_min {θ : U → ℝ} {L : U →L[ℝ] E} {Y : Set E}
    {uBar : U} (hY_conv : Convex ℝ Y) (hθ : Differentiable ℝ θ)
    (hmin : L uBar ∈ Y ∧ ∀ u : U, L u ∈ Y → θ uBar ≤ θ u) :
    ∀ u : U, L u ∈ Y → 0 ≤ ⟪gradient θ uBar, u - uBar⟫_ℝ := by
  intro u hu
  let γ : ℝ → U := fun t ↦ uBar + t • (u - uBar)
  have hγ : HasDerivAt γ (u - uBar) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • (u - uBar)) ((1 : ℝ) • (u - uBar)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (u - uBar)
    rw [one_smul] at h1
    exact h1.const_add uBar
  have hcomp : HasDerivAt (θ ∘ γ) (fderiv ℝ θ uBar (u - uBar)) 0 := by
    have hf : HasFDerivAt θ (fderiv ℝ θ uBar) (γ 0) := by
      simpa [γ] using (hθ uBar).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hγ
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (θ (γ t) - θ (γ 0))) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ θ uBar (u - uBar))) := by
    have hslope := hasDerivAt_iff_tendsto_slope.mp hcomp
    refine (hslope.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [Function.comp_apply, slope_def_module, sub_zero, smul_eq_mul]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * (θ (γ t) - θ (γ 0)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ 1 := ht.2.le
    have hLγ : L (γ t) ∈ Y := by
      have hconv_eq : L (γ t) = (1 - t) • L uBar + t • L u := by
        dsimp [γ]
        rw [map_add, map_smul, map_sub, sub_smul, one_smul, smul_sub]
        abel
      rw [hconv_eq]
      exact hY_conv hmin.1 hu (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
    have hle : θ (γ 0) ≤ θ (γ t) := by
      have hγ0 : γ 0 = uBar := by simp [γ]
      rw [hγ0]
      exact hmin.2 (γ t) hLγ
    exact mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr hle)
  have hnonneg : 0 ≤ fderiv ℝ θ uBar (u - uBar) := ge_of_tendsto htend hev
  have hgrad := (hθ uBar).hasGradientAt.hasFDerivAt.unique (hθ uBar).hasFDerivAt
  have hinner : ⟪gradient θ uBar, u - uBar⟫_ℝ = fderiv ℝ θ uBar (u - uBar) := by
    have h := DFunLike.congr_fun hgrad (u - uBar)
    rwa [InnerProductSpace.toDual_apply_apply] at h
  rw [hinner]
  exact hnonneg

/-- Existence of a Banach-dual KKT multiplier `ℓ : StrongDual ℝ E` for `min θ(u)` s.t.
`L u ∈ Y` under Slater's condition `∃ u₀, L u₀ ∈ interior Y` (line 1282). -/
theorem exists_banach_kkt_multiplier_of_slater {θ : U → ℝ} {L : U →L[ℝ] E} {Y : Set E}
    {uBar : U} (hY_conv : Convex ℝ Y) (hθ : Differentiable ℝ θ)
    (hmin : L uBar ∈ Y ∧ ∀ u : U, L u ∈ Y → θ uBar ≤ θ u)
    (hslater : ∃ u₀ : U, L u₀ ∈ interior Y) :
    ∃ ℓ : StrongDual ℝ E,
      (∀ v : U, ⟪gradient θ uBar, v⟫_ℝ + ℓ (L v) = 0) ∧
        (∀ ζ ∈ Y, 0 ≤ -ℓ (ζ - L uBar)) := by
  have hvi := gradient_sub_nonneg_of_convex_min hY_conv hθ hmin
  let g : U := gradient θ uBar
  let K₁ : Set (E × ℝ) :=
    {p : E × ℝ | ∃ (y : E) (u : U) (r : ℝ), y ∈ interior Y ∧ 0 < r ∧
      p = (y - L (u - uBar), ⟪g, u - uBar⟫_ℝ + r)}
  have hK₁_open : IsOpen K₁ := by
    have heq : K₁ = ⋃ u : U, (fun q : E × ℝ ↦ q + (-L (u - uBar), ⟪g, u - uBar⟫_ℝ)) ''
        (interior Y ×ˢ Set.Ioi (0 : ℝ)) := by
      ext p
      constructor
      · rintro ⟨y, u, r, hy, hr, rfl⟩
        refine Set.mem_iUnion.mpr ⟨u, (y, r), ⟨hy, hr⟩, ?_⟩
        apply Prod.ext <;> simp [sub_eq_add_neg, add_comm]
      · intro hp
        obtain ⟨u, q, ⟨hy, hr⟩, hq⟩ := Set.mem_iUnion.mp hp
        refine ⟨q.1, u, q.2, hy, hr, ?_⟩
        rw [← hq]
        apply Prod.ext <;> simp [sub_eq_add_neg, add_comm]
    rw [heq]
    refine isOpen_iUnion fun u ↦ ?_
    exact (Homeomorph.addRight (-L (u - uBar), ⟪g, u - uBar⟫_ℝ)).isOpen_image.mpr
      (isOpen_interior.prod isOpen_Ioi)
  have hK₁_conv : Convex ℝ K₁ := by
    rintro p₁ ⟨y₁, u₁, r₁, hy₁, hr₁, rfl⟩ p₂ ⟨y₂, u₂, r₂, hy₂, hr₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, a • u₁ + b • u₂, a * r₁ + b * r₂,
      hY_conv.interior hy₁ hy₂ ha hb hab, ?_, ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hr₂
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hr₁) (mul_nonneg hb hr₂.le)
    · have hu_comb : a • u₁ + b • u₂ - uBar = a • (u₁ - uBar) + b • (u₂ - uBar) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      apply Prod.ext
      · change a • (y₁ - L (u₁ - uBar)) + b • (y₂ - L (u₂ - uBar)) =
          a • y₁ + b • y₂ - L (a • u₁ + b • u₂ - uBar)
        rw [hu_comb, map_add, map_smul, map_smul, smul_sub, smul_sub]
        abel
      · change a * (⟪g, u₁ - uBar⟫_ℝ + r₁) + b * (⟪g, u₂ - uBar⟫_ℝ + r₂) =
          ⟪g, a • u₁ + b • u₂ - uBar⟫_ℝ + (a * r₁ + b * r₂)
        rw [hu_comb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        ring
  have hK₁_not : (L uBar, (0 : ℝ)) ∉ K₁ := by
    rintro ⟨y, u, r, hy, hr, h_eq⟩
    have hfst := congrArg Prod.fst h_eq
    dsimp at hfst
    rw [map_sub] at hfst
    have hL : L u = y := by
      have h1 := congrArg (· + (L u - L uBar)) hfst
      rw [sub_add_cancel] at h1
      calc L u = L uBar + (L u - L uBar) := by abel
        _ = y := h1
    have h0 : ⟪g, u - uBar⟫_ℝ + r = 0 := (congrArg Prod.snd h_eq).symm
    have hle : 0 ≤ ⟪g, u - uBar⟫_ℝ := hvi u (hL ▸ interior_subset hy)
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK₁_conv hK₁_open hK₁_not
  let ℓ₁ : StrongDual ℝ E := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let α₀ : ℝ := f (0, 1)
  have hf_eq : ∀ (e : E) (t : ℝ), f (e, t) = ℓ₁ e + α₀ * t := fun e t ↦ by
    have hsplit : (e, t) = ContinuousLinearMap.inl ℝ E ℝ e + t • ((0 : E), (1 : ℝ)) := by
      apply Prod.ext <;> simp
    conv_lhs => rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm t α₀]
    rfl
  obtain ⟨u₀, hu₀⟩ := hslater
  have hα₀_neg : α₀ < 0 := by
    let r₁ : ℝ := max (1 - ⟪g, u₀ - uBar⟫_ℝ) 1
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hr₁_ge : 1 ≤ ⟪g, u₀ - uBar⟫_ℝ + r₁ := by
      have hmax := le_max_left (1 - ⟪g, u₀ - uBar⟫_ℝ) 1
      linarith
    have hmem : (L uBar, ⟪g, u₀ - uBar⟫_ℝ + r₁) ∈ K₁ :=
      ⟨L u₀, u₀, r₁, hu₀, hr₁_pos, Prod.ext (by rw [map_sub]; abel) rfl⟩
    have hlt := hf _ hmem
    rw [hf_eq, hf_eq, mul_zero, add_zero] at hlt
    have hprod : α₀ * (⟪g, u₀ - uBar⟫_ℝ + r₁) < 0 := by linarith
    by_contra hge
    push Not at hge
    exact (mul_nonneg hge (by linarith)).not_gt hprod
  let ℓ : StrongDual ℝ E := (-α₀)⁻¹ • ℓ₁
  have hpos_α : 0 < -α₀ := neg_pos.mpr hα₀_neg
  have h_int : ∀ y ∈ interior Y, ∀ u : U, ℓ (y - L u) ≤ ⟪g, u - uBar⟫_ℝ := by
    intro y hy u
    have hbound : ℓ₁ (y - L u) ≤ (-α₀) * ⟪g, u - uBar⟫_ℝ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let r : ℝ := ε / (-α₀)
      have hr : 0 < r := div_pos hε hpos_α
      have hmem : (y - L (u - uBar), ⟪g, u - uBar⟫_ℝ + r) ∈ K₁ :=
        ⟨y, u, r, hy, hr, rfl⟩
      have hlt := hf _ hmem
      rw [hf_eq, hf_eq, mul_zero, add_zero, map_sub, map_sub, map_sub] at hlt
      have hαr : α₀ * r = -ε := by
        dsimp [r]
        rw [div_neg, mul_neg, ← mul_div_assoc, mul_div_cancel_left₀ _ hα₀_neg.ne]
      have hlt' : ℓ₁ y - (ℓ₁ (L u) - ℓ₁ (L uBar)) + α₀ * ⟪g, u - uBar⟫_ℝ + α₀ * r <
          ℓ₁ (L uBar) := by
        linarith
      rw [hαr] at hlt'
      have hℓsub : ℓ₁ (y - L u) = ℓ₁ y - ℓ₁ (L u) := map_sub ℓ₁ y (L u)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hpos_α).le
    have hinv : (-α₀)⁻¹ * ((-α₀) * ⟪g, u - uBar⟫_ℝ) = ⟪g, u - uBar⟫_ℝ := by
      rw [← mul_assoc, inv_mul_cancel₀ hpos_α.ne', one_mul]
    rw [hinv] at hmul
    rwa [show ℓ (y - L u) = (-α₀)⁻¹ * ℓ₁ (y - L u) from rfl]
  have h_all : ∀ ζ ∈ Y, ∀ u : U, ℓ (ζ - L u) ≤ ⟪g, u - uBar⟫_ℝ := by
    intro ζ hζ u
    by_contra hlt
    push Not at hlt
    let d : ℝ := ℓ (ζ - L u) - ⟪g, u - uBar⟫_ℝ
    have hd : 0 < d := sub_pos.mpr hlt
    let B : ℝ := ℓ (L u₀ - ζ)
    let ε : ℝ := min 1 (d / (2 * (|B| + 1)))
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    have hε_le : ε ≤ 1 := min_le_left _ _
    have hz_int : (1 - ε) • ζ + ε • L u₀ ∈ interior Y :=
      hY_conv.combo_self_interior_mem_interior hζ hu₀ (sub_nonneg.mpr hε_le) hε_pos
        (sub_add_cancel 1 ε)
    have h_step := h_int _ hz_int u
    have hsplit : (1 - ε) • ζ + ε • L u₀ - L u = (ζ - L u) + ε • (L u₀ - ζ) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hsplit, map_add, map_smul, smul_eq_mul] at h_step
    have hεB : ε * (-B) ≤ d / 2 := by
      have h1 : ε * (-B) ≤ ε * (|B| + 1) :=
        mul_le_mul_of_nonneg_left (le_trans (neg_le_abs B) (by linarith)) hε_pos.le
      have h2 : ε ≤ d / (2 * (|B| + 1)) := min_le_right _ _
      have h3 : ε * (|B| + 1) ≤ d / (2 * (|B| + 1)) * (|B| + 1) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 : d / (2 * (|B| + 1)) * (|B| + 1) = d / 2 := by
        have hnz : (|B| + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hnz]
      linarith
    linarith [h_step, hεB]
  refine ⟨ℓ, ?_, ?_⟩
  · intro v
    have h1 : ℓ (L v) ≤ -⟪g, v⟫_ℝ := by
      have h := h_all (L uBar) hmin.1 (uBar - v)
      rw [← map_sub L, sub_sub_cancel, sub_sub_cancel_left, inner_neg_right] at h
      exact h
    have h2 : ℓ (L (-v)) ≤ -⟪g, -v⟫_ℝ := by
      have h := h_all (L uBar) hmin.1 (uBar - (-v))
      rw [← map_sub L, sub_sub_cancel, sub_sub_cancel_left, inner_neg_right] at h
      exact h
    rw [map_neg, map_neg, inner_neg_right, neg_neg] at h2
    linarith
  · intro ζ hζ
    have h := h_all ζ hζ uBar
    rw [sub_self, inner_zero_right] at h
    linarith

end BanachSlaterAndHahnBanach

section RieszMarkovSignedDecomposition

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

private def posDomSet (ℓ : StrongDual ℝ C(K, ℝ)) (f : C_c(K, ℝ≥0)) : Set ℝ :=
  {r : ℝ | ∃ g : C(K, ℝ), (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ (f x : ℝ)) ∧ ℓ g = r}

omit [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] in
private lemma zero_mem_posDomSet (ℓ : StrongDual ℝ C(K, ℝ)) (f : C_c(K, ℝ≥0)) :
    (0 : ℝ) ∈ posDomSet ℓ f :=
  ⟨0, fun _ ↦ le_rfl, fun _ ↦ NNReal.coe_nonneg _, map_zero ℓ⟩

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] in
private lemma bddAbove_posDomSet (ℓ : StrongDual ℝ C(K, ℝ)) (f : C_c(K, ℝ≥0)) :
    BddAbove (posDomSet ℓ f) := by
  let fR : C(K, ℝ) := f.toReal.toContinuousMap
  have hfR_apply : ∀ x, fR x = (f x : ℝ) := fun x ↦ by simp [fR]
  refine ⟨‖ℓ‖ * ‖fR‖, ?_⟩
  rintro r ⟨g, hgnn, hgle, rfl⟩
  have hg_norm : ‖g‖ ≤ ‖fR‖ := (ContinuousMap.norm_le g (norm_nonneg fR)).mpr fun x ↦ by
    have hx_le : g x ≤ fR x := (hgle x).trans (hfR_apply x).symm.le
    rw [Real.norm_eq_abs, abs_of_nonneg (hgnn x)]
    exact hx_le.trans (le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm fR x))
  have h1 : ℓ g ≤ ‖ℓ g‖ := le_abs_self _
  have h2 : ‖ℓ g‖ ≤ ‖ℓ‖ * ‖g‖ := ℓ.le_opNorm g
  have h3 : ‖ℓ‖ * ‖g‖ ≤ ‖ℓ‖ * ‖fR‖ := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg ℓ)
  linarith

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] in
private lemma posPartVal_nonneg (ℓ : StrongDual ℝ C(K, ℝ)) (f : C_c(K, ℝ≥0)) :
    0 ≤ sSup (posDomSet ℓ f) :=
  le_csSup (bddAbove_posDomSet ℓ f) (zero_mem_posDomSet ℓ f)

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] in
private lemma posPartVal_add (ℓ : StrongDual ℝ C(K, ℝ)) (f₁ f₂ : C_c(K, ℝ≥0)) :
    sSup (posDomSet ℓ (f₁ + f₂)) = sSup (posDomSet ℓ f₁) + sSup (posDomSet ℓ f₂) := by
  apply le_antisymm
  · refine csSup_le ⟨0, zero_mem_posDomSet ℓ (f₁ + f₂)⟩ ?_
    rintro r ⟨g, hgnn, hgle, rfl⟩
    let f₁R : C(K, ℝ) := f₁.toReal.toContinuousMap
    have hf₁R : ∀ x, f₁R x = (f₁ x : ℝ) := fun x ↦ by simp [f₁R]
    let g₁ : C(K, ℝ) := ⟨fun x ↦ min (g x) (f₁R x), g.continuous.min f₁R.continuous⟩
    let g₂ : C(K, ℝ) := g - g₁
    have hg₁_nn : ∀ x, 0 ≤ g₁ x := fun x ↦ le_min (hgnn x) (by rw [hf₁R]; exact NNReal.coe_nonneg _)
    have hg₁_le : ∀ x, g₁ x ≤ (f₁ x : ℝ) := fun x ↦ by
      change min (g x) (f₁R x) ≤ (f₁ x : ℝ)
      rw [← hf₁R]; exact min_le_right _ _
    have hg₂_nn : ∀ x, 0 ≤ g₂ x := fun x ↦ sub_nonneg.mpr (min_le_left _ _)
    have hg₂_le : ∀ x, g₂ x ≤ (f₂ x : ℝ) := fun x ↦ by
      change g x - min (g x) (f₁R x) ≤ (f₂ x : ℝ)
      rw [hf₁R]
      have hf := hgle x
      change g x ≤ (f₁ x : ℝ) + (f₂ x : ℝ) at hf
      by_cases h : g x ≤ (f₁ x : ℝ)
      · rw [min_eq_left h, sub_self]; exact NNReal.coe_nonneg _
      · rw [min_eq_right (le_of_not_ge h)]; linarith
    have hsplit : g = g₁ + g₂ := by ext x; simp [g₂]
    have hℓ : ℓ g = ℓ g₁ + ℓ g₂ := by rw [hsplit, map_add]
    rw [hℓ]
    exact add_le_add
      (le_csSup (bddAbove_posDomSet ℓ f₁) ⟨g₁, hg₁_nn, hg₁_le, rfl⟩)
      (le_csSup (bddAbove_posDomSet ℓ f₂) ⟨g₂, hg₂_nn, hg₂_le, rfl⟩)
  · have hadd : ∀ r₁ ∈ posDomSet ℓ f₁, ∀ r₂ ∈ posDomSet ℓ f₂,
        r₁ + r₂ ≤ sSup (posDomSet ℓ (f₁ + f₂)) := by
      rintro r₁ ⟨g₁, hg₁_nn, hg₁_le, rfl⟩ r₂ ⟨g₂, hg₂_nn, hg₂_le, rfl⟩
      refine le_csSup (bddAbove_posDomSet ℓ (f₁ + f₂)) ⟨g₁ + g₂,
        fun x ↦ add_nonneg (hg₁_nn x) (hg₂_nn x),
        fun x ↦ by change g₁ x + g₂ x ≤ (f₁ x : ℝ) + (f₂ x : ℝ); linarith [hg₁_le x, hg₂_le x],
        map_add ℓ g₁ g₂⟩
    have h1 : ∀ r₁ ∈ posDomSet ℓ f₁,
        r₁ + sSup (posDomSet ℓ f₂) ≤ sSup (posDomSet ℓ (f₁ + f₂)) := fun r₁ hr₁ ↦ by
      have hle : sSup (posDomSet ℓ f₂) ≤ sSup (posDomSet ℓ (f₁ + f₂)) - r₁ :=
        csSup_le ⟨0, zero_mem_posDomSet ℓ f₂⟩ fun r₂ hr₂ ↦ by linarith [hadd r₁ hr₁ r₂ hr₂]
      linarith
    have h2 : sSup (posDomSet ℓ f₁) ≤ sSup (posDomSet ℓ (f₁ + f₂)) - sSup (posDomSet ℓ f₂) :=
      csSup_le ⟨0, zero_mem_posDomSet ℓ f₁⟩ fun r₁ hr₁ ↦ by linarith [h1 r₁ hr₁]
    linarith

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] in
private lemma posPartVal_smul (ℓ : StrongDual ℝ C(K, ℝ)) (c : ℝ≥0) (f : C_c(K, ℝ≥0)) :
    sSup (posDomSet ℓ (c • f)) = (c : ℝ) * sSup (posDomSet ℓ f) := by
  rcases eq_or_lt_of_le c.coe_nonneg with hc0 | hc_pos
  · have hc : c = 0 := NNReal.coe_injective hc0.symm
    subst hc
    rw [zero_smul, NNReal.coe_zero, zero_mul]
    apply le_antisymm
    · refine csSup_le ⟨0, zero_mem_posDomSet ℓ 0⟩ ?_
      rintro r ⟨g, hgnn, hgle, rfl⟩
      have hg0 : g = 0 := by
        ext x; exact le_antisymm (by simpa using hgle x) (hgnn x)
      simp [hg0]
    · exact posPartVal_nonneg ℓ 0
  · apply le_antisymm
    · refine csSup_le ⟨0, zero_mem_posDomSet ℓ (c • f)⟩ ?_
      rintro r ⟨g, hgnn, hgle, rfl⟩
      have hcinv : 0 < (c : ℝ)⁻¹ := inv_pos.mpr hc_pos
      let g' : C(K, ℝ) := (c : ℝ)⁻¹ • g
      have hg' : ℓ g' ∈ posDomSet ℓ f :=
        ⟨g', fun x ↦ mul_nonneg hcinv.le (hgnn x), fun x ↦ by
          change (c : ℝ)⁻¹ * g x ≤ (f x : ℝ)
          have hgx : g x ≤ (c : ℝ) * (f x : ℝ) := by simpa using hgle x
          calc (c : ℝ)⁻¹ * g x ≤ (c : ℝ)⁻¹ * ((c : ℝ) * (f x : ℝ)) :=
                mul_le_mul_of_nonneg_left hgx hcinv.le
            _ = (f x : ℝ) := by field_simp [hc_pos.ne'], rfl⟩
      have hle := le_csSup (bddAbove_posDomSet ℓ f) hg'
      rw [map_smul, smul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
    · have hle : sSup (posDomSet ℓ f) ≤ (c : ℝ)⁻¹ * sSup (posDomSet ℓ (c • f)) := by
        refine csSup_le ⟨0, zero_mem_posDomSet ℓ f⟩ ?_
        rintro r ⟨g, hgnn, hgle, rfl⟩
        have hcg : ℓ ((c : ℝ) • g) ∈ posDomSet ℓ (c • f) :=
          ⟨(c : ℝ) • g, fun x ↦ mul_nonneg hc_pos.le (hgnn x), fun x ↦ by
            change (c : ℝ) * g x ≤ ((c • f) x : ℝ)
            simpa using mul_le_mul_of_nonneg_left (hgle x) hc_pos.le, rfl⟩
        have h1 := le_csSup (bddAbove_posDomSet ℓ (c • f)) hcg
        rw [map_smul, smul_eq_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc_pos).le
        rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h2
      have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

/-- Jordan-type Riesz–Markov–Kakutani representation for any continuous linear functional
`ℓ : StrongDual ℝ C(K, ℝ)` on a compact Hausdorff Borel space `K`: there exist finite regular
positive Borel measures `μ⁺, μ⁻ : Measure K` (and hence the signed Borel measure
`μ⁺.toSignedMeasure - μ⁻.toSignedMeasure : SignedMeasure K`) such that
`ℓ f = ∫ x, f x ∂μ⁺ - ∫ x, f x ∂μ⁻` for every `f : C(K, ℝ)`. -/
theorem exists_regular_measures_of_strongDual_continuousMap (ℓ : StrongDual ℝ C(K, ℝ)) :
    ∃ (μPos μNeg : Measure K),
      IsFiniteMeasure μPos ∧ IsFiniteMeasure μNeg ∧ μPos.Regular ∧ μNeg.Regular ∧
      ∀ f : C(K, ℝ), ℓ f = ∫ x, f x ∂μPos - ∫ x, f x ∂μNeg := by
  let Λ₀ : C_c(K, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 :=
    { toFun := fun f ↦ ⟨sSup (posDomSet ℓ f), posPartVal_nonneg ℓ f⟩
      map_add' := fun f₁ f₂ ↦ NNReal.eq (posPartVal_add ℓ f₁ f₂)
      map_smul' := fun c f ↦ NNReal.eq (posPartVal_smul ℓ c f) }
  let ΛPos : C_c(K, ℝ) →ₚ[ℝ] ℝ := CompactlySupportedContinuousMap.toRealPositiveLinear Λ₀
  have hℓ_le_pos : ∀ f : C_c(K, ℝ), (∀ x, 0 ≤ f x) → ℓ f.toContinuousMap ≤ ΛPos f := by
    intro f hf_nn
    have hf_eq : f.nnrealPart.toReal = f := by
      ext x; simp [hf_nn x]
    have hΛ_eq : ΛPos f = sSup (posDomSet ℓ f.nnrealPart) := by
      conv_lhs => rw [← hf_eq]
      rw [eq_toRealPositiveLinear_toReal]
      rfl
    rw [hΛ_eq]
    refine le_csSup (bddAbove_posDomSet ℓ f.nnrealPart) ⟨f.toContinuousMap, hf_nn, fun x ↦ ?_, rfl⟩
    simp [hf_nn x]
  let ΛNeg : C_c(K, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f ↦ ΛPos f - ℓ f.toContinuousMap
      map_add' := fun f₁ f₂ ↦ by
        have htc : (f₁ + f₂).toContinuousMap = f₁.toContinuousMap + f₂.toContinuousMap := by
          ext x; rfl
        rw [map_add, htc, map_add]; ring
      map_smul' := fun c f ↦ by
        have htc : (c • f).toContinuousMap = c • f.toContinuousMap := by
          ext x; rfl
        rw [RingHom.id_apply, map_smul, htc, map_smul, smul_eq_mul, smul_eq_mul]; ring }
    (fun f hf ↦ sub_nonneg.mpr (hℓ_le_pos f hf))
  let μPos : Measure K := RealRMK.rieszMeasure ΛPos
  let μNeg : Measure K := RealRMK.rieszMeasure ΛNeg
  refine ⟨μPos, μNeg, inferInstance, inferInstance, RealRMK.regular_rieszMeasure ΛPos,
    RealRMK.regular_rieszMeasure ΛNeg, fun f ↦ ?_⟩
  let fc : C_c(K, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
  have h1 : ∫ x, f x ∂μPos = ΛPos fc := RealRMK.integral_rieszMeasure ΛPos fc
  have h2 : ∫ x, f x ∂μNeg = ΛNeg fc := RealRMK.integral_rieszMeasure ΛNeg fc
  have hΛNeg : ΛNeg fc = ΛPos fc - ℓ f := rfl
  rw [h1, h2, hΛNeg]
  ring

end RieszMarkovSignedDecomposition

section ContinuousEllipticStateMultiplier

/-- Margin interiority criterion for `continuousStateBoxSet Ω a b`: if `y : C(closure Ω, ℝ)`
satisfies `a x + δ ≤ y x ≤ b x - δ` a.e. on `Ω` for some `δ > 0`, then
`y ∈ interior (continuousStateBoxSet Ω a b)`. -/
theorem mem_interior_continuousStateBoxSet_of_margin {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {a b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {y : C(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hlo : ∀ᵐ x ∂volume, ∀ hx : x ∈ (Omega : Set _), a x + δ ≤ y ⟨x, subset_closure hx⟩)
    (hhi : ∀ᵐ x ∂volume, ∀ hx : x ∈ (Omega : Set _), y ⟨x, subset_closure hx⟩ ≤ b x - δ) :
    let _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
    y ∈ interior (continuousStateBoxSet Omega a b) := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  refine mem_interior.mpr ⟨Metric.ball y δ, fun z hz ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hδ⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hpt : ∀ x : closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      |z x - y x| ≤ ‖z - y‖ := fun x ↦
    (Real.norm_eq_abs _).symm ▸ ContinuousMap.norm_coe_le_norm (z - y) x
  rw [mem_continuousStateBoxSet_iff]
  refine ⟨?_, ?_⟩
  · filter_upwards [hlo] with x hx_lo hxO
    have hbd := abs_le.mp ((hpt ⟨x, subset_closure hxO⟩).trans hz.le)
    linarith [hx_lo hxO, hbd.1]
  · filter_upwards [hhi] with x hx_hi hxO
    have hbd := abs_le.mp ((hpt ⟨x, subset_closure hxO⟩).trans hz.le)
    linarith [hx_hi hxO, hbd.2]

/-- Section 5.1 continuous-setting Robinson condition and measure-space multiplier existence under
Slater's condition (line 1282): on a bounded convex open planar domain `Ω ⊆ ℝ²`, if Slater's
condition holds (`∃ u₀, poissonContinuousOp Ω u₀ ∈ interior (continuousStateBoxSet Ω a b)`), then
Robinson's condition holds in `C(closure Ω, ℝ)` at the unique optimal state `L₁ uBar`, there exists
a dual KKT multiplier `ℓ ∈ StrongDual ℝ C(closure Ω, ℝ)`, and `ℓ` is represented by regular finite
Borel measures `μ⁺, μ⁻ : Measure ↥(closure Ω)` (forming the regular signed Borel measure
`μ⁺.toSignedMeasure - μ⁻.toSignedMeasure : SignedMeasure ↥(closure Ω)`). -/
theorem exists_continuous_elliptic_ocp_multiplier_of_slater
    (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_conv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (yd : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    {α : ℝ} (hα : 0 < α) (a b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hslater : let _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
        isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
      ∃ u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))),
        poissonContinuousOp Omega hOmega_bdd hOmega_conv u₀ ∈
          interior (continuousStateBoxSet (n := 1) Omega a b)) :
    let _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
    let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
    let L₁ := poissonContinuousOp Omega hOmega_bdd hOmega_conv
    let ι₁ := continuousToL2Op (n := 1) Omega hOmega_bdd
    let Yad₁ := continuousStateBoxSet (n := 1) Omega a b
    let θ₁ := ocpReducedObj L₁ ι₁ yd α
    ∃ uBar : Lp ℝ 2 μ,
      L₁ uBar ∈ Yad₁ ∧
      (∀ u : Lp ℝ 2 μ, L₁ u ∈ Yad₁ → θ₁ uBar ≤ θ₁ u) ∧
      IsBanachRobinsonCondition L₁ (L₁ uBar) Yad₁ ∧
      ∃ (ℓ : StrongDual ℝ C(closure (Omega : Set (EuclideanSpace ℝ (Fin 2))), ℝ))
        (μPos μNeg : Measure ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin 2))))),
        IsFiniteMeasure μPos ∧ IsFiniteMeasure μNeg ∧ μPos.Regular ∧ μNeg.Regular ∧
        (∀ f : C(closure (Omega : Set (EuclideanSpace ℝ (Fin 2))), ℝ),
          ℓ f = ∫ x, f x ∂μPos - ∫ x, f x ∂μNeg) ∧
        (∀ v : Lp ℝ 2 μ, ⟪gradient θ₁ uBar, v⟫_ℝ + ℓ (L₁ v) = 0) ∧
        (∀ ζ ∈ Yad₁, 0 ≤ -ℓ (ζ - L₁ uBar)) ∧
        (∀ v : Lp ℝ 2 μ,
          ⟪gradient θ₁ uBar, v⟫_ℝ + (∫ x, L₁ v x ∂μPos - ∫ x, L₁ v x ∂μNeg) = 0) ∧
        (∀ ζ ∈ Yad₁,
          0 ≤ -(∫ x, (ζ - L₁ uBar) x ∂μPos - ∫ x, (ζ - L₁ uBar) x ∂μNeg)) := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let L₂ := poissonSolutionOp (n := 1) Omega hOmega_bdd
  let L₁ := poissonContinuousOp Omega hOmega_bdd hOmega_conv
  let ι₁ := continuousToL2Op (n := 1) Omega hOmega_bdd
  let Yad₁ := continuousStateBoxSet (n := 1) Omega a b
  let θ₁ := ocpReducedObj L₁ ι₁ yd α
  obtain ⟨u₀, hu₀_int⟩ := hslater
  have hfeas : (L₂ ⁻¹' lpBoxSet μ a b).Nonempty := ⟨u₀,
    (poissonContinuousOp_mem_continuousStateBoxSet_iff Omega hOmega_bdd hOmega_conv a b u₀).mp
      (interior_subset hu₀_int)⟩
  obtain ⟨uBar, ⟨-, huBarFeas₁, huBarOpt₁, -, -⟩, -⟩ :=
    elliptic_ocp_minimizer_coincides_continuous_and_l2 Omega hOmega_bdd hOmega_conv yd hα a b hfeas
  have hmin : L₁ uBar ∈ Yad₁ ∧ ∀ u : Lp ℝ 2 μ, L₁ u ∈ Yad₁ → θ₁ uBar ≤ θ₁ u :=
    ⟨huBarFeas₁, fun u hu ↦ by
      simpa only [θ₁, ocpReducedObj_def] using huBarOpt₁ u hu⟩
  have hrob : IsBanachRobinsonCondition L₁ (L₁ uBar) Yad₁ :=
    isBanachRobinsonCondition_of_slater huBarFeas₁ ⟨u₀, hu₀_int⟩
  obtain ⟨ℓ, hstat, hdual⟩ := exists_banach_kkt_multiplier_of_slater
    (convex_continuousStateBoxSet (n := 1) Omega hOmega_bdd a b)
    (differentiable_ocpReducedObj L₁ ι₁ yd α) hmin ⟨u₀, hu₀_int⟩
  obtain ⟨μPos, μNeg, hfinP, hfinN, hregP, hregN, hrepr⟩ :=
    exists_regular_measures_of_strongDual_continuousMap ℓ
  refine ⟨uBar, hmin.1, hmin.2, hrob, ℓ, μPos, μNeg, hfinP, hfinN, hregP, hregN, hrepr,
    hstat, hdual, fun v ↦ ?_, fun ζ hζ ↦ ?_⟩
  · rw [← hrepr (L₁ v)]; exact hstat v
  · rw [← hrepr (ζ - L₁ uBar)]; exact hdual ζ hζ

end ContinuousEllipticStateMultiplier

end

end

end Papers.arxiv_2306_03261
