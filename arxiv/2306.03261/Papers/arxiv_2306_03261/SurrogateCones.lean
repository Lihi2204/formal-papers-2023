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
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Tangent, Weak Tangent, Linearizing, and Polar Cones in Hilbert Spaces

Topological, convexity, duality, and first-order optimality relations among sequential tangent
cones, weak sequential tangent cones, linearizing cones, closed-target linearizing cones, and polar
cones for constrained optimization and variational inequalities in real Hilbert spaces.

## Main declarations

- `Papers.arxiv_2306_03261.isClosed_seqTangentCone`: closedness of the sequential tangent cone.
- `Papers.arxiv_2306_03261.seqTangentCone_subset_weakSeqTangentCone`: inclusion of the sequential
  tangent cone into the weak sequential tangent cone.
- `Papers.arxiv_2306_03261.closure_linearizingCone_eq_seqTangentCone` and
  `Papers.arxiv_2306_03261.seqTangentCone_eq_weakSeqTangentCone_of_linear`: equality of the
  closed linearizing cone, sequential tangent cone, and weak sequential tangent cone under a
  continuous linear constraint map.
- `Papers.arxiv_2306_03261.neg_gradient_mem_polarCone_weakSeqTangentCone`: first-order necessary
  optimality condition `-∇f(uStar) ∈ T_w(M, uStar)°` at a local constrained minimizer.
- `Papers.arxiv_2306_03261.neg_mem_polarCone_weakSeqTangentCone_of_variational_ineq`: polar-cone
  reformulation of variational inequalities on the weak sequential tangent cone.
- `Papers.arxiv_2306_03261.weakSeqTangentCone_subset_closedLinearizingCone` and
  `Papers.arxiv_2306_03261.polarCone_closedLinearizingCone_subset`: inclusion of the weak
  sequential tangent cone into the closed-target linearizing cone and dual polar inclusion.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), Section 2.1–2.3: `eq:LC` (Eq. 2.3), `eq:dual_cone`
  (Eq. 2.4), Lemma 2.1 (`lem:TL_L`, Eq. 2.5), `eq:GO_FO` (Eq. 2.6), `eq:VI` (Eq. 2.7), and
  `eq:L_sub_T` (Eq. 2.14); see `README.md#formalization-notes` regarding `closedLinearizingCone`
  versus `linearizingCone` when the radial cone of `K - G(uStar)` is not closed.
-/

namespace Papers.arxiv_2306_03261

open Filter Topology InnerProductSpace Set

public section

section BasicConeProperties

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Inclusion of the sequential tangent cone `T(M, uBar)` into the weak sequential tangent cone
`T_w(M, uBar)`. -/
theorem seqTangentCone_subset_weakSeqTangentCone (M : Set U) (uBar : U) :
    seqTangentCone M uBar ⊆ weakSeqTangentCone M uBar := by
  intro v hv
  rw [mem_seqTangentCone_iff] at hv
  rw [mem_weakSeqTangentCone_iff]
  obtain ⟨u, t, hu, ht, hu_lim, ht_lim, hv_lim⟩ := hv
  exact ⟨u, t, hu, ht, hu_lim, ht_lim, fun w ↦ hv_lim.inner tendsto_const_nhds⟩

/-- Closedness of the sequential tangent cone `T(M, uBar)` via diagonal sequence extraction. -/
theorem isClosed_seqTangentCone (M : Set U) (uBar : U) :
    IsClosed (seqTangentCone M uBar) := by
  rw [← closure_subset_iff_isClosed]
  intro v hv
  have happrox : ∀ k : ℕ, ∃ (u : U) (t : ℝ),
      u ∈ M ∧ 0 < t ∧ ‖u - uBar‖ < 1 / ((k : ℝ) + 1) ∧
      t < 1 / ((k : ℝ) + 1) ∧ ‖t⁻¹ • (u - uBar) - v‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hv (ε / 2) (half_pos hε)
    rw [dist_eq_norm, norm_sub_rev] at hy_dist
    rw [mem_seqTangentCone_iff] at hy_mem
    obtain ⟨u, t, hu, ht, hu_lim, ht_lim, hy_lim⟩ := hy_mem
    have hev1 : ∀ᶠ m in atTop, ‖u m - uBar‖ < ε := by
      have h := tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
      exact (tendsto_order.mp h).2 ε hε
    have hev2 : ∀ᶠ m in atTop, t m < ε := (tendsto_order.mp ht_lim).2 ε hε
    have hev3 : ∀ᶠ m in atTop, ‖(t m)⁻¹ • (u m - uBar) - y‖ < ε / 2 := by
      have h := tendsto_iff_norm_sub_tendsto_zero.mp hy_lim
      exact (tendsto_order.mp h).2 (ε / 2) (half_pos hε)
    obtain ⟨m, hm1, hm2, hm3⟩ := (hev1.and (hev2.and hev3)).exists
    refine ⟨u m, t m, hu m, ht m, hm1, hm2, ?_⟩
    calc
      ‖(t m)⁻¹ • (u m - uBar) - v‖
          = ‖((t m)⁻¹ • (u m - uBar) - y) + (y - v)‖ := by congr 1; abel
      _ ≤ ‖(t m)⁻¹ • (u m - uBar) - y‖ + ‖y - v‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hm3 hy_dist
      _ = ε := add_halves ε
  choose u t hu ht hu_bound ht_bound hv_bound using happrox
  rw [mem_seqTangentCone_iff]
  have hzero : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, t, hu, ht, ?_, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hu_bound k).le) hzero
  · exact squeeze_zero (fun k ↦ (ht k).le) (fun k ↦ (ht_bound k).le) hzero
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hv_bound k).le) hzero

end BasicConeProperties

section LinearizingAndLinearCones

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma convex_radialCone {K : Set X} (hK : Convex ℝ K) (ζ₀ : X) :
    Convex ℝ {z : X | ∃ (t : ℝ) (ζ : X), 0 < t ∧ ζ ∈ K ∧ z = t • (ζ - ζ₀)} := by
  rintro z₁ ⟨t₁, ζ₁, ht₁, hζ₁, rfl⟩ z₂ ⟨t₂, ζ₂, ht₂, hζ₂, rfl⟩ a b ha hb hab
  let s : ℝ := a * t₁ + b * t₂
  have hs : 0 < s := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · dsimp [s]
      simp only [zero_add] at hab
      rw [zero_mul, zero_add, hab, one_mul]
      exact ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' ht₁) (mul_nonneg hb ht₂.le)
  let α : ℝ := a * t₁ / s
  let β : ℝ := b * t₂ / s
  have hα : 0 ≤ α := div_nonneg (mul_nonneg ha ht₁.le) hs.le
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb ht₂.le) hs.le
  have hαβ : α + β = 1 := by
    dsimp [α, β]
    rw [← add_div, div_self hs.ne']
  refine ⟨s, α • ζ₁ + β • ζ₂, hs, hK hζ₁ hζ₂ hα hβ hαβ, ?_⟩
  have hmul1 : s • (α • ζ₁) = (a * t₁) • ζ₁ := by
    rw [smul_smul, mul_div_cancel₀ _ hs.ne']
  have hmul2 : s • (β • ζ₂) = (b * t₂) • ζ₂ := by
    rw [smul_smul, mul_div_cancel₀ _ hs.ne']
  calc
    a • (t₁ • (ζ₁ - ζ₀)) + b • (t₂ • (ζ₂ - ζ₀))
        = (a * t₁) • ζ₁ + (b * t₂) • ζ₂ - s • ζ₀ := by
          simp only [s, smul_sub, smul_smul, add_smul]
          abel
    _ = s • (α • ζ₁) + s • (β • ζ₂) - s • ζ₀ := by rw [hmul1, hmul2]
    _ = s • (α • ζ₁ + β • ζ₂ - ζ₀) := by rw [← smul_add, ← smul_sub]

/-- Characterization of `linearizingCone G K uBar` as the preimage under `fderiv ℝ G uBar` of the
positive radial cone `{t • (ζ - G uBar) | t > 0, ζ ∈ K}`. -/
theorem linearizingCone_eq_preimage_radialCone (G : U → X) (K : Set X) (uBar : U) :
    linearizingCone G K uBar =
      (fderiv ℝ G uBar) ⁻¹' {z : X | ∃ (t : ℝ) (ζ : X), 0 < t ∧ ζ ∈ K ∧ z = t • (ζ - G uBar)} := by
  ext w
  rw [mem_linearizingCone_iff, Set.mem_preimage, Set.mem_ofPred]
  constructor
  · rintro ⟨t, v, ht, hv, rfl⟩
    refine ⟨t, G uBar + fderiv ℝ G uBar v, ht, hv, ?_⟩
    rw [map_smul, add_sub_cancel_left]
  · rintro ⟨t, ζ, ht, hζ, hw⟩
    refine ⟨t, t⁻¹ • w, ht, ?_, smul_inv_smul₀ ht.ne' w |>.symm⟩
    rw [map_smul, hw, inv_smul_smul₀ ht.ne', add_sub_cancel]
    exact hζ

/-- Convexity of `linearizingCone G K uBar` whenever `K` is convex. -/
theorem convex_linearizingCone (G : U → X) {K : Set X} (hK : Convex ℝ K) (uBar : U) :
    Convex ℝ (linearizingCone G K uBar) := by
  rw [linearizingCone_eq_preimage_radialCone]
  exact (convex_radialCone hK (G uBar)).linear_preimage (fderiv ℝ G uBar).toLinearMap

/-- Inclusion of `linearizingCone G K uBar` into `closedLinearizingCone G K uBar`. -/
theorem linearizingCone_subset_closedLinearizingCone (G : U → X) (K : Set X) (uBar : U) :
    linearizingCone G K uBar ⊆ closedLinearizingCone G K uBar := by
  rw [linearizingCone_eq_preimage_radialCone, closedLinearizingCone_def]
  exact preimage_mono subset_closure

/-- Closedness of `closedLinearizingCone G K uBar` in `U`. -/
theorem isClosed_closedLinearizingCone (G : U → X) (K : Set X) (uBar : U) :
    IsClosed (closedLinearizingCone G K uBar) := by
  rw [closedLinearizingCone_def]
  exact isClosed_closure.preimage (fderiv ℝ G uBar).continuous

/-- Inclusion `closure (linearizingCone G K uBar) ⊆ closedLinearizingCone G K uBar`. -/
theorem closure_linearizingCone_subset_closedLinearizingCone (G : U → X) (K : Set X) (uBar : U) :
    closure (linearizingCone G K uBar) ⊆ closedLinearizingCone G K uBar :=
  closure_minimal (linearizingCone_subset_closedLinearizingCone G K uBar)
    (isClosed_closedLinearizingCone G K uBar)

/-- Equality `closedLinearizingCone G K uBar = linearizingCone G K uBar` when the positive radial
cone `{t • (ζ - G uBar) | t > 0, ζ ∈ K}` is closed in `X`. -/
theorem closedLinearizingCone_eq_linearizingCone_of_isClosed {G : U → X} {K : Set X} {uBar : U}
    (hcl : IsClosed {z : X | ∃ (t : ℝ) (ζ : X), 0 < t ∧ ζ ∈ K ∧ z = t • (ζ - G uBar)}) :
    closedLinearizingCone G K uBar = linearizingCone G K uBar := by
  rw [closedLinearizingCone_def, hcl.closure_eq, linearizingCone_eq_preimage_radialCone]
  rfl

/-- Equality `closure (linearizingCone G K uBar) = seqTangentCone (G ⁻¹' K) uBar` for a continuous
linear operator `G : U →L[ℝ] X` and convex target set `K` at a feasible point `uBar`. -/
theorem closure_linearizingCone_eq_seqTangentCone (G : U →L[ℝ] X) {K : Set X} {uBar : U}
    (hK_conv : Convex ℝ K) (huBar : uBar ∈ G ⁻¹' K) :
    closure (linearizingCone G K uBar) = seqTangentCone (G ⁻¹' K) uBar := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (isClosed_seqTangentCone (G ⁻¹' K) uBar)
    intro w hw
    rw [mem_linearizingCone_iff] at hw
    obtain ⟨t₀, v₀, ht₀, hv₀, rfl⟩ := hw
    rw [G.fderiv] at hv₀
    rw [mem_seqTangentCone_iff]
    let s : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hs_lim : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨fun n ↦ uBar + s n • v₀, fun n ↦ s n / t₀, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      rw [Set.mem_preimage]
      have hs0 : 0 ≤ s n := by dsimp [s]; positivity
      have hs1 : s n ≤ 1 := by
        dsimp [s]
        rw [one_div]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hmem := hK_conv huBar hv₀ (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 (s n))
      have heq : (1 - s n) • G uBar + s n • (G uBar + G v₀) = G (uBar + s n • v₀) := by
        rw [map_add, map_smul, sub_smul, one_smul, smul_add]
        abel
      rwa [← heq]
    · intro n
      dsimp [s]
      positivity
    · have hsmul : Tendsto (fun n ↦ s n • v₀) atTop (𝓝 0) := by
        simpa using hs_lim.smul_const v₀
      simpa using (tendsto_const_nhds (x := uBar)).add hsmul
    · simpa [div_eq_mul_inv] using hs_lim.mul_const t₀⁻¹
    · have hconst : (fun n : ℕ ↦ (s n / t₀)⁻¹ • (uBar + s n • v₀ - uBar)) = fun _ ↦ t₀ • v₀ := by
        ext n
        have hs_ne : s n ≠ 0 := by dsimp [s]; positivity
        rw [add_sub_cancel_left, inv_div, div_eq_mul_inv, smul_smul, mul_assoc,
          inv_mul_cancel₀ hs_ne, mul_one]
      rw [hconst]
      exact tendsto_const_nhds
  · intro v hv
    rw [mem_seqTangentCone_iff] at hv
    obtain ⟨u, t, hu, ht, _, _, hv_lim⟩ := hv
    refine mem_closure_of_tendsto hv_lim (Eventually.of_forall fun n ↦ ?_)
    rw [mem_linearizingCone_iff]
    refine ⟨(t n)⁻¹, u n - uBar, inv_pos.mpr (ht n), ?_, rfl⟩
    rw [G.fderiv, ← map_add, add_sub_cancel]
    exact hu n

/-- Equality `seqTangentCone (G ⁻¹' K) uBar = weakSeqTangentCone (G ⁻¹' K) uBar` in a real Hilbert
space when `G : U →L[ℝ] X` is continuous linear, `K` is convex, and `uBar ∈ G ⁻¹' K`. -/
theorem seqTangentCone_eq_weakSeqTangentCone_of_linear [CompleteSpace U] (G : U →L[ℝ] X)
    {K : Set X} {uBar : U} (hK_conv : Convex ℝ K) (huBar : uBar ∈ G ⁻¹' K) :
    seqTangentCone (G ⁻¹' K) uBar = weakSeqTangentCone (G ⁻¹' K) uBar := by
  apply Subset.antisymm (seqTangentCone_subset_weakSeqTangentCone (G ⁻¹' K) uBar)
  rw [← closure_linearizingCone_eq_seqTangentCone G hK_conv huBar]
  intro v hv
  by_contra hv_not_mem
  have hC_conv : Convex ℝ (closure (linearizingCone G K uBar)) :=
    (convex_linearizingCone G hK_conv uBar).closure
  obtain ⟨φ, α, hφv, hφC⟩ :=
    geometric_hahn_banach_point_closed hC_conv isClosed_closure hv_not_mem
  rw [mem_weakSeqTangentCone_iff] at hv
  obtain ⟨u, t, hu, ht, _, _, hw_lim⟩ := hv
  let z : U := (toDual ℝ U).symm φ
  have hφ_eq : ∀ x : U, φ x = ⟪x, z⟫_ℝ := fun x ↦ by
    have h := DFunLike.congr_fun ((toDual ℝ U).apply_symm_apply φ) x
    rw [← h, toDual_apply_apply, real_inner_comm]
  have hmem_C : ∀ n : ℕ, (t n)⁻¹ • (u n - uBar) ∈ closure (linearizingCone G K uBar) := by
    intro n
    apply subset_closure
    rw [mem_linearizingCone_iff]
    refine ⟨(t n)⁻¹, u n - uBar, inv_pos.mpr (ht n), ?_, rfl⟩
    rw [G.fderiv, ← map_add, add_sub_cancel]
    exact hu n
  have hlim : Tendsto (fun n ↦ φ ((t n)⁻¹ • (u n - uBar))) atTop (𝓝 (φ v)) := by
    simp_rw [hφ_eq]
    exact hw_lim z
  have hge : α ≤ φ v := ge_of_tendsto' hlim fun n ↦ (hφC _ (hmem_C n)).le
  linarith

end LinearizingAndLinearCones

section FirstOrderAndGouldTolle

variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma exists_pos_norm_le_of_weak_convergent {w : ℕ → U} {v : U}
    (hw : ∀ z : U, Tendsto (fun n ↦ ⟪w n, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖w n‖ ≤ B := by
  let g : ℕ → U →L[ℝ] ℝ := fun n ↦ innerSL ℝ (w n)
  have hpointwise : ∀ z : U, ∃ C : ℝ, ∀ n : ℕ, ‖g n z‖ ≤ C := by
    intro z
    have hnorm : Tendsto (fun n ↦ ‖g n z‖) atTop (𝓝 ‖⟪v, z⟫_ℝ‖) := (hw z).norm
    have hev : ∀ᶠ n in atTop, ‖g n z‖ < ‖⟪v, z⟫_ℝ‖ + 1 :=
      (tendsto_order.mp hnorm).2 _ (lt_add_one _)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨‖⟪v, z⟫_ℝ‖ + 1 + ∑ k ∈ Finset.range N, ‖g k z‖, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have hsum : 0 ≤ ∑ k ∈ Finset.range N, ‖g k z‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith [hN n hn]
    · push Not at hn
      have hle : ‖g n z‖ ≤ ∑ k ∈ Finset.range N, ‖g k z‖ :=
        Finset.single_le_sum (f := fun k ↦ ‖g k z‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hn)
      have hnn : 0 ≤ ‖⟪v, z⟫_ℝ‖ + 1 := by positivity
      linarith
  obtain ⟨C', hC'⟩ := banach_steinhaus hpointwise
  let B : ℝ := max C' 1
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_right C' 1), fun n ↦ ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg (w n)) with h0 | hpos
  · linarith [lt_of_lt_of_le zero_lt_one (le_max_right C' 1)]
  · have hsq : ‖w n‖ * ‖w n‖ ≤ B * ‖w n‖ := by
      calc
        ‖w n‖ * ‖w n‖ = ‖w n‖ ^ 2 := (sq ‖w n‖).symm
        _ = ⟪w n, w n⟫_ℝ := (real_inner_self_eq_norm_sq (w n)).symm
        _ ≤ ‖g n (w n)‖ := by
          dsimp [g]
          exact le_abs_self _
        _ ≤ ‖g n‖ * ‖w n‖ := (g n).le_opNorm (w n)
        _ ≤ C' * ‖w n‖ := mul_le_mul_of_nonneg_right (hC' n) hpos.le
        _ ≤ B * ‖w n‖ := mul_le_mul_of_nonneg_right (le_max_left C' 1) hpos.le
    exact le_of_mul_le_mul_right hsq hpos

/-- First-order necessary optimality condition `-∇f(uStar) ∈ T_w(M, uStar)°` at a local minimizer
`uStar` of `f` on `M` in a real Hilbert space. -/
theorem neg_gradient_mem_polarCone_weakSeqTangentCone {f : U → ℝ} {M : Set U} {uStar : U}
    (hf : DifferentiableAt ℝ f uStar) (hmin : IsLocalMinOn f M uStar) :
    -gradient f uStar ∈ Optimization.polarCone (weakSeqTangentCone M uStar) := by
  rw [Optimization.mem_polarCone_iff]
  intro v hv
  rw [inner_neg_left]
  by_contra hlt
  push Not at hlt
  have hgrad_lt : ⟪v, gradient f uStar⟫_ℝ < 0 := by
    rw [real_inner_comm]
    linarith
  let ε : ℝ := -⟪v, gradient f uStar⟫_ℝ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  rw [mem_weakSeqTangentCone_iff] at hv
  obtain ⟨u, t, hu, ht, hu_lim, _, hw_lim⟩ := hv
  let w : ℕ → U := fun n ↦ (t n)⁻¹ • (u n - uStar)
  obtain ⟨B, hB_pos, hw_bound⟩ := exists_pos_norm_le_of_weak_convergent hw_lim
  have hev_min : ∀ᶠ n in atTop, f uStar ≤ f (u n) := by
    have hnhds : Tendsto u atTop (𝓝[M] uStar) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu⟩
    exact hnhds.eventually hmin
  have hev_o : ∀ᶠ n in atTop,
      ‖f (u n) - f uStar - toDual ℝ U (gradient f uStar) (u n - uStar)‖ ≤
        (ε / B) * ‖u n - uStar‖ :=
    hu_lim.eventually (hf.hasGradientAt.hasFDerivAt.isLittleO.def (div_pos hε hB_pos))
  have hev_inner : ∀ᶠ n in atTop, ⟪w n, gradient f uStar⟫_ℝ < -ε := by
    have hlt_eps : ⟪v, gradient f uStar⟫_ℝ < -ε := by dsimp [ε]; linarith
    exact (tendsto_order.mp (hw_lim (gradient f uStar))).2 (-ε) hlt_eps
  obtain ⟨n, hn_min, hn_o, hn_inner⟩ := (hev_min.and (hev_o.and hev_inner)).exists
  have hu_sub : u n - uStar = t n • w n := (smul_inv_smul₀ (ht n).ne' (u n - uStar)).symm
  have hnorm_u : ‖u n - uStar‖ ≤ B * t n := by
    rw [hu_sub, norm_smul, Real.norm_of_nonneg (ht n).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hw_bound n) (ht n).le
  have hrem : f (u n) - f uStar - t n * ⟪w n, gradient f uStar⟫_ℝ ≤ ε * t n := by
    have hlin : toDual ℝ U (gradient f uStar) (u n - uStar) = t n * ⟪w n, gradient f uStar⟫_ℝ := by
      rw [toDual_apply_apply, hu_sub, inner_smul_right, real_inner_comm]
    rw [← hlin]
    calc
      f (u n) - f uStar - toDual ℝ U (gradient f uStar) (u n - uStar)
          ≤ ‖f (u n) - f uStar - toDual ℝ U (gradient f uStar) (u n - uStar)‖ := by
            rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ (ε / B) * ‖u n - uStar‖ := hn_o
      _ ≤ (ε / B) * (B * t n) := mul_le_mul_of_nonneg_left hnorm_u (div_pos hε hB_pos).le
      _ = ε * t n := by field_simp
  have hprod : t n * ⟪w n, gradient f uStar⟫_ℝ < -(ε * t n) := by
    have h := mul_lt_mul_of_pos_left hn_inner (ht n)
    linarith
  linarith

/-- Nonnegativity `0 ≤ ⟪∇f(uStar), v⟫` for every weak sequential tangent direction
`v ∈ T_w(M, uStar)` at a local constrained minimizer `uStar`. -/
theorem gradient_inner_nonneg_of_mem_weakSeqTangentCone {f : U → ℝ} {M : Set U} {uStar v : U}
    (hf : DifferentiableAt ℝ f uStar) (hmin : IsLocalMinOn f M uStar)
    (hv : v ∈ weakSeqTangentCone M uStar) :
    0 ≤ ⟪gradient f uStar, v⟫_ℝ := by
  have hmem := neg_gradient_mem_polarCone_weakSeqTangentCone hf hmin
  rw [Optimization.mem_polarCone_iff] at hmem
  have h := hmem v hv
  rw [inner_neg_left] at h
  linarith

omit [CompleteSpace U] in
/-- Polar-cone equivalence `(∀ v ∈ T_w(M, uStar), 0 ≤ ⟪F uStar, v⟫) ↔ -F uStar ∈ T_w(M, uStar)°`
unifying variational inequalities with first-order optimization optimality conditions. -/
theorem neg_mem_polarCone_weakSeqTangentCone_of_variational_ineq (F : U → U) (M : Set U)
    (uStar : U) :
    (∀ v ∈ weakSeqTangentCone M uStar, 0 ≤ ⟪F uStar, v⟫_ℝ) ↔
      -F uStar ∈ Optimization.polarCone (weakSeqTangentCone M uStar) := by
  simp [Optimization.mem_polarCone_iff, inner_neg_left]

/-- Inclusion `T_w(G ⁻¹' K, uStar) ⊆ closedLinearizingCone G K uStar` for a Fréchet differentiable
map `G : U → X` and convex set `K ⊆ X` when `U` is a real Hilbert space. -/
theorem weakSeqTangentCone_subset_closedLinearizingCone {G : U → X} {K : Set X} {uStar : U}
    (hG : DifferentiableAt ℝ G uStar) (hK_conv : Convex ℝ K) :
    weakSeqTangentCone (G ⁻¹' K) uStar ⊆ closedLinearizingCone G K uStar := by
  intro v hv
  rw [mem_closedLinearizingCone_iff]
  let C_X : Set X := {z : X | ∃ (t : ℝ) (ζ : X), 0 < t ∧ ζ ∈ K ∧ z = t • (ζ - G uStar)}
  change fderiv ℝ G uStar v ∈ closure C_X
  by_contra hv_not_mem
  obtain ⟨ψ, α, hψv, hψC⟩ :=
    geometric_hahn_banach_point_closed (convex_radialCone hK_conv (G uStar)).closure
      isClosed_closure hv_not_mem
  rw [mem_weakSeqTangentCone_iff] at hv
  obtain ⟨u, t, hu, ht, hu_lim, _, hw_lim⟩ := hv
  let w : ℕ → U := fun n ↦ (t n)⁻¹ • (u n - uStar)
  obtain ⟨B, hB_pos, hw_bound⟩ := exists_pos_norm_le_of_weak_convergent hw_lim
  let L : U →L[ℝ] X := fderiv ℝ G uStar
  let z_U : U := (toDual ℝ U).symm (ψ.comp L)
  have hψL_eq : ∀ y : U, ψ (L y) = ⟪y, z_U⟫_ℝ := fun y ↦ by
    have h := DFunLike.congr_fun ((toDual ℝ U).apply_symm_apply (ψ.comp L)) y
    rw [ContinuousLinearMap.comp_apply] at h
    rw [← h, toDual_apply_apply, real_inner_comm]
  have hψL_lim : Tendsto (fun n ↦ ψ (L (w n))) atTop (𝓝 (ψ (L v))) := by
    simp_rw [hψL_eq]
    exact hw_lim z_U
  have hrem_lim :
      Tendsto (fun n ↦ (t n)⁻¹ * (ψ (G (u n)) - ψ (G uStar)) - ψ (L (w n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcomp : HasFDerivAt (ψ ∘ G) (ψ.comp L) uStar := ψ.hasFDerivAt.comp uStar hG.hasFDerivAt
    have hev := hu_lim.eventually (hcomp.isLittleO.def (div_pos (half_pos hε) hB_pos))
    filter_upwards [hev] with n hn
    have hu_sub : u n - uStar = t n • w n := (smul_inv_smul₀ (ht n).ne' (u n - uStar)).symm
    have hnorm_u : ‖u n - uStar‖ ≤ B * t n := by
      rw [hu_sub, norm_smul, Real.norm_of_nonneg (ht n).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw_bound n) (ht n).le
    have hrew : (t n)⁻¹ * (ψ (G (u n)) - ψ (G uStar)) - ψ (L (w n)) =
        (t n)⁻¹ * ((ψ ∘ G) (u n) - (ψ ∘ G) uStar - (ψ.comp L) (u n - uStar)) := by
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
      have hLw : ψ (L (u n - uStar)) = t n * ψ (L (w n)) := by
        rw [hu_sub, map_smul, map_smul, smul_eq_mul]
      rw [hLw]
      field_simp [(ht n).ne']
    rw [dist_zero_right, hrew, norm_mul, Real.norm_of_nonneg (inv_pos.mpr (ht n)).le]
    calc
      (t n)⁻¹ * ‖(ψ ∘ G) (u n) - (ψ ∘ G) uStar - (ψ.comp L) (u n - uStar)‖
          ≤ (t n)⁻¹ * ((ε / 2 / B) * ‖u n - uStar‖) :=
            mul_le_mul_of_nonneg_left hn (inv_pos.mpr (ht n)).le
      _ ≤ (t n)⁻¹ * ((ε / 2 / B) * (B * t n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hnorm_u (div_pos (half_pos hε) hB_pos).le)
              (inv_pos.mpr (ht n)).le
      _ = ε / 2 := by field_simp [(ht n).ne', hB_pos.ne']
      _ < ε := half_lt_self hε
  have hseq_lim : Tendsto (fun n ↦ (t n)⁻¹ * (ψ (G (u n)) - ψ (G uStar))) atTop (𝓝 (ψ (L v))) := by
    have h := hrem_lim.add hψL_lim
    simpa [sub_add_cancel] using h
  have hmem_C : ∀ n : ℕ, α ≤ (t n)⁻¹ * (ψ (G (u n)) - ψ (G uStar)) := by
    intro n
    have hz : (t n)⁻¹ • (G (u n) - G uStar) ∈ closure C_X :=
      subset_closure ⟨(t n)⁻¹, G (u n), inv_pos.mpr (ht n), hu n, rfl⟩
    have hgt := (hψC _ hz).le
    rwa [map_smul, map_sub, smul_eq_mul] at hgt
  have hge : α ≤ ψ (L v) := ge_of_tendsto' hseq_lim hmem_C
  linarith

/-- Dual polar inclusion `Optimization.polarCone (closedLinearizingCone G K uStar) ⊆`
`T_w(G ⁻¹' K, uStar)°` for Fréchet differentiable `G` and convex `K`. -/
theorem polarCone_closedLinearizingCone_subset {G : U → X} {K : Set X} {uStar : U}
    (hG : DifferentiableAt ℝ G uStar) (hK_conv : Convex ℝ K) :
    Optimization.polarCone (closedLinearizingCone G K uStar) ⊆
      Optimization.polarCone (weakSeqTangentCone (G ⁻¹' K) uStar) :=
  Optimization.polarCone_antitone (weakSeqTangentCone_subset_closedLinearizingCone hG hK_conv)

end FirstOrderAndGouldTolle

end

end Papers.arxiv_2306_03261
