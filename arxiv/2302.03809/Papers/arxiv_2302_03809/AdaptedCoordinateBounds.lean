
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Howard, "Shur type comparison
   theorems for affine curves with application to lattice point estimates", arXiv:2302.03809,
   https://arxiv.org/abs/2302.03809. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03809.AdaptedCoordinates

/-!
# Adapted Coordinate Bounds and Inscribed Triangle Area (Section 5.5–5.8 of `arXiv:2302.03809v1`)

This module formalizes the second half of Section 5 (`\label{sec:geo_bds}`, lines 1275–1435) of
Ralph Howard, *"Shur type comparison theorems for affine curves with application to lattice point
estimates"*, `arXiv:2302.03809v1`:

- **Theorem 5.5 (`\label{thm:coord_bds}`):** `adapted_coord_bounds`, proving
  $\overline{x}_{k_1}(|s|) \le |x(s)| \le \overline{x}_{k_0}(|s|)$ and
  $\overline{y}_{k_1}(s) \le y(s) \le \overline{y}_{k_0}(s)$ on $(-L, L)$ when
  $k_0 \le \varkappa \le k_1 \le (\pi/(2L))^2$, containment of $(-R, R)$ ($R = \si_{k_1}(L)$)
  in the graphing interval, and equality rigidity.
- **Corollary 5.6 (`\label{cor:global_graph}`) & Example 5.7:** `global_graph_of_curvature_nonpos`
  for complete curves with $\varkappa \le 0$ and `example_circle_not_global_graph` for the
  constant-curvature circle $x^2 + y^2 = k^{-3/4}$ ($k > 0$).
- **Theorem 5.8 (`\label{thm:triangle2}`):** `triangleArea_le_modelHomotheticArea_half`,
  proving $\mathrm{area}(\triangle p_1 p_2 p_3) \le
  \overline{x}_{k_0}(L)\overline{y}_{k_0}(L)$ for three points on an arc of affine length $2L$
  with $k_0 \le \varkappa \le k_1 \le (\pi/(2L))^2$, with equality iff $\varkappa \equiv k_0$ and
  $p_1, p_2, p_3$ are the initial point, midpoint, and endpoint.
-/

namespace Papers.arxiv_2302_03809

open Set Filter MeasureTheory
open scoped Topology Pointwise

public section

noncomputable section

section AdaptedCoordinateBoundsTheorem

private lemma modelY_pos_of_pi_div_sq {k u : ℝ} (hu : 0 < u) (hk : k ≤ (Real.pi / u) ^ 2) :
    0 < modelY k u := by
  refine modelY_pos_of_pos hu ?_
  rcases le_or_gt k 0 with hk0 | hk0
  · exact Or.inl hk0
  · right
    have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
    have hsqrt_le : Real.sqrt k ≤ Real.pi / u := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi / u)]
      exact Real.sqrt_le_sqrt hk
    rw [lt_div_iff₀ hsqrt_pos]
    have h1 := (le_div_iff₀ hu).1 hsqrt_le
    linarith [Real.pi_pos]

private lemma strictMonoOn_modelX_Icc_of_pi_div_two_sq {k L : ℝ} (hL : 0 < L)
    (hk : k ≤ (Real.pi / (2 * L)) ^ 2) :
    StrictMonoOn (modelX k) (Icc 0 L) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 L) (contDiff_modelX k 1).continuous.continuousOn
    fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_modelX k s).deriv]
  refine genCos_pos_of_nonneg hs.1.le ?_
  rcases le_or_gt k 0 with hk0 | hk0
  · exact Or.inl hk0
  · right
    have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
    have hsqrt_le : Real.sqrt k ≤ Real.pi / (2 * L) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi / (2 * L))]
      exact Real.sqrt_le_sqrt hk
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * L)).1 hsqrt_le
    rw [lt_div_iff₀ (by positivity)]
    have h2 := mul_lt_mul_of_pos_left hs.2 (by positivity : 0 < 2 * Real.sqrt k)
    linarith

/-- **Theorem 5.5 (`\label{thm:coord_bds}`, lines 1275–1347):**
Let $c$ be $C^4$ affine unit speed on $[-L, L]$ ($L > 0$) with $k_0 \le \varkappa(s) \le k_1$ on
$[-L, L]$ and $k_1 \le (\pi/(2L))^2$, and let $x(s) = \xi(c(s))$, $y(s) = \eta(c(s))$ be the
adapted coordinates centered at $p_0 = c(0)$. Then:
1. $x'(s) > 0$ on $(-L, L)$, so $(-L, L)$ is contained in the graphing parameter set;
2. for all $s \in [-L, L]$,
   $\overline{x}_{k_1}(|s|) \le |x(s)| \le \overline{x}_{k_0}(|s|)$ and
   $\overline{y}_{k_1}(s) \le y(s) \le \overline{y}_{k_0}(s)$;
3. setting $R := \si_{k_1}(L)$, the graphing interval $x((-L, L))$ contains $(-R, R)$;
4. equality in any lower (resp. upper) bound at $s_1 \in [-L, L] \setminus \{0\}$ forces
   $\varkappa \equiv k_1$ (resp. $\varkappa \equiv k_0$) on the interval between $0$ and $s_1$. -/
theorem adapted_coord_bounds
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {L k₀ k₁ : ℝ} (hL : 0 < L)
    (hc4 : ContDiffOn ℝ 4 c (Icc (-L) L))
    (hunit : IsAffineUnitSpeedOn c (Icc (-L) L))
    (hk₀ : ∀ s ∈ Icc (-L) L, k₀ ≤ affineCurvatureOn c (Icc (-L) L) s)
    (hk₁ : ∀ s ∈ Icc (-L) L, affineCurvatureOn c (Icc (-L) L) s ≤ k₁)
    (hk₁_len : k₁ ≤ (Real.pi / (2 * L)) ^ 2) :
    let x : ℝ → ℝ := fun s ↦ affineAdaptedXi c (Icc (-L) L) 0 (c s)
    let y : ℝ → ℝ := fun s ↦ affineAdaptedEta c (Icc (-L) L) 0 (c s)
    (∀ s ∈ Ioo (-L) L, 0 < derivWithin x (Icc (-L) L) s) ∧
    IsGraphInAdaptedCoords c (Icc (-L) L) 0 (Ioo (-L) L) ∧
    (∀ s ∈ Icc (-L) L,
      modelX k₁ |s| ≤ |x s| ∧ |x s| ≤ modelX k₀ |s| ∧
      modelY k₁ s ≤ y s ∧ y s ≤ modelY k₀ s) ∧
    Ioo (-genSin k₁ L) (genSin k₁ L) ⊆ graphingInterval c (Icc (-L) L) 0 (Ioo (-L) L) ∧
    (∀ s₁ ∈ Icc (-L) L, s₁ ≠ 0 →
      (|x s₁| = modelX k₁ |s₁| ∨ y s₁ = modelY k₁ s₁) →
      ∀ s ∈ uIcc 0 s₁, affineCurvatureOn c (Icc (-L) L) s = k₁) ∧
    (∀ s₁ ∈ Icc (-L) L, s₁ ≠ 0 →
      (|x s₁| = modelX k₀ |s₁| ∨ y s₁ = modelY k₀ s₁) →
      ∀ s ∈ uIcc 0 s₁, affineCurvatureOn c (Icc (-L) L) s = k₀) := by
  have hudL := uniqueDiffOn_Icc (by linarith : -L < L)
  have hneL : (Icc (-L) L).Nontrivial :=
    ⟨-L, left_mem_Icc.2 (by linarith), L, right_mem_Icc.2 (by linarith), by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith, by linarith⟩
  have hκ_cont : ContinuousOn (affineCurvatureOn c (Icc (-L) L)) (Icc (-L) L) :=
    continuousOn_affineCurvatureOn ordConnected_Icc hneL (hc4.of_le (by norm_num))
  obtain ⟨hx_cd, hy_cd, hx_ode, ⟨hx0, hx'0, hx''0⟩, hy_ode, ⟨hy0, hy'0, hy''0⟩⟩ :=
    adapted_xy_ivp ordConnected_Icc hneL (hc4.of_le (by norm_num)) hunit h0_mem
  let x : ℝ → ℝ := fun s ↦ affineAdaptedXi c (Icc (-L) L) 0 (c s)
  let y : ℝ → ℝ := fun s ↦ affineAdaptedEta c (Icc (-L) L) 0 (c s)
  have hpos_rhs : ∀ s ∈ Ico 0 L, 0 < derivWithin x (Icc (-L) L) s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [hx'0]; exact zero_lt_one
    · let u := (s + L) / 2
      have hu_pos : 0 < u := by dsimp [u]; linarith
      have hu_lt_L : u < L := by dsimp [u]; linarith [hs.2]
      have hsub : Icc 0 u ⊆ Icc (-L) L := Icc_subset_Icc (by linarith) hu_lt_L.le
      have huds := uniqueDiffOn_Icc hu_pos
      have hx_cd_u : ContDiffOn ℝ 3 x (Icc 0 u) := hx_cd.mono hsub
      have hlen_u : k₁ ≤ (Real.pi / (2 * (u - 0))) ^ 2 := by
        rw [sub_zero]
        exact hk₁_len.trans (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)) 2)
      have hpos_at := sturm_pos_of_deriv_zero_of_init_pos hu_pos (hκ_cont.mono hsub)
        (hx_cd_u.derivWithin huds (by decide))
        (fun t ht ↦ by
          have hd2 : iteratedDerivWithin 2 (derivWithin x (Icc 0 u)) (Icc 0 u) t =
              iteratedDerivWithin 3 x (Icc 0 u) t := by rw [← iteratedDerivWithin_succ']
          have hd1 : derivWithin x (Icc 0 u) t = iteratedDerivWithin 1 x (Icc 0 u) t := by
            rw [iteratedDerivWithin_one]
          simp only [hd2, hd1, iteratedDerivWithin_eq_iteratedFDerivWithin]
          rw [iteratedFDerivWithin_subset hsub huds hudL hx_cd ht,
            iteratedFDerivWithin_subset hsub huds hudL (hx_cd.of_le (by norm_num)) ht]
          simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using hx_ode t (hsub ht))
        (fun t ht ↦ hk₁ t (hsub ht))
        (by
          have hd1 : derivWithin x (Icc 0 u) 0 = derivWithin x (Icc (-L) L) 0 :=
            (((hx_cd.of_le (by norm_num)).differentiableOn one_ne_zero 0
              h0_mem).hasDerivWithinAt.mono hsub).derivWithin (huds 0 (left_mem_Icc.2 hu_pos.le))
          rw [hd1, hx'0]; exact zero_lt_one)
        (by
          rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_succ']
          simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
          rw [iteratedFDerivWithin_subset hsub huds hudL (hx_cd.of_le (by norm_num))
            (left_mem_Icc.2 hu_pos.le)]
          simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using hx''0)
        (Or.inr hlen_u) s ⟨hs_pos.le, by dsimp [u]; linarith [hs.2]⟩
      have hd_eq : derivWithin x (Icc 0 u) s = derivWithin x (Icc (-L) L) s :=
        ((hx_cd.of_le (by norm_num)).differentiableOn one_ne_zero s
          (hsub ⟨hs_pos.le, by dsimp [u]; linarith [hs.2]⟩)).hasDerivWithinAt.mono hsub
          |>.derivWithin (huds s ⟨hs_pos.le, by dsimp [u]; linarith [hs.2]⟩)
      rwa [hd_eq] at hpos_at
  let xTil : ℝ → ℝ := fun t ↦ -x (-t)
  let yTil : ℝ → ℝ := fun t ↦ y (-t)
  let κTil : ℝ → ℝ := fun t ↦ affineCurvatureOn c (Icc (-L) L) (-t)
  have hmaps_neg : MapsTo (fun t : ℝ ↦ -t) (Icc 0 L) (Icc (-L) L) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hκTil_cont : ContinuousOn κTil (Icc 0 L) :=
    hκ_cont.comp continuous_neg.continuousOn hmaps_neg
  have hxTil_cd : ContDiffOn ℝ 3 xTil (Icc 0 L) :=
    (hx_cd.comp contDiff_neg.contDiffOn hmaps_neg).neg
  have hyTil_cd : ContDiffOn ℝ 3 yTil (Icc 0 L) :=
    hy_cd.comp contDiff_neg.contDiffOn hmaps_neg
  have hneg_Icc : -(Icc (0 : ℝ) L) = Icc (-L) 0 := by rw [Set.neg_Icc, neg_zero]
  have hsub_neg : Icc (-L) 0 ⊆ Icc (-L) L := Icc_subset_Icc le_rfl hL.le
  have hud_neg : UniqueDiffOn ℝ (Icc (-L) 0) := uniqueDiffOn_Icc (by linarith)
  have hcomp_neg : ∀ (f : ℝ → ℝ), ContDiffOn ℝ 3 f (Icc (-L) L) →
      ∀ m ≤ 3, ∀ t ∈ Icc 0 L,
        iteratedDerivWithin m (fun u ↦ f (-u)) (Icc 0 L) t =
          (-1 : ℝ) ^ m * iteratedDerivWithin m f (Icc (-L) L) (-t) := by
    intro f hf m hm t ht
    rw [iteratedDerivWithin_comp_neg t, smul_eq_mul, hneg_Icc]
    congr 1
    have ⟨ht0, htL⟩ := ht
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hsub_neg hud_neg hudL
      (hf.of_le (by exact_mod_cast hm)) ⟨by linarith, neg_nonpos.mpr ht0⟩]
  have hx_deriv_neg : ∀ m ≤ 3, ∀ t ∈ Icc 0 L,
      iteratedDerivWithin m xTil (Icc 0 L) t =
        (-1 : ℝ) ^ (m + 1) * iteratedDerivWithin m x (Icc (-L) L) (-t) := by
    intro m hm t ht
    have h1 := hcomp_neg x hx_cd m hm t ht
    have h2 : iteratedDerivWithin m xTil (Icc 0 L) t =
        -iteratedDerivWithin m (fun u ↦ x (-u)) (Icc 0 L) t := by
      change iteratedDerivWithin m (-(fun u ↦ x (-u))) (Icc 0 L) t = _
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_neg_apply (uniqueDiffOn_Icc hL) ht]
      simp
    rw [h2]
    simpa [pow_succ, neg_mul, one_mul] using congrArg Neg.neg h1
  have hy_deriv_neg : ∀ m ≤ 3, ∀ t ∈ Icc 0 L,
      iteratedDerivWithin m yTil (Icc 0 L) t =
        (-1 : ℝ) ^ m * iteratedDerivWithin m y (Icc (-L) L) (-t) :=
    hcomp_neg y hy_cd
  have hxTil_ode : ∀ t ∈ Icc 0 L,
      iteratedDerivWithin 3 xTil (Icc 0 L) t +
        κTil t * iteratedDerivWithin 1 xTil (Icc 0 L) t = 0 := fun t ht ↦ by
    rw [hx_deriv_neg 3 (le_refl 3) t ht, hx_deriv_neg 1 (by decide) t ht]
    have hode : iteratedDerivWithin 3 x (Icc (-L) L) (-t) +
        κTil t * iteratedDerivWithin 1 x (Icc (-L) L) (-t) = 0 := hx_ode (-t) (hmaps_neg ht)
    rw [show (3 + 1 : ℕ) = 4 by rfl, show (1 + 1 : ℕ) = 2 by rfl]
    simp only [pow_succ, pow_zero, one_mul, neg_mul, neg_neg]
    linarith
  have hyTil_ode : ∀ t ∈ Icc 0 L,
      iteratedDerivWithin 3 yTil (Icc 0 L) t +
        κTil t * iteratedDerivWithin 1 yTil (Icc 0 L) t = 0 := fun t ht ↦ by
    rw [hy_deriv_neg 3 (le_refl 3) t ht, hy_deriv_neg 1 (by decide) t ht]
    have hode : iteratedDerivWithin 3 y (Icc (-L) L) (-t) +
        κTil t * iteratedDerivWithin 1 y (Icc (-L) L) (-t) = 0 := hy_ode (-t) (hmaps_neg ht)
    simp only [pow_succ, pow_zero, one_mul, neg_mul, neg_neg]
    linarith
  have hxTil_init : xTil 0 = 0 ∧ derivWithin xTil (Icc 0 L) 0 = 1 ∧
      iteratedDerivWithin 2 xTil (Icc 0 L) 0 = 0 := by
    refine ⟨by simp [xTil, x, hx0], ?_, ?_⟩
    · rw [← iteratedDerivWithin_one, hx_deriv_neg 1 (by decide) 0 (left_mem_Icc.2 hL.le)]
      simp [iteratedDerivWithin_one, x, hx'0]
    · rw [hx_deriv_neg 2 (by decide) 0 (left_mem_Icc.2 hL.le)]
      simp [x, hx''0]
  have hyTil_init : yTil 0 = 0 ∧ derivWithin yTil (Icc 0 L) 0 = 0 ∧
      iteratedDerivWithin 2 yTil (Icc 0 L) 0 = 1 := by
    refine ⟨by simp [yTil, y, hy0], ?_, ?_⟩
    · rw [← iteratedDerivWithin_one, hy_deriv_neg 1 (by decide) 0 (left_mem_Icc.2 hL.le)]
      simp [iteratedDerivWithin_one, y, hy'0]
    · rw [hy_deriv_neg 2 (by decide) 0 (left_mem_Icc.2 hL.le)]
      simp [y, hy''0]
  have hpos_lhs : ∀ s ∈ Ioo (-L) 0, 0 < derivWithin x (Icc (-L) L) s := by
    intro s hs
    have hneg_s_pos : 0 < -s := by linarith [hs.2]
    let b := (-s + L) / 2
    have hb_pos : 0 < b := by dsimp [b]; linarith [hs.1]
    have hneg_lt_b : -s < b := by dsimp [b]; linarith [hs.1]
    have hb_lt_L : b < L := by dsimp [b]; linarith [hs.1]
    have hsub : Icc 0 b ⊆ Icc 0 L := Icc_subset_Icc le_rfl hb_lt_L.le
    have huds := uniqueDiffOn_Icc hb_pos
    have hlen_s : k₁ ≤ (Real.pi / (2 * (b - 0))) ^ 2 := by
      rw [sub_zero]
      exact hk₁_len.trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)) 2)
    have hpos_at := sturm_pos_of_deriv_zero_of_init_pos hb_pos (hκTil_cont.mono hsub)
      ((hxTil_cd.mono hsub).derivWithin huds (by decide))
      (fun t ht ↦ by
        have hd2 : iteratedDerivWithin 2 (derivWithin xTil (Icc 0 b)) (Icc 0 b) t =
            iteratedDerivWithin 3 xTil (Icc 0 b) t := by rw [← iteratedDerivWithin_succ']
        have hd1 : derivWithin xTil (Icc 0 b) t = iteratedDerivWithin 1 xTil (Icc 0 b) t := by
          rw [iteratedDerivWithin_one]
        simp only [hd2, hd1, iteratedDerivWithin_eq_iteratedFDerivWithin]
        rw [iteratedFDerivWithin_subset hsub huds (uniqueDiffOn_Icc hL) hxTil_cd ht,
          iteratedFDerivWithin_subset hsub huds (uniqueDiffOn_Icc hL)
            (hxTil_cd.of_le (by norm_num)) ht]
        simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using hxTil_ode t (hsub ht))
      (fun t ht ↦ hk₁ (-t) (hmaps_neg (hsub ht)))
      (by
        have hd1 : derivWithin xTil (Icc 0 b) 0 = derivWithin xTil (Icc 0 L) 0 :=
          ((hxTil_cd.of_le (by norm_num)).differentiableOn one_ne_zero 0
            (left_mem_Icc.2 hL.le)).hasDerivWithinAt.mono hsub |>.derivWithin
            (huds 0 (left_mem_Icc.2 hb_pos.le))
        rw [hd1, hxTil_init.2.1]; exact zero_lt_one)
      (by
        rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_succ']
        simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
        rw [iteratedFDerivWithin_subset hsub huds (uniqueDiffOn_Icc hL)
          (hxTil_cd.of_le (by norm_num)) (left_mem_Icc.2 hb_pos.le)]
        simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using hxTil_init.2.2)
      (Or.inr hlen_s) (-s) ⟨hneg_s_pos.le, hneg_lt_b⟩
    have hneg_in_b : -s ∈ Icc 0 b := ⟨hneg_s_pos.le, hneg_lt_b.le⟩
    have hd_eq : derivWithin xTil (Icc 0 b) (-s) = derivWithin xTil (Icc 0 L) (-s) :=
      ((hxTil_cd.of_le (by norm_num)).differentiableOn one_ne_zero (-s)
        (hsub hneg_in_b)).hasDerivWithinAt.mono hsub |>.derivWithin
        (huds (-s) hneg_in_b)
    rw [hd_eq, ← iteratedDerivWithin_one,
      hx_deriv_neg 1 (by decide) (-s) (hsub hneg_in_b),
      show (1 + 1 : ℕ) = 2 by rfl] at hpos_at
    simp only [iteratedDerivWithin_one, neg_neg, pow_succ, pow_zero,
      one_mul, neg_mul, neg_neg] at hpos_at
    linarith
  have hx'_oo : ∀ s ∈ Ioo (-L) L, 0 < derivWithin x (Icc (-L) L) s := fun s hs ↦ by
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · exact hpos_lhs s ⟨hs.1, hneg⟩
    · exact hpos_rhs 0 ⟨le_rfl, hL⟩
    · exact hpos_rhs s ⟨hpos.le, hs.2⟩
  have hgraph_oo := graphing_of_derivWithin_pos ordConnected_Icc hneL ordConnected_Ioo
    Ioo_subset_Icc_self (hc4.of_le (by norm_num)) ⟨by linarith, hL⟩ hx'_oo
  have hsub_props_x (u : ℝ) (hu : 0 < u) (huL : u ≤ L) :
      let hsub : Icc 0 u ⊆ Icc (-L) L := Icc_subset_Icc (by linarith) huL
      let huds := uniqueDiffOn_Icc hu
      (∀ t ∈ Icc 0 u, iteratedDerivWithin 3 x (Icc 0 u) t +
        affineCurvatureOn c (Icc (-L) L) t * iteratedDerivWithin 1 x (Icc 0 u) t = 0) ∧
      derivWithin x (Icc 0 u) 0 = 1 ∧ iteratedDerivWithin 2 x (Icc 0 u) 0 = 0 ∧
      (k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (2 * (u - 0))) ^ 2) := by
    have hsub : Icc 0 u ⊆ Icc (-L) L := Icc_subset_Icc (by linarith) huL
    have huds := uniqueDiffOn_Icc hu
    refine ⟨fun t ht ↦ ?_, ?_, ?_, Or.inr ?_⟩
    · simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub huds hudL hx_cd ht,
        iteratedFDerivWithin_subset hsub huds hudL (hx_cd.of_le (by norm_num)) ht]
      simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using hx_ode t (hsub ht)
    · have hd := ((hx_cd.of_le (by norm_num)).differentiableOn one_ne_zero 0
        h0_mem).hasDerivWithinAt.mono hsub |>.derivWithin (huds 0 (left_mem_Icc.2 hu.le))
      rwa [hd]
    · simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub huds hudL (hx_cd.of_le (by norm_num))
        (left_mem_Icc.2 hu.le)]
      simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using hx''0
    · rw [sub_zero]
      exact hk₁_len.trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)) 2)
  have hsub_props_y (u : ℝ) (hu : 0 < u) (huL : u ≤ L) :
      let hsub : Icc 0 u ⊆ Icc (-L) L := Icc_subset_Icc (by linarith) huL
      let huds := uniqueDiffOn_Icc hu
      (∀ t ∈ Icc 0 u, iteratedDerivWithin 3 y (Icc 0 u) t +
        affineCurvatureOn c (Icc (-L) L) t * iteratedDerivWithin 1 y (Icc 0 u) t = 0) ∧
      derivWithin y (Icc 0 u) 0 = 0 ∧ iteratedDerivWithin 2 y (Icc 0 u) 0 = 1 ∧
      (k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (u - 0)) ^ 2) := by
    have hsub : Icc 0 u ⊆ Icc (-L) L := Icc_subset_Icc (by linarith) huL
    have huds := uniqueDiffOn_Icc hu
    refine ⟨fun t ht ↦ ?_, ?_, ?_, Or.inr ?_⟩
    · simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub huds hudL hy_cd ht,
        iteratedFDerivWithin_subset hsub huds hudL (hy_cd.of_le (by norm_num)) ht]
      simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using hy_ode t (hsub ht)
    · have hd := ((hy_cd.of_le (by norm_num)).differentiableOn one_ne_zero 0
        h0_mem).hasDerivWithinAt.mono hsub |>.derivWithin (huds 0 (left_mem_Icc.2 hu.le))
      rwa [hd]
    · simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub huds hudL (hy_cd.of_le (by norm_num))
        (left_mem_Icc.2 hu.le)]
      simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using hy''0
    · rw [sub_zero]
      exact hk₁_len.trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le hu (by linarith)) 2)
  have hsub_props_xTil (u : ℝ) (hu : 0 < u) (huL : u ≤ L) :
      let hsub : Icc 0 u ⊆ Icc 0 L := Icc_subset_Icc le_rfl huL
      let huds := uniqueDiffOn_Icc hu
      (∀ t ∈ Icc 0 u, iteratedDerivWithin 3 xTil (Icc 0 u) t +
        κTil t * iteratedDerivWithin 1 xTil (Icc 0 u) t = 0) ∧
      derivWithin xTil (Icc 0 u) 0 = 1 ∧ iteratedDerivWithin 2 xTil (Icc 0 u) 0 = 0 ∧
      (k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (2 * (u - 0))) ^ 2) := by
    have hsub : Icc 0 u ⊆ Icc 0 L := Icc_subset_Icc le_rfl huL
    have huds := uniqueDiffOn_Icc hu
    refine ⟨fun t ht ↦ ?_, ?_, ?_, Or.inr ?_⟩
    · simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub huds (uniqueDiffOn_Icc hL) hxTil_cd ht,
        iteratedFDerivWithin_subset hsub huds (uniqueDiffOn_Icc hL)
          (hxTil_cd.of_le (by norm_num)) ht]
      simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using hxTil_ode t (hsub ht)
    · have hd := ((hxTil_cd.of_le (by norm_num)).differentiableOn one_ne_zero 0
        (left_mem_Icc.2 hL.le)).hasDerivWithinAt.mono hsub |>.derivWithin
        (huds 0 (left_mem_Icc.2 hu.le))
      rw [hd, hxTil_init.2.1]
    · simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub huds (uniqueDiffOn_Icc hL)
        (hxTil_cd.of_le (by norm_num)) (left_mem_Icc.2 hu.le)]
      simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using hxTil_init.2.2
    · rw [sub_zero]
      exact hk₁_len.trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)) 2)
  have hsub_props_yTil (u : ℝ) (hu : 0 < u) (huL : u ≤ L) :
      let hsub : Icc 0 u ⊆ Icc 0 L := Icc_subset_Icc le_rfl huL
      let huds := uniqueDiffOn_Icc hu
      (∀ t ∈ Icc 0 u, iteratedDerivWithin 3 yTil (Icc 0 u) t +
        κTil t * iteratedDerivWithin 1 yTil (Icc 0 u) t = 0) ∧
      derivWithin yTil (Icc 0 u) 0 = 0 ∧ iteratedDerivWithin 2 yTil (Icc 0 u) 0 = 1 ∧
      (k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (u - 0)) ^ 2) := by
    have hsub : Icc 0 u ⊆ Icc 0 L := Icc_subset_Icc le_rfl huL
    have huds := uniqueDiffOn_Icc hu
    refine ⟨fun t ht ↦ ?_, ?_, ?_, Or.inr ?_⟩
    · simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub huds (uniqueDiffOn_Icc hL) hyTil_cd ht,
        iteratedFDerivWithin_subset hsub huds (uniqueDiffOn_Icc hL)
          (hyTil_cd.of_le (by norm_num)) ht]
      simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using hyTil_ode t (hsub ht)
    · have hd := ((hyTil_cd.of_le (by norm_num)).differentiableOn one_ne_zero 0
        (left_mem_Icc.2 hL.le)).hasDerivWithinAt.mono hsub |>.derivWithin
        (huds 0 (left_mem_Icc.2 hu.le))
      rw [hd, hyTil_init.2.1]
    · simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub huds (uniqueDiffOn_Icc hL)
        (hyTil_cd.of_le (by norm_num)) (left_mem_Icc.2 hu.le)]
      simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using hyTil_init.2.2
    · rw [sub_zero]
      exact hk₁_len.trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le hu (by linarith)) 2)
  have hbds_pos : ∀ s ∈ Icc 0 L,
      modelX k₁ s ≤ x s ∧ x s ≤ modelX k₀ s ∧ modelY k₁ s ≤ y s ∧ y s ≤ modelY k₀ s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [x, y, hx0, hy0]
    · have hsub : Icc 0 s ⊆ Icc (-L) L := Icc_subset_Icc (by linarith) hs.2
      obtain ⟨h1, h2, h3, h4⟩ := hsub_props_x s hs_pos hs.2
      obtain ⟨g1, g2, g3, g4⟩ := hsub_props_y s hs_pos hs.2
      have hx_b := modelX_le_and_le_modelX hs_pos (hκ_cont.mono hsub) (hx_cd.mono hsub)
        h1 hx0 h2 h3 (fun t ht ↦ hk₀ t (hsub ht)) (fun t ht ↦ hk₁ t (hsub ht)) h4
      have hy_b := modelY_le_and_le_modelY hs_pos (hκ_cont.mono hsub) (hy_cd.mono hsub)
        g1 hy0 g2 g3 (fun t ht ↦ hk₀ t (hsub ht)) (fun t ht ↦ hk₁ t (hsub ht)) g4
      simp only [sub_zero] at hx_b hy_b
      exact ⟨hx_b.1, hx_b.2, hy_b.1, hy_b.2⟩
  have hbds_til : ∀ t ∈ Icc 0 L,
      modelX k₁ t ≤ xTil t ∧ xTil t ≤ modelX k₀ t ∧
      modelY k₁ t ≤ yTil t ∧ yTil t ≤ modelY k₀ t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [xTil, yTil, x, y, hx0, hy0]
    · have hsub : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc le_rfl ht.2
      obtain ⟨h1, h2, h3, h4⟩ := hsub_props_xTil t ht_pos ht.2
      obtain ⟨g1, g2, g3, g4⟩ := hsub_props_yTil t ht_pos ht.2
      have hx_b := modelX_le_and_le_modelX ht_pos (hκTil_cont.mono hsub) (hxTil_cd.mono hsub)
        h1 hxTil_init.1 h2 h3 (fun τ hτ ↦ hk₀ (-τ) (hmaps_neg (hsub hτ)))
        (fun τ hτ ↦ hk₁ (-τ) (hmaps_neg (hsub hτ))) h4
      have hy_b := modelY_le_and_le_modelY ht_pos (hκTil_cont.mono hsub) (hyTil_cd.mono hsub)
        g1 hyTil_init.1 g2 g3 (fun τ hτ ↦ hk₀ (-τ) (hmaps_neg (hsub hτ)))
        (fun τ hτ ↦ hk₁ (-τ) (hmaps_neg (hsub hτ))) g4
      simp only [sub_zero] at hx_b hy_b
      exact ⟨hx_b.1, hx_b.2, hy_b.1, hy_b.2⟩
  have hbds_all : ∀ s ∈ Icc (-L) L,
      modelX k₁ |s| ≤ |x s| ∧ |x s| ≤ modelX k₀ |s| ∧
      modelY k₁ s ≤ y s ∧ y s ≤ modelY k₀ s := by
    intro s hs
    rcases le_total 0 s with hs0 | hs0
    · obtain ⟨h1, h2, h3, h4⟩ := hbds_pos s ⟨hs0, hs.2⟩
      have hx_nonneg : 0 ≤ x s := by
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · simp [x, hx0]
        · exact (genSin_nonneg_of_nonneg hs_pos.le (Or.inr (hk₁_len.trans
            (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
                (by linarith [hs.2])) 2)))).trans h1
      rw [abs_of_nonneg hs0, abs_of_nonneg hx_nonneg]
      exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hbds_til (-s) ⟨by linarith, by linarith [hs.1]⟩
      have hxTil_nonneg : 0 ≤ xTil (-s) := by
        rcases eq_or_lt_of_le hs0 with rfl | hs_neg
        · simp [xTil, x, hx0]
        · have hneg_pos : 0 < -s := neg_pos.2 hs_neg
          exact (genSin_nonneg_of_nonneg hneg_pos.le (Or.inr (hk₁_len.trans
            (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
                (by linarith [hs.1])) 2)))).trans h1
      have h1' : genSin k₁ (-s) ≤ -x s := by
        have htmp := h1
        dsimp only [xTil] at htmp
        rwa [neg_neg] at htmp
      have hx_nonpos : x s ≤ 0 := by
        have hsin_nonneg : 0 ≤ genSin k₁ (-s) := by
          rcases eq_or_lt_of_le hs0 with rfl | hs_neg
          · simp
          · have hneg_pos : 0 < -s := neg_pos.2 hs_neg
            exact genSin_nonneg_of_nonneg hneg_pos.le (Or.inr (hk₁_len.trans
              (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
                  (by linarith [hs.1])) 2)))
        linarith
      have habs_xs : |x s| = xTil (-s) := by
        dsimp only [xTil]; rw [neg_neg, abs_of_nonpos hx_nonpos]
      rw [abs_of_nonpos hs0, habs_xs]
      refine ⟨h1, h2, ?_, ?_⟩
      · simpa only [yTil, modelY_neg, neg_neg] using h3
      · simpa only [yTil, modelY_neg, neg_neg] using h4
  have hgraph_int : Ioo (-genSin k₁ L) (genSin k₁ L) ⊆
      graphingInterval c (Icc (-L) L) 0 (Ioo (-L) L) := by
    intro u hu
    obtain ⟨h1L, _, _, _⟩ := hbds_pos L ⟨hL.le, le_rfl⟩
    obtain ⟨h1NegL, _, _, _⟩ := hbds_til L ⟨hL.le, le_rfl⟩
    have h1L' : genSin k₁ L ≤ affineAdaptedXi c (Icc (-L) L) 0 (c L) := h1L
    have h1NegL' : genSin k₁ L ≤ -affineAdaptedXi c (Icc (-L) L) 0 (c (-L)) := by
      dsimp only [xTil, x] at h1NegL
      exact h1NegL
    obtain ⟨s, hs_cc, hsu⟩ := intermediate_value_Icc (by linarith : -L ≤ L) hx_cd.continuousOn
      (⟨by linarith [hu.1], by linarith [hu.2]⟩ :
        u ∈ Icc ((fun t ↦ affineAdaptedXi c (Icc (-L) L) 0 (c t)) (-L))
          ((fun t ↦ affineAdaptedXi c (Icc (-L) L) 0 (c t)) L))
    exact ⟨s, ⟨lt_of_le_of_ne hs_cc.1 (by rintro rfl; linarith [hu.1, h1NegL']),
      lt_of_le_of_ne hs_cc.2 (by rintro rfl; linarith [hu.2, h1L'])⟩, hsu⟩
  refine ⟨hx'_oo, hgraph_oo.2.1, hbds_all, hgraph_int, ?_, ?_⟩
  · intro s₁ hs₁ hs₁_ne heq s hs
    rcases lt_or_gt_of_ne hs₁_ne with hneg | hpos
    · rw [uIcc_of_ge hneg.le] at hs
      have hsub : Icc 0 (-s₁) ⊆ Icc 0 L := Icc_subset_Icc le_rfl (by linarith [hs₁.1])
      obtain ⟨h1, h2, h3, h4⟩ := hsub_props_xTil (-s₁) (by linarith) (by linarith [hs₁.1])
      obtain ⟨g1, g2, g3, g4⟩ := hsub_props_yTil (-s₁) (by linarith) (by linarith [hs₁.1])
      have htil : κTil (-s) = k₁ := by
        rcases heq with hx_eq | hy_eq
        · have hb := (hbds_til (-s₁) ⟨by linarith, by linarith [hs₁.1]⟩).1
          have hx_nonpos : x s₁ ≤ 0 := by
            have hb' : genSin k₁ (-s₁) ≤ -x s₁ := by
              dsimp only [xTil] at hb
              rwa [neg_neg] at hb
            have hneg_pos : 0 < -s₁ := neg_pos.2 hneg
            linarith [genSin_nonneg_of_nonneg hneg_pos.le
              (Or.inr (hk₁_len.trans (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
                  (by linarith [hs₁.1])) 2)))]
          rw [abs_of_nonpos hx_nonpos, abs_of_nonpos hneg.le] at hx_eq
          exact (eq_const_and_eq_modelX_of_eq_left (by linarith) (hκTil_cont.mono hsub)
            (hxTil_cd.mono hsub) h1 hxTil_init.1 h2 h3
            (fun τ hτ ↦ hk₁ (-τ) (hmaps_neg (hsub hτ))) h4
            (by simpa [xTil, sub_zero] using hx_eq) (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1
        · exact (eq_const_and_eq_modelY_of_eq_left (by linarith) (hκTil_cont.mono hsub)
            (hyTil_cd.mono hsub) g1 hyTil_init.1 g2 g3
            (fun τ hτ ↦ hk₁ (-τ) (hmaps_neg (hsub hτ))) g4
            (by
              dsimp only [yTil, y] at hy_eq ⊢
              rw [neg_neg, hy_eq, show s₁ = -(-s₁) by ring, modelY_neg, sub_zero]
              simp only [neg_neg])
            (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1
      simpa [κTil] using htil
    · rw [uIcc_of_le hpos.le] at hs
      have hsub : Icc 0 s₁ ⊆ Icc (-L) L := Icc_subset_Icc (by linarith) hs₁.2
      obtain ⟨h1, h2, h3, h4⟩ := hsub_props_x s₁ hpos hs₁.2
      obtain ⟨g1, g2, g3, g4⟩ := hsub_props_y s₁ hpos hs₁.2
      rcases heq with hx_eq | hy_eq
      · have hb := (hbds_pos s₁ ⟨hpos.le, hs₁.2⟩).1
        have hx_nonneg : 0 ≤ x s₁ := (genSin_nonneg_of_nonneg hpos.le (Or.inr (hk₁_len.trans
          (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
              (by linarith [hs₁.2])) 2)))).trans hb
        rw [abs_of_nonneg hx_nonneg, abs_of_nonneg hpos.le] at hx_eq
        exact (eq_const_and_eq_modelX_of_eq_left hpos (hκ_cont.mono hsub) (hx_cd.mono hsub)
          h1 hx0 h2 h3 (fun t ht ↦ hk₁ t (hsub ht)) h4
          (by simpa [sub_zero] using hx_eq) s hs).1
      · exact (eq_const_and_eq_modelY_of_eq_left hpos (hκ_cont.mono hsub) (hy_cd.mono hsub)
          g1 hy0 g2 g3 (fun t ht ↦ hk₁ t (hsub ht)) g4
          (by simpa [sub_zero] using hy_eq) s hs).1
  · intro s₁ hs₁ hs₁_ne heq s hs
    rcases lt_or_gt_of_ne hs₁_ne with hneg | hpos
    · rw [uIcc_of_ge hneg.le] at hs
      have hsub : Icc 0 (-s₁) ⊆ Icc 0 L := Icc_subset_Icc le_rfl (by linarith [hs₁.1])
      obtain ⟨h1, h2, h3, h4⟩ := hsub_props_xTil (-s₁) (by linarith) (by linarith [hs₁.1])
      obtain ⟨g1, g2, g3, g4⟩ := hsub_props_yTil (-s₁) (by linarith) (by linarith [hs₁.1])
      have htil : κTil (-s) = k₀ := by
        rcases heq with hx_eq | hy_eq
        · have hb := (hbds_til (-s₁) ⟨by linarith, by linarith [hs₁.1]⟩).1
          have hx_nonpos : x s₁ ≤ 0 := by
            have hb' : genSin k₁ (-s₁) ≤ -x s₁ := by
              dsimp only [xTil] at hb
              rwa [neg_neg] at hb
            linarith [genSin_nonneg_of_nonneg (by linarith : 0 ≤ -s₁)
              (Or.inr (hk₁_len.trans (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_left Real.pi_pos.le (by linarith)
                  (by linarith [hs₁.1])) 2)))]
          rw [abs_of_nonpos hx_nonpos, abs_of_nonpos hneg.le] at hx_eq
          exact (eq_const_and_eq_modelX_of_eq_right (by linarith) (hκTil_cont.mono hsub)
            (hxTil_cd.mono hsub) h1 hxTil_init.1 h2 h3
            (fun τ hτ ↦ hk₀ (-τ) (hmaps_neg (hsub hτ)))
            (fun τ hτ ↦ hk₁ (-τ) (hmaps_neg (hsub hτ))) h4
            (by simpa [xTil, sub_zero] using hx_eq) (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1
        · exact (eq_const_and_eq_modelY_of_eq_right (by linarith) (hκTil_cont.mono hsub)
            (hyTil_cd.mono hsub) g1 hyTil_init.1 g2 g3
            (fun τ hτ ↦ hk₀ (-τ) (hmaps_neg (hsub hτ)))
            (fun τ hτ ↦ hk₁ (-τ) (hmaps_neg (hsub hτ))) g4
            (by
              dsimp only [yTil, y] at hy_eq ⊢
              rw [neg_neg, hy_eq, show s₁ = -(-s₁) by ring, modelY_neg, sub_zero]
              simp only [neg_neg])
            (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1
      simpa [κTil] using htil
    · rw [uIcc_of_le hpos.le] at hs
      have hsub : Icc 0 s₁ ⊆ Icc (-L) L := Icc_subset_Icc (by linarith) hs₁.2
      obtain ⟨h1, h2, h3, h4⟩ := hsub_props_x s₁ hpos hs₁.2
      obtain ⟨g1, g2, g3, g4⟩ := hsub_props_y s₁ hpos hs₁.2
      rcases heq with hx_eq | hy_eq
      · have hb := (hbds_pos s₁ ⟨hpos.le, hs₁.2⟩).1
        have hx_nonneg : 0 ≤ x s₁ := (genSin_nonneg_of_nonneg hpos.le (Or.inr (hk₁_len.trans
          (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
              (by linarith [hs₁.2])) 2)))).trans hb
        rw [abs_of_nonneg hx_nonneg, abs_of_nonneg hpos.le] at hx_eq
        exact (eq_const_and_eq_modelX_of_eq_right hpos (hκ_cont.mono hsub) (hx_cd.mono hsub)
          h1 hx0 h2 h3 (fun t ht ↦ hk₀ t (hsub ht)) (fun t ht ↦ hk₁ t (hsub ht)) h4
          (by simpa [sub_zero] using hx_eq) s hs).1
      · exact (eq_const_and_eq_modelY_of_eq_right hpos (hκ_cont.mono hsub) (hy_cd.mono hsub)
          g1 hy0 g2 g3 (fun t ht ↦ hk₀ t (hsub ht)) (fun t ht ↦ hk₁ t (hsub ht)) g4
          (by simpa [sub_zero] using hy_eq) s hs).1

/-- **Corollary 5.6 (`\label{cor:global_graph}`, lines 1351–1368):**
If $c : \mathbb{R} \to \mathbb{R}^2$ is $C^4$ affine unit speed on all of $\mathbb{R}$ with
$\varkappa(s) \le 0$ for all $s \in \mathbb{R}$, then $c$ is injective on $\mathbb{R}$ and for
every basepoint $p_0 = c(s_0)$, $c(\mathbb{R})$ is globally a graph $\eta = f(\xi)$ over all of
$\mathbb{R}$ in the affine adapted coordinates at $p_0$. -/
theorem global_graph_of_curvature_nonpos
    {c : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc4 : ContDiff ℝ 4 c) (hunit : IsAffineUnitSpeedOn c univ)
    (hκ_nonpos : ∀ s : ℝ, affineCurvatureOn c univ s ≤ 0) (s₀ : ℝ) :
    Function.Injective c ∧
    IsGraphInAdaptedCoords c univ s₀ univ ∧
    graphingInterval c univ s₀ univ = univ ∧
    ∃ f : ℝ → ℝ, ∀ s : ℝ,
      affineAdaptedEta c univ s₀ (c s) = f (affineAdaptedXi c univ s₀ (c s)) := by
  let cShift : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ c (t + s₀)
  have hcShift4 : ContDiff ℝ 4 cShift := hc4.comp (contDiff_id.add contDiff_const)
  have huShift : IsAffineUnitSpeedOn cShift univ := by
    rw [isAffineUnitSpeedOn_iff]
    refine ⟨hcShift4.contDiffOn.of_le (by norm_num), fun t _ ↦ ?_⟩
    have hw := affineWronskianOn_comp_shift c univ s₀ t
    simp only [preimage_univ] at hw
    rw [hw]
    exact hunit.affineWronskianOn_eq_one (mem_univ (t + s₀))
  have hκShift_nonpos : ∀ t : ℝ, affineCurvatureOn cShift univ t ≤ 0 := fun t ↦ by
    have hκ_eq : affineCurvatureOn cShift univ t = affineCurvatureOn c univ (t + s₀) := by
      simp only [affineCurvatureOn_apply, iteratedDerivWithin_univ, cShift]
      rw [iteratedDeriv_comp_add_const, iteratedDeriv_comp_add_const]
    rw [hκ_eq]; exact hκ_nonpos (t + s₀)
  have hcoord_shift : ∀ L : ℝ, 0 < L → ∀ t : ℝ,
      affineAdaptedXi cShift (Icc (-L) L) 0 (cShift t) =
        affineAdaptedXi c univ s₀ (c (t + s₀)) := by
    intro L hL t
    have hsub : Icc (-L) L ⊆ univ := subset_univ _
    have huds := uniqueDiffOn_Icc (by linarith : -L < L)
    have h0_in : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith, by linarith⟩
    have hd1 : derivWithin cShift (Icc (-L) L) 0 = derivWithin c univ s₀ := by
      have h1 := (((hcShift4.contDiffOn (s := univ)).of_le (by norm_num)).differentiableOn
        one_ne_zero 0 (mem_univ 0)).hasDerivWithinAt.mono hsub
      rw [h1.derivWithin (huds 0 h0_in)]
      simp only [derivWithin_univ, cShift]; rw [deriv_comp_add_const, zero_add]
    have hd2 : iteratedDerivWithin 2 cShift (Icc (-L) L) 0 = iteratedDerivWithin 2 c univ s₀ := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub huds uniqueDiffOn_univ
        ((hcShift4.contDiffOn (s := univ)).of_le (by norm_num)) h0_in]
      simp only [← iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_univ, cShift]
      rw [iteratedDeriv_comp_add_const]; dsimp; rw [zero_add]
    simp only [affineAdaptedXi_def, hd2, cShift, zero_add]
  have hκShift_icc : ∀ L : ℝ, 0 < L → ∀ t ∈ Icc (-L) L,
      affineCurvatureOn cShift (Icc (-L) L) t ≤ 0 := by
    intro L hL t ht
    have hsub : Icc (-L) L ⊆ univ := subset_univ _
    have huds := uniqueDiffOn_Icc (by linarith : -L < L)
    simp only [affineCurvatureOn_apply, iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hsub huds uniqueDiffOn_univ
        ((hcShift4.contDiffOn (s := univ)).of_le (by norm_num)) ht,
      iteratedFDerivWithin_subset hsub huds uniqueDiffOn_univ
        ((hcShift4.contDiffOn (s := univ)).of_le (by norm_num)) ht]
    simpa [affineCurvatureOn_apply, iteratedDerivWithin_univ,
      iteratedDerivWithin_eq_iteratedFDerivWithin] using hκShift_nonpos t
  have hx_strict_mono : StrictMono (fun s ↦ affineAdaptedXi c univ s₀ (c s)) := by
    intro s₁ s₂ hs
    let L := max (|s₁ - s₀|) (|s₂ - s₀|) + 1
    have hL : 0 < L := by positivity
    have hsub : Icc (-L) L ⊆ univ := subset_univ _
    have huds := uniqueDiffOn_Icc (by linarith : -L < L)
    obtain ⟨tMin, _, htMin⟩ :=
      (isCompact_Icc : IsCompact (Icc (-L) L)).exists_isMinOn ⟨0, ⟨by linarith, by linarith⟩⟩
      (continuousOn_affineCurvatureOn ordConnected_Icc
        ⟨-L, left_mem_Icc.2 (by linarith), L, right_mem_Icc.2 (by linarith), by linarith⟩
        (hcShift4.contDiffOn.of_le (by norm_num)))
    let k₀ := affineCurvatureOn cShift (Icc (-L) L) tMin
    have huL := huShift.mono hsub huds uniqueDiffOn_univ
    have hbds := adapted_coord_bounds (c := cShift) (L := L) (k₀ := k₀) (k₁ := 0) hL
      hcShift4.contDiffOn huL (fun t ht ↦ htMin ht) (hκShift_icc L hL) (by positivity)
    have hx_cd := (adapted_xy_ivp (s₀ := 0) ordConnected_Icc
      ⟨-L, left_mem_Icc.2 (by linarith), L, right_mem_Icc.2 (by linarith), by linarith⟩
      (hcShift4.contDiffOn.of_le (by norm_num)) huL ⟨by linarith, by linarith⟩).1
    have hx_sm : StrictMonoOn (fun t ↦ affineAdaptedXi cShift (Icc (-L) L) 0 (cShift t))
        (Ioo (-L) L) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-L) L)
        (hx_cd.continuousOn.mono Ioo_subset_Icc_self) fun t ht ↦ ?_
      rw [interior_Ioo] at ht
      have hd_eq : deriv (fun τ ↦ affineAdaptedXi cShift (Icc (-L) L) 0 (cShift τ)) t =
          derivWithin (fun τ ↦ affineAdaptedXi cShift (Icc (-L) L) 0 (cShift τ))
            (Icc (-L) L) t :=
        ((hx_cd.differentiableOn (by norm_num) t
          (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.deriv
      rw [hd_eq]; exact hbds.1 t ht
    have h1_oo : s₁ - s₀ ∈ Ioo (-L) L :=
      ⟨by linarith [neg_abs_le (s₁ - s₀), le_max_left (|s₁ - s₀|) (|s₂ - s₀|)],
       by linarith [le_abs_self (s₁ - s₀), le_max_left (|s₁ - s₀|) (|s₂ - s₀|)]⟩
    have h2_oo : s₂ - s₀ ∈ Ioo (-L) L :=
      ⟨by linarith [neg_abs_le (s₂ - s₀), le_max_right (|s₁ - s₀|) (|s₂ - s₀|)],
       by linarith [le_abs_self (s₂ - s₀), le_max_right (|s₁ - s₀|) (|s₂ - s₀|)]⟩
    have hlt := hx_sm h1_oo h2_oo (by linarith)
    have he1 := hcoord_shift L hL (s₁ - s₀)
    have he2 := hcoord_shift L hL (s₂ - s₀)
    simp only [sub_add_cancel] at he1 he2
    dsimp only; rw [← he1, ← he2]; exact hlt
  have hgraph_univ : graphingInterval c univ s₀ univ = univ := by
    ext u
    refine ⟨fun _ ↦ mem_univ u, fun _ ↦ ?_⟩
    let L := |u| + 1
    have hL : 0 < L := by positivity
    have hsub : Icc (-L) L ⊆ univ := subset_univ _
    have huds := uniqueDiffOn_Icc (by linarith : -L < L)
    obtain ⟨tMin, _, htMin⟩ :=
      (isCompact_Icc : IsCompact (Icc (-L) L)).exists_isMinOn ⟨0, ⟨by linarith, by linarith⟩⟩
      (continuousOn_affineCurvatureOn ordConnected_Icc
        ⟨-L, left_mem_Icc.2 (by linarith), L, right_mem_Icc.2 (by linarith), by linarith⟩
        (hcShift4.contDiffOn.of_le (by norm_num)))
    let k₀ := affineCurvatureOn cShift (Icc (-L) L) tMin
    have hbds := adapted_coord_bounds (c := cShift) (L := L) (k₀ := k₀) (k₁ := 0) hL
      hcShift4.contDiffOn (huShift.mono hsub huds uniqueDiffOn_univ)
      (fun t ht ↦ htMin ht) (hκShift_icc L hL) (by positivity)
    have hu_mem : u ∈ Ioo (-genSin 0 L) (genSin 0 L) := by
      simp only [genSin_zero_coeff, mem_Ioo]
      exact ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
    obtain ⟨t, _, htu⟩ := hbds.2.2.2.1 hu_mem
    refine ⟨t + s₀, mem_univ _, ?_⟩
    dsimp only; rw [← hcoord_shift L hL t]; exact htu
  refine ⟨fun s₁ s₂ heq ↦ hx_strict_mono.injective (by simp [affineAdaptedXi_def, heq]),
    (fun s₁ _ s₂ _ heq ↦ hx_strict_mono.injective heq), hgraph_univ, ?_⟩
  let x : ℝ → ℝ := fun s ↦ affineAdaptedXi c univ s₀ (c s)
  let y : ℝ → ℝ := fun s ↦ affineAdaptedEta c univ s₀ (c s)
  refine ⟨fun u ↦ y (Function.invFun x u), fun s ↦ ?_⟩
  dsimp only
  rw [Function.leftInverse_invFun hx_strict_mono.injective s]

/-- **Example 5.7 (lines 1370–1380):** for any $k > 0$, the circle
$c(s) = (k^{-3/4}\cos(k^{1/2}s), k^{-3/4}\sin(k^{1/2}s))$ is $C^\infty$ affine unit speed with
constant affine curvature $k$, is periodic (not injective), and is not globally a graph in any
adapted coordinate system. -/
theorem example_circle_not_global_graph {k : ℝ} (hk : 0 < k) :
    let r : ℝ := k ^ (-(3 / 4 : ℝ))
    let c : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun s ↦ WithLp.toLp 2 ![r * Real.cos (Real.sqrt k * s), r * Real.sin (Real.sqrt k * s)]
    ContDiff ℝ (⊤ : ℕ∞) c ∧
    IsAffineUnitSpeedOn c univ ∧
    (∀ s : ℝ, affineCurvatureOn c univ s = k) ∧
    c (2 * Real.pi / Real.sqrt k) = c 0 ∧
    ¬ Function.Injective c ∧
    ∀ s₀ : ℝ, ¬ IsGraphInAdaptedCoords c univ s₀ univ := by
  let r : ℝ := k ^ (-(3 / 4 : ℝ))
  let c : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 ![r * Real.cos (Real.sqrt k * s), r * Real.sin (Real.sqrt k * s)]
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hsqrt_sq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have hr_pow : r ^ 2 * Real.sqrt k * k = 1 := by
    dsimp only [r]
    rw [← Real.rpow_natCast (k ^ (-(3 / 4 : ℝ))) 2, ← Real.rpow_mul hk.le,
      Real.sqrt_eq_rpow, ← Real.rpow_add hk]
    calc k ^ (-(3 / 4 : ℝ) * (2 : ℕ) + 1 / 2) * k
        = k ^ (-(1 : ℝ)) * k ^ (1 : ℝ) := by norm_num
      _ = k ^ (-(1 : ℝ) + 1) := (Real.rpow_add hk _ _).symm
      _ = 1 := by norm_num
  have hcd : ContDiff ℝ (⊤ : ℕ∞) c := by
    let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    have heq : c = e ∘
        fun s ↦ ![r * Real.cos (Real.sqrt k * s), r * Real.sin (Real.sqrt k * s)] :=
      rfl
    rw [heq]
    refine e.contDiff.comp (contDiff_pi.2 fun i ↦ ?_)
    fin_cases i
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hcd4 : ContDiff ℝ 4 c := hcd.of_le (by norm_num)
  have hcd3 : ContDiff ℝ 3 (deriv c) := (contDiff_succ_iff_deriv (n := 3).1 hcd4).2.2
  have hcd2 : ContDiff ℝ 2 (iteratedDeriv 2 c) := by
    have heq : iteratedDeriv 2 c = deriv (deriv c) := by
      ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq]; exact (contDiff_succ_iff_deriv (n := 2).1 hcd3).2.2
  let projCoord : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hd1 : ∀ s : ℝ, deriv c s =
      WithLp.toLp 2 ![-r * Real.sqrt k * Real.sin (Real.sqrt k * s),
        r * Real.sqrt k * Real.cos (Real.sqrt k * s)] := by
    intro s; ext i; fin_cases i
    · have h0 : HasDerivAt (fun t : ℝ ↦ projCoord 0 (c t))
          (-r * Real.sqrt k * Real.sin (Real.sqrt k * s)) s :=
        (((Real.hasDerivAt_cos (Real.sqrt k * s)).comp s
          ((hasDerivAt_id' s).const_mul (Real.sqrt k))).const_mul r).congr_deriv (by ring)
      have hproj := ((projCoord 0).hasFDerivAt.comp_hasDerivAt s
        ((hcd4.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
      dsimp only [Function.comp_def] at hproj
      exact (hproj.symm.trans h0.deriv)
    · have h1 : HasDerivAt (fun t : ℝ ↦ projCoord 1 (c t))
          (r * Real.sqrt k * Real.cos (Real.sqrt k * s)) s :=
        (((Real.hasDerivAt_sin (Real.sqrt k * s)).comp s
          ((hasDerivAt_id' s).const_mul (Real.sqrt k))).const_mul r).congr_deriv (by ring)
      have hproj := ((projCoord 1).hasFDerivAt.comp_hasDerivAt s
        ((hcd4.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
      dsimp only [Function.comp_def] at hproj
      exact (hproj.symm.trans h1.deriv)
  have hd2 : ∀ s : ℝ, iteratedDeriv 2 c s =
      WithLp.toLp 2 ![-r * k * Real.cos (Real.sqrt k * s),
        -r * k * Real.sin (Real.sqrt k * s)] := by
    intro s; rw [iteratedDeriv_succ, iteratedDeriv_one]; ext i; fin_cases i
    · have h0 : HasDerivAt (fun t : ℝ ↦ projCoord 0 (deriv c t))
          (-r * k * Real.cos (Real.sqrt k * s)) s := by
        have hfun : (fun t : ℝ ↦ projCoord 0 (deriv c t)) =
            fun t ↦ (-r * Real.sqrt k) * Real.sin (Real.sqrt k * t) :=
          funext fun t ↦ by rw [hd1 t]; rfl
        rw [hfun]
        exact (((Real.hasDerivAt_sin (Real.sqrt k * s)).comp s
          ((hasDerivAt_id' s).const_mul (Real.sqrt k))).const_mul (-r * Real.sqrt k)).congr_deriv
          (by calc (-r * Real.sqrt k) * (Real.cos (Real.sqrt k * s) * (Real.sqrt k * 1))
                = -r * (Real.sqrt k ^ 2) * Real.cos (Real.sqrt k * s) := by ring
              _ = -r * k * Real.cos (Real.sqrt k * s) := by rw [hsqrt_sq])
      have hproj := ((projCoord 0).hasFDerivAt.comp_hasDerivAt s
        ((hcd3.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
      dsimp only [Function.comp_def] at hproj
      exact (hproj.symm.trans h0.deriv)
    · have h1 : HasDerivAt (fun t : ℝ ↦ projCoord 1 (deriv c t))
          (-r * k * Real.sin (Real.sqrt k * s)) s := by
        have hfun : (fun t : ℝ ↦ projCoord 1 (deriv c t)) =
            fun t ↦ (r * Real.sqrt k) * Real.cos (Real.sqrt k * t) :=
          funext fun t ↦ by rw [hd1 t]; rfl
        rw [hfun]
        exact (((Real.hasDerivAt_cos (Real.sqrt k * s)).comp s
          ((hasDerivAt_id' s).const_mul (Real.sqrt k))).const_mul (r * Real.sqrt k)).congr_deriv
          (by calc (r * Real.sqrt k) * (-Real.sin (Real.sqrt k * s) * (Real.sqrt k * 1))
                = -r * (Real.sqrt k ^ 2) * Real.sin (Real.sqrt k * s) := by ring
              _ = -r * k * Real.sin (Real.sqrt k * s) := by rw [hsqrt_sq])
      have hproj := ((projCoord 1).hasFDerivAt.comp_hasDerivAt s
        ((hcd3.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
      dsimp only [Function.comp_def] at hproj
      exact (hproj.symm.trans h1.deriv)
  have hd3 : ∀ s : ℝ, iteratedDeriv 3 c s = (-k) • deriv c s := by
    intro s; rw [iteratedDeriv_succ]; ext i; fin_cases i
    · have h0 : HasDerivAt (fun t : ℝ ↦ projCoord 0 (iteratedDeriv 2 c t))
          ((-k) * (-r * Real.sqrt k * Real.sin (Real.sqrt k * s))) s := by
        have hfun : (fun t : ℝ ↦ projCoord 0 (iteratedDeriv 2 c t)) =
            fun t ↦ (-r * k) * Real.cos (Real.sqrt k * t) := funext fun t ↦ by rw [hd2 t]; rfl
        rw [hfun]
        exact (((Real.hasDerivAt_cos (Real.sqrt k * s)).comp s
          ((hasDerivAt_id' s).const_mul (Real.sqrt k))).const_mul (-r * k)).congr_deriv (by ring)
      have hproj := ((projCoord 0).hasFDerivAt.comp_hasDerivAt s
        ((hcd2.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
      dsimp only [Function.comp_def] at hproj
      rw [hd1 s]; exact (hproj.symm.trans h0.deriv)
    · have h1 : HasDerivAt (fun t : ℝ ↦ projCoord 1 (iteratedDeriv 2 c t))
          ((-k) * (r * Real.sqrt k * Real.cos (Real.sqrt k * s))) s := by
        have hfun : (fun t : ℝ ↦ projCoord 1 (iteratedDeriv 2 c t)) =
            fun t ↦ (-r * k) * Real.sin (Real.sqrt k * t) := funext fun t ↦ by rw [hd2 t]; rfl
        rw [hfun]
        exact (((Real.hasDerivAt_sin (Real.sqrt k * s)).comp s
          ((hasDerivAt_id' s).const_mul (Real.sqrt k))).const_mul (-r * k)).congr_deriv (by ring)
      have hproj := ((projCoord 1).hasFDerivAt.comp_hasDerivAt s
        ((hcd2.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
      dsimp only [Function.comp_def] at hproj
      rw [hd1 s]; exact (hproj.symm.trans h1.deriv)
  have hunit : IsAffineUnitSpeedOn c univ := by
    rw [isAffineUnitSpeedOn_iff]
    refine ⟨hcd.contDiffOn.of_le (by norm_num), fun s _ ↦ ?_⟩
    rw [affineWronskianOn_apply, derivWithin_univ, iteratedDerivWithin_univ, hd1 s, hd2 s,
      Affine.planarDetForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (-r * Real.sqrt k * Real.sin (Real.sqrt k * s)) * (-r * k * Real.sin (Real.sqrt k * s)) -
          r * Real.sqrt k * Real.cos (Real.sqrt k * s) * (-r * k * Real.cos (Real.sqrt k * s))
        = (r ^ 2 * Real.sqrt k * k) *
            (Real.sin (Real.sqrt k * s) ^ 2 + Real.cos (Real.sqrt k * s) ^ 2) := by ring
      _ = 1 * 1 := by rw [hr_pow, Real.sin_sq_add_cos_sq]
      _ = 1 := mul_one 1
  have hcurv : ∀ s : ℝ, affineCurvatureOn c univ s = k := fun s ↦ by
    rw [affineCurvatureOn_apply, iteratedDerivWithin_univ, iteratedDerivWithin_univ, hd2 s, hd3 s,
      hd1 s, Affine.planarDetForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.smul_apply,
      smul_eq_mul]
    calc (-r * k * Real.cos (Real.sqrt k * s)) *
            (-k * (r * Real.sqrt k * Real.cos (Real.sqrt k * s))) -
          (-r * k * Real.sin (Real.sqrt k * s)) *
            (-k * (-r * Real.sqrt k * Real.sin (Real.sqrt k * s)))
        = (r ^ 2 * Real.sqrt k * k) * k *
            (Real.cos (Real.sqrt k * s) ^ 2 + Real.sin (Real.sqrt k * s) ^ 2) := by ring
      _ = 1 * k * 1 := by rw [hr_pow, Real.cos_sq_add_sin_sq]
      _ = k := by ring
  have hper : c (2 * Real.pi / Real.sqrt k) = c 0 := by
    have harg : Real.sqrt k * (2 * Real.pi / Real.sqrt k) = 2 * Real.pi :=
      mul_div_cancel₀ _ hsqrt_pos.ne'
    dsimp only [c]; rw [harg, mul_zero, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero,
      Real.sin_zero]
  have hT_ne : 2 * Real.pi / Real.sqrt k ≠ 0 := by positivity
  refine ⟨hcd, hunit, hcurv, hper, fun hinj ↦ hT_ne (hinj hper), fun s₀ hgraph ↦ hT_ne ?_⟩
  refine hgraph (mem_univ (2 * Real.pi / Real.sqrt k)) (mem_univ 0) ?_
  change affineAdaptedXi c univ s₀ (c (2 * Real.pi / Real.sqrt k)) =
    affineAdaptedXi c univ s₀ (c 0)
  rw [hper]

/-- **Theorem 5.8 (`\label{thm:triangle2}`, lines 1384–1413):**
Let $c : [0, 2L] \to \mathbb{R}^2$ ($L > 0$, affine arc length $\Lambda(\mathcal{C}) = 2L$) be
$C^4$ affine unit speed with $k_0 \le \varkappa(s) \le k_1$ on $[0, 2L]$ and
$k_1 \le (\pi/(2L))^2$. Then for any three ordered parameters $0 \le s_1 < s_2 < s_3 \le 2L$,
$$\mathrm{area}(\triangle c(s_1) c(s_2) c(s_3))
  \le \overline{x}_{k_0}(L)\,\overline{y}_{k_0}(L),$$
with equality if and only if $\varkappa(s) = k_0$ for all $s \in [0, 2L]$, $s_1 = 0$, $s_2 = L$,
and $s_3 = 2L$. -/
theorem triangleArea_le_modelHomotheticArea_half
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {L k₀ k₁ : ℝ} (hL : 0 < L)
    (hc4 : ContDiffOn ℝ 4 c (Icc 0 (2 * L)))
    (hunit : IsAffineUnitSpeedOn c (Icc 0 (2 * L)))
    (hk₀ : ∀ s ∈ Icc 0 (2 * L), k₀ ≤ affineCurvatureOn c (Icc 0 (2 * L)) s)
    (hk₁ : ∀ s ∈ Icc 0 (2 * L), affineCurvatureOn c (Icc 0 (2 * L)) s ≤ k₁)
    (hk₁_len : k₁ ≤ (Real.pi / (2 * L)) ^ 2)
    {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ∈ Icc 0 (2 * L)) (hs₃ : s₃ ∈ Icc 0 (2 * L))
    (hs₁₂ : s₁ < s₂) (hs₂₃ : s₂ < s₃) :
    triangleArea (c s₁) (c s₂) (c s₃) ≤ modelHomotheticArea k₀ L ∧
      (triangleArea (c s₁) (c s₂) (c s₃) = modelHomotheticArea k₀ L ↔
        (∀ s ∈ Icc 0 (2 * L), affineCurvatureOn c (Icc 0 (2 * L)) s = k₀) ∧
        s₁ = 0 ∧ s₂ = L ∧ s₃ = 2 * L) := by
  let cMid : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ c (t + L)
  have hmaps : MapsTo (fun t : ℝ ↦ t + L) (Icc (-L) L) (Icc 0 (2 * L)) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmaps_inv : MapsTo (fun s : ℝ ↦ s + (-L)) (Icc 0 (2 * L)) (Icc (-L) L) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcMid4 : ContDiffOn ℝ 4 cMid (Icc (-L) L) :=
    hc4.comp (contDiff_id.add contDiff_const).contDiffOn hmaps
  have huMid : IsAffineUnitSpeedOn cMid (Icc (-L) L) := by
    rw [isAffineUnitSpeedOn_iff]
    refine ⟨hcMid4.of_le (by norm_num), fun t ht ↦ ?_⟩
    have hw := affineWronskianOn_comp_shift c (Icc 0 (2 * L)) L t
    have hpre : (· + L) ⁻¹' Icc 0 (2 * L) = Icc (-L) L := by
      ext u; simp only [mem_preimage, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [hpre] at hw
    rw [hw]
    exact hunit.affineWronskianOn_eq_one (hmaps ht)
  have hκMid_eq : ∀ t ∈ Icc (-L) L,
      affineCurvatureOn cMid (Icc (-L) L) t = affineCurvatureOn c (Icc 0 (2 * L)) (t + L) := by
    intro t ht
    have hud1 := uniqueDiffOn_Icc (by linarith : -L < L)
    have hud2 := uniqueDiffOn_Icc (by linarith : (0 : ℝ) < 2 * L)
    have hshift_iter : ∀ n ≤ 3, ∀ τ ∈ Icc (-L) L,
        iteratedDerivWithin n cMid (Icc (-L) L) τ =
          iteratedDerivWithin n c (Icc 0 (2 * L)) (τ + L) := by
      intro n hn
      induction n with
      | zero => intro τ _; simp [cMid]
      | succ m ih =>
        intro τ hτ
        have ih' := ih (Nat.le_of_succ_le hn)
        have hlt : (m : WithTop ℕ∞) < 4 := by
          exact_mod_cast Nat.lt_succ_of_le (Nat.le_of_succ_le hn)
        have hd_c := ((hc4.differentiableOn_iteratedDerivWithin hlt hud2 (τ + L)
          (hmaps hτ)).hasDerivWithinAt.scomp τ
          ((hasDerivAt_id' τ).add_const L).hasDerivWithinAt hmaps).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall ih') (ih' τ hτ)
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
        rw [one_smul] at hd_c
        exact hd_c.derivWithin (hud1 τ hτ)
    simp only [affineCurvatureOn_apply, hshift_iter 2 (by decide) t ht,
      hshift_iter 3 (le_refl 3) t ht]
  have hbds := adapted_coord_bounds (c := cMid) (L := L) (k₀ := k₀) (k₁ := k₁) hL
    hcMid4 huMid (fun t ht ↦ by rw [hκMid_eq t ht]; exact hk₀ _ (hmaps ht))
    (fun t ht ↦ by rw [hκMid_eq t ht]; exact hk₁ _ (hmaps ht)) hk₁_len
  let φ := affineAdaptedCoords cMid (Icc (-L) L) 0
  have hφ_sam : IsSpecialAffineMotion φ :=
    isSpecialAffineMotion_affineAdaptedCoords huMid ⟨by linarith, by linarith⟩
  let x : ℝ → ℝ := fun t ↦ affineAdaptedXi cMid (Icc (-L) L) 0 (cMid t)
  let y : ℝ → ℝ := fun t ↦ affineAdaptedEta cMid (Icc (-L) L) 0 (cMid t)
  have hφ_c : ∀ t : ℝ, φ (cMid t) = ![x t, y t] := fun _ ↦ rfl
  let t₁ := s₁ - L; let t₂ := s₂ - L; let t₃ := s₃ - L
  have ht₁ : t₁ ∈ Icc (-L) L := ⟨by linarith [hs₁.1], by linarith [hs₃.2]⟩
  have ht₂ : t₂ ∈ Icc (-L) L := ⟨by linarith [hs₁.1], by linarith [hs₃.2]⟩
  have ht₃ : t₃ ∈ Icc (-L) L := ⟨by linarith [hs₁.1], by linarith [hs₃.2]⟩
  have ht₁₂ : t₁ < t₂ := by dsimp [t₁, t₂]; linarith
  have ht₂₃ : t₂ < t₃ := by dsimp [t₂, t₃]; linarith
  have hk₀_le : k₀ ≤ (Real.pi / (2 * L)) ^ 2 :=
    (hk₀ 0 ⟨le_rfl, by linarith⟩).trans ((hk₁ 0 ⟨le_rfl, by linarith⟩).trans hk₁_len)
  have hk₀_lt_pi_div : k₀ ≤ 0 ∨ L < Real.pi / Real.sqrt k₀ := by
    rcases le_or_gt k₀ 0 with hk0 | hk0
    · exact Or.inl hk0
    · right
      have hsqrt_pos : 0 < Real.sqrt k₀ := Real.sqrt_pos.2 hk0
      have hsqrt_le : Real.sqrt k₀ ≤ Real.pi / (2 * L) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi / (2 * L))]
        exact Real.sqrt_le_sqrt hk₀_le
      have h2L : 2 * L ≤ Real.pi / Real.sqrt k₀ := by
        rw [le_div_iff₀ hsqrt_pos]
        linarith [(le_div_iff₀ (by positivity : 0 < 2 * L)).1 hsqrt_le]
      linarith
  have hX_pos : 0 < modelX k₀ L := genSin_pos_of_pos hL hk₀_lt_pi_div
  have hY_pos : 0 < modelY k₀ L := modelY_pos_of_pos hL (hk₀_lt_pi_div.imp_right fun hlt ↦ by
    have hpi_nn : 0 ≤ Real.pi / Real.sqrt k₀ := div_nonneg Real.pi_pos.le (Real.sqrt_nonneg k₀)
    have h2 : Real.pi / Real.sqrt k₀ ≤ 2 * Real.pi / Real.sqrt k₀ := by
      rw [mul_div_assoc]; linarith
    exact hlt.trans_le h2)
  have hY_mono : StrictMonoOn (modelY k₀) (Icc 0 L) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 L) (contDiff_modelY k₀ 1).continuous.continuousOn
      fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hasDerivAt_modelY k₀ s).deriv]
    refine genSin_pos_of_pos hs.1 (hk₀_lt_pi_div.imp_right fun hlt ↦ hs.2.trans hlt)
  have hx_box : ∀ t ∈ Icc (-L) L, -modelX k₀ L ≤ x t ∧ x t ≤ modelX k₀ L := by
    intro t ht
    obtain ⟨_, h2, _, _⟩ := hbds.2.2.1 t ht
    have hmono := (strictMonoOn_modelX_Icc_of_pi_div_two_sq hL hk₀_le).monotoneOn
      ⟨abs_nonneg t, abs_le.2 ⟨ht.1, ht.2⟩⟩ ⟨hL.le, le_rfl⟩ (abs_le.2 ⟨ht.1, ht.2⟩)
    have habs_le : |x t| ≤ modelX k₀ L := h2.trans hmono
    exact abs_le.1 habs_le
  have hy_box : ∀ t ∈ Icc (-L) L, 0 ≤ y t ∧ y t ≤ modelY k₀ L := by
    intro t ht
    obtain ⟨_, _, h3, h4⟩ := hbds.2.2.1 t ht
    refine ⟨(modelY_nonneg k₁ t).trans h3, h4.trans ?_⟩
    rcases le_total 0 t with ht0 | ht0
    · exact hY_mono.monotoneOn ⟨ht0, ht.2⟩ ⟨hL.le, le_rfl⟩ ht.2
    · rw [show t = -(-t) by ring, modelY_neg]
      exact hY_mono.monotoneOn ⟨by linarith, by linarith [ht.1]⟩ ⟨hL.le, le_rfl⟩
        (by linarith [ht.1])
  have htri_eq : triangleArea (c s₁) (c s₂) (c s₃) =
      |(x t₂ - x t₁) * (y t₃ - y t₂) + (x t₃ - x t₂) * (y t₁ - y t₂)| / 2 := by
    have hshift : c s₁ = cMid t₁ ∧ c s₂ = cMid t₂ ∧ c s₃ = cMid t₃ := by
      simp [cMid, t₁, t₂, t₃]
    rw [hshift.1, hshift.2.1, hshift.2.2, ← triangleArea_specialAffineMotion hφ_sam,
      triangleArea_def, Affine.planarDetForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.sub_apply,
      hφ_c]
    congr 2; ring
  have hx_strict : StrictMonoOn x (Icc (-L) L) := by
    have hneL : (Icc (-L) L).Nontrivial :=
      ⟨-L, left_mem_Icc.2 (by linarith : -L ≤ L), L, right_mem_Icc.2 (by linarith : -L ≤ L),
        (by linarith : -L ≠ L)⟩
    have hx_cd := (adapted_xy_ivp ordConnected_Icc hneL
      (hcMid4.of_le (by norm_num)) huMid ⟨(by linarith : -L ≤ 0), (by linarith : (0 : ℝ) ≤ L)⟩).1
    refine strictMonoOn_of_deriv_pos (convex_Icc (-L) L) hx_cd.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd_eq : deriv x t = derivWithin x (Icc (-L) L) t :=
      ((hx_cd.differentiableOn (by norm_num) t
        (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.deriv
    rw [hd_eq]; exact hbds.1 t ht
  have hx12_pos : 0 < x t₂ - x t₁ := sub_pos.2 (hx_strict ht₁ ht₂ ht₁₂)
  have hx23_pos : 0 < x t₃ - x t₂ := sub_pos.2 (hx_strict ht₂ ht₃ ht₂₃)
  have hy32_le : |y t₃ - y t₂| ≤ modelY k₀ L := by
    rw [abs_le]; constructor <;> linarith [(hy_box t₂ ht₂).1, (hy_box t₂ ht₂).2,
      (hy_box t₃ ht₃).1, (hy_box t₃ ht₃).2]
  have hy12_le : |y t₁ - y t₂| ≤ modelY k₀ L := by
    rw [abs_le]; constructor <;> linarith [(hy_box t₁ ht₁).1, (hy_box t₁ ht₁).2,
      (hy_box t₂ ht₂).1, (hy_box t₂ ht₂).2]
  have hx31_le : x t₃ - x t₁ ≤ 2 * modelX k₀ L := by
    linarith [(hx_box t₁ ht₁).1, (hx_box t₃ ht₃).2]
  have hbound : triangleArea (c s₁) (c s₂) (c s₃) ≤ modelHomotheticArea k₀ L := by
    rw [htri_eq, modelHomotheticArea_def]
    have habs1 : |(x t₂ - x t₁) * (y t₃ - y t₂) + (x t₃ - x t₂) * (y t₁ - y t₂)| ≤
        (x t₂ - x t₁) * |y t₃ - y t₂| + (x t₃ - x t₂) * |y t₁ - y t₂| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_pos hx12_pos, abs_of_pos hx23_pos])
    have habs2 : (x t₂ - x t₁) * |y t₃ - y t₂| + (x t₃ - x t₂) * |y t₁ - y t₂| ≤
        (x t₃ - x t₁) * modelY k₀ L := by
      nlinarith
    have habs3 : (x t₃ - x t₁) * modelY k₀ L ≤ 2 * (modelX k₀ L * modelY k₀ L) := by
      nlinarith
    linarith
  refine ⟨hbound, ⟨fun heq ↦ ?_, ?_⟩⟩
  · -- Necessity of $\varkappa \equiv k_0$, $s_1 = 0$, $s_2 = L$, $s_3 = 2L$
    rw [htri_eq, modelHomotheticArea_def] at heq
    have habs1 : |(x t₂ - x t₁) * (y t₃ - y t₂) + (x t₃ - x t₂) * (y t₁ - y t₂)| ≤
        (x t₂ - x t₁) * |y t₃ - y t₂| + (x t₃ - x t₂) * |y t₁ - y t₂| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_pos hx12_pos, abs_of_pos hx23_pos])
    have habs2 : (x t₂ - x t₁) * |y t₃ - y t₂| + (x t₃ - x t₂) * |y t₁ - y t₂| ≤
        (x t₃ - x t₁) * modelY k₀ L := by nlinarith
    have hx31_eq : x t₃ - x t₁ = 2 * modelX k₀ L := by nlinarith
    have hx1_eq : x t₁ = -modelX k₀ L := by linarith [(hx_box t₁ ht₁).1, (hx_box t₃ ht₃).2]
    have hx3_eq : x t₃ = modelX k₀ L := by linarith [(hx_box t₁ ht₁).1, (hx_box t₃ ht₃).2]
    have hy32_eq : |y t₃ - y t₂| = modelY k₀ L := by nlinarith
    have hy12_eq : |y t₁ - y t₂| = modelY k₀ L := by nlinarith
    have hy_corners : (y t₁ = modelY k₀ L ∧ y t₂ = 0 ∧ y t₃ = modelY k₀ L) ∨
        (y t₁ = 0 ∧ y t₂ = modelY k₀ L ∧ y t₃ = 0) := by
      rcases abs_cases (y t₃ - y t₂) with ⟨h32, h32_nn⟩ | ⟨h32, h32_neg⟩ <;>
        rcases abs_cases (y t₁ - y t₂) with ⟨h12, h12_nn⟩ | ⟨h12, h12_neg⟩
      · left
        have hy2_0 : y t₂ = 0 := by linarith [(hy_box t₂ ht₂).1, (hy_box t₃ ht₃).2]
        exact ⟨by linarith, hy2_0, by linarith⟩
      · exfalso; linarith [(hy_box t₁ ht₁).1, (hy_box t₃ ht₃).2, hY_pos]
      · exfalso; linarith [(hy_box t₁ ht₁).2, (hy_box t₃ ht₃).1, hY_pos]
      · right
        have hy2_Y : y t₂ = modelY k₀ L := by linarith [(hy_box t₂ ht₂).2, (hy_box t₃ ht₃).1]
        exact ⟨by linarith, hy2_Y, by linarith⟩
    have ht1_eq : t₁ = -L := by
      by_contra hne
      have hlt : t₁ > -L := lt_of_le_of_ne ht₁.1 (Ne.symm hne)
      have hmono := (strictMonoOn_modelX_Icc_of_pi_div_two_sq hL hk₀_le)
        ⟨abs_nonneg t₁, abs_le.2 ⟨ht₁.1, ht₁.2⟩⟩ ⟨hL.le, le_rfl⟩
        (abs_lt.2 ⟨hlt, (ht₁₂.trans ht₂₃).trans_le ht₃.2⟩)
      have habs := (hbds.2.2.1 t₁ ht₁).2.1
      linarith [neg_abs_le (x t₁)]
    have ht3_eq : t₃ = L := by
      by_contra hne
      have hlt : t₃ < L := lt_of_le_of_ne ht₃.2 hne
      have hmono := (strictMonoOn_modelX_Icc_of_pi_div_two_sq hL hk₀_le)
        ⟨abs_nonneg t₃, abs_le.2 ⟨ht₃.1, ht₃.2⟩⟩ ⟨hL.le, le_rfl⟩
        (abs_lt.2 ⟨ht₁.1.trans_lt (ht₁₂.trans ht₂₃), hlt⟩)
      have habs := (hbds.2.2.1 t₃ ht₃).2.1
      linarith [le_abs_self (x t₃)]
    have hcurv_mid : ∀ t ∈ Icc (-L) L, affineCurvatureOn cMid (Icc (-L) L) t = k₀ := by
      intro t ht
      rcases le_total 0 t with ht0 | ht0
      · have hxL_eq : |x L| = modelX k₀ |L| := by
          have ht3_abs : |t₃| = L := by rw [ht3_eq, abs_of_pos hL]
          rw [← ht3_eq, hx3_eq, abs_of_pos hX_pos, ht3_abs]
        exact hbds.2.2.2.2.2 L ⟨by linarith, le_rfl⟩ hL.ne' (Or.inl hxL_eq) t
          (by rw [uIcc_of_le hL.le]; exact ⟨ht0, ht.2⟩)
      · have hxNegL_eq : |x (-L)| = modelX k₀ |(-L)| := by
          rw [abs_neg, abs_of_pos hL, ← ht1_eq, hx1_eq, abs_neg, abs_of_pos hX_pos]
        exact hbds.2.2.2.2.2 (-L) ⟨le_rfl, by linarith⟩ (by linarith) (Or.inl hxNegL_eq) t
          (by rw [uIcc_of_ge (by linarith)]; exact ⟨ht.1, ht0⟩)
    have ht2_eq : t₂ = 0 := by
      rcases hy_corners with ⟨_, hy2_0, _⟩ | ⟨hy1_0, _, _⟩
      · by_contra ht2_ne
        have hy_gt : 0 < y t₂ := by
          have hb := (hbds.2.2.1 t₂ ht₂).2.2.1
          have hy_pos : 0 < modelY k₁ t₂ := by
            rcases lt_or_gt_of_ne ht2_ne with hneg | hpos
            · rw [show t₂ = -(-t₂) by ring, modelY_neg]
              have hle_2L : -t₂ ≤ 2 * L := by linarith [ht₂.1]
              exact modelY_pos_of_pi_div_sq (by linarith) (hk₁_len.trans
                (pow_le_pow_left₀ (by positivity)
                  (div_le_div_of_nonneg_left Real.pi_pos.le (by linarith : 0 < -t₂)
                    hle_2L) 2))
            · exact modelY_pos_of_pi_div_sq hpos (hk₁_len.trans
                (pow_le_pow_left₀ (by positivity)
                  (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
                    (by linarith [ht₂.2, hpos])) 2))
          linarith
        linarith
      · exfalso
        have hy1_pos : 0 < y (-L) := by
          have hb := (hbds.2.2.1 (-L) ⟨le_rfl, by linarith⟩).2.2.1
          have hy_pos : 0 < modelY k₁ (-L) := by
            rw [show -L = -(L) by ring, modelY_neg]
            exact modelY_pos_of_pi_div_sq hL (hk₁_len.trans
              (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
                  (by linarith)) 2))
          linarith
        rw [ht1_eq] at hy1_0; linarith
    refine ⟨fun s hs ↦ ?_, by dsimp [t₁] at ht1_eq; linarith,
      by dsimp [t₂] at ht2_eq; linarith, by dsimp [t₃] at ht3_eq; linarith⟩
    have h1 := hcurv_mid (s - L) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hκMid_eq (s - L) ⟨by linarith [hs.1], by linarith [hs.2]⟩, sub_add_cancel] at h1
    exact h1
  · -- Sufficiency: when $\varkappa \equiv k_0$, $s_1 = 0, s_2 = L, s_3 = 2L$, area = $H_{k_0}(L)$
    rintro ⟨hκ_const, hs₁_eq, hs₂_eq, hs₃_eq⟩
    have hcurv_mid : ∀ t ∈ Icc (-L) L, affineCurvatureOn cMid (Icc (-L) L) t = k₀ := fun t ht ↦ by
      rw [hκMid_eq t ht]; exact hκ_const (t + L) (hmaps ht)
    have hbds0 := adapted_coord_bounds (c := cMid) (L := L) (k₀ := k₀) (k₁ := k₀) hL
      hcMid4 huMid (fun t ht ↦ (hcurv_mid t ht).ge) (fun t ht ↦ (hcurv_mid t ht).le) hk₀_le
    have hL_in : L ∈ Icc (-L) L := ⟨by linarith, le_rfl⟩
    have hNegL_in : -L ∈ Icc (-L) L := ⟨le_rfl, by linarith⟩
    have hx0_eq : x 0 = 0 := by simp [x, affineAdaptedXi_def, Affine.planarDetForm_apply]
    have hx_L : x L = modelX k₀ L := by
      obtain ⟨h1, h2, _, _⟩ := hbds0.2.2.1 L hL_in
      have hx_pos : 0 < x L := by
        simpa only [hx0_eq] using
          hx_strict ⟨(by linarith : -L ≤ 0), (by linarith : (0 : ℝ) ≤ L)⟩ hL_in hL
      rw [abs_of_pos hL, abs_of_pos hx_pos] at h1 h2; linarith
    have hx_NegL : x (-L) = -modelX k₀ L := by
      obtain ⟨h1, h2, _, _⟩ := hbds0.2.2.1 (-L) hNegL_in
      have hx_neg : x (-L) < 0 := by
        simpa only [hx0_eq] using hx_strict hNegL_in
          ⟨(by linarith : -L ≤ 0), (by linarith : (0 : ℝ) ≤ L)⟩ (neg_lt_zero.2 hL)
      rw [abs_neg, abs_of_pos hL, abs_of_neg hx_neg] at h1 h2; linarith
    have hy_L : y L = modelY k₀ L := by
      obtain ⟨_, _, h3, h4⟩ := hbds0.2.2.1 L hL_in; linarith
    have hy_NegL : y (-L) = modelY k₀ L := by
      obtain ⟨_, _, h3, h4⟩ := hbds0.2.2.1 (-L) hNegL_in
      rw [modelY_neg] at h3 h4; linarith
    have hy_0 : y 0 = 0 := by simp [y, affineAdaptedEta_def, Affine.planarDetForm_apply]
    have hx_0 : x 0 = 0 := by simp [x, affineAdaptedXi_def, Affine.planarDetForm_apply]
    have ht1_eq : t₁ = -L := by dsimp [t₁]; linarith
    have ht2_eq : t₂ = 0 := by dsimp [t₂]; linarith
    have ht3_eq : t₃ = L := by dsimp [t₃]; linarith
    rw [htri_eq, ht1_eq, ht2_eq, ht3_eq, hx_NegL, hx_0, hx_L, hy_NegL, hy_0, hy_L,
      modelHomotheticArea_def]
    have hid : (0 - -modelX k₀ L) * (modelY k₀ L - 0) +
        (modelX k₀ L - 0) * (modelY k₀ L - 0) = 2 * (modelX k₀ L * modelY k₀ L) := by ring
    rw [hid, abs_of_nonneg (mul_nonneg zero_le_two (mul_nonneg hX_pos.le hY_pos.le))]
    ring

end AdaptedCoordinateBoundsTheorem

end

end

end Papers.arxiv_2302_03809
