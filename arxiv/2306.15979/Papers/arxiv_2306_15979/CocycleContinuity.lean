module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tom Meyerovitch and Omri Nisan Solan, "Automatic continuity of polynomial maps and cocycles",
arXiv:2306.15979, https://arxiv.org/abs/2306.15979 (DOI: https://doi.org/10.1090/proc/17069).
Original paper copyright (c) 2023 Tom Meyerovitch and Omri Nisan Solan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2306_15979.Defs

import Papers.arxiv_2306_15979.MeasureLemma
import Papers.arxiv_2306_15979.RealPolynomial
import TauCeti.MeasureTheory.Group.TypeTags

/-!
# Automatic Continuity of Cocycles and Leibman Polynomial Maps

This file establishes the main automatic continuity theorems of Meyerovitch and Solan:

1. **Automatic continuity of cocycles** (`MulAction.continuous_of_isCocycle_nullMeasurable`):
   for a continuous action of a locally compact Polish group `G` on a Polish space `X` (in
   particular, any locally compact Polish space) and a locally compact Polish target group `H`, any
   cocycle `c : G × X → H` that is continuous in `x ∈ X` for every `g ∈ G` and Haar-null-measurable
   in `g ∈ G` for every `x ∈ X` is jointly continuous on `G × X`.
2. **Automatic continuity from continuous difference operators**
   (`Function.continuous_of_nullMeasurable_continuous_diffOp` and its additive counterpart
   `Function.continuous_of_nullMeasurable_continuous_addDiffOp`): a Haar-null-measurable map
   `f : G → H` between locally compact Polish groups whose difference operators `Δ_g f` are
   continuous for every `g ∈ G` is continuous.
3. **Automatic continuity of Leibman polynomial maps**
   (`Function.continuous_of_isLeibmanPolynomial_nullMeasurable` and its additive counterpart
   `Function.continuous_of_isAddLeibmanPolynomial_nullMeasurable`): every Haar-null-measurable
   Leibman polynomial map of degree at most `d` between locally compact Polish groups is
   continuous.
4. **Characterization of Lebesgue-measurable real polynomial maps**
   (`Function.exists_polynomial_of_isAddLeibmanPolynomial_nullMeasurable` and
   `Function.exists_fin_sum_pow_of_isAddLeibmanPolynomial_nullMeasurable`): every
   Lebesgue-null-measurable function `f : ℝ → ℝ` annihilated by all `(d + 1)`-fold difference
   operators agrees everywhere with a real polynomial of degree at most `d`.
5. **Classical corollaries and concrete witnesses**: Weil's automatic continuity theorem for
   Haar-null-measurable homomorphisms (`MonoidHom.continuous_of_nullMeasurable_polish`) as the
   singleton-action case of the cocycle theorem, Fréchet's theorem on Cauchy's functional equation
   (`Function.exists_mul_of_cauchy_nullMeasurable`) as the `d = 1` real polynomial case, and
   non-degenerate concrete instantiations of the cocycle and real polynomial theorems.

## Main declarations

* `MulAction.continuous_of_isCocycle_nullMeasurable`: joint continuity of Haar-null-measurable
  cocycles that are continuous in the space variable.
* `MonoidHom.continuous_of_nullMeasurable_polish`: Weil's automatic continuity theorem for
  Haar-null-measurable homomorphisms between locally compact Polish groups.
* `Function.continuous_of_nullMeasurable_continuous_diffOp` and
  `Function.continuous_of_nullMeasurable_continuous_addDiffOp`: automatic continuity of
  Haar-null-measurable maps with continuous difference operators.
* `Function.continuous_of_isLeibmanPolynomial_nullMeasurable` and
  `Function.continuous_of_isAddLeibmanPolynomial_nullMeasurable`: automatic continuity of
  Haar-null-measurable Leibman polynomials between locally compact Polish groups.
* `Function.exists_polynomial_of_isAddLeibmanPolynomial_nullMeasurable` and
  `Function.exists_fin_sum_pow_of_isAddLeibmanPolynomial_nullMeasurable`: polynomial
  representation of Lebesgue-null-measurable real maps annihilated by `(d + 1)` difference
  operators.
* `Function.exists_mul_of_cauchy_nullMeasurable`: Fréchet's theorem for Lebesgue-null-measurable
  solutions of Cauchy's functional equation.
* `Function.continuous_quadratic_translation_cocycle` and
  `Function.isAddLeibmanPolynomial_quadratic_real`: concrete non-degenerate witnesses on `ℝ`.

## Source correspondence

* `poly_cocycle_auto_cont.tex`:
  * `\label{thm:aut_cont_cocycle}` (Section 1, lines 217–224; Section 2, lines 312–391):
    `MulAction.continuous_of_isCocycle_nullMeasurable`.
  * Section 1, line 226 (singleton-space specialization to Weil's theorem):
    `MonoidHom.continuous_of_nullMeasurable_polish`.
  * `\label{thm:diff_aut_cont}` (Section 1, lines 182–191, 227):
    `Function.continuous_of_nullMeasurable_continuous_diffOp`,
    `Function.continuous_of_nullMeasurable_continuous_addDiffOp`.
  * `\label{thm:poly_aut_cont}` (Section 1, lines 164–166, 193):
    `Function.continuous_of_isLeibmanPolynomial_nullMeasurable`,
    `Function.continuous_of_isAddLeibmanPolynomial_nullMeasurable`.
  * `\label{thm:poly_R_diff}` (Section 1, lines 124–132):
    `Function.exists_polynomial_of_isAddLeibmanPolynomial_nullMeasurable`,
    `Function.exists_fin_sum_pow_of_isAddLeibmanPolynomial_nullMeasurable`.
  * Section 1, lines 110, 119–123 (Fréchet's theorem):
    `Function.exists_mul_of_cauchy_nullMeasurable`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Pointwise Topology

namespace Papers.arxiv_2306_15979

namespace MulAction

private lemma exists_uniform_mul_inv_radius {H : Type*} [Group H] [MetricSpace H]
    [IsTopologicalGroup H] {K V : Set H} (hK : IsCompact K) (hV : V ∈ 𝓝 (1 : H)) :
    ∃ δ > 0, ∀ h ∈ K, ∀ a b : H, dist a h ≤ δ → dist b h ≤ δ → a * b⁻¹ ∈ V := by
  have hloc : ∀ h ∈ K, ∃ r > 0, ∀ a b : H, dist a h < 2 * r → dist b h < 2 * r → a * b⁻¹ ∈ V := by
    intro h _
    have hcont : ContinuousAt (fun p : H × H ↦ p.1 * p.2⁻¹) (h, h) :=
      (continuous_fst.mul continuous_snd.inv).continuousAt
    have hmem : (fun p : H × H ↦ p.1 * p.2⁻¹) ⁻¹' V ∈ 𝓝 (h, h) := by
      have h1 : (h, h).1 * (h, h).2⁻¹ = 1 := mul_inv_cancel h
      exact hcont.preimage_mem_nhds (by simpa [h1] using hV)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := hmem
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
    refine ⟨min r₁ r₂ / 2, by positivity, fun a b ha hb ↦ ?_⟩
    have ha' : a ∈ U₁ := hball₁ (by
      rw [Metric.mem_ball]
      linarith [min_le_left r₁ r₂])
    have hb' : b ∈ U₂ := hball₂ (by
      rw [Metric.mem_ball]
      linarith [min_le_right r₁ r₂])
    exact hU (mk_mem_prod ha' hb')
  choose r hr_pos hr_spec using hloc
  classical
  let R : H → ℝ := fun h ↦ if hh : h ∈ K then r h hh else 1
  have hR_pos : ∀ h, 0 < R h := fun h ↦ by
    by_cases hh : h ∈ K
    · simp only [R, hh, ↓reduceDIte]
      exact hr_pos h hh
    · simp only [R, hh, ↓reduceDIte]
      norm_num
  have hcov : K ⊆ ⋃ h ∈ K, Metric.ball h (R h) := fun h hh ↦
    mem_biUnion hh (Metric.mem_ball_self (hR_pos h))
  obtain ⟨s, hsK, hsfin, hscov⟩ := hK.elim_finite_subcover_image (fun h _ ↦ Metric.isOpen_ball) hcov
  let sf : Finset H := hsfin.toFinset
  by_cases hs : sf.Nonempty
  · refine ⟨sf.inf' hs (fun h ↦ R h / 2), ?_, ?_⟩
    · change 0 < sf.inf' hs (fun h ↦ R h / 2)
      rw [Finset.lt_inf'_iff]
      intro h _
      linarith [hR_pos h]
    · intro y hy a b ha hb
      obtain ⟨h, hhs, hyh⟩ := mem_iUnion₂.mp (hscov hy)
      have hhsf : h ∈ sf := hsfin.mem_toFinset.mpr hhs
      have hhK : h ∈ K := hsK hhs
      have hδ_le : sf.inf' hs (fun h ↦ R h / 2) ≤ R h / 2 := Finset.inf'_le (fun h ↦ R h / 2) hhsf
      have hyh' : dist y h < R h := Metric.mem_ball.mp hyh
      have hR_eq : R h = r h hhK := by simp only [R, hhK, ↓reduceDIte]
      have ha' : dist a h < 2 * r h hhK := by
        have htri : dist a h ≤ dist a y + dist y h := dist_triangle a y h
        linarith [hR_pos h]
      have hb' : dist b h < 2 * r h hhK := by
        have htri : dist b h ≤ dist b y + dist y h := dist_triangle b y h
        linarith [hR_pos h]
      exact hr_spec h hhK a b ha' hb'
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
    obtain ⟨h, hhs, -⟩ := mem_iUnion₂.mp (hscov hy)
    have hmem : h ∈ sf := hsfin.mem_toFinset.mpr hhs
    rw [hs] at hmem
    exact (Finset.notMem_empty h hmem).elim

private lemma continuousAt_one_of_isCocycle_nullMeasurable
    {G X H : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SeparableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MetricSpace X] [SeparableSpace X]
    [MulAction G X] [ContinuousSMul G X]
    [Group H] [MetricSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [PolishSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {c : G × X → H} (hc : IsCocycle c)
    (hc_cont : ∀ g : G, Continuous fun x : X ↦ c (g, x))
    (hc_meas : ∀ x : X, NullMeasurable (fun g : G ↦ c (g, x)) μ)
    (x₀ : X) :
    ContinuousAt c (1, x₀) := by
  rw [ContinuousAt, hc.map_one x₀]
  intro V hV
  have hL_exh : SigmaCompactSpace G := inferInstance
  have hH_exh : SigmaCompactSpace H := inferInstance
  let L : CompactExhaustion G := CompactExhaustion.choice G
  let K_H : CompactExhaustion H := CompactExhaustion.choice H
  let Y : ℕ → Set X := fun m ↦ (fun g : G ↦ g⁻¹ • x₀) '' L m
  have hY_compact : ∀ m, IsCompact (Y m) := fun m ↦
    (L.isCompact m).image (continuous_inv.smul continuous_const)
  let A : ℕ → ℕ → Set G := fun m n ↦ {g ∈ L m | ∀ x ∈ Y m, c (g, x) ∈ K_H n}
  have hA_meas : ∀ m n, NullMeasurableSet (A m n) μ := by
    intro m n
    obtain ⟨D, hDc, hDdense⟩ := TopologicalSpace.exists_countable_dense (Y m)
    have hEq : A m n = L m ∩ ⋂ y ∈ D, (fun g : G ↦ c (g, y.1)) ⁻¹' K_H n := by
      ext g
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
      refine and_congr_right fun _ ↦ ⟨fun h y _ ↦ h y.1 y.2, fun h x hx ↦ ?_⟩
      have hcl : IsClosed {y : Y m | c (g, y.1) ∈ K_H n} :=
        (K_H.isCompact n).isClosed.preimage ((hc_cont g).comp continuous_subtype_val)
      have hsub : D ⊆ {y : Y m | c (g, y.1) ∈ K_H n} := fun y hy ↦ h y hy
      have hcl_sub := hcl.closure_subset_iff.mpr hsub
      rw [hDdense.closure_eq] at hcl_sub
      exact hcl_sub (mem_univ ⟨x, hx⟩)
    rw [hEq]
    refine (L.isCompact m).isClosed.measurableSet.nullMeasurableSet.inter ?_
    exact NullMeasurableSet.biInter hDc fun y _ ↦
      hc_meas y.1 (K_H.isCompact n).isClosed.measurableSet
  have hA_cov : (⋃ p : ℕ × ℕ, A p.1 p.2) = univ := by
    ext g
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := mem_iUnion.mp (L.iUnion_eq.symm ▸ mem_univ g)
    have himg : IsCompact ((fun x : X ↦ c (g, x)) '' Y m) :=
      (hY_compact m).image (hc_cont g)
    obtain ⟨n, hn⟩ := K_H.exists_superset_of_isCompact himg
    refine ⟨(m, n), hm, fun x hx ↦ hn (mem_image_of_mem _ hx)⟩
  have huniv_pos : 0 < μ univ := isOpen_univ.measure_pos μ univ_nonempty
  have hex_mn : ∃ p : ℕ × ℕ, 0 < μ (A p.1 p.2) := by
    by_contra hall
    push Not at hall
    have hnull : μ (⋃ p : ℕ × ℕ, A p.1 p.2) = 0 :=
      measure_iUnion_null fun p ↦ nonpos_iff_eq_zero.mp (hall p)
    rw [hA_cov] at hnull
    exact huniv_pos.ne' hnull
  obtain ⟨⟨m₀, n₀⟩, hE₀_pos⟩ := hex_mn
  set E₀ : Set G := A m₀ n₀
  set K : Set H := K_H n₀
  have hE₀_nm : NullMeasurableSet E₀ μ := hA_meas m₀ n₀
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := exists_uniform_mul_inv_radius (K_H.isCompact n₀) hV
  let F : G × G → H := fun p ↦ c (p.1, p.2⁻¹ • x₀)
  have hF_cont : ∀ g₁ : G, Continuous fun g₂ : G ↦ F (g₁, g₂) := fun g₁ ↦
    (hc_cont g₁).comp (continuous_inv.smul continuous_const)
  have hF_meas : ∀ g₂ : G, NullMeasurable (fun g₁ : G ↦ F (g₁, g₂)) μ := fun g₂ ↦
    hc_meas (g₂⁻¹ • x₀)
  obtain ⟨E₁, hE₁E₀, hE₁m, hE₁_pos, hE₁_diam⟩ :=
    MeasureTheory.exists_measurableSet_small_image_diam μ hF_cont hF_meas
      (by positivity : 0 < δ / 2) hE₀_nm hE₀_pos
  have hE₁_ne : E₁.Nonempty := nonempty_of_measure_ne_zero hE₁_pos.ne'
  obtain ⟨g₀, hg₀E₁⟩ := hE₁_ne
  set h₀ : H := F (g₀, g₀)
  have hh₀K : h₀ ∈ K := by
    have hg₀E₀ : g₀ ∈ E₀ := hE₁E₀ hg₀E₁
    exact hg₀E₀.2 (g₀⁻¹ • x₀) (mem_image_of_mem _ hg₀E₀.1)
  have hE₁_ball : ∀ g₁ ∈ E₁, ∀ g₂ ∈ E₁, dist (c (g₁, g₂⁻¹ • x₀)) h₀ < δ / 2 := fun g₁ hg₁ g₂ hg₂ ↦
    hE₁_diam g₁ hg₁ g₂ hg₂ g₀ hg₀E₁ g₀ hg₀E₁
  obtain ⟨E₂, hE₂E₁, hE₂c, hE₂_pos⟩ := hE₁m.exists_lt_isCompact hE₁_pos
  let Wk : ℕ → Set X := fun k ↦ Metric.ball x₀ (1 / ((k : ℝ) + 1))
  let B : ℕ → Set G := fun k ↦
    {g₁ ∈ E₂ | ∀ g₂ ∈ E₂, ∀ x ∈ Wk k, dist (c (g₁, g₂⁻¹ • x)) h₀ ≤ δ}
  have hB_cov : E₂ ⊆ ⋃ k : ℕ, B k := by
    intro g₁ hg₁
    let ψ : G × X → H := fun p ↦ c (g₁, p.1⁻¹ • p.2)
    have hψ_cont : Continuous ψ :=
      (hc_cont g₁).comp ((continuous_inv.comp continuous_fst).smul continuous_snd)
    let U_g : Set (G × X) := ψ ⁻¹' Metric.ball h₀ δ
    have hU_open : IsOpen U_g := Metric.isOpen_ball.preimage hψ_cont
    have hprod_sub : E₂ ×ˢ ({x₀} : Set X) ⊆ U_g := by
      rintro ⟨g₂, x⟩ ⟨hg₂, hx⟩
      dsimp only at hg₂ hx
      rw [mem_singleton_iff] at hx
      rw [hx]
      change dist (c (g₁, g₂⁻¹ • x₀)) h₀ < δ
      have hlt : dist (c (g₁, g₂⁻¹ • x₀)) h₀ < δ / 2 :=
        hE₁_ball g₁ (hE₂E₁ hg₁) g₂ (hE₂E₁ hg₂)
      linarith
    obtain ⟨O_G, O_X, hOG_open, hOX_open, hE₂OG, hx₀OX, hO_sub⟩ :=
      generalized_tube_lemma hE₂c isCompact_singleton hU_open hprod_sub
    have hx₀_mem : x₀ ∈ O_X := hx₀OX (mem_singleton x₀)
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hOX_open x₀ hx₀_mem
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
    refine mem_iUnion.mpr ⟨k, hg₁, fun g₂ hg₂ x hx ↦ ?_⟩
    have hx_OX : x ∈ O_X := hr_ball (Metric.ball_subset_ball hk.le hx)
    have hmem : (g₂, x) ∈ U_g := hO_sub (mk_mem_prod (hE₂OG hg₂) hx_OX)
    exact (Metric.mem_ball.mp hmem).le
  have hB_meas : ∀ k : ℕ, NullMeasurableSet (B k) μ := by
    intro k
    obtain ⟨D_G, hDGc, hDGdense⟩ := TopologicalSpace.exists_countable_dense E₂
    obtain ⟨D_X, hDXc, hDXdense⟩ := TopologicalSpace.exists_countable_dense (Wk k)
    have hEq : B k = E₂ ∩
        ⋂ g₂ ∈ D_G, ⋂ x ∈ D_X, (fun g₁ : G ↦ c (g₁, g₂.1⁻¹ • x.1)) ⁻¹' Metric.closedBall h₀ δ := by
      ext g₁
      simp only [B, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, Metric.mem_closedBall]
      refine and_congr_right fun _ ↦ ⟨fun h g₂ _ x _ ↦ h g₂.1 g₂.2 x.1 x.2, fun h g₂ hg₂ x hx ↦ ?_⟩
      let S : Set (E₂ × Wk k) := {p | dist (c (g₁, p.1.1⁻¹ • p.2.1)) h₀ ≤ δ}
      have hS_closed : IsClosed S :=
        isClosed_le
          (((hc_cont g₁).comp
            ((continuous_inv.comp (continuous_subtype_val.comp continuous_fst)).smul
              (continuous_subtype_val.comp continuous_snd))).dist continuous_const)
          continuous_const
      have hD_prod_dense : Dense (D_G ×ˢ D_X) := hDGdense.prod hDXdense
      have hsub : D_G ×ˢ D_X ⊆ S := fun p hp ↦ h p.1 hp.1 p.2 hp.2
      have hcl_sub := hS_closed.closure_subset_iff.mpr hsub
      rw [hD_prod_dense.closure_eq] at hcl_sub
      exact hcl_sub (mem_univ (⟨g₂, hg₂⟩, ⟨x, hx⟩))
    rw [hEq]
    refine hE₂c.isClosed.measurableSet.nullMeasurableSet.inter ?_
    refine NullMeasurableSet.biInter hDGc fun g₂ _ ↦ ?_
    exact NullMeasurableSet.biInter hDXc fun x _ ↦
      hc_meas (g₂.1⁻¹ • x.1) Metric.isClosed_closedBall.measurableSet
  have hex_k : ∃ k : ℕ, 0 < μ (B k) := by
    by_contra hall
    push Not at hall
    have hnull : μ (⋃ k : ℕ, B k) = 0 :=
      measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hall k)
    exact hE₂_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hB_cov).trans hnull.le))
  obtain ⟨k₀, hBk₀_pos⟩ := hex_k
  set E : Set G := B k₀
  have hE_nm : NullMeasurableSet E μ := hB_meas k₀
  have hU_nhds : E * E⁻¹ ∈ 𝓝 (1 : G) :=
    mem_interior_iff_mem_nhds.mp
      (MeasureTheory.one_mem_interior_mul_inv_of_polish_haar_pos μ hE_nm hBk₀_pos)
  have hW_nhds : Wk k₀ ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (by positivity)
  rw [mem_map, nhds_prod_eq, Filter.mem_prod_iff]
  refine ⟨E * E⁻¹, hU_nhds, Wk k₀, hW_nhds, ?_⟩
  rintro ⟨g, x⟩ ⟨hg, hx⟩
  obtain ⟨g₁, hg₁, g₂', hg₂', rfl⟩ := Set.mem_mul.mp hg
  have hg₂ : g₂'⁻¹ ∈ E := Set.mem_inv.mp hg₂'
  set g₂ : G := g₂'⁻¹
  have hg₂'_eq : g₂' = g₂⁻¹ := (inv_inv g₂').symm
  rw [hg₂'_eq]
  change c (g₁ * g₂⁻¹, x) ∈ V
  rw [hc.map_mul_inv g₁ g₂ x]
  have hd₁ : dist (c (g₁, g₂⁻¹ • x)) h₀ ≤ δ := hg₁.2 g₂ hg₂.1 x hx
  have hd₂ : dist (c (g₂, g₂⁻¹ • x)) h₀ ≤ δ := hg₂.2 g₂ hg₂.1 x hx
  exact hδ_spec h₀ hh₀K _ _ hd₁ hd₂

/-- **Automatic continuity of Haar-measurable cocycles**: let `G` and `H` be locally compact Polish
topological groups and `X` a Polish space on which `G` acts continuously (in particular, any
locally compact Polish space). If `c : G × X → H` is a cocycle such that `x ↦ c (g, x)` is
continuous for every `g : G` and `g ↦ c (g, x)` is `μ`-null-measurable with respect to a left Haar
measure `μ` on `G` for every `x : X`, then `c` is jointly continuous on `G × X`. -/
theorem continuous_of_isCocycle_nullMeasurable
    {G X H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [PolishSpace X]
    [MulAction G X] [ContinuousSMul G X]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [PolishSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure]
    {c : G × X → H} (hc : IsCocycle c)
    (hc_cont : ∀ g : G, Continuous fun x : X ↦ c (g, x))
    (hc_meas : ∀ x : X, NullMeasurable (fun g : G ↦ c (g, x)) μ) :
    Continuous c := by
  have hcont_one : ∀ x₀ : X, ContinuousAt c (1, x₀) := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable G
    let := TopologicalSpace.upgradeIsCompletelyMetrizable X
    let := TopologicalSpace.upgradeIsCompletelyMetrizable H
    exact fun x₀ ↦ continuousAt_one_of_isCocycle_nullMeasurable μ hc hc_cont hc_meas x₀
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, x₀⟩
  have heq : c = fun p : G × X ↦ c (p.1 * g₀⁻¹, g₀ • p.2) * c (g₀, p.2) := by
    ext ⟨g, x⟩
    have hmul := hc.map_mul (g * g₀⁻¹) g₀ x
    rwa [inv_mul_cancel_right] at hmul
  rw [heq]
  have hshift : ContinuousAt (fun p : G × X ↦ (p.1 * g₀⁻¹, g₀ • p.2)) (g₀, x₀) :=
    ((continuous_fst.mul continuous_const).prodMk
      (continuous_const.smul continuous_snd)).continuousAt
  have h1 : ContinuousAt (fun p : G × X ↦ c (p.1 * g₀⁻¹, g₀ • p.2)) (g₀, x₀) := by
    have hcat : ContinuousAt c ((fun p : G × X ↦ (p.1 * g₀⁻¹, g₀ • p.2)) (g₀, x₀)) := by
      dsimp only
      rw [mul_inv_cancel]
      exact hcont_one (g₀ • x₀)
    exact ContinuousAt.comp hcat hshift
  have h2 : ContinuousAt (fun p : G × X ↦ c (g₀, p.2)) (g₀, x₀) :=
    ((hc_cont g₀).comp continuous_snd).continuousAt
  exact h1.mul h2

end MulAction

namespace MonoidHom

/-- **Weil's automatic continuity theorem for locally compact Polish groups**: every
Haar-null-measurable group homomorphism `φ : G →* H` between locally compact Polish groups is
continuous, obtained as the singleton-space case of
`MulAction.continuous_of_isCocycle_nullMeasurable`. -/
theorem continuous_of_nullMeasurable_polish
    {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [PolishSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure]
    (φ : G →* H) (hφ : NullMeasurable φ μ) :
    Continuous φ := by
  let : MulAction G Unit :=
    { smul := fun _ _ ↦ ()
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have : ContinuousSMul G Unit := ⟨continuous_const⟩
  have hc : Continuous (fun p : G × Unit ↦ φ p.1) :=
    MulAction.continuous_of_isCocycle_nullMeasurable (X := Unit) μ
      (MulAction.IsCocycle.of_monoidHom φ)
      (fun g ↦ continuous_const (y := φ g))
      (fun _ ↦ hφ)
  exact hc.comp (continuous_id.prodMk (continuous_const (y := ())))

end MonoidHom

namespace Function

/-- **Automatic continuity from continuous difference operators**: if `f : G → H` is a
Haar-null-measurable function between locally compact Polish groups such that `diffOp g f` is
continuous for every `g : G`, then `f` is continuous. -/
theorem continuous_of_nullMeasurable_continuous_diffOp
    {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [PolishSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → H} (hf : NullMeasurable f μ)
    (hdiff : ∀ g : G, Continuous (diffOp g f)) :
    Continuous f := by
  have hc_cont : ∀ g : G, Continuous fun x : G ↦ MulAction.coboundary f (g, x) := by
    intro g
    have heq : (fun x : G ↦ MulAction.coboundary f (g, x)) = diffOp g f :=
      funext (MulAction.coboundary_self_eq_diffOp f g)
    rw [heq]
    exact hdiff g
  have hc_meas : ∀ x : G, NullMeasurable (fun g : G ↦ MulAction.coboundary f (g, x)) μ := by
    intro x
    have hshift : NullMeasurable (fun g : G ↦ f (g * x)) μ :=
      hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_right μ x)
    have hmul : @Measurable (NullMeasurableSpace G μ) H _ _ (fun g : G ↦ f (g * x) * (f x)⁻¹) :=
      hshift.measurable'.mul measurable_const
    have heq : (fun g : G ↦ MulAction.coboundary f (g, x)) = fun g : G ↦ f (g * x) * (f x)⁻¹ :=
      funext fun g ↦ MulAction.coboundary_apply f g x
    rw [heq]
    exact hmul
  have hc : Continuous (MulAction.coboundary (G := G) f) :=
    MulAction.continuous_of_isCocycle_nullMeasurable μ (MulAction.isCocycle_coboundary f)
      hc_cont hc_meas
  have h1 : Continuous fun g : G ↦ MulAction.coboundary f (g, (1 : G)) * f 1 :=
    (hc.comp (continuous_id.prodMk continuous_const)).mul continuous_const
  have heq : (fun g : G ↦ MulAction.coboundary f (g, (1 : G)) * f 1) = f := by
    ext g
    simp [MulAction.coboundary_apply]
  rwa [heq] at h1

private theorem polishSpace_multiplicative {G : Type*} [TopologicalSpace G] [h : PolishSpace G] :
    PolishSpace (Multiplicative G) := h

/-- **Additive automatic continuity from continuous difference operators**: if `f : G → H` is a
Haar-null-measurable function between locally compact Polish additive groups such that
`addDiffOp g f` is continuous for every `g : G`, then `f` is continuous. -/
theorem continuous_of_nullMeasurable_continuous_addDiffOp
    {G H : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [LocallyCompactSpace H]
    [PolishSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsAddHaarMeasure]
    {f : G → H} (hf : NullMeasurable f μ)
    (hdiff : ∀ g : G, Continuous (addDiffOp g f)) :
    Continuous f := by
  have : PolishSpace (Multiplicative G) := polishSpace_multiplicative
  have : PolishSpace (Multiplicative H) := polishSpace_multiplicative
  let f' : Multiplicative G → Multiplicative H :=
    fun x ↦ Multiplicative.ofAdd (f (Multiplicative.toAdd x))
  have hf' : NullMeasurable f' (μ : Measure (Multiplicative G)) := hf
  have hdiff' : ∀ g : Multiplicative G, Continuous (diffOp g f') := fun g ↦ by
    have heq : diffOp g f' =
        fun x : Multiplicative G ↦ Multiplicative.ofAdd (addDiffOp (Multiplicative.toAdd g) f
          (Multiplicative.toAdd x)) := by
      ext x
      rw [diffOp_apply, addDiffOp_apply]
      rfl
    rw [heq]
    exact hdiff (Multiplicative.toAdd g)
  exact continuous_of_nullMeasurable_continuous_diffOp
    (G := Multiplicative G) (H := Multiplicative H) (μ : Measure (Multiplicative G)) hf' hdiff'

/-- **Automatic continuity of Leibman polynomial maps**: every Haar-null-measurable Leibman
polynomial map `P : G → H` of degree at most `d` between locally compact Polish groups is
continuous. -/
theorem continuous_of_isLeibmanPolynomial_nullMeasurable
    {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [PolishSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure]
    {d : ℕ} {P : G → H} (hP_poly : IsLeibmanPolynomial d P)
    (hP_meas : NullMeasurable P μ) :
    Continuous P := by
  induction d generalizing P with
  | zero =>
    obtain ⟨c, hc⟩ := isLeibmanPolynomial_zero_iff.mp hP_poly
    have hEq : P = fun _ ↦ c := funext hc
    rw [hEq]
    exact continuous_const
  | succ d ih =>
    have hdiff_poly : ∀ g : G, IsLeibmanPolynomial d (diffOp g P) :=
      isLeibmanPolynomial_succ_iff.mp hP_poly
    have hdiff_cont : ∀ g : G, Continuous (diffOp g P) := fun g ↦
      ih (hdiff_poly g) (MeasureTheory.NullMeasurable.diffOp hP_meas g)
    exact continuous_of_nullMeasurable_continuous_diffOp μ hP_meas hdiff_cont

/-- **Automatic continuity of additive Leibman polynomial maps**: every Haar-null-measurable
additive Leibman polynomial map `P : G → H` of degree at most `d` between locally compact Polish
additive groups is continuous. -/
theorem continuous_of_isAddLeibmanPolynomial_nullMeasurable
    {G H : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [LocallyCompactSpace H]
    [PolishSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsAddHaarMeasure]
    {d : ℕ} {P : G → H} (hP_poly : IsAddLeibmanPolynomial d P)
    (hP_meas : NullMeasurable P μ) :
    Continuous P := by
  induction d generalizing P with
  | zero =>
    obtain ⟨c, hc⟩ := isAddLeibmanPolynomial_zero_iff.mp hP_poly
    have hEq : P = fun _ ↦ c := funext hc
    rw [hEq]
    exact continuous_const
  | succ d ih =>
    have hdiff_poly : ∀ g : G, IsAddLeibmanPolynomial d (addDiffOp g P) :=
      isAddLeibmanPolynomial_succ_iff.mp hP_poly
    have hdiff_cont : ∀ g : G, Continuous (addDiffOp g P) := fun g ↦
      ih (hdiff_poly g) (MeasureTheory.NullMeasurable.addDiffOp hP_meas g)
    exact continuous_of_nullMeasurable_continuous_addDiffOp μ hP_meas hdiff_cont

/-- **Characterization of Lebesgue-measurable real polynomial maps (polynomial form)**: if
`f : ℝ → ℝ` is Lebesgue-null-measurable and annihilated by all `(d + 1)`-fold difference
operators (`IsAddLeibmanPolynomial d f`), then `f` agrees everywhere with a real polynomial of
degree at most `d`. -/
theorem exists_polynomial_of_isAddLeibmanPolynomial_nullMeasurable
    {d : ℕ} {f : ℝ → ℝ} (hf_meas : NullMeasurable f volume)
    (hf_poly : IsAddLeibmanPolynomial d f) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ x : ℝ, f x = p.eval x := by
  induction d generalizing f with
  | zero =>
    obtain ⟨c, hc⟩ := isAddLeibmanPolynomial_zero_iff.mp hf_poly
    refine ⟨Polynomial.C c, by simp, fun x ↦ ?_⟩
    rw [hc x, Polynomial.eval_C]
  | succ d ih =>
    have hf_cont : Continuous f :=
      continuous_of_isAddLeibmanPolynomial_nullMeasurable volume hf_poly hf_meas
    have hdiff_poly : ∀ t : ℝ, IsAddLeibmanPolynomial d (addDiffOp t f) :=
      isAddLeibmanPolynomial_succ_iff.mp hf_poly
    have hdiff : ∀ t : ℝ, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧
        ∀ x : ℝ, f (x + t) - f x = q.eval x := by
      intro t
      obtain ⟨q, hq_deg, hq_eq⟩ :=
        ih (MeasureTheory.NullMeasurable.addDiffOp hf_meas t) (hdiff_poly t)
      refine ⟨q, hq_deg, fun x ↦ ?_⟩
      rw [← addDiffOp_eq_add_right t f x, hq_eq x]
    exact Polynomial.exists_polynomial_of_continuous_sub_eq_eval hf_cont hdiff

/-- **Characterization of Lebesgue-measurable real polynomial maps (coefficient-sum form)**: if
`f : ℝ → ℝ` is Lebesgue-null-measurable and annihilated by all `(d + 1)`-fold difference
operators (`IsAddLeibmanPolynomial d f`), then there exist coefficients `a₀, …, a_d ∈ ℝ` such that
`f x = ∑ i : Fin (d + 1), a i * x ^ (i : ℕ)` for all `x : ℝ`. -/
theorem exists_fin_sum_pow_of_isAddLeibmanPolynomial_nullMeasurable
    {d : ℕ} {f : ℝ → ℝ} (hf_meas : NullMeasurable f volume)
    (hf_poly : IsAddLeibmanPolynomial d f) :
    ∃ a : Fin (d + 1) → ℝ, ∀ x : ℝ, f x = ∑ i : Fin (d + 1), a i * x ^ (i : ℕ) :=
  Polynomial.exists_fin_sum_pow_iff_exists_polynomial_natDegree_le.mp
    (exists_polynomial_of_isAddLeibmanPolynomial_nullMeasurable hf_meas hf_poly)

/-- **Fréchet's theorem on Cauchy's functional equation**: every Lebesgue-null-measurable function
`φ : ℝ → ℝ` satisfying `φ (x + y) = φ x + φ y` for all `x, y : ℝ` is linear, i.e., `φ x = a * x`
for some `a : ℝ`, deduced as the `d = 1` case of
`exists_fin_sum_pow_of_isAddLeibmanPolynomial_nullMeasurable`. -/
theorem exists_mul_of_cauchy_nullMeasurable
    {φ : ℝ → ℝ} (hφ_meas : NullMeasurable φ volume)
    (hφ_add : ∀ x y : ℝ, φ (x + y) = φ x + φ y) :
    ∃ a : ℝ, ∀ x : ℝ, φ x = a * x := by
  obtain ⟨hφ_poly, hφ0⟩ := isAddLeibmanPolynomial_one_and_zero_iff.mpr hφ_add
  obtain ⟨a, ha⟩ := exists_fin_sum_pow_of_isAddLeibmanPolynomial_nullMeasurable hφ_meas hφ_poly
  have ha0 : a 0 = 0 := by
    have h0 := ha 0
    rw [Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, mul_zero, add_zero] at h0
    linarith
  refine ⟨a 1, fun x ↦ ?_⟩
  have hx := ha x
  rw [Fin.sum_univ_two] at hx
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one] at hx
  linarith

section ConcreteWitnesses

/-- Non-degenerate concrete instantiation of `MulAction.continuous_of_isCocycle_nullMeasurable` on
the translation action of `Multiplicative ℝ` on `ℝ` with the nontrivial quadratic cocycle
`c (g, x) = ofAdd (toAdd g * x + (toAdd g) ^ 2 / 2)`. -/
theorem continuous_quadratic_translation_cocycle :
    Continuous (fun p : Multiplicative ℝ × ℝ ↦
      Multiplicative.ofAdd
        (Multiplicative.toAdd p.1 * p.2 + (Multiplicative.toAdd p.1) ^ 2 / 2)) := by
  have : PolishSpace (Multiplicative ℝ) := polishSpace_multiplicative
  let : MulAction (Multiplicative ℝ) ℝ :=
    { smul := fun g x ↦ Multiplicative.toAdd g + x
      one_smul := fun x ↦ zero_add x
      mul_smul := fun g₁ g₂ x ↦ add_assoc (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂) x }
  have : ContinuousSMul (Multiplicative ℝ) ℝ := ⟨continuous_fst.add continuous_snd⟩
  let c : Multiplicative ℝ × ℝ → Multiplicative ℝ :=
    fun p ↦
      Multiplicative.ofAdd (Multiplicative.toAdd p.1 * p.2 + (Multiplicative.toAdd p.1) ^ 2 / 2)
  have hc : MulAction.IsCocycle c := by
    rw [MulAction.isCocycle_iff]
    intro g₁ g₂ x
    change Multiplicative.ofAdd
      ((Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) * x +
        (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) ^ 2 / 2) =
      Multiplicative.ofAdd
        ((Multiplicative.toAdd g₁ * (Multiplicative.toAdd g₂ + x) +
          (Multiplicative.toAdd g₁) ^ 2 / 2) +
          (Multiplicative.toAdd g₂ * x + (Multiplicative.toAdd g₂) ^ 2 / 2))
    congr 1
    ring
  have hc_cont : ∀ g : Multiplicative ℝ, Continuous fun x : ℝ ↦ c (g, x) := fun g ↦ by
    change Continuous (fun x : ℝ ↦ Multiplicative.toAdd g * x + (Multiplicative.toAdd g) ^ 2 / 2)
    exact (continuous_const.mul continuous_id).add continuous_const
  have hc_meas : ∀ x : ℝ, NullMeasurable (fun g : Multiplicative ℝ ↦ c (g, x))
      ((volume : Measure ℝ) : Measure (Multiplicative ℝ)) := fun x ↦ by
    have hcont : Continuous (fun g : ℝ ↦ g * x + g ^ 2 / 2) :=
      (continuous_id.mul continuous_const).add ((continuous_id.pow 2).div_const 2)
    exact hcont.measurable.nullMeasurable
  exact MulAction.continuous_of_isCocycle_nullMeasurable
    (G := Multiplicative ℝ) (X := ℝ) (H := Multiplicative ℝ)
    ((volume : Measure ℝ) : Measure (Multiplicative ℝ)) hc hc_cont hc_meas

/-- Non-degenerate concrete instantiation of `IsAddLeibmanPolynomial 2` and
`exists_polynomial_of_isAddLeibmanPolynomial_nullMeasurable` on the real quadratic function
`x ↦ x ^ 2 + 3 * x + 1`. -/
theorem isAddLeibmanPolynomial_quadratic_real :
    IsAddLeibmanPolynomial 2 (fun x : ℝ ↦ x ^ 2 + 3 * x + 1) := by
  rw [isAddLeibmanPolynomial_def]
  intro g x
  simp only [List.ofFn_succ, List.ofFn_zero, iterAddDiffOp_cons, iterAddDiffOp_nil, addDiffOp_apply]
  ring

end ConcreteWitnesses

end Function

end Papers.arxiv_2306_15979
