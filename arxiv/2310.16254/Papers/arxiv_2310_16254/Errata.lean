module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Li Cheng, Lishan Liu, Linsen Xie,
   "Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
   Hilbertian Bochner Spaces", arXiv:2310.16254v1, https://arxiv.org/abs/2310.16254v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16254.BochnerSpaces
public import Papers.arxiv_2310_16254.TrigL2

/-!
# Counterexamples for Source Statement Discrepancies in `arXiv:2310.16254`

Compiling counterexamples on genuine Hilbert and Bochner spaces illustrating the four statement
discrepancies recorded in `README.md#formalization-notes` for
Jinlu Li, Li Cheng, Lishan Liu, and Linsen Xie,
*Directional Differentiability of the Metric Projection Operator in Hilbert Spaces and
Hilbertian Bochner Spaces* (`arXiv:2310.16254`):

* `Papers.«arxiv-2310.16254».counterexample_eq_1_6`: failure of the unamended variational
  inequality `⟪x - u, u - z⟫_ℝ ≥ ‖x - u‖ ^ 2` in `Proposition 1.1(iii)` (`(1.6)`).
* `Papers.«arxiv-2310.16254».counterexample_lemma_6_1_i`: basis-index parity reversal in
  `Lemma 6.1(i)` for odd functions in `L^2([-\pi, \pi])`.
* `Papers.«arxiv-2310.16254».counterexample_corollary_6_2_c`: missing positive-part truncation in
  `Corollary 6.2(c)` for odd functions in `L^2([-\pi, \pi])`.
* `Papers.«arxiv-2310.16254».counterexample_corollary_7_1_iii`: strict vs. non-strict inequality
  and overlapping branch conditions in `Corollary 7.1(iii)`.
-/

public section

namespace Papers.arxiv_2310_16254

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

/-- **Counterexample to `Proposition 1.1(iii)` (`(1.6)`)**: On `H = ℝ` with `C = {0}`, `x = 1`,
and `u = P_C(1) = 0`, taking `z = 0 ∈ C` yields `⟪x - u, u - z⟫_ℝ = 0 < 1 = ‖x - u‖ ^ 2`. -/
theorem counterexample_eq_1_6 :
    let C : Set ℝ := {0}
    let hCne : C.Nonempty := ⟨0, rfl⟩
    let hCcl : IsClosed C := isClosed_singleton
    let hCcvx : Convex ℝ C := convex_singleton 0
    let u := metricProj C hCne hCcl hCcvx (1 : ℝ)
    u = 0 ∧ ∃ z ∈ C, ⟪(1 : ℝ) - u, u - z⟫_ℝ < ‖(1 : ℝ) - u‖ ^ 2 := by
  intro C hCne hCcl hCcvx u
  have hu : u = 0 := metricProj_mem hCne hCcl hCcvx 1
  refine ⟨hu, 0, rfl, ?_⟩
  rw [hu]
  norm_num

/-- **Counterexample to `Lemma 6.1(i)`**: In `L^2([-π, π])` with the trigonometric orthonormal
basis `(6.1)`/`(6.3)`, the third basis element `e_3` (`trigLp 2`, representing `sin(t) / √π`) lies
in `K ∩ O \ {0}`, yet `⟪e_3, e_3⟫_ℝ = 1 ≠ 0` while `⟪e_3, e_2⟫_ℝ = 0`, contradicting
`M_g ⊇ {1, 3, 5, ...}`. -/
theorem counterexample_lemma_6_1_i :
    let g := trigLp 2
    g ∈ trigPosCone ∧ g ∈ oddL2Submodule ∧ g ≠ 0 ∧
      ⟪g, trigLp 2⟫_ℝ ≠ 0 ∧ ⟪g, trigLp 1⟫_ℝ = 0 := by
  intro g
  have horth := orthonormal_iff_ite.1 orthonormal_trigLp
  have hgK : g ∈ trigPosCone := by
    rw [mem_basisPosCone_iff]
    intro n
    rw [trigHilbertBasis_apply, horth 2 n]
    split_ifs <;> norm_num
  have hgO : g ∈ oddL2Submodule := by
    rw [mem_oddL2Submodule_iff]
    refine ⟨?_, fun m hm => ?_⟩
    · have h0 := horth 2 0
      rw [inner_trigLp_zero] at h0
      exact (mul_eq_zero.mp (by simpa [g] using h0)).resolve_left (by positivity)
    · have hcos := horth 2 (2 * m - 1)
      have hne : (2 : ℕ) ≠ 2 * m - 1 := by omega
      simp only [hne, ↓reduceIte] at hcos
      rw [inner_trigLp_two_mul_sub_one _ hm] at hcos
      exact (mul_eq_zero.mp (by simpa [g] using hcos)).resolve_left (by positivity)
  have hg_self : ⟪g, trigLp 2⟫_ℝ = 1 := by
    simpa [g] using horth 2 2
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hg_self
    norm_num at hg_self
  have hg_cos1 : ⟪g, trigLp 1⟫_ℝ = 0 := by
    simpa [g] using horth 2 1
  exact ⟨hgK, hgO, hg0, by rw [hg_self]; norm_num, hg_cos1⟩

/-- **Counterexample to `Corollary 6.2(c)`**: For `f = e_3 - e_5` (`trigLp 2 - trigLp 4`,
representing `(sin(t) - sin(2t)) / √π`), we have `f ∈ O \ (K ∪ K^{⋈})` and `P_K(f) = e_3 ≠ f`,
whereas the untruncated sine series in `Corollary 6.2(c)` sums to `f`. -/
theorem counterexample_corollary_6_2_c :
    let f := trigLp 2 - trigLp 4
    f ∈ oddL2Submodule ∧ f ∈ (trigPosCone ∪ trigDualCone)ᶜ ∧
      metricProj trigPosCone (basisPosCone_nonempty trigHilbertBasis)
        (isClosed_basisPosCone trigHilbertBasis)
        (convex_basisPosCone trigHilbertBasis) f = trigLp 2 ∧
      trigLp 2 ≠ f := by
  intro f
  have horth := orthonormal_iff_ite.1 orthonormal_trigLp
  have hmem_odd (m : ℕ) (hm : 1 ≤ m) : trigLp (2 * m) ∈ oddL2Submodule := by
    rw [mem_oddL2Submodule_iff]
    refine ⟨?_, fun k hk => ?_⟩
    · have h0 := horth (2 * m) 0
      have hne : 2 * m ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at h0
      rw [inner_trigLp_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    · have hcos := horth (2 * m) (2 * k - 1)
      have hne : 2 * m ≠ 2 * k - 1 := by omega
      simp only [hne, ↓reduceIte] at hcos
      rw [inner_trigLp_two_mul_sub_one _ hk] at hcos
      exact (mul_eq_zero.mp hcos).resolve_left (by positivity)
  have hfO : f ∈ oddL2Submodule :=
    oddL2Submodule.sub_mem (hmem_odd 1 le_rfl) (hmem_odd 2 (by norm_num))
  have hf_compl : f ∈ (trigPosCone ∪ trigDualCone)ᶜ := by
    rw [Set.mem_compl_iff, Set.mem_union, not_or]
    refine ⟨fun hfK => ?_, fun hfD => ?_⟩
    · have h4 := mem_basisPosCone_iff.mp hfK 4
      rw [trigHilbertBasis_apply, inner_sub_left, horth 2 4, horth 4 4] at h4
      norm_num at h4
    · have h2 := (mem_basisDualCone_iff.mp hfD) 2
      rw [trigHilbertBasis_apply, inner_sub_left, horth 2 2, horth 4 2] at h2
      norm_num at h2
  have hproj : metricProj trigPosCone (basisPosCone_nonempty trigHilbertBasis)
      (isClosed_basisPosCone trigHilbertBasis)
      (convex_basisPosCone trigHilbertBasis) f = trigLp 2 := by
    symm
    have hgK : trigLp 2 ∈ trigPosCone := by
      rw [mem_basisPosCone_iff]
      intro n
      rw [trigHilbertBasis_apply, horth 2 n]
      split_ifs <;> norm_num
    rw [eq_metricProj_iff_inner_ge_zero (basisPosCone_nonempty trigHilbertBasis)
      (isClosed_basisPosCone trigHilbertBasis) (convex_basisPosCone trigHilbertBasis) hgK]
    intro z hz
    have hsub : f - trigLp 2 = -trigLp 4 := by
      dsimp [f]
      abel
    rw [hsub, inner_neg_left, inner_sub_right, horth 4 2, real_inner_comm]
    norm_num
    simpa [trigHilbertBasis_apply] using mem_basisPosCone_iff.mp hz 4
  have hne : trigLp 2 ≠ f := by
    intro heq
    have h4 : ⟪trigLp 2, trigLp 4⟫_ℝ = ⟪f, trigLp 4⟫_ℝ := congrArg (fun x => ⟪x, trigLp 4⟫_ℝ) heq
    rw [inner_sub_left, horth 2 4, horth 4 4] at h4
    norm_num at h4
  exact ⟨hfO, hf_compl, hproj, hne⟩

local instance instProbBoolHalfCount :
    IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.count : Measure Bool) := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by
    ext b
    cases b <;> simp
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, huniv]
  rw [measure_union (by simp) (measurableSet_singleton _),
    Measure.count_singleton, Measure.count_singleton, one_add_one_eq_two, one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- **Counterexample to `Corollary 7.1(iii)`**: On `S = Bool` with the uniform probability measure
and `H = L^2([-π, π])` equipped with `trigHilbertBasis`, taking
`g = 1_{\{true\}} ⊗ e_1 ∈ ∂K \ {0}` and `f = 1_{\{true\}} ⊗ e_1 - 1_{\{false\}} ⊗ e_2` gives
`f ∈ P_K⁻¹(g)` and `f ≠ g`, yet on the positive-measure event `{false}` we have
`⟪g false, e_1⟫_ℝ = 0` while `⟪f false, e_1⟫_ℝ = 0` is not strictly negative. -/
theorem counterexample_corollary_7_1_iii :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
    let g : Lp (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 2 μ :=
      indicatorConstLp 2 (measurableSet_singleton true) (by simp) (trigLp 0)
    let f : Lp (Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) 2 μ :=
      indicatorConstLp 2 (measurableSet_singleton true) (by simp) (trigLp 0) -
        indicatorConstLp 2 (measurableSet_singleton false) (by simp) (trigLp 1)
    g ∈ bochnerPosConeBoundary (μ := μ) trigHilbertBasis \ {0} ∧
      f ∈ metricProj (bochnerPosCone (μ := μ) trigHilbertBasis)
        (bochnerPosCone_nonempty trigHilbertBasis)
        (isClosed_bochnerPosCone trigHilbertBasis)
        (convex_bochnerPosCone trigHilbertBasis) ⁻¹' {g} ∧
      f ≠ g ∧
      0 < μ {false} ∧
      ∀ᵐ s ∂μ, s = false →
        ⟪g s, trigHilbertBasis 0⟫_ℝ = 0 ∧ ¬ ⟪f s, trigHilbertBasis 0⟫_ℝ < 0 := by
  intro μ g f
  have horth := orthonormal_iff_ite.1 orthonormal_trigLp
  have hg_ae : (g : Bool → _) =ᵐ[μ] ({true} : Set Bool).indicator (fun _ => trigLp 0) :=
    indicatorConstLp_coeFn
  have hf_ae : (f : Bool → _) =ᵐ[μ] fun s =>
      ({true} : Set Bool).indicator (fun _ => trigLp 0) s -
        ({false} : Set Bool).indicator (fun _ => trigLp 1) s := by
    filter_upwards [Lp.coeFn_sub
        (indicatorConstLp 2 (measurableSet_singleton true) (by simp) (trigLp 0))
        (indicatorConstLp 2 (measurableSet_singleton false) (by simp) (trigLp 1)),
      indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := measurableSet_singleton true)
        (hμs := by simp) (c := trigLp 0),
      indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := measurableSet_singleton false)
        (hμs := by simp) (c := trigLp 1)] with s hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hgK : g ∈ bochnerPosCone (μ := μ) trigHilbertBasis := by
    rw [mem_bochnerPosCone_iff]
    intro n
    filter_upwards [hg_ae] with s hs
    rw [hs, trigHilbertBasis_apply]
    cases s <;> simp [horth 0 n]
    split_ifs <;> norm_num
  have hfalse_pos : 0 < μ {false} := by
    simp [μ]
  have htrue_pos : 0 < μ {true} := by
    simp [μ]
  have hfalse_ae : ∀ᵐ s ∂μ, s = false → g s = 0 ∧ f s = -trigLp 1 := by
    filter_upwards [hg_ae, hf_ae] with s hgs hfs hsf
    subst hsf
    simp [hgs, hfs]
  have htrue_ae : ∀ᵐ s ∂μ, s = true → g s = trigLp 0 ∧ f s = trigLp 0 := by
    filter_upwards [hg_ae, hf_ae] with s hgs hfs hst
    subst hst
    simp [hgs, hfs]
  have hg_bnd : g ∈ bochnerPosConeBoundary (μ := μ) trigHilbertBasis := by
    rw [mem_bochnerPosConeBoundary_iff]
    refine ⟨hgK, 0, lt_of_lt_of_le hfalse_pos (measure_mono_ae ?_)⟩
    filter_upwards [hfalse_ae] with s hs hsf
    rw [mem_singleton_iff] at hsf
    rw [(hs hsf).1, inner_zero_left]
  have hg0 : g ≠ 0 := by
    intro h0
    have hzero_ae : ∀ᵐ s ∂μ, g s = 0 := by
      filter_upwards [Lp.coeFn_zero (E := Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)))
        (p := 2) (μ := μ)] with s hs
      rw [h0, hs, Pi.zero_apply]
    have htrig0_ne : trigLp 0 ≠ 0 := by
      intro htr
      have h1 := horth 0 0
      rw [htr, inner_zero_left] at h1
      norm_num at h1
    have hsub_ae : ({true} : Set Bool) ≤ᵐ[μ] {s | g s ≠ 0} := by
      filter_upwards [htrue_ae] with s hs hst
      rw [mem_singleton_iff] at hst
      rw [(hs hst).1]
      exact htrig0_ne
    have hnull : μ {true} = 0 :=
      le_bot_iff.mp ((measure_mono_ae hsub_ae).trans (le_of_eq (ae_iff.mp hzero_ae)))
    exact htrue_pos.ne' hnull
  have hfg_ne : f ≠ g := by
    intro hfg
    have hfalse_eq : ∀ᵐ s ∂μ, s = false → f s = g s :=
      Filter.Eventually.of_forall fun s _ => by rw [hfg]
    have hneg_ae : ({false} : Set Bool) ≤ᵐ[μ] {s | (-trigLp 1 : _) = 0} := by
      filter_upwards [hfalse_ae, hfalse_eq] with s hs heq hsf
      rw [mem_singleton_iff] at hsf
      rw [← (hs hsf).2, heq hsf, (hs hsf).1]
    have htrig1_ne : (-trigLp 1 : Lp ℝ 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) ≠ 0 := by
      intro h1
      have horth1 := horth 1 1
      have h1' : trigLp 1 = 0 := neg_eq_zero.mp h1
      rw [h1', inner_zero_left] at horth1
      norm_num at horth1
    have hnull : μ {false} = 0 := by
      have hemp : ({s : Bool | (-trigLp 1 : _) = 0}) = ∅ := by
        ext s
        simp [htrig1_ne]
      rw [hemp] at hneg_ae
      exact le_bot_iff.mp ((measure_mono_ae hneg_ae).trans (by simp))
    exact hfalse_pos.ne' hnull
  have hproj : f ∈ metricProj (bochnerPosCone (μ := μ) trigHilbertBasis)
      (bochnerPosCone_nonempty trigHilbertBasis)
      (isClosed_bochnerPosCone trigHilbertBasis)
      (convex_bochnerPosCone trigHilbertBasis) ⁻¹' {g} := by
    simp only [mem_preimage, mem_singleton_iff]
    symm
    rw [proposition_7_2 trigHilbertBasis hgK]
    intro n
    filter_upwards [htrue_ae, hfalse_ae] with s hst hsf
    cases s
    · obtain ⟨hgs, hfs⟩ := hsf rfl
      rw [hgs, hfs, trigHilbertBasis_apply, inner_zero_left, inner_neg_left, horth 1 n]
      split_ifs with h1n <;> linarith
    · obtain ⟨hgs, hfs⟩ := hst rfl
      rw [hgs, hfs, trigHilbertBasis_apply, horth 0 n]
      split_ifs with h0n <;> linarith
  refine ⟨⟨hg_bnd, hg0⟩, hproj, hfg_ne, hfalse_pos, ?_⟩
  filter_upwards [hfalse_ae] with s hs hsf
  obtain ⟨hgs, hfs⟩ := hs hsf
  rw [hgs, hfs, trigHilbertBasis_apply, inner_zero_left, inner_neg_left, horth 1 0]
  norm_num

end Papers.arxiv_2310_16254
